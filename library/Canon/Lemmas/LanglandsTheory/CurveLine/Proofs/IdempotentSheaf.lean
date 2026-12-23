import Canon.Lemmas.DerivedGeometry.InvertibleSheaf
import Canon.Lemmas.DerivedGeometry.PerfectStacks.PerfectDualisable
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.MappingSimplexDescent
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Idempotent sheaves with trivial values are trivial

Let restriction of sheaves on `Y` to a family `j` of dg points be an equivalence, as for the
classical points of finite type of the de Rham prestack of a smooth scheme.  Isomorphisms and
duals of sheaves are then seen on the family.  So a sheaf whose values there are those of the
structure sheaf is invertible, and if it is its own square it is the structure sheaf.

## Main results

* `LanglandsTheory.isInvertibleEdge_of_forall_restrict`
* `LanglandsTheory.isDualisable_of_forall_restrict`
* `LanglandsTheory.sheafClass_eq_one_of_idempotent`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {P : SSet.{u + 1}}
  {j : P ⟶ (dgPoints Y : SSet.{u + 1})}
  (hj : InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ NFin.{u + 1}) j))

include hj in
/-- An edge of sheaves that is invertible at the points of the family is invertible. -/
theorem isInvertibleEdge_of_forall_restrict {x x' : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : Edge x x')
    (h : ∀ p, (moduleFamily k).IsInvertibleEdge ((coCartesianSectionsEval (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1}) (j.app _ p)).app _ e.edge.1)) :
    IsInvertibleEdge e := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have := quasicategory_coCartesianSections_of_innerFibration (moduleFamilyProj k)
    (j ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1})
  let R := coCartesianSectionsRestrict (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ NFin.{u + 1}) j
  have hbase : ((QCohTensor Y).ι ≫ snd _ _).app _ e.edge.1 =
      NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) :=
    (congrArg (fun φ : (QCoh Y : SSet.{u + 1}) ⟶ NFin.{u + 1} => φ.app _ e.edge)
      (InfinityCat.fibre_ι_comp (qcohProj Y) (NFin.pt.{u + 1} 1))).trans
        (SSet.const_app_one_eq_σ _ _)
  have he : IsInvertibleEdge (Edge.mk' e.edge.1) := by
    refine IsEquivalence.isInvertibleEdge_of_map hj _ ?_
    refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_coCartesianSections_of_forall
      ((Edge.mk' e.edge.1).map R) (z := NFin.pt.{u + 1} 1) ?_ fun p => ?_)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (coCartesianSectionsRestrict_proj (moduleFamilyProj k) _ j) (op ⦋1⦌)) e.edge.1).trans hbase
    · have hp := ConcreteCategory.congr_hom (NatTrans.congr_app
        (coCartesianSectionsRestrict_eval (moduleFamilyProj k)
          (dgPoints.algebra Y ▷ NFin.{u + 1}) j p) (op ⦋1⦌)) e.edge.1
      simp only [NatTrans.comp_app] at hp
      exact hp.symm ▸ h p
  have : Quasicategory (QCohTensor Y : SSet.{u + 1}) :=
    quasicategory_coCartesianSections_of_innerFibration _ _
  have : InnerFibration (qcohProj Y) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) (qcohProj Y)
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := quasicategory_fibre (qcohProj Y) _
  exact (isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (Straightening.isInvertibleEdge_fibre
      (isSymmetricMonoidal_qcoh Y).isCoCartesianFibration _
      (isCoCartesianEdge_of_isInvertibleEdge
        (isSymmetricMonoidal_qcoh Y).isCoCartesianFibration.1 (Edge.mk' _)
        ((isInvertibleEdge_iff_edge _).1 he))))

include hj in
/-- A sheaf that is dualisable at the points of the family is dualisable. -/
theorem isDualisable_of_forall_restrict [Quasicategory P] (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ p, IsDualisable (modProj ((dgPoints.algebra Y).app _ (j.app _ p)))
      ((InfinityCat.underlyingMap (evaluation Y (j.app _ p))
        (evaluation_proj Y (j.app _ p))).app _ x)) : IsDualisable (qcohProj Y) x := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v) := fun v => by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    exact isSymmetricMonoidal_modProj R
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩
  let f := j ≫ dgPoints.algebra Y
  suffices key : ∀ g, g = f ▷ NFin.{u + 1} → (g = j ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ _) →
      ∀ b : (underlying (coCartesianSectionsProj (moduleFamilyProj k) g) : SSet.{u + 1}) _⦋0⦌,
        (∀ (p : P _⦋0⦌) (w : (underlying (modProj (f.app _ p)) : SSet.{u + 1}) _⦋0⦌),
          (DerivedGeometry.Mod (f.app _ p)).ι.app _ w.1 =
            (coCartesianSectionsEval (moduleFamilyProj k) g p).app _ b.1 →
          IsDualisable (modProj (f.app _ p)) w) →
        IsDualisable (coCartesianSectionsProj (moduleFamilyProj k) g) b by
    refine IsEquivalence.isDualisable_of_app (C := C)
      (D := familyOver.sectionsCategory hq (dgPoints.algebra Y) j)
      (hq.isSymMonFunctor_restrict _ _) hj (key _ (comp_whiskerRight _ _ _).symm rfl _ ?_)
    intro p w hw
    let y := j.app (op ⦋0⦌) p
    have h₀ : evaluation Y y ≫ (DerivedGeometry.Mod _).ι = coCartesianSectionsEval
        (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) y := Subcomplex.lift_ι _ _
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) x.1
    simp only [NatTrans.comp_app] at e
    have hp := ConcreteCategory.congr_hom (NatTrans.congr_app (coCartesianSectionsRestrict_eval
      (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) j p) (op ⦋0⦌)) x.1
    simp only [NatTrans.comp_app] at hp
    have hwx : w = (InfinityCat.underlyingMap (evaluation Y y) (evaluation_proj Y y)).app
        (op ⦋0⦌) x := by
      refine Subtype.ext ?_
      refine Eq.trans ?_ (underlyingMap_app_val _ _ x).symm
      exact Subtype.ext ((hw.trans ((congrArg _ (underlyingMap_app_val _ _ x)).trans hp)).trans
        e.symm)
    rw [hwx]
    exact h p
  rintro _ rfl - b hb
  exact familyOver.isDualisable_of_forall_value hq (f := f)
    (D := fun p => ⟨_, modProj (f.app _ p), hv _⟩)
    (t := fun p => (DerivedGeometry.Mod (f.app _ p)).ι) (fun p => isPullback_mod _) b hb

include hj in
/-- **Evaluations at the points of the family detect isomorphisms** in the monoidal homotopy
category. -/
theorem isIso_homotopyColours_of_forall_restrict [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v))
    {A B : Colours (isOperatorCategory_homotopyIndex
      (⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩ :
        SymmetricMonoidalInfinityCategory.{u + 1}))} (m : A ⟶ B)
    (hm : ∀ p, IsIso ((homotopyColours
      (C := ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩)
      (D := ⟨_, modProj ((dgPoints.algebra Y).app _ (j.app _ p)), hv _⟩)
      (isSymMonFunctor_evaluation hq Y (j.app _ p))).map m)) : IsIso m := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩
  have := isEquivalence_underlyingToColours C
  let U := underlyingToColours C
  suffices key : ∀ {a b} (n : a ⟶ b), (∀ p, IsIso ((homotopyColours (C := C)
      (D := ⟨_, modProj ((dgPoints.algebra Y).app _ (j.app _ p)), hv _⟩)
      (isSymMonFunctor_evaluation hq Y (j.app _ p))).map (U.map n))) → IsIso n by
    let n := U.preimage ((U.objObjPreimageIso A).hom ≫ m ≫ (U.objObjPreimageIso B).inv)
    have : IsIso n := key n fun p => by
      have := hm p
      simp only [n, Functor.map_preimage, Functor.map_comp]
      infer_instance
    rw [show m = (U.objObjPreimageIso A).inv ≫ U.map n ≫ (U.objObjPreimageIso B).hom by simp [n]]
    infer_instance
  intro a b n hn
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : InnerFibration (qcohProj Y) :=
    (isSymmetricMonoidal_qcohProj hq Y).isCoCartesianFibration.1
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := quasicategory_fibre (qcohProj Y) _
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  obtain ⟨x', rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := (QCoh Y : SSet.{u + 1})) n
  refine (isInvertibleEdge_iff_isIso_class e).1
    (isInvertibleEdge_of_forall_restrict hj e fun p => ?_)
  let y := j.app (op ⦋0⦌) p
  let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, modProj ((dgPoints.algebra Y).app _ y), hv _⟩
  have hF := isSymMonFunctor_evaluation hq Y y
  have := isEquivalence_underlyingToColours D
  have : Quasicategory (underlying D.proj : SSet.{u + 1}) := quasicategory_fibre_proj D _
  let g := InfinityCat.underlyingMap (evaluation Y y) hF.1
  have h₁ : IsIso ((underlyingToColours D).map ((hoFunctor.map g).toFunctor.map
      (Truncated.HomotopyCategory.homMk e.toTruncated))) :=
    (NatIso.isIso_map_iff (underlyingColoursIso (C := C) (D := D) hF) _).2 (hn p)
  have := Functor.FullyFaithful.ofFullyFaithful (underlyingToColours D)
  have h₂ : IsIso ((hoFunctor.map g).toFunctor.map
      (Truncated.HomotopyCategory.homMk e.toTruncated)) :=
    this.isIso_of_isIso_map _
  have hI := ((isInvertibleEdge_iff_isIso_class (e.map g)).2 h₂).map
    ((underlying D.proj).ι ≫ (DerivedGeometry.Mod _).ι)
  refine (congrArg _ ?_).mp ((isInvertibleEdge_iff_edge _).1 hI)
  exact congrArg (fun φ : (QCohTensor Y : SSet.{u + 1}) ⟶ moduleFamily k =>
    φ.app _ ((QCoh Y).ι.app _ e.edge))
    (show evaluation Y y ≫ (DerivedGeometry.Mod _).ι =
      coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) y from
      Subcomplex.lift_ι _ _)

variable {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
  (hx : ∀ p, Nonempty (hoObj ((InfinityCat.underlyingMap (evaluation Y (j.app _ p))
      (evaluation_proj Y (j.app _ p))).app _ x) ≅
    hoObj ((InfinityCat.underlyingMap (evaluation Y (j.app _ p))
      (evaluation_proj Y (j.app _ p))).app _ (structureSheaf Y))))

include hj hx in
/-- **An idempotent sheaf with the values of the structure sheaf at the points of the family is
the structure sheaf.** -/
theorem sheafClass_eq_one_of_idempotent [Quasicategory P]
    (h : sheafClass x * sheafClass x = sheafClass x) : sheafClass x = 1 := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v) := fun v => by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    exact isSymmetricMonoidal_modProj R
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩
  obtain ⟨i₀⟩ := nonempty_objColour_iso_unit (C := C)
    ((isUnitVertex_structureSheaf Y).isUnitObject C.isSymmetricMonoidal)
  have h₁ : IsDualisable C.proj (structureSheaf Y) := by
    refine (isDualisable_iff_exactPairing (C := C)).2 ⟨𝟙_ _, ⟨?_⟩⟩
    have : ExactPairing (𝟙_ (Colours (isOperatorCategory_homotopyIndex C)))
      (𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) := exactPairingUnit
    exact exactPairingCongrLeft (Y := 𝟙_ _) i₀
  have hd : IsDualisable C.proj x := by
    refine isDualisable_of_forall_restrict hj x fun p => ?_
    let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
      ⟨_, modProj ((dgPoints.algebra Y).app _ (j.app _ p)), hv _⟩
    exact isDualisable_of_iso (C := D) (hx p).some
      (isDualisable_map (C := C) (D := D) (isSymMonFunctor_evaluation hq Y _) h₁)
  obtain ⟨d, ⟨pd⟩⟩ := (isDualisable_iff_exactPairing (C := C)).1 hd
  let X := objColour (C := C) x
  have hη : IsIso (η_ X d) := by
    refine isIso_homotopyColours_of_forall_restrict hj hq hv _ fun p => ?_
    let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
      ⟨_, modProj ((dgPoints.algebra Y).app _ (j.app _ p)), hv _⟩
    have hF := isSymMonFunctor_evaluation hq Y (j.app (op ⦋0⦌) p)
    let G := homotopyColours (C := C) (D := D) hF
    obtain ⟨i⟩ := hx p
    let t : G.obj X ≅ 𝟙_ _ :=
      ((underlyingColoursIso (C := C) (D := D) hF).app (hoObj x)).symm ≪≫
        (underlyingToColours D).mapIso i ≪≫
        (underlyingColoursIso (C := C) (D := D) hF).app (hoObj (structureSheaf Y)) ≪≫
        G.mapIso i₀ ≪≫ (Functor.Monoidal.εIso G).symm
    let q : ExactPairing (G.obj X) (G.obj d) := Functor.Monoidal.mapExactPairing G X d
    obtain ⟨-, hη⟩ := ExactPairing.isIso_of_tensorIso (p := q) (Y := 𝟙_ _)
      (whiskerRightIso t _ ≪≫ λ_ _) (whiskerLeftIso _ t ≪≫ λ_ _)
    have hη' : IsIso (Functor.LaxMonoidal.ε G ≫ G.map (η_ X d) ≫
      Functor.OplaxMonoidal.δ G X d) := hη
    have : IsIso (G.map (η_ X d) ≫ Functor.OplaxMonoidal.δ G X d) :=
      IsIso.of_isIso_comp_left (Functor.LaxMonoidal.ε G) _
    exact IsIso.of_isIso_comp_right _ (Functor.OplaxMonoidal.δ G X d)
  have := isEquivalence_underlyingToColours C
  obtain ⟨x', hx'⟩ := Truncated.HomotopyCategory.mk_surjective
    (V := (truncation 2).obj (underlyingSSet C)) ((underlyingToColours C).objPreimage d)
  have hone : sheafClass x * sheafClass x' = 1 :=
    (Skeleton.toSkeleton_tensorObj _ _).symm.trans (Prestack.toSkeleton_eq_toSkeleton_iff.2
      ⟨whiskerLeftIso X ((underlyingToColours C).mapIso (eqToIso hx') ≪≫
        (underlyingToColours C).objObjPreimageIso d) ≪≫ (asIso (η_ X d)).symm⟩)
  calc sheafClass x = sheafClass x * (sheafClass x * sheafClass x') := by rw [hone, mul_one]
    _ = sheafClass x * sheafClass x' := by rw [← mul_assoc, h]
    _ = 1 := hone

end LanglandsTheory

end
