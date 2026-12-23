import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.LeftModuleColimit
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ZeroLift
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Left modules over the set without points as modules over the algebra

A left module over the set without points is a family over the cut with invertible arrows from
its image to the algebra.  Transporting the family along these arrows puts it strictly over the
algebra, so that it becomes a left module of the restricted left tensored infinity-category.

See more: Lurie, *Higher algebra*, Sections 4.2.1 and 4.8.4.

## Main results

* `InfinityCat.leftModuleFamily.exists_straightening`
* `InfinityCat.leftModuleFamily.exists_hom_leftModulesOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat

/-- An invertible transformation carries coCartesian values to coCartesian values. -/
theorem IsInvertibleTransformation.isCoCartesianEdge_end {X N B : SSet.{u}} {π : N ⟶ B}
    (hπ : InnerFibration π) [Quasicategory N] [Quasicategory B] {H : X ⊗ Δ[1] ⟶ N}
    (hH : IsInvertibleTransformation H) (e : X _⦋1⦌)
    (he : IsCoCartesianEdge π ((ι₀ ≫ H).app _ e)) :
    IsCoCartesianEdge π ((ι₁ ≫ H).app _ e) := by
  let ε : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e
  have hside : ∀ i : Fin 2, SSet.yonedaEquiv (CartesianMonoidalCategory.lift
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫
        CartesianMonoidalCategory.lift (snd _ _ ≫ ε) (fst _ _) ≫ H) =
          (CartesianMonoidalCategory.lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
            H).app _ e := fun i => by
    rw [comp_lift_assoc, lift_snd_assoc, lift_fst, Category.id_comp]
    refine (yonedaEquiv_comp _ H).trans (congrArg (H.app _) (Prod.ext ?_ rfl))
    exact Equiv.apply_symm_apply SSet.yonedaEquiv e
  have hvert : ∀ j : Fin 2, IsCoCartesianEdge π (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
        CartesianMonoidalCategory.lift (snd _ _ ≫ ε) (fst _ _) ≫ H)) := fun j => by
    rw [comp_lift_assoc, lift_snd_assoc, lift_fst, const_comp]
    exact isCoCartesianEdge_of_isInvertibleEdge hπ (Edge.mk' _)
      ((isInvertibleEdge_iff_edge _).1 (hH _))
  exact hside 1 ▸ isCoCartesianEdge_of_square hπ
    (CartesianMonoidalCategory.lift (snd _ _ ≫ ε) (fst _ _) ≫ H) (hside 0 ▸ he) hvert

/-- The cylinder of constant arrows is constant. -/
theorem arrowCylinder_comp_curry_snd {T X : SSet.{u}} (f : T ⟶ X) :
    arrowCylinder (f ≫ curry (snd (Δ[1] : SSet.{u}) X)) = fst _ _ ≫ f := by
  rw [arrowCylinder, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd, braiding_hom_snd_assoc]

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- The algebra as a section of the monoidal infinity-category. -/
noncomputable abbrev algebraSection : NDelta.{u} 1 ⟶ associativeMonoidalTotal q :=
  associativeAlgebraSection (p := associativeMonoidal q) A

/-- The algebra is a section. -/
theorem algebraSection_comp : algebraSection A ≫ associativeMonoidal q = 𝟙 _ :=
  ((vertex_mem_fullSubcomplex_iff _).1 A.2.2).1

/-- Adding the steps to the set without points gives the cut. -/
theorem whiskerLeft_const_addSteps {B : SSet.{u}} :
    (NDelta.{u} 1 ◁ (SSet.const (NMarked.pt 0) : B ⟶ NMarked.{u} Unit)) ≫
      uncurry (NMarked.addSteps ()) = fst _ _ ≫ NMarked.cut := by
  rw [← NMarked.const_addSteps, comp_lift_assoc, Category.comp_id, comp_const]
  refine congrArg (· ≫ uncurry (NMarked.addSteps ())) ?_
  ext d x <;> rfl

variable (q s r) in
/-- The families of the left modules over the set without points. -/
noncomputable abbrev zeroValue :
    NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶
      commutativeModuleRestriction s :=
  pullback.lift ((NDelta.{u} 1 ◁ (fibre (toBase q s r A) (NMarked.pt 0)).ι) ≫ value q s r A)
    (fst _ _) (by
      rw [Category.assoc, value_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, fibre_ι_comp,
        whiskerLeft_const_addSteps])

variable (q s r) in
/-- The arrows from the families of the left modules over the set without points to the
algebra. -/
noncomputable abbrev zeroArrows :
    NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj V :=
  (NDelta.{u} 1 ◁ (fibre (toBase q s r A) (NMarked.pt 0)).ι) ≫ algebraArrows q s r A

/-- The arrows to the algebra keep the steps. -/
theorem zeroArrows_comp_map :
    zeroArrows q s r A ≫ (ihom (Δ[1] : SSet.{u})).map q =
      fst _ _ ≫ curry (snd _ _ ≫ NDelta.cut.{u} 1) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
  refine (evaluation_edges_app A _).1.2.1.trans ?_
  refine (congrArg (fun b => (nervePairArrow (MarkedFin.keepSteps.{u} ())).app d (y.1, b))
    (congrArg (fun φ : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ _ => φ.app d y.2)
      (fibre_ι_comp (toBase q s r A) _) :)).trans ?_
  exact congrArg (fun φ : NDelta.{u} 1 ⟶ _ => φ.app d y.1) const_nervePairArrow_keepSteps.{u}

/-- The arrows to the algebra have these ends. -/
theorem zeroArrows_ends :
    zeroArrows q s r A ≫ arrowEnd V 0 = zeroValue q s r A ≫ pullback.fst _ _ ≫ r ∧
      zeroArrows q s r A ≫ arrowEnd V 1 = fst _ _ ≫ algebraFamily q A := by
  refine ⟨?_, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y =>
    (evaluation_edges_app A _).1.2.2⟩
  rw [pullback.lift_fst_assoc]
  exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => (evaluation_edges_app A _).1.1

variable (q s r) in
/-- The transformation from the images of the families to the algebra. -/
noncomputable abbrev algebraCylinder :
    (NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) ⊗ Δ[1] ⟶
      associativeMonoidalTotal q :=
  pullback.lift (arrowCylinder (zeroArrows q s r A)) (fst _ _ ≫ fst _ _) (by
    rw [arrowCylinder, Category.assoc, ← MonoidalClosed.uncurry_natural_right,
      zeroArrows_comp_map, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      whiskerLeft_snd_assoc, braiding_hom_snd_assoc, Category.assoc])

/-- The ends of the transformation to the algebra. -/
theorem algebraCylinder_ends (hs : r ≫ q = s ≫ NMarked.collapse) :
    ι₀ ≫ algebraCylinder q s r A =
        zeroValue q s r A ≫ commutativeModuleRestrictionToMonoidal q s r hs ∧
      ι₁ ≫ algebraCylinder q s r A = fst _ _ ≫ algebraSection A := by
  constructor <;> refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, ι₀_arrowCylinder, (zeroArrows_ends A).1,
      commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, commutativeModuleRestrictionToMonoidal,
      Category.assoc, pullback.lift_snd, pullback.lift_snd]
  · rw [Category.assoc, pullback.lift_fst, ι₁_arrowCylinder, (zeroArrows_ends A).2,
      Category.assoc]
    rfl
  · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, Category.assoc]
    exact ((congrArg (fst _ _ ≫ ·) (algebraSection_comp A)).trans (Category.comp_id _)).symm

variable (h : IsCommutativeModule q s r)
include h

/-- The transformation to the algebra is invertible. -/
theorem isInvertibleTransformation_algebraCylinder :
    IsInvertibleTransformation (algebraCylinder q s r A) := by
  intro y
  have hq := h.isSymmetricMonoidal
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  have := Straightening.innerFibration_of_isPullback sq hq.isCoCartesianFibration.1
  let E := Edge.mk' (yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ algebraCylinder q s r A))
  have hc : IsCoCartesianEdge q ((pullback.fst q (NDelta.cut.{u} 1)).app _ E.edge) := by
    have e : (pullback.fst q (NDelta.cut.{u} 1)).app _ E.edge =
        ihomEdge ((zeroArrows q s r A).app _ y) := by
      refine (yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc, pullback.lift_fst]
      refine congrArg SSet.yonedaEquiv ?_
      rw [arrowCylinder, lift_braiding_hom_assoc, MonoidalClosed.uncurry_eq,
        lift_whiskerLeft_assoc, const_comp]
    rw [e]
    exact (arrowOf_edge _) ▸ isCoCartesianEdge_toAlgebraArrow A y.1 y.2.1
  have : Quasicategory (associativeMonoidalTotal q) :=
    quasicategory_of_innerFibration (pullback.snd q (NDelta.cut.{u} 1))
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_of_invStruct_map E
    (IsCoCartesianEdge.of_isPullback sq hc) (p := pullback.snd q (NDelta.cut.{u} 1))
    ⟨(Edge.InvStruct.invStructId y.1).ofEq (by
      refine Eq.symm ((yonedaEquiv_comp _ _).symm.trans ?_)
      rw [Category.assoc, pullback.lift_snd, lift_fst_assoc, const_comp]
      exact yonedaEquiv_const_edge _)⟩
  exact (isInvertibleEdge_iff_edge E).2 ⟨I⟩

/-- **Straightening**: the families of the left modules over the set without points are moved
to families strictly over the algebra, by an invertible transformation. -/
theorem exists_straightening :
    ∃ H : (NDelta.{u} 1 ⊗ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) ⊗ Δ[1] ⟶
        commutativeModuleRestriction s,
      ι₀ ≫ H = zeroValue q s r A ∧
      H ≫ commutativeModuleRestrictionToMonoidal q s r h.comp_eq = algebraCylinder q s r A ∧
      IsInvertibleTransformation H :=
  h.isLeftTensored.isIsofibration.exists_lift_transformation _ _
    (algebraCylinder_ends A h.comp_eq).1.symm (isInvertibleTransformation_algebraCylinder A h)

/-- Families over the algebra with coCartesian values give left modules over it. -/
theorem exists_hom_leftModulesOver {T : SSet.{u}}
    (G : NDelta.{u} 1 ⊗ T ⟶ commutativeModuleRestriction s)
    (hG : G ≫ commutativeModuleRestrictionToMonoidal q s r h.comp_eq = fst _ _ ≫ algebraSection A)
    (hc : ∀ (x : T _⦋0⦌) e, NDelta.IsLastVertexEdge e →
      IsCoCartesianEdge (pullback.snd s NMarked.cut.{u}) (G.app _ (e, T.σ 0 x))) :
    ∃ g : T ⟶ leftModulesOver (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) A,
      uncurry (g ≫ leftModulesOverIncl (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) A) = G := by
  obtain ⟨g₀, hg₀⟩ := exists_hom_sections G hG
  obtain ⟨ε, hε⟩ := exists_iso_fullSubcomplex_leftModulesOver
    (r := commutativeModuleRestrictionToMonoidal q s r h.comp_eq) A
  refine ⟨Subcomplex.lift g₀ (range_le_fullSubcomplex _ fun x => ?_) ≫ ε.hom, ?_⟩
  · change IsLeftModule _ _ ((homVertexEquiv _ _).symm
      ((g₀ ≫ (sections _ (algebraSection A)).ι).app _ x))
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    erw [hg₀]
    refine ⟨?_, fun e he => ?_⟩
    · rw [Category.assoc, hG, lift_fst_assoc, Category.id_comp]
      exact (vertex_mem_fullSubcomplex_iff _).1 A.2.2
    · rw [commutativeModuleRestrictionToMonoidal, associativeMonoidal, pullback.lift_snd]
      have := hc x e he
      rwa [← SSet.const_app_one_eq_σ x e] at this
  · rw [Category.assoc, hε, Subcomplex.lift_ι_assoc, hg₀]

end leftModuleFamily

end InfinityCat
