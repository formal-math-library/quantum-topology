import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.Loops
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.TorsorSections
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointHomology
import Canon.Lemmas.InfinityCat.CechConerveEdge
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.UnitalLifts.AlgebrasWithUnit
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.TorsorFamilyClasses

/-!
# A sheaf with the classes of a representation at the trivial torsors

For a classifying stack `pt/G` and a representation `V` of `Gᵐ`, some sheaf on the power of the
stack has the classes of `V` along dg points that lift the trivial torsors: the free modules of
the torsors are sections over them, and these are the sheaves.

## Main results

* `LanglandsTheory.exists_sheaf_actionClasses`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Frame LanglandsStatement
open MonoidalClosed (uncurry)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace LanglandsTheory

section Reflect

/-- Maps to dg algebras with equivalent animated algebras are equivalent. -/
theorem areNaturallyEquivalent_of_toAnimated {k : Type u} [CommRing k] {X : SSet.{u + 1}}
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {f g : X ⟶ DGAlgebra k}
    (h : AreNaturallyEquivalent (f ≫ toAnimated k) (g ≫ toAnimated k)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨hD, -, T, hT', -⟩ := hT
  have := hD
  have h' := h.comp_right T
  have hf := hT'.comp_left f
  have hg := hT'.comp_left g
  rw [Category.comp_id, ← Category.assoc] at hf hg
  exact hf.trans (h'.trans hg.symm)

/-- A transformation over a constant vertex whose components are invertible is one in the fibre. -/
theorem isInvertibleTransformation_fibre {A D S : SSet.{u + 1}} {q : D ⟶ S} [InnerFibration q]
    {s : S _⦋0⦌} {h : A ⊗ Δ[1] ⟶ (fibre q s : SSet.{u + 1})}
    (hh : IsInvertibleTransformation (h ≫ (fibre q s).ι)) : IsInvertibleTransformation h := by
  intro a
  let z := SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ h)
  have e : SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ h ≫ (fibre q s).ι) =
      z.1 := (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _)
  have hz : IsInvertibleEdge (Edge.mk' z.1) :=
    InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' _) e (hh a)
  have hq : q.app _ z.1 = S.σ 0 s :=
    ((mem_ofSimplex_vertex_iff s _).1 z.2).trans
      (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S.map r.op s) (Subsingleton.elim _ _))
  obtain ⟨e', he', hi⟩ := exists_invertible_fibre_edge hz hq
  obtain rfl : e' = z := Subtype.ext he'
  exact hi

end Reflect

variable {k : Type u} [Field k] [CharZero k]

section Vertex

variable {K : Type u} [CommRing K] [HopfAlgebra k K]

/-- The modules of sections over the trivial torsors, at all of them at once. -/
def sectionsModules : nerve (TrivialTorsors k K) ⊗ (TrivialTorsors.sections k K : SSet.{u + 1}) ⟶
    moduleFamily k :=
  uncurry ((TrivialTorsors.sections k K).ι ≫ fst _ _)

/-- They lie over the positions of the sections. -/
theorem sectionsModules_toNFin : sectionsModules (k := k) (K := K) ≫ moduleFamilyToNFin k =
    snd _ _ ≫ TrivialTorsors.sectionsProj k K := by
  have h := congrArg (· ≫ snd _ _)
    (uncurry_coCartesianSections_comp (𝟙 (TrivialTorsors.sections k K : SSet.{u + 1})))
  rw [Category.id_comp, Category.id_comp] at h
  simp only [Category.assoc, moduleFamilyProj, lift_snd, whiskerRight_snd] at h
  exact h

/-- The modules of the sections of a family of single modules over the resolutions. -/
theorem exists_section_of_family {F : nerve (TrivialTorsors k K) ⟶ singleModuleFamilies k}
    (hF : F ≫ markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0] =
      TrivialTorsors.resolutionsMap k K) :
    ∃ σ : (TrivialTorsors.sections k K : SSet.{u + 1}) _⦋0⦌,
      (TrivialTorsors.sectionsProj k K).app _ σ = NFin.pt.{u + 1} 1 ∧
      lift (𝟙 _) (SSet.const σ) ≫ sectionsModules = F ≫ moduleValue k := by
  obtain ⟨h, hh, hc⟩ := exists_hom_coCartesianSections (q := moduleFamilyProj k)
    (g := TrivialTorsors.resolutionsMap k K ▷ NFin.{u + 1})
    (fst _ (Δ[0] : SSet.{u + 1}) ≫ F ≫ moduleValue k) (SSet.const (NFin.pt.{u + 1} 1)) (by
      rw [Category.assoc, Category.assoc, comp_moduleValue_proj, hF]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)
    (fun e _ => isCoCartesianEdge_moduleValue (F.app _ e))
  refine ⟨h.app _ (stdSimplex.obj₀Equiv.symm 0), ?_, ?_⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  · rw [sectionsModules]
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).symm.trans ?_
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (h ≫ (TrivialTorsors.sections k K).ι ≫
      fst _ _) (stdSimplex.obj₀Equiv.symm 0)).trans ?_
    rw [hh, ← Category.assoc, lift_fst, Category.id_comp]

/-- An invertible edge of sections from the restriction of a sheaf to a section makes the values
of the sheaf along the restriction the modules of the section. -/
theorem areNaturallyEquivalent_sheafSingle {Y : Prestack k}
    {s : nerve (TrivialTorsors k K) ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}
    (hs : s ▷ NFin.{u + 1} ≫ (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) =
      TrivialTorsors.resolutionsMap k K ▷ NFin.{u + 1})
    (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {σ : (TrivialTorsors.sections k K : SSet.{u + 1}) _⦋0⦌}
    {Φ : nerve (TrivialTorsors k K) ⟶ (singleModules k : SSet.{u + 1})}
    (hΦ : lift (𝟙 _) (SSet.const σ) ≫ sectionsModules = Φ ≫ (singleModules k).ι)
    {kh : Δ[1] ⟶ (TrivialTorsors.sections k K : SSet.{u + 1})}
    (h₀ : kh.app _ (stdSimplex.obj₀Equiv.symm 0) =
      (coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs).app _ E.1)
    (h₁ : kh.app _ (stdSimplex.obj₀Equiv.symm 1) = σ)
    (hN : kh ≫ TrivialTorsors.sectionsProj k K = SSet.const (NFin.pt.{u + 1} 1))
    (hi : IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv kh))) :
    AreNaturallyEquivalent (s ≫ Prestack.sheafSingle E) Φ := by
  have := quasicategory_moduleFamily (k := k)
  have : InnerFibration (moduleFamilyToNFin k) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) (moduleFamilyToNFin k)
  let Hm := nerve (TrivialTorsors k K) ◁ kh ≫ sectionsModules (k := k) (K := K)
  have hHm : Hm ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    simp only [Hm, Category.assoc, sectionsModules_toNFin, whiskerLeft_snd_assoc, hN, comp_const]
  have hends : ∀ i : Fin 2, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Hm =
      lift (𝟙 _) (SSet.const (kh.app _ (stdSimplex.obj₀Equiv.symm i))) ≫ sectionsModules :=
    fun i => by simp only [Hm, ← Category.assoc, lift_whiskerLeft, const_comp]
  refine ⟨Subcomplex.lift Hm (range_le_fibre _ _ _ hHm), ?_, ?_,
    isInvertibleTransformation_fibre fun o => ?_⟩
  · refine (cancel_mono (singleModules k).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, Category.assoc, Prestack.sheafSingle, Subcomplex.lift_ι]
    refine (hends 0).trans ?_
    rw [h₀, Prestack.sectionMap, sectionsModules]
    let j := (coCartesianSections (moduleFamilyProj k)
      (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1})).ι ≫ fst _ _
    have hpre : coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs ≫
        (TrivialTorsors.sections k K).ι ≫ fst _ _ =
          j ≫ (MonoidalClosed.pre s).app (moduleFamily k) := by
      rw [← Category.assoc, coCartesianSectionsRestrictTo_ι, Category.assoc, whiskerRight_fst]
      exact (Category.assoc _ _ _).symm
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).symm.trans ?_
    refine (congrArg (fun g => (homVertexEquiv _ _).symm (g.app _ E.1)) hpre).trans ?_
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).trans ?_
    rw [MonoidalClosed.uncurry_pre_app]
    refine Eq.trans ?_ (congrArg (s ≫ ·) (homVertexEquiv_symm_app_eq_lift_comp_uncurry j E.1).symm)
    simp only [← Category.assoc, lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id]
    exact congrArg (fun c => lift s c ≫ _) (SSet.comp_const s E.1).symm
  · refine (cancel_mono (singleModules k).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι]
    exact (hends 1).trans ((congrArg (fun y => lift (𝟙 _) (SSet.const y) ≫ sectionsModules)
      h₁).trans hΦ)
  · refine InfinityCat.isInvertibleEdge_of_edge_eq ?_
      (hi.map (lift (SSet.const o) (𝟙 _) ≫ sectionsModules))
    refine Eq.trans (b := SSet.yonedaEquiv (kh ≫ lift (SSet.const o) (𝟙 _) ≫ sectionsModules))
      (SSet.yonedaEquiv_comp kh (lift (SSet.const o) (𝟙 _) ≫ sectionsModules)).symm
      (congrArg SSet.yonedaEquiv ?_)
    simp only [Subcomplex.lift_ι, Hm, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
      lift_whiskerLeft, Category.id_comp]

/-- A sheaf inverse to restriction has the modules of the section along the restriction. -/
theorem exists_sheaf_of_section {Y : Prestack k}
    {s : nerve (TrivialTorsors k K) ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}
    (hs : s ▷ NFin.{u + 1} ≫ (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) =
      TrivialTorsors.resolutionsMap k K ▷ NFin.{u + 1})
    {G : (TrivialTorsors.sections k K : SSet.{u + 1}) ⟶ (Prestack.QCohTensor Y : SSet.{u + 1})}
    (hG : G ≫ Prestack.qcohProj Y = TrivialTorsors.sectionsProj k K)
    (hGR : AreNaturallyEquivalentOver (TrivialTorsors.sectionsProj k K)
      (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs) (𝟙 _))
    {σ : (TrivialTorsors.sections k K : SSet.{u + 1}) _⦋0⦌}
    (hσ : (TrivialTorsors.sectionsProj k K).app _ σ = NFin.pt.{u + 1} 1)
    {Φ : nerve (TrivialTorsors k K) ⟶ (singleModules k : SSet.{u + 1})}
    (hΦ : lift (𝟙 _) (SSet.const σ) ≫ sectionsModules = Φ ≫ (singleModules k).ι) :
    ∃ E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌,
      AreNaturallyEquivalent (s ≫ Prestack.sheafSingle E) Φ := by
  obtain ⟨h, h₀, h₁, hq, hh⟩ := hGR.exists_invertibleTransformation
  have hp : (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs) ≫
      TrivialTorsors.sectionsProj k K = TrivialTorsors.sectionsProj k K :=
    (Category.assoc _ _ _).trans ((congrArg (G ≫ ·)
      (coCartesianSectionsRestrictTo_proj s hs)).trans hG)
  have hN : (lift (SSet.const σ) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ h) ≫
      TrivialTorsors.sectionsProj k K = SSet.const (NFin.pt.{u + 1} 1) :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hq.trans (congrArg (fst _ _ ≫ ·) hp)))).trans
      (by rw [lift_fst_assoc, const_comp, hσ])
  have hE₀ : (Prestack.qcohProj Y).app (op ⦋0⦌) (G.app (op ⦋0⦌) σ) = NFin.pt.{u + 1} 1 := by
    rw [← NatTrans.comp_app_apply, hG]
    exact hσ
  let E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌ :=
    show { x // x ∈ (InfinityCat.fibre (Prestack.qcohProj Y) (NFin.pt.{u + 1} 1)).obj (op ⦋0⦌) } from
      ⟨G.app (op ⦋0⦌) σ, (vertex_mem_fibre_iff _ _ _).2 hE₀⟩
  have hv : ∀ i : Fin 2, (lift (SSet.const σ) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ h).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm i) = h.app (op ⦋0⦌) (σ, stdSimplex.obj₀Equiv.symm i) := fun i => by
    simp only [NatTrans.comp_app_apply]
    refine congrArg (h.app (op ⦋0⦌)) (Prod.ext ?_ rfl)
    exact InfinityCat.const_app_vertex σ (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
  have e₀ : (lift (SSet.const σ) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ h).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) =
      (coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs).app (op ⦋0⦌) E.1 :=
    (hv 0).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) σ)
  have e₁ : (lift (SSet.const σ) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ h).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) = σ :=
    (hv 1).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) σ)
  exact ⟨E, areNaturallyEquivalent_sheafSingle hs E hΦ e₀ e₁ hN (hh σ)⟩

end Vertex

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}

/-- **A sheaf on the power of the classifying stack with the classes of the representation**,
along dg points lifting the trivial torsors. -/
theorem exists_sheaf_actionClasses (hη : IsClassifyingStack k H η) {m : ℕ}
    (V : PowerRepresentation k H m) :
    ∃ (E : (Prestack.QCoh (prestackPower BG m) : SSet.{u + 1}) _⦋0⦌)
      (S : PowerTorsor k H m ⥤ ((truncation 2).obj
        (Prestack.dgPoints (prestackPower BG m) : SSet.{u + 1})).HomotopyCategory),
      Nonempty (S ⋙ mapHomotopyCategory ((truncation 2).map
          ((Prestack.dgPoints (prestackPower BG m)).ι ≫ fst _ _)) ≅
        nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (powerClassifyingMap η m).left)) ∧
      HasActionClasses V
        (S ⋙ mapHomotopyCategory ((truncation 2).map (Prestack.sheafSingle E))) := by
  classical
  have hT := isEquivalence_toAnimated (k := k)
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have := quasicategory_singleModules (k := k)
  have := quasicategory_moduleFamily (k := k)
  have : Quasicategory (singleModuleFamilies k) := quasicategory_singleModuleFamilies
  let Y := prestackPower BG m
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨K, _, _, e, hK⟩ := exists_isClassifyingStack_power hη m
  let η' : classifyingPoints k K ⟶ Y.obj :=
    ClassicalPrestack.animatedPointsMap (ClassicalPrestack.classifyingHom e.hom) ≫
      powerClassifyingMap η m
  have hm : IsCoCartesianFamily (moduleFamilyProj k) := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨s, hs, G', hsη, hG', -, hGR⟩ :=
    PerfectStacks.exists_sectionsEquivalence hm (η := η') hK
  -- the free modules, moved over the resolutions
  let b := Module.finBasis k V.carrier
  let ρ := actionHom V b e.hom
  have hρ : IsNaturalAction ρ := isNaturalAction_actionHom V b e.hom
  obtain ⟨L, F, hL, hF⟩ := exists_torsorFamily ρ hρ
  let p := markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0]
  have hsR : (s ≫ (Prestack.dgPoints Y).ι ≫ fst _ _) ≫ Y.proj =
      TrivialTorsors.resolutionsMap k K ≫ toAnimated k := by
    rw [← hs]
    simp only [Category.assoc]
    exact congrArg (s ≫ ·) ((Category.assoc _ _ _).symm.trans
      (Prestack.isPullback_dgPoints Y).w)
  have hbase : AreNaturallyEquivalent (TrivialTorsors.resolutionsMap k K) (F ≫ p) := by
    refine (areNaturallyEquivalent_of_toAnimated hT
      ((areNaturallyEquivalent_torsorFamily ρ hρ hL hF).trans ?_)).symm
    rw [← hsR]
    exact (congrArg (AreNaturallyEquivalent · _) (Over.w η')).mp (hsη.comp_right Y.proj)
  obtain ⟨F', hF', hFF⟩ := exists_eq_hom_of_areNaturallyEquivalent
    (leftFibrations_markedFamiliesProj (isCoCartesianFibration_moduleFamilyProj k)
      (singlePosition k) Δ[0]) F hbase
  obtain ⟨σ, hσ, hσF⟩ := exists_section_of_family hF'
  -- the sheaf
  obtain ⟨E, hE⟩ := exists_sheaf_of_section
    ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) hs)) hG'.1 hGR hσ
    (Φ := F' ≫ toSingleModules k)
    (hσF.trans (by rw [Category.assoc, toSingleModules, Subcomplex.lift_ι]))
  have : Quasicategory (classifyingPoints k K).left :=
    inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (Prestack.dgPoints Y : SSet.{u + 1}) :=
    (Prestack.isEquivalence_dgPoints_fst hT Y).1
  obtain ⟨α₁⟩ := hE.nonempty_iso_hoFunctor
  obtain ⟨α₂⟩ := (hFF.comp_right (toSingleModules k)).nonempty_iso_hoFunctor
  let P : PowerTorsor k H m ⥤ TrivialTorsors k K :=
    (ClassicalPrestack.classifyingHom e.inv).toFunctor
  refine ⟨E, P ⋙ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map s), ?_, ?_⟩
  · obtain ⟨β⟩ := hsη.nonempty_iso_hoFunctor
    refine ⟨Functor.isoWhiskerLeft P (Functor.isoWhiskerLeft nerveToHo
      (eqToIso (mapHomotopyCategory_comp s _).symm ≪≫ β.symm)) ≪≫ eqToIso (CategoryTheory.Functor.ext
        (fun o => show HomotopyCategory.mk
              (V := (truncation 2).obj Y.points)
              ((powerClassifyingMap η m).left.app (op ⦋0⦌)
                ((nerveMap (ClassicalPrestack.classifyingHom e.hom).toFunctor).app (op ⦋0⦌)
                  (nerveEquiv.symm (P.obj o)))) =
            HomotopyCategory.mk ((powerClassifyingMap η m).left.app (op ⦋0⦌) (nerveEquiv.symm o))
          from congrArg _ (congrArg ((powerClassifyingMap η m).left.app (op ⦋0⦌))
            (ComposableArrows.ext₀ rfl)))
        fun o o' f => (exists_homMk_eq_of_edge_eq ((nerve.edgeMk (P.map f)).map η'.left)
          ((nerve.edgeMk f).map (powerClassifyingMap η m).left)
          (congrArg ((powerClassifyingMap η m).left.app (op ⦋1⦌)) ?_)).choose_spec.choose_spec)⟩
    exact (show (nerveMap (ClassicalPrestack.classifyingHom e.hom).toFunctor).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (P.map f)) =
          ComposableArrows.mk₁ ((ClassicalPrestack.classifyingHom e.hom).toFunctor.map (P.map f))
      from ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm).trans
      (congrArg ComposableArrows.mk₁ (ActedFunctor.QuotientPoint.Hom.ext rfl
        (ConcreteCategory.congr_hom (e.inv_hom_id_app o'.base) f.elem)))
  · refine (hasActionClasses_torsorFamily e V b hL hF).of_iso ?_
    exact Functor.isoWhiskerLeft P (Functor.isoWhiskerLeft nerveToHo
      (α₂.symm ≪≫ α₁.symm ≪≫ eqToIso (mapHomotopyCategory_comp s (Prestack.sheafSingle E))))

end LanglandsTheory

end
