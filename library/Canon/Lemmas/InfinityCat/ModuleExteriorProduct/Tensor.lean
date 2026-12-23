import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Existence
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Families
import Canon.Lemmas.FurtherNotions.SelfModule.Pairs

/-!
# The values of an exterior product are tensor products

Let `hB : B ⟶ T` and `hC : C ⟶ T` be symmetric monoidal functors under `V`.  The family
`(hB b, hC c)` of a pair over the empty set goes to `hB b` and `hC c` by keeping one entry and to
the value of the exterior product by the multiplication, so this value is `hB b ⊗ hC c`.

See more: Lurie, *Higher algebra*, Definition 4.5.1.3 and Remark 4.8.4.7.

## Main results

* `InfinityCat.IsExternalTensorProduct.areNaturallyEquivalent_tensor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed FurtherNotions

namespace InfinityCat

variable {V B C T : SSet.{u}} {qB : B ⟶ NFin.{u}} {qC : C ⟶ NFin.{u}} {qT : T ⟶ NFin.{u}}
  {fB : V ⟶ B} {fC : V ⟶ C} {fT : V ⟶ T} {hB : B ⟶ T} {hC : C ⟶ T}

/-- The sources of coCartesian edges of `T`, as a module over itself, that lie over a component of
a transformation of marked sets form a coCartesian transformation of `T`. -/
theorem selfModule.isCoCartesianTransformation_sources {X : SSet.{u}}
    {p : X ⟶ NMarked.{u} (Fin 2)} {G : MarkedFin.{u} (Fin 2) ⥤ MarkedFin.{u} Unit}
    (hT : IsSymmetricMonoidal qT) (α : MarkedFin.promote ⟶ G) (n : ℕ)
    {z : X ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule qT)}
    (hz : z ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase qT) = p ≫ transformationArrow α)
    (hzc : ∀ k, IsCoCartesianEdge (selfModule.toBase qT) (ihomEdge (z.app _ k))) :
    IsCoCartesianTransformation qT
      (nerve.edgeMk (MarkedFin.withMarked.map (α.app (MarkedFin.of n)))).edge
      ((fibre p (NMarked.pt n)).ι ▷ Δ[1] ≫ arrowHomotopy z ≫
        selfModule.arrow qT ≫ arrowEnd T 0) := by
  have hh : IsCoCartesianTransformation (selfModule.toBase qT)
      (nerve.edgeMk (α.app (MarkedFin.of n))).edge
      ((fibre p (NMarked.pt n)).ι ▷ Δ[1] ≫ arrowHomotopy z) := by
    refine ⟨?_, fun k => ?_⟩
    · have e : arrowHomotopy z ≫ selfModule.toBase qT = p ▷ Δ[1] ≫ nerveHomotopy α := by
        rw [arrowHomotopy_comp, hz, ← arrowHomotopy_transformationArrow]
        exact (whiskerRight_arrowHomotopy _ _).symm
      refine (Category.assoc _ _ _).trans
        ((congrArg ((fibre p (NMarked.pt n)).ι ▷ Δ[1] ≫ ·) e).trans
          ((comp_whiskerRight_assoc _ _ _ _).symm.trans ?_))
      rw [fibre_ι_comp]
      exact const_whiskerRight_nerveHomotopy _ _ _
    · rw [lift_whiskerRight_assoc, const_comp, yonedaEquiv_arrowHomotopy]
      exact hzc _
  have e : (nerveMap MarkedFin.withMarked.{u}).app _ (nerve.edgeMk (α.app (MarkedFin.of n))).edge =
      (nerve.edgeMk (MarkedFin.withMarked.map (α.app (MarkedFin.of n)))).edge :=
    nerveMap_app_mk₁ _ _
  have key := FurtherNotions.isCoCartesianTransformation_sources hT.isCoCartesianFibration hh
  rw [e] at key
  exact Eq.mp (congrArg (IsCoCartesianTransformation qT _) (Category.assoc _ _ _)) key

/-- Merging the promoted point over the empty set multiplies two objects. -/
theorem MarkedFin.withMarked_map_mergePromoted :
    MarkedFin.withMarked.map (MarkedFin.mergePromoted.app (MarkedFin.of.{u} (ι := Fin 2) 0)) =
      FinPtd.fold 2 := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [MarkedFin.withMarked, MarkedPos.keepMap, Fin.lastCases_last]; rfl
  | cast j =>
    obtain rfl : j = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- Forgetting the promoted point over the empty set keeps the second of two objects. -/
theorem MarkedFin.withMarked_map_forgetPromoted :
    MarkedFin.withMarked.map (MarkedFin.forgetPromoted.app (MarkedFin.of.{u} (ι := Fin 2) 0)) =
      FinPtd.rho 2 1 := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [MarkedFin.withMarked, MarkedPos.keepMap, Fin.lastCases_last]; rfl
  | cast j =>
    obtain rfl : j = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- Forgetting the last of two objects keeps the first. -/
theorem MarkedPos.forgetKept_one :
    (MarkedPos.forgetKept 1 : FinPtd.of.{u} 2 ⟶ FinPtd.of 1) = FinPtd.rho 2 0 := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [MarkedPos.forgetKept, Fin.lastCases_last]; rfl
  | cast j =>
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- The family of an object of a module is given by the source of its edge. -/
theorem functorModuleFamily_ι (n : ℕ) :
    functorModuleFamily qB fB n ≫ (fibre qB (NFin.pt (n + 1))).ι =
      (fibre (functorModule.toBase qB fB) (NMarked.pt n)).ι ≫
        pullback.fst _ _ ≫ selfModule.arrow qB ≫ arrowEnd B 0 :=
  (Category.assoc _ _ _).trans ((congrArg (fibreMap _ _ _ ≫ ·)
    (TransformationArrows.fibreStart_ι _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ selfModule.arrow qB ≫ arrowEnd B 0) (Subcomplex.lift_ι _ _)).trans
        (Category.assoc _ _ _))))

/-- The family of the value of a map to a module is given by the source of its edge. -/
theorem fibreMapOver_functorModuleFamily_ι {X : SSet.{u}} {p : X ⟶ NMarked.{u} (Fin 2)}
    (ψ : Fin 2 → Option Unit) (F : X ⟶ functorModule qB fB)
    (h : F ≫ functorModule.toBase qB fB = p ≫ NMarked.relabel ψ) (n : ℕ) :
    (fibreMapOver (NMarked.relabel ψ) F h (NMarked.pt n) ≫ functorModuleFamily qB fB n) ≫
        (fibre qB (NFin.pt (n + 1))).ι =
      (fibre p (NMarked.pt n)).ι ≫ F ≫ pullback.fst _ _ ≫ selfModule.arrow qB ≫ arrowEnd B 0 :=
  (Category.assoc _ _ _).trans ((congrArg (fibreMapOver _ _ _ _ ≫ ·)
    (functorModuleFamily_ι n)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _ ≫ selfModule.arrow qB ≫ arrowEnd B 0)
        (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _))))

/-- The image of such a family under a functor over pointed finite sets. -/
theorem fibreMapOver_functorModuleFamily_fibreMap_ι {X : SSet.{u}} {p : X ⟶ NMarked.{u} (Fin 2)}
    (ψ : Fin 2 → Option Unit) (F : X ⟶ functorModule qB fB)
    (h : F ≫ functorModule.toBase qB fB = p ≫ NMarked.relabel ψ) (n : ℕ) (hh : hB ≫ qT = qB) :
    ((fibreMapOver (NMarked.relabel ψ) F h (NMarked.pt n) ≫ functorModuleFamily qB fB n) ≫
        fibreMap hB hh (NFin.pt (n + 1))) ≫ (fibre qT (NFin.pt (n + 1))).ι =
      (fibre p (NMarked.pt n)).ι ≫ F ≫ pullback.fst _ _ ≫ selfModule.arrow qB ≫
        (ihom (Δ[1] : SSet.{u})).map hB ≫ arrowEnd T 0 := by
  refine (Category.assoc _ _ _).trans ((congrArg ((fibreMapOver _ F h _ ≫ _) ≫ ·)
    (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hB)
      (fibreMapOver_functorModuleFamily_ι ψ F h n)).trans ?_)))
  simp only [map_arrowEnd, Category.assoc]

namespace IsExternalTensorProduct

/-- **The values of an exterior product are the tensor products** `hB b ⊗ hC c`. -/
theorem areNaturallyEquivalent_tensor (hT : IsSymmetricMonoidal qT)
    (hhB : IsSymMonFunctor qB qT hB) (hhC : IsSymMonFunctor qC qT hC)
    {P : functorPairs qB qC fB fC ⟶ functorModule qT fT}
    (hP : IsExternalTensorProduct qB qC qT fB fC fT hB hC P)
    {m : (underlying qT : SSet.{u}) ⊗ (underlying qT : SSet.{u}) ⟶ (underlying qT : SSet.{u})}
    (hm : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨T, qT, hT⟩ m) :
    AreNaturallyEquivalent
      (fibreMapOver (NMarked.relabel NMarked.keepBoth) P hP.comp_toBase (NMarked.pt 0) ≫
        functorModuleFamily qT fT 0)
      (lift (fstFamily qB qC fB fC 0 ≫ fibreMap hB hhB.1 (NFin.pt 1))
        (sndFamily qB qC fB fC 0 ≫ fibreMap hC hhC.1 (NFin.pt 1)) ≫ m) := by
  obtain ⟨M, G, hM, hG, hMG⟩ := hm
  obtain ⟨ε, hε₀, hε₁, hεs, -⟩ := hP.exists_edges
  have eB := hP.fst_comp
  have eC := hP.snd_comp
  have hc := hT.isCoCartesianFibration
  have := hc.1
  have := quasicategory_fibre qT (NFin.pt.{u} 1)
  -- a choice of families
  obtain ⟨σ, -, hσ, -⟩ := exists_section_homotopy_over
    (pullback.snd (selfModule.edgeData qT) (functorPairs.sides qB qC fB fC hB hC)) fun n =>
      exteriorFamilies.rlp_snd hT hhB hhC eB eC _
        (MorphismProperty.monomorphisms.infer_property (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)
  obtain ⟨hr, hs, he⟩ := exteriorFamilies.edge_sides (qB := qB) (fB := fB) (hB := hB) hhC eC
  let D := functorPairs qB qC fB fC
  let y : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule qT) := σ ≫ exteriorFamilies.edge
  let z : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule qT) := σ ≫ ε ≫ (coCartesianArrows _).ι
  have hσa : ∀ {Z : SSet.{u}} (φ : D ⟶ Z), σ ≫ pullback.snd _ _ ≫ φ = φ := fun φ =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) hσ).trans (Category.id_comp φ))
  have hys : y ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase qT) =
      functorPairs.set qB qC fB fC ≫ NMarked.forgetPromotedArrow :=
    (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) hs).trans (hσa _))
  have hyr : y ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra qT) =
      functorPairs.fstEdge qB qC fB fC hB :=
    (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) hr).trans (hσa _))
  have hy₁ : y ≫ arrowEnd (selfModule qT) 1 =
      bilinearDomain.sndVar _ _ _ _ ≫ functorModule.map hhC eC ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) he).trans (hσa _))
  have hz₀ : z ≫ arrowEnd (selfModule qT) 0 = y ≫ arrowEnd (selfModule qT) 0 := by
    simp only [z, y, Category.assoc]
    exact congrArg (σ ≫ ·) hε₀
  have hz₁ : z ≫ arrowEnd (selfModule qT) 1 = P ≫ pullback.fst _ _ := by
    simp only [z, Category.assoc]
    exact (congrArg (σ ≫ ·) hε₁).trans (hσa _)
  have hzs : z ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase qT) =
      functorPairs.set qB qC fB fC ≫ NMarked.mergePromotedArrow := by
    simp only [z, Category.assoc]
    exact (congrArg (σ ≫ ·) hεs).trans (hσa _)
  -- the family `(hB b, hC c)`
  let ι := (fibre (functorPairs.set qB qC fB fC) (NMarked.pt.{u} (ι := Fin 2) 0)).ι
  let L : (fibre (functorPairs.set qB qC fB fC) (NMarked.pt.{u} (ι := Fin 2) 0) : SSet.{u}) ⟶
      fibre (selfModule.toBase qT) (NMarked.pt 1) :=
    Subcomplex.lift (ι ≫ y ≫ arrowEnd _ 0) (range_le_fibre _ _ _ (by
      have e : (y ≫ arrowEnd (selfModule qT) 0) ≫ selfModule.toBase qT =
          functorPairs.set qB qC fB fC ≫ nerveMap MarkedFin.promote.{u} := by
        rw [Category.assoc, ← map_arrowEnd, reassoc_of% hys]
        exact congrArg (_ ≫ ·) (transformationArrow_arrowEnd_zero MarkedFin.forgetPromoted)
      exact (Category.assoc _ _ _).trans ((congrArg (ι ≫ ·) e).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fibre_ι_comp _ _)).trans
          ((const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))))))))
  have hL : L ≫ (fibre (selfModule.toBase qT) (NMarked.pt 1)).ι = ι ≫ y ≫ arrowEnd _ 0 :=
    Subcomplex.lift_ι _ _
  have hF : (L ≫ selfModuleFamily qT 1) ≫ (fibre qT (NFin.pt 2)).ι =
      ι ≫ y ≫ arrowEnd _ 0 ≫ selfModule.arrow qT ≫ arrowEnd T 0 :=
    (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (TransformationArrows.fibreStart_ι _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ selfModule.arrow qT ≫ arrowEnd T 0)
        hL).trans (by simp only [Category.assoc]))))
  have hw₀ (w : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule qT)) :
      ι₀ ≫ ι ▷ Δ[1] ≫ arrowHomotopy w ≫ selfModule.arrow qT ≫ arrowEnd T 0 =
        ι ≫ w ≫ arrowEnd _ 0 ≫ selfModule.arrow qT ≫ arrowEnd T 0 := by
    rw [ι₀_comp_assoc, reassoc_of% (ι₀_arrowHomotopy w)]
  have hw₁ (w : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule qT)) :
      ι₁ ≫ ι ▷ Δ[1] ≫ arrowHomotopy w ≫ selfModule.arrow qT ≫ arrowEnd T 0 =
        ι ≫ w ≫ arrowEnd _ 1 ≫ selfModule.arrow qT ≫ arrowEnd T 0 := by
    rw [ι₁_comp_assoc, reassoc_of% (ι₁_arrowHomotopy w)]
  -- the three values
  have h₁ : AreNaturallyEquivalent
      (fibreMapOver (NMarked.relabel NMarked.keepBoth) P hP.comp_toBase (NMarked.pt 0) ≫
        functorModuleFamily qT fT 0) ((L ≫ selfModuleFamily qT 1) ≫ M) := by
    refine areNaturallyEquivalent_of_transformation hc hM
      (MarkedFin.withMarked_map_mergePromoted.{u} ▸
        selfModule.isCoCartesianTransformation_sources hT MarkedFin.mergePromoted 0 hzs fun k =>
          (vertex_mem_fullSubcomplex_iff _).1 ((σ ≫ ε).app _ k).2) ?_ ?_
    · refine (hw₀ z).trans (Eq.trans ?_ hF.symm)
      rw [reassoc_of% hz₀]
    · refine (hw₁ z).trans (Eq.trans ?_ (fibreMapOver_functorModuleFamily_ι _ _ _ 0).symm)
      rw [reassoc_of% hz₁]
  have h₂ : AreNaturallyEquivalent (fstFamily qB qC fB fC 0 ≫ fibreMap hB hhB.1 (NFin.pt 1))
      ((L ≫ selfModuleFamily qT 1) ≫ G 0) := by
    have hG₀ : IsAssociatedFunctor qT (nerve.edgeMk (FinPtd.rho 2 0)) (G 0) := hG 0
    refine (congrArg₂ AreNaturallyEquivalent ((cancel_mono (fibre qT _).ι).1 (Eq.trans ?_
      (fibreMapOver_functorModuleFamily_fibreMap_ι _ _ _ _ _).symm)) (Category.assoc _ _ _).symm).mp
        ((areNaturallyEquivalent_toAlgebra hT 1 (MarkedPos.forgetKept_one.symm ▸ hG₀)).comp_left L)
    refine (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (Subcomplex.lift_ι _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ selfModule.toAlgebra qT) hL).trans ?_)))
    simp only [Category.assoc, ← map_arrowEnd, reassoc_of% hyr, functorModule.arrow]
    rfl
  have h₃ : AreNaturallyEquivalent (sndFamily qB qC fB fC 0 ≫ fibreMap hC hhC.1 (NFin.pt 1))
      ((L ≫ selfModuleFamily qT 1) ≫ G 1) := by
    refine areNaturallyEquivalent_of_transformation hc (hG 1)
      (MarkedFin.withMarked_map_forgetPromoted.{u} ▸
        selfModule.isCoCartesianTransformation_sources hT MarkedFin.forgetPromoted 0 hys fun k =>
          (vertex_mem_fullSubcomplex_iff _).1 ((σ ≫ pullback.fst _ _).app _ k).2) ?_ ?_
    · exact (hw₀ y).trans hF.symm
    · refine (hw₁ y).trans (Eq.trans ?_
        (fibreMapOver_functorModuleFamily_fibreMap_ι _ _ _ _ _).symm)
      rw [reassoc_of% hy₁, reassoc_of% (functorModule.map_fst_arrow hhC eC)]
      simp only [functorModule.arrow, Category.assoc]
      rfl
  refine h₁.trans ((hMG.comp_left (L ≫ selfModuleFamily qT 1)).trans ?_)
  have h := (h₂.prod_lift h₃).comp_right m
  rw [← comp_lift, Category.assoc] at h
  exact h.symm

end IsExternalTensorProduct

end InfinityCat
