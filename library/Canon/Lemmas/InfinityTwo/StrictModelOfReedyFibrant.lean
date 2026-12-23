import Canon.Lemmas.InfinityCat.LeftModuleFamily.StepTrivialFibration
import Canon.Lemmas.InfinityTwo.CompleteRows
import Canon.Lemmas.InfinityTwo.SegalTransfer
import Canon.Lemmas.InfinityTwo.StrictModelBifibrant

/-!
# Reedy fibrant (∞,2)-categories are strict models

A Reedy fibrant simplicial object that is equivalent in every level to an (∞,2)-category is a strict
model of it.

## Main results

* `AdditionalLemmas.InfinityTwo.isStrictModel_of_isEquivalence`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open HigherFusion FoundationalLemmas.Joyal HigherCat Checks.FunctorSpace
open SSet.modelCategoryQuillen
open InfinityCat (core coreMap IsEquivalence)

namespace AdditionalLemmas.InfinityTwo

variable {T P : SimplicialObject SSet.{u}} (hT : T.IsInfinityTwoCategory) (hP : IsReedyFibrant P)
  (c : T ⟶ P) (hc : ∀ a, IsEquivalence (c.app a))

include hT hP hc

/-- The level `0` is a space. -/
theorem kanComplex_zero_of_isEquivalence : (P _⦋0⦌).KanComplex := by
  have := hP.quasicategory
  have := hT.kanComplex_zero
  obtain ⟨h₁, h₂, G, h₃, h₄⟩ := hc (op ⦋0⦌)
  have hG : IsEquivalence G := ⟨h₂, h₁, _, h₄.symm, h₃.symm⟩
  refine FieldTheoryResults.DefectTriple.kanComplex_of_core_eq_top fun q s e => ?_
  exact (InfinityCat.isInvertibleEdge_iff_edge _).2 (hG.isInvertibleEdge_of_app
    ((InfinityCat.isInvertibleEdge_iff_edge (SSet.Edge.mk' _)).1
      (InfinityCat.isInvertibleEdge_of_kanComplex _)))

/-- The Segal condition. -/
theorem rlp_res_splitShape_of_isEquivalence {n : ℕ} (p : Fin (n + 1)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res (splitShape p ∅).ι P) := by
  have := kanComplex_zero_of_isEquivalence hT hP c hc
  have := hT.quasicategory
  obtain ⟨m, hm⟩ := p
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hm)
  obtain ⟨s, hs, hs', hse⟩ := hT.segal m j
  have h : SimplexCategory.mkHom (⟨Fin.natAdd m, fun _ _ h => Nat.add_le_add_left h _⟩ :
      Fin (j + 1) →o Fin (m + j + 1)) = SimplexCategory.subinterval m j le_rfl := by
    ext t
    exact Nat.add_comm _ _
  have h' : SimplexCategory.mkHom (⟨Fin.castLE (by omega), fun _ _ h => h⟩ :
      Fin (m + 1) →o Fin (m + j + 1)) = SimplexCategory.subinterval 0 m (by omega) := by
    ext t
    rfl
  rw [h, h'] at hs
  let g := (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
  have : Mono (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) :=
    SimplexCategory.mono_iff_injective.2 fun x y _ => Subsingleton.elim (α := Fin 1) x y
  have w : (SimplexCategory.subinterval (n := m + j) 0 m (by omega)).op ≫ g =
      (SimplexCategory.subinterval (n := m + j) m j le_rfl).op ≫
        (SimplexCategory.const ⦋0⦌ ⦋j⦌ 0).op := by
    rw [← op_comp, ← op_comp]
    congr 1
    ext t
    change (Fin.last m).val + 0 = 0 + m
    simp
  have := (FieldTheoryResults.DefectTriple.isIsofibration_comma_toProd (T.map g)
    (T.map (SimplexCategory.const ⦋0⦌ ⦋j⦌ 0).op)).1
  have hw : (SimplexCategory.const ⦋0⦌ ⦋m + j⦌ (Fin.natAdd m (0 : Fin (j + 1)))).op =
      (SimplexCategory.subinterval (n := m + j) 0 m (by omega)).op ≫ g := by
    rw [← op_comp]
    rfl
  rw [hw] at hs'
  have key := isEquivalence_gap c hc (hP.isIsofibration_map g) hs hs'
    (isEquivalence_of_isCategoricalEquivalence hse) (map_comp_map_eq _ _ P w)
  obtain ⟨e, he⟩ := exists_iso_gluedShape (H := P) _ _ w (op_meet (subinterval_meet m j))
  rw [he] at key
  rw [splitShape_empty]
  refine InfinityCat.rlp_monomorphisms_of_isIsofibration (hP.isIsofibration _) ?_
  simpa using key.iso_comp_iso (shapeSpace.evalIso _ P) e.symm

/-- The cores of the levels form a complete Segal space. -/
theorem isCompleteSegalSpace_coreObject_of_isEquivalence : IsCompleteSegalSpace (coreObject P) := by
  have hq := hP.quasicategory
  have hq' := hT.quasicategory
  have hK : ∀ {H : SimplicialObject SSet.{u}}, (∀ a, (H.obj a).Quasicategory) →
      ∀ m : ℕ, ((coreObject H) _⦋m⦌).KanComplex := fun h m =>
    have := h (op ⦋m⦌)
    InfinityCat.kanComplex_core_of_innerHorns _
  let φ : coreObject T ⟶ coreObject P :=
    { app := fun a => coreMap (c.app a)
      naturality := fun a b f => (InfinityCat.coreMap_comp _ _).symm.trans
        ((congrArg coreMap (c.naturality f)).trans (InfinityCat.coreMap_comp _ _)) }
  have hφ : ∀ m : ℕ, HigherCat.IsWeakEquivalence (φ.app (op ⦋m⦌)) := fun m => by
    have := hK hq m
    have := hK hq' m
    exact (SSet.isEquivalence_iff_isWeakEquivalence _).1
      (FieldTheoryResults.DefectTriple.isEquivalence_coreMap (hc (op ⦋m⦌)))
  have hS : IsSegalSpace (coreObject P) := isSegalSpace_of_rlp hP.hasFibrantRestrictions
    (fun d => hK hq d.unop.len) fun p =>
      hP.rlp_res_coreObject _ (rlp_res_splitShape_of_isEquivalence hT hP c hc p)
  have hS' := (isSegalSpace_iff_of_isWeakEquivalence φ hφ (hK hq') (hK hq)).2 hS
  exact (isCompleteSegalSpace_iff_of_isWeakEquivalence φ hφ (hK hq') (hK hq)).1
    ((isCompleteSegalSpace_coreObject_iff hq' hT.kanComplex_zero hS').2 hT.complete)

/-- **A Reedy fibrant simplicial object that is equivalent to an (∞,2)-category is a strict
model.** -/
theorem isStrictModel_of_isEquivalence : IsStrictModel P := by
  have h₀ := kanComplex_zero_of_isEquivalence hT hP c hc
  have hs := fun {n : ℕ} (p : Fin (n + 1)) => rlp_res_splitShape_of_isEquivalence hT hP c hc p
  have hC := isCompleteSegalSpace_coreObject_of_isEquivalence hT hP c hc
  have hC₁ := hP.isCompleteSegalSpace_coreRow h₀ hs hC 1
  have : (shapeSpace (Δ[0] : SSet.{u}) P).KanComplex :=
    HomotopicalAlgebra.isFibrant_of_fibration (levelIso P 0).hom
  refine ⟨hP, h₀, hs, rlp_of_rlp_coreMap (hP.isIsofibration _) ?_ ?_⟩
  · exact (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk (hP.coreIso _) (hP.coreIso _)
      (hP.res_coreIso _).symm)).1
        ((isCompleteSegalSpace_iff_rlp hP.hasFibrantRestrictions hC.1).1 hC)
  · exact (MorphismProperty.arrow_mk_iso_iff _ (resCoreRowIso hP _ Δ[1])).1
      ((isCompleteSegalSpace_iff_rlp (hP.power Δ[1]).hasFibrantRestrictions hC₁.1).1 hC₁)

end AdditionalLemmas.InfinityTwo
