import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Dimension
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.RegularSmooth

/-!
# Dimension of the variety of a power of a group and a slice

The functions on the factors are algebraic over `dim G` of them on each factor, so the variety of
`G^α × S` has dimension at most `#α dim G + dim S`.

## Main results

* `FurtherTheory.GinzburgKazhdan.ringKrullDim_regularFunctions_le`: the bound.
-/

noncomputable section

open HopfAlgebra WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)} {α : Type} {r : ℕ}
  (C : SliceCoordinates S r)

include C in
/-- Functions on a factor embed in the regular functions. -/
theorem legInclusion_injective [ConnectedSpace (PrimeSpectrum G.functions)] (a : α) :
    Function.Injective (legInclusion S a) := by
  have := isDomain_of_connectedSpace ℂ G.functions
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ by_contra fun hne ↦ ?_
  obtain ⟨x, hx⟩ := exists_point_ne_zero (k := ℂ) hne
  exact hx (congrFun (congrFun (congrArg Subtype.val hf) fun _ ↦ toConv x) (C.equiv.symm 0))

include C in
/-- The dimension of the variety of a power of a group and a slice is at most the expected one. -/
theorem ringKrullDim_regularFunctions_le [Finite α] [ConnectedSpace (PrimeSpectrum G.functions)] :
    ringKrullDim (regularFunctions S α) ≤
      (Nat.card α * Module.finrank ℂ G.LieAlg + r : ℕ) := by
  have := isDomain_regularFunctions (α := α) C
  have := finiteType_regularFunctions (S := S) (α := α)
  have := isDomain_of_connectedSpace ℂ G.functions
  have := Fintype.ofFinite α
  obtain ⟨p, hp, hpG⟩ :=
    Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim ℂ (A := G.functions)
  obtain ⟨q, hq, hqB⟩ :=
    Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim ℂ (A := regularFunctions S α)
  rw [ringKrullDim_eq_finrank_pointDerivation (k := ℂ)] at hpG
  have hpG' : Module.finrank ℂ G.LieAlg = p := by exact_mod_cast hpG
  have : FaithfulSMul ℂ G.functions :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℂ G.functions
  have htp : Cardinal.mk t = p := ht.cardinalMk_eq_trdeg.trans hp
  have htf : t.Finite := Cardinal.lt_aleph0_iff_finite.1 (htp ▸ Cardinal.natCast_lt_aleph0)
  have htn : t.ncard = p := by
    rw [Set.ncard_def, Set.encard, ENat.card, htp]
    simp
  let X : Set (regularFunctions S α) :=
    (fun p : α × G.functions ↦ legInclusion S p.1 p.2) '' (Set.univ ×ˢ t) ∪
      Set.range (linearFunction S ∘ C.element)
  have hXf : X.Finite := ((Set.finite_univ.prod htf).image _).union (Set.finite_range _)
  have hX : Algebra.IsAlgebraic (Algebra.adjoin ℂ X) (regularFunctions S α) := by
    let K : Subalgebra ℂ (regularFunctions S α) :=
      (Subalgebra.algebraicClosure (Algebra.adjoin ℂ X) (regularFunctions S α)).restrictScalars ℂ
    suffices K = ⊤ from ⟨fun F ↦ (this ▸ Algebra.mem_top : F ∈ K)⟩
    have hcoord : ∀ i, linearFunction S (C.element i) ∈ Algebra.adjoin ℂ X := fun i ↦
      Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    rw [eq_top_iff, ← adjoin_legInclusion_union_linearFunction, Algebra.adjoin_le_iff,
      Set.union_subset_iff, Set.iUnion_subset_iff]
    refine ⟨fun a ↦ ?_, ?_⟩
    · rintro _ ⟨f, rfl⟩
      have hle : (Algebra.adjoin ℂ t).map (legInclusion S a) ≤ Algebra.adjoin ℂ X := by
        rw [AlgHom.map_adjoin]
        refine Algebra.adjoin_mono ?_
        rintro _ ⟨f, hf, rfl⟩
        exact Or.inl ⟨(a, f), ⟨trivial, hf⟩, rfl⟩
      let f₀ : Algebra.adjoin ℂ t →ₐ[ℂ] Algebra.adjoin ℂ X :=
        ((legInclusion S a).comp (Algebra.adjoin ℂ t).val).codRestrict _ fun x ↦ hle ⟨x, x.2, rfl⟩
      have halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ t) G.functions := by
        rw [← Subtype.range_coe (s := t)]
        exact ht.isAlgebraic
      exact IsAlgebraic.ringHom_of_comp_eq f₀.toRingHom (legInclusion S a).toRingHom
        (halg.isAlgebraic f)
        (fun x y hxy ↦ Subtype.ext (legInclusion_injective C a (congrArg Subtype.val hxy))) rfl
    · rintro _ ⟨ξ, rfl⟩
      have h : linearFunction S ξ ∈ Algebra.adjoin ℂ X := by
        rw [linearFunction_eq C ξ]
        exact add_mem (algebraMap_mem _ _) (sum_mem fun i _ ↦ mul_mem
          (sub_mem (hcoord i) (algebraMap_mem _ _)) (algebraMap_mem _ _))
      exact isAlgebraic_algebraMap (⟨_, h⟩ : Algebra.adjoin ℂ X)
  have : FaithfulSMul ℂ (regularFunctions S α) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨u, huX, hu⟩ := exists_isTranscendenceBasis_subset (R := ℂ) X
  have hun : u.ncard = q := by
    rw [Set.ncard_def, Set.encard, ENat.card, hu.cardinalMk_eq_trdeg.trans hq]
    simp
  rw [hqB, ← hun]
  suffices u.ncard ≤ Nat.card α * Module.finrank ℂ G.LieAlg + r by exact_mod_cast this
  refine (Set.ncard_le_ncard huX hXf).trans ((Set.ncard_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (Set.ncard_image_le (Set.finite_univ.prod htf)).trans ?_
    rw [Set.ncard_prod, Set.ncard_univ, htn, hpG']
  · rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp)

end FurtherTheory.GinzburgKazhdan
