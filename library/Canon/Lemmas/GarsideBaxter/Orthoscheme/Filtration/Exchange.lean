import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Level
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Exchanging vectors of a common adapted basis

Two flags that share a chamber take their least value, over the coordinates of a given vector, at
one common place, and there the vector may replace the basis vector. Dually a hyperplane takes one
vector of the basis outside it. So a common adapted basis may be assumed to contain a given line,
or to have all but one of its vectors in a given hyperplane.

* `GarsideBaxter.Orthoscheme.WeightedFlag.exists_adapted_mem`: a line in the basis.
* `GarsideBaxter.Orthoscheme.WeightedFlag.exists_adapted_ker`: a hyperplane spanned by the basis.
-/

open Module Finset

namespace GarsideBaxter.Orthoscheme.WeightedFlag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*}

/-- A family with values at least those of an adapted basis that spans each vector of that basis
by vectors of no smaller value is an adapted basis with the same values. -/
theorem adapted_of_le {v : WeightedFlag K V} {b g : Basis ι K V} {a : ι → ℝ}
    (h : v.Adapted b a) (hle : ∀ i, (a i : WithTop ℝ) ≤ v (g i))
    (hspan : ∀ i, b i ∈ Submodule.span K (g '' {j | a i ≤ a j})) : v.Adapted g a := by
  have : v = ofBasis g a := eq_of_level_eq fun s => by
    rw [h.level_eq, (adapted_ofBasis g a).level_eq]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, hi, rfl⟩
      have hsub : {j | a i ≤ a j} ⊆ {j | s ≤ a j} := fun j (hj : a i ≤ a j) =>
        le_trans (show s ≤ a i from hi) hj
      exact Submodule.span_mono (Set.image_mono hsub) (hspan i)
    · rintro _ ⟨i, hi, rfl⟩
      rw [← h.level_eq, SetLike.mem_coe, mem_level]
      exact (WithTop.coe_le_coe.2 hi).trans (hle i)
  rw [this]
  exact adapted_ofBasis g a

/-- In a set of places two families that never order a pair oppositely have a common least
place. -/
theorem exists_least_common {a c : ι → ℝ} (hac : ∀ i j, a i < a j → c i ≤ c j) (s : Finset ι)
    (hs : s.Nonempty) : ∃ i ∈ s, ∀ j ∈ s, a i ≤ a j ∧ c i ≤ c j := by
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun j => toLex (a j, c j)) hs
  refine ⟨i, hi, fun j hj => ?_⟩
  rcases Prod.Lex.le_iff.1 (hmin j hj) with h | ⟨h, h'⟩
  · exact ⟨h.le, hac i j h⟩
  · exact ⟨h.le, h'⟩

variable [Fintype ι] {v w : WeightedFlag K V} {b : Basis ι K V} {a c : ι → ℝ}

/-- A common adapted basis of two flags in one chamber may be assumed to contain a given nonzero
vector, and the values stay the same. -/
theorem exists_adapted_mem (hv : v.Adapted b a) (hw : w.Adapted b c)
    (hac : ∀ i j, a i < a j → c i ≤ c j) {x : V} (hx : x ≠ 0) :
    ∃ (g : Basis ι K V) (i₀ : ι), g i₀ = x ∧ v.Adapted g a ∧ w.Adapted g c := by
  classical
  obtain ⟨i₀, hi₀, hmin⟩ := exists_least_common hac (b.repr x).support
    (Finsupp.support_nonempty_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 hx))
  set g : ι → V := Function.update b i₀ x
  have hmem : ∀ f : ι → ℝ, (∀ j ∈ (b.repr x).support, f i₀ ≤ f j) →
      ∀ i, b i ∈ Submodule.span K (g '' {j | f i ≤ f j}) := fun f hf i => by
    by_cases hi : i = i₀
    · subst hi
      have hsum : ∑ j ∈ (b.repr x).support, b.repr x j • b j = x := b.linearCombination_repr x
      rw [← Finset.add_sum_erase _ _ hi₀] at hsum
      have key : b.repr x i • b i ∈ Submodule.span K (g '' {j | f i ≤ f j}) := by
        rw [eq_sub_of_add_eq hsum]
        refine sub_mem (Submodule.subset_span ⟨i, le_refl (f i), Function.update_self ..⟩)
          (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
        exact ⟨j, hf j (Finset.mem_of_mem_erase hj),
          Function.update_of_ne (Finset.ne_of_mem_erase hj) ..⟩
      simpa [smul_smul, inv_mul_cancel₀ (Finsupp.mem_support_iff.1 hi₀)] using
        Submodule.smul_mem _ (b.repr x i)⁻¹ key
    · exact Submodule.subset_span ⟨i, le_refl (f i), Function.update_of_ne hi ..⟩
  have htop : ⊤ ≤ Submodule.span K (Set.range g) :=
    b.span_eq.symm.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact Submodule.span_mono (Set.image_subset_range _ _)
        (hmem a (fun j hj => (hmin j hj).1) i)))
  let G : Basis ι K V :=
    basisOfTopLeSpanOfCardEqFinrank g htop (finrank_eq_card_basis b).symm
  have hG : ⇑G = g := coe_basisOfTopLeSpanOfCardEqFinrank ..
  have main : ∀ (u : WeightedFlag K V) (f : ι → ℝ), u.Adapted b f →
      (∀ j ∈ (b.repr x).support, f i₀ ≤ f j) → u.Adapted G f := fun u f hu hf => by
    refine adapted_of_le hu (fun i => ?_) (hG ▸ hmem f hf)
    rw [hG]
    by_cases hi : i = i₀
    · subst hi
      rw [show g i = x from Function.update_self .., hu x]
      exact Finset.le_inf fun j hj => WithTop.coe_le_coe.2 (hf j hj)
    · rw [show g i = b i from Function.update_of_ne hi .., hu.apply_basis]
  exact ⟨G, i₀, by rw [hG]; exact Function.update_self ..,
    main v a hv fun j hj => (hmin j hj).1, main w c hw fun j hj => (hmin j hj).2⟩

/-- A common adapted basis of two flags in one chamber may be assumed to have all vectors but one
in a given hyperplane, and the values stay the same. -/
theorem exists_adapted_ker (hv : v.Adapted b a) (hw : w.Adapted b c)
    (hac : ∀ i j, a i < a j → c i ≤ c j) {φ : V →ₗ[K] K} (hφ : φ ≠ 0) :
    ∃ (g : Basis ι K V) (i₀ : ι), φ (g i₀) ≠ 0 ∧ (∀ i, i ≠ i₀ → φ (g i) = 0) ∧
      v.Adapted g a ∧ w.Adapted g c := by
  classical
  have hne : ({i | φ (b i) ≠ 0} : Finset ι).Nonempty := by
    by_contra h
    exact hφ (b.ext fun i => not_not.1 fun hi =>
      h ⟨i, mem_filter.2 ⟨mem_univ i, by simpa using hi⟩⟩)
  obtain ⟨i₀, hi₀, hmax⟩ := exists_least_common (a := fun i => -a i) (c := fun i => -c i)
    (fun i j h => neg_le_neg (hac j i (neg_lt_neg_iff.1 h))) _ hne
  have hi₀' : φ (b i₀) ≠ 0 := (mem_filter.1 hi₀).2
  set g : ι → V := fun i => if i = i₀ then b i₀ else b i - (φ (b i) / φ (b i₀)) • b i₀
  have hker : ∀ i, i ≠ i₀ → φ (g i) = 0 := fun i hi => by simp [g, hi, hi₀']
  have hdom : ∀ i, φ (b i) ≠ 0 → a i ≤ a i₀ ∧ c i ≤ c i₀ := fun i hi =>
    have h := hmax i (mem_filter.2 ⟨mem_univ i, hi⟩)
    ⟨neg_le_neg_iff.1 h.1, neg_le_neg_iff.1 h.2⟩
  have hmem : ∀ f : ι → ℝ, (∀ i, φ (b i) ≠ 0 → f i ≤ f i₀) →
      ∀ i, b i ∈ Submodule.span K (g '' {j | f i ≤ f j}) := fun f hf i => by
    by_cases hi : i = i₀
    · exact Submodule.subset_span ⟨i, le_refl (f i), by simp [g, hi]⟩
    have hself : g i ∈ Submodule.span K (g '' {j | f i ≤ f j}) :=
      Submodule.subset_span ⟨i, le_refl (f i), rfl⟩
    by_cases h0 : φ (b i) = 0
    · simpa [g, hi, h0] using hself
    have hpiv : g i₀ ∈ Submodule.span K (g '' {j | f i ≤ f j}) :=
      Submodule.subset_span ⟨i₀, hf i h0, rfl⟩
    have := add_mem hself (Submodule.smul_mem _ (φ (b i) / φ (b i₀)) hpiv)
    simpa [g, hi] using this
  have htop : ⊤ ≤ Submodule.span K (Set.range g) :=
    b.span_eq.symm.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact Submodule.span_mono (Set.image_subset_range _ _)
        (hmem a (fun j hj => (hdom j hj).1) i)))
  let G : Basis ι K V :=
    basisOfTopLeSpanOfCardEqFinrank g htop (finrank_eq_card_basis b).symm
  have hG : ⇑G = g := coe_basisOfTopLeSpanOfCardEqFinrank ..
  have main : ∀ (u : WeightedFlag K V) (f : ι → ℝ), u.Adapted b f →
      (∀ i, φ (b i) ≠ 0 → f i ≤ f i₀) → u.Adapted G f := fun u f hu hf => by
    refine adapted_of_le hu (fun i => ?_) (hG ▸ hmem f hf)
    rw [hG, hu (g i)]
    refine Finset.le_inf fun j hj => WithTop.coe_le_coe.2 ?_
    by_cases hi : i = i₀
    · subst hi
      simp [g] at hj
      rw [hj]
    have hj' : b.repr (g i) j ≠ 0 := Finsupp.mem_support_iff.1 hj
    by_cases hji : j = i
    · rw [hji]
    by_cases h0 : φ (b i) = 0
    · simp [g, hi, h0, Ne.symm hji] at hj'
    by_cases hj0 : j = i₀
    · rw [hj0]
      exact hf i h0
    simp [g, hi, Ne.symm hji, Ne.symm hj0] at hj'
  exact ⟨G, i₀, by rw [hG]; simpa [g] using hi₀', fun i hi => hG ▸ hker i hi,
    main v a hv fun i hi => (hdom i hi).1, main w c hw fun i hi => (hdom i hi).2⟩

end GarsideBaxter.Orthoscheme.WeightedFlag
