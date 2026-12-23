/-
The members of the global basis that kill a highest weight vector, and the anti-involution.
-/
import Canon.Lemmas.Crystal.Global.Comparison
import Canon.Lemmas.Crystal.Global.IntegralKernel
import Canon.Lemmas.Crystal.Global.NegativeFormFree

/-!
# The members of the global basis that kill a highest weight vector

Let `G` be a member of the global basis of the negative part `f` of a quantum group and `v_λ` the
highest weight vector of an integrable module with `⟨h_i, λ⟩ = n i`.  Then `G v_λ = 0` exactly when
`ẽ_i ^ (n i + 1) G*` is not in `q L(∞)` for some `i`, where `*` is the anti-involution of `f`.

## Main results

* `QuantumGroup.LusztigAlgebraB.mem_lowerForm_iff_of_mem_globalBasis`: the members of the global
  basis in the span of the products `θ_i^(s) y` with `s ≥ c`.
* `QuantumGroup.LusztigAlgebraB.smul_vector_eq_zero_iff_of_mem_globalBasis`.
-/

namespace QuantumGroup.LusztigAlgebraB

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I}

/-- A member `G` of the global basis lies in the span of the products `θ_i^(s) y` with `s ≥ c`
exactly when `ẽ_i ^ c G` is not in `q L(∞)`. -/
theorem mem_lowerForm_iff_of_mem_globalBasis (i : I) {c : ℕ} (hc : 1 ≤ c) {G : LusztigAlgebraB C}
    (hG : G ∈ globalBasis C) :
    G ∈ lowerForm C i c ↔
      (kashiwaraE C i ^ c) G ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
  have h := IntegrableModule.RootForm.loopOutput C
  obtain ⟨ξ, hξ⟩ := exists_mem_weightSpace_of_mem_globalBasis h (globalInv C) hG
  obtain ⟨Gl, hG1, -, hG3, -, hG5, hinj, hspan, hrange⟩ := exists_ladder h (globalInv C) i ξ
  -- the power `ẽ_i ^ c` on the members of the ladder
  have key : ∀ j : lowerIndex C i ξ,
      (kashiwaraE C i ^ c) (Gl j) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ↔ j.1.1 < c := by
    intro j
    have h1 := kashiwaraE_pow_mem_X_smul h i c (hG5 j)
    rw [map_sub] at h1
    have h2 : (kashiwaraE C i ^ c) (Gl j) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ↔
        (kashiwaraE C i ^ c) ((kashiwaraF C i ^ j.1.1) j.1.2) ∈
          (RatFunc.X : RatFunc ℚ) • crystalLattice C :=
      ⟨fun h3 => by simpa using sub_mem h3 h1, fun h3 => by simpa using add_mem h1 h3⟩
    rw [h2]
    constructor
    · intro h3
      by_contra hle
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (not_lt.mp hle)
      rw [ht, pow_add, Module.End.mul_apply, kashiwaraE_pow_kashiwaraF_pow_apply] at h3
      have h4 := kashiwaraE_pow_mem_X_smul h i t h3
      rw [kashiwaraE_pow_kashiwaraF_pow_apply] at h4
      exact notMem_X_smul_of_mem_globalBasis j.2.2.1 h4
    · intro hlt
      obtain ⟨t, ht⟩ : ∃ t, c = t + 1 + j.1.1 := ⟨c - j.1.1 - 1, by omega⟩
      rw [ht, pow_add, Module.End.mul_apply, kashiwaraE_pow_kashiwaraF_pow_apply, pow_succ,
        Module.End.mul_apply]
      exact kashiwaraE_pow_mem_X_smul h i t j.2.2.2.2
  constructor
  · intro hmem
    have h1 : G ∈ Gl '' {j | c ≤ j.1.1} := by
      by_contra hG'
      refine (linearIndependent_ratFunc_globalBasis C).notMem_span_image (x := ⟨G, hG⟩)
        (s := {g | g.1 ∈ Gl '' {j | c ≤ j.1.1}}) hG' ?_
      refine Submodule.span_le_restrictScalars (laurentSubalgebra ℚ ℚ) (RatFunc ℚ) _
        (Submodule.span_mono ?_ (hspan c hc G hmem hξ))
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨⟨Gl j, hG1 j⟩, ⟨j, hj, rfl⟩, rfl⟩
    obtain ⟨j, hj, rfl⟩ := h1
    exact fun h2 => absurd ((key j).mp h2) (not_lt.mpr hj)
  · intro hne
    have h1 : kashiwaraE C i G ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := fun h1 => by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hc
      rw [pow_succ, Module.End.mul_apply] at hne
      exact hne (kashiwaraE_pow_mem_X_smul h i t h1)
    obtain ⟨j, rfl⟩ := hrange G hG hξ h1
    have hj : c ≤ j.1.1 := not_lt.mp fun hlt => hne ((key j).mpr hlt)
    have hprod : ∀ j' : lowerIndex C i ξ, c ≤ j'.1.1 → lowerProduct C i ξ j' ∈ lowerForm C i c :=
      fun j' hj' => Submodule.subset_span ⟨j'.1.1, hj', j'.1.2, j'.2.2.1.1, rfl⟩
    have h2 : Gl j - lowerProduct C i ξ j ∈ lowerForm C i c := by
      refine (Submodule.span_le.mpr ?_) (hG3 j)
      rintro _ ⟨j', hj', rfl⟩
      exact hprod j' (le_trans hj (le_of_lt hj'))
    have h3 := add_mem h2 (hprod j hj)
    rwa [sub_add_cancel] at h3

/-- The anti-involution of `f` maps the global basis to itself up to signs. -/
theorem exists_star_eq_or_eq_neg {G : LusztigAlgebraB C} (hG : G ∈ globalBasis C) :
    ∃ G' ∈ globalBasis C, star C G = G' ∨ star C G = -G' := by
  have h := IntegrableModule.RootForm.loopOutput C
  obtain ⟨⟨ν, hν⟩, h1, h2, h3⟩ := mem_signedBasis_of_mem_globalBasis h (globalInv C) hG
  refine exists_eq_or_eq_neg_of_mem_signedBasis h (globalInv C)
    ⟨⟨ν, star_mem_weightSpace C hν⟩, star_mem_dividedPowerSubalgebra C _ h1, ?_, ?_⟩
  · rw [bar_star, h2]
  · intro b hb b' hb'
    obtain ⟨p, hp⟩ := h3 G rfl G rfl
    refine ⟨p, ?_⟩
    rw [Set.mem_singleton_iff.mp hb, Set.mem_singleton_iff.mp hb', form_star, hp, if_pos rfl,
      if_pos rfl]

/-- For a combination `x` of products `θ_i^(s) y` with `s > ⟨h_i, λ⟩`, the element `x*` kills the
highest weight vector `v_λ`. -/
theorem star_smul_vector_eq_zero_of_mem_lowerForm (n : I → ℕ) {i : I} {x : LusztigAlgebraB C}
    (hx : x ∈ lowerForm C i (n i + 1)) :
    star C x • IntegrableModule.RootForm.vector C n = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, y, -, rfl⟩ := hx
    rw [star_mul, star_dividedPower, mul_smul,
      IntegrableModule.RootForm.dividedPower_theta_smul_vector_eq_zero C n i hs, smul_zero]
  | zero => rw [map_zero, zero_smul]
  | add x y _ _ hx hy => rw [map_add, add_smul, hx, hy, add_zero]
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower, smul_assoc, hx, smul_zero]

/-- If `P` in the rational form of `f` kills the highest weight vector `v_λ`, then `P*` is a
combination of members of the global basis in the spans of the `θ_i^(s) y` with `s > ⟨h_i, λ⟩`. -/
theorem star_mem_span_globalBasis_inter (n : I → ℕ) {P : LusztigAlgebraB C}
    (hP : P ∈ rationalForm C) (h0 : P • IntegrableModule.RootForm.vector C n = 0) :
    star C P ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
      (globalBasis C ∩ ⋃ i, (lowerForm C i (n i + 1) : Set (LusztigAlgebraB C))) := by
  have h1 := mem_span_mul_dividedPower_of_smul_vector_eq_zero C n hP h0
  clear hP h0
  induction h1 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, s, y, hs, hy, rfl⟩ := hx
    rw [star_mul, star_dividedPower]
    have h1 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) s * star C y ∈ lowerForm C i (n i + 1) :=
      Submodule.subset_span ⟨s, hs, star C y, star_mem_rationalForm C hy, rfl⟩
    refine Submodule.span_mono ?_
      (lowerForm_le_span_globalBasis_inter C i (Nat.succ_pos (n i)) h1)
    exact fun x hx => ⟨hx.1, Set.mem_iUnion.mpr ⟨i, hx.2⟩⟩
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hx

/-- A member `G` of the global basis kills the highest weight vector `v_λ` exactly when, for some
`i`, the element `ẽ_i ^ (⟨h_i, λ⟩ + 1) G*` is not in `q L(∞)`. -/
theorem smul_vector_eq_zero_iff_of_mem_globalBasis (n : I → ℕ) {G : LusztigAlgebraB C}
    (hG : G ∈ globalBasis C) :
    G • IntegrableModule.RootForm.vector C n = 0 ↔ ∃ i, (kashiwaraE C i ^ (n i + 1)) (star C G) ∉
      (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
  obtain ⟨G', hG', hGG'⟩ := exists_star_eq_or_eq_neg hG
  have hsign : ∀ i, (kashiwaraE C i ^ (n i + 1)) (star C G) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C ↔
        (kashiwaraE C i ^ (n i + 1)) G' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := fun i => by
    rcases hGG' with h | h
    · rw [h]
    · rw [h, map_neg, neg_mem_iff]
  have hG'v : G • IntegrableModule.RootForm.vector C n = 0 ↔
      star C G' • IntegrableModule.RootForm.vector C n = 0 := by
    rcases hGG' with h | h
    · rw [← h, star_star]
    · rw [← neg_eq_iff_eq_neg.mpr h, map_neg, star_star, neg_smul, neg_eq_zero]
  rw [hG'v, exists_congr fun i => not_congr (hsign i), exists_congr fun i =>
    (mem_lowerForm_iff_of_mem_globalBasis i (Nat.succ_pos (n i)) hG').symm]
  refine ⟨fun h0 => ?_, fun ⟨i, hi⟩ => star_smul_vector_eq_zero_of_mem_lowerForm n hi⟩
  by_contra hne
  refine (linearIndependent_ratFunc_globalBasis C).notMem_span_image (x := ⟨G', hG'⟩)
    (s := {g | g.1 ∈ ⋃ i, (lowerForm C i (n i + 1) : Set (LusztigAlgebraB C))})
    (fun h => hne (Set.mem_iUnion.mp h)) ?_
  have h1 := star_mem_span_globalBasis_inter n (star_mem_rationalForm C hG'.1) h0
  rw [star_star] at h1
  refine Submodule.span_le_restrictScalars (laurentSubalgebra ℚ ℚ) (RatFunc ℚ) _
    (Submodule.span_mono ?_ h1)
  exact fun g hg => ⟨⟨g, hg.1⟩, hg.2, rfl⟩

end QuantumGroup.LusztigAlgebraB
