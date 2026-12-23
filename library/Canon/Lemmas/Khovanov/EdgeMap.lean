/-
The maps of the edges of the Khovanov cube that change one crossing: first properties.
-/
import Canon.Khovanov.EdgeMap
import Canon.Lemmas.Khovanov.Incidence

/-!
# Edge maps: first properties

* `KhovanovB.differential_eq_sum_edgeMap`: the Khovanov differential is the sum over the crossings
  of the edge maps with the signs of the edges.
* `KhovanovB.natAbs_incidence_eq`: the absolute value of an entry of the matrix of the
  differential is the entry of the edge map.
* `KhovanovB.vecMulLinear_natAbs_incidence_eq_edgeMap`: the map whose matrix is the absolute value
  of a block of the matrix of the differential is the edge map on the chains of that block.
* `Submodule.map_id_add_comp_sup`: the image of a sum of two submodules under a map of the form
  `id + t ∘ δ`.
-/

namespace KhovanovB

open Diagram

universe u

variable (R : Type u) [CommRing R] (D : PD)

/-- The coefficients of the image of a chain under the map of the edges that change `c`. -/
theorem edgeMap_apply (c : D.Crossing) (f : EnhancedState D → R) (y : EnhancedState D) :
    edgeMap R D c f y = ∑ x, f x * (edgeIncidence mulCoeff comulCoeff D c x y : R) :=
  rfl

variable {D}

/-- A nonzero entry of the matrix of the edges that change `c` goes from an enhanced state with
the 0-smoothing at `c` to one whose state differs exactly by the 1-smoothing at `c`. -/
theorem edgeIncidence_ne_zero {m Δ : Bool → Bool → Bool → ℤ} {c : D.Crossing}
    {x y : EnhancedState D} (h : edgeIncidence m Δ D c x y ≠ 0) :
    x.state c = false ∧ y.state = Function.update x.state c true := by
  unfold edgeIncidence at h
  split_ifs at h with h1
  · exact ⟨h1.1, h1.2.1⟩
  · exact ⟨h1.1, h1.2.1⟩
  · exact absurd rfl h
  · exact absurd rfl h

/-- The structure constants of the multiplication are not negative. -/
theorem mulCoeff_nonneg (a b c : Bool) : 0 ≤ mulCoeff a b c := by
  revert a b c; decide

/-- The structure constants of the comultiplication are not negative. -/
theorem comulCoeff_nonneg (a b c : Bool) : 0 ≤ comulCoeff a b c := by
  revert a b c; decide

/-- The entries of the matrix of the edges that change `c` are not negative. -/
theorem edgeIncidence_nonneg (c : D.Crossing) (x y : EnhancedState D) :
    0 ≤ edgeIncidence mulCoeff comulCoeff D c x y := by
  unfold edgeIncidence
  split_ifs
  · exact mulCoeff_nonneg _ _ _
  · exact comulCoeff_nonneg _ _ _
  · exact le_rfl
  · exact le_rfl

/-- Between an enhanced state with the 0-smoothing at `c` and one with the 1-smoothing at `c`,
the entry of the matrix of the Khovanov differential is the entry of the edges that change `c`,
with the sign of the edge. -/
theorem incidence_eq_edgeSign_mul (c : D.Crossing) (x y : EnhancedState D)
    (hx : x.state c = false) (hy : y.state c = true) :
    incidence D x y = edgeSign x.state c * edgeIncidence mulCoeff comulCoeff D c x y := by
  unfold incidence cubeIncidence
  rw [Finset.sum_eq_single c]
  · intro k _ hk
    by_contra h0
    have h1 : edgeIncidence mulCoeff comulCoeff D k x y ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    obtain ⟨-, h2⟩ := edgeIncidence_ne_zero h1
    rw [h2, Function.update_of_ne (Ne.symm hk), hx] at hy
    exact Bool.false_ne_true hy
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- The sign of an edge of the cube is `1` or `-1`. -/
theorem edgeSign_eq_one_or (s : D.State) (c : D.Crossing) :
    edgeSign s c = 1 ∨ edgeSign s c = -1 := by
  unfold edgeSign
  rcases Nat.even_or_odd (Finset.univ.filter fun k => k < c ∧ s k = true).card with h | h
  · left; exact h.neg_one_pow
  · right; exact h.neg_one_pow

/-- Between an enhanced state with the 0-smoothing at `c` and one with the 1-smoothing at `c`,
the absolute value of the entry of the matrix of the Khovanov differential is the entry of the
edges that change `c`. -/
theorem natAbs_incidence_eq (c : D.Crossing) (x y : EnhancedState D)
    (hx : x.state c = false) (hy : y.state c = true) :
    ((incidence D x y).natAbs : ℤ) = edgeIncidence mulCoeff comulCoeff D c x y := by
  rw [incidence_eq_edgeSign_mul c x y hx hy, Int.natCast_natAbs, abs_mul,
    abs_of_nonneg (edgeIncidence_nonneg c x y)]
  rcases edgeSign_eq_one_or x.state c with h | h
  · rw [h, abs_one, one_mul]
  · rw [h, abs_neg, abs_one, one_mul]

/-- The Khovanov differential of a chain is the sum over the crossings of the maps of the edges
that change the crossing, applied to the chain with the signs of the edges. -/
theorem differential_eq_sum_edgeMap (f : EnhancedState D → R) :
    differential R D f =
      ∑ c, edgeMap R D c fun x => (edgeSign x.state c : R) * f x := by
  funext y
  rw [differential_apply, Finset.sum_apply]
  simp only [edgeMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold incidence cubeIncidence
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Int.cast_mul]
  ring

/-- On chains over enhanced states with the 0-smoothing at `k` that satisfy three further
conditions, the map whose matrix is the absolute value of the matrix of the Khovanov
differential between these enhanced states and those with the 1-smoothing at `k` is the map of
the edges that change `k`. -/
theorem vecMulLinear_natAbs_incidence_eq_edgeMap (k : D.Crossing)
    (p q r : EnhancedState D → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hk : ∀ S, p S → q S → r S → S.state k = false) (v : EnhancedState D → R)
    (hv : ∀ S, v S ≠ 0 → p S ∧ q S ∧ r S) :
    Matrix.vecMulLinear (Matrix.of fun S T : EnhancedState D =>
      if p S ∧ q S ∧ r S ∧ T.state k = true then ((incidence D S T).natAbs : R) else 0) v =
      edgeMap R D k v := by
  funext T
  rw [edgeMap_apply]
  show ∑ S, v S * (if p S ∧ q S ∧ r S ∧ T.state k = true then
    ((incidence D S T).natAbs : R) else 0) = _
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h0 : v S = 0
  · rw [h0, zero_mul, zero_mul]
  · obtain ⟨h1, h2, h3⟩ := hv S h0
    have hS := hk S h1 h2 h3
    by_cases hT : T.state k = true
    · rw [if_pos ⟨h1, h2, h3, hT⟩, ← natAbs_incidence_eq k S T hS hT, Int.cast_natCast]
    · rw [if_neg fun h => hT h.2.2.2]
      have : edgeIncidence mulCoeff comulCoeff D k S T = 0 := by
        by_contra h
        obtain ⟨-, h4⟩ := edgeIncidence_ne_zero h
        exact hT (by rw [h4, Function.update_self])
      rw [this, Int.cast_zero]

/-- The same map vanishes on chains over enhanced states that fail the third condition. -/
theorem vecMulLinear_natAbs_incidence_eq_zero (k : D.Crossing)
    (p q r : EnhancedState D → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (v : EnhancedState D → R) (hv : ∀ S, v S ≠ 0 → ¬ r S) :
    Matrix.vecMulLinear (Matrix.of fun S T : EnhancedState D =>
      if p S ∧ q S ∧ r S ∧ T.state k = true then ((incidence D S T).natAbs : R) else 0) v =
      0 := by
  funext T
  show ∑ S, v S * (if p S ∧ q S ∧ r S ∧ T.state k = true then
    ((incidence D S T).natAbs : R) else 0) = 0
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases h0 : v S = 0
  · rw [h0, zero_mul]
  · rw [if_neg fun h => hv S h0 h.2.2.1, mul_zero]

end KhovanovB

section Module

variable {R : Type*} [CommRing R] {M M' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- If two maps agree on `P₀` and the first vanishes on `P₁`, the image of `P₀ ⊔ P₁` under the
identity plus the first map followed by `t` is the image of `P₀` under the identity plus the
second map followed by `t`, together with `P₁`. -/
theorem Submodule.map_id_add_comp_sup (P₀ P₁ : Submodule R M) (t δ δ' : M →ₗ[R] M)
    (h₀ : ∀ v ∈ P₀, δ v = δ' v) (h₁ : ∀ v ∈ P₁, δ v = 0) :
    (P₀ ⊔ P₁).map (LinearMap.id + t ∘ₗ δ) = P₀.map (LinearMap.id + t ∘ₗ δ') ⊔ P₁ := by
  rw [Submodule.map_sup]
  congr 1
  · ext w
    simp only [Submodule.mem_map, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, by rw [h₀ v hv]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, by rw [h₀ v hv]⟩
  · ext w
    simp only [Submodule.mem_map, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [h₁ v hv, map_zero, add_zero]
      exact hv
    · intro hw
      exact ⟨w, hw, by rw [h₁ w hw, map_zero, add_zero]⟩

end Module
