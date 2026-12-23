import Canon.Lemmas.Links2.CharacterValuation.Valuation
import Canon.Published2.Novikov
import Mathlib.Algebra.Ring.GeomSum

/-!
# Properties of the Novikov completion

The elements of the Novikov completion of a group ring that lie in a division ring form a ring. It
contains the inverse of `1 - p` for every element `p` of the group ring that has a positive value.
-/

namespace Published2.IsNovikov

open HughesFree CharacterValuation

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D]
  {f : MonoidAlgebra K G →+* D} {φ : G →* Multiplicative ℝ}

private theorem map_mem (f : MonoidAlgebra K G →+* D) (p : MonoidAlgebra K G) :
    f p ∈ divisionClosure f ⊤ :=
  Subfield.subset_closure ⟨p, fun _ _ => trivial, rfl⟩

/-- The elements of the group ring belong to its completion. -/
theorem map (hf : IsStronglyHughesFree f) (φ : G →* Multiplicative ℝ) (p : MonoidAlgebra K G) :
    IsNovikov f φ (f p) :=
  ⟨map_mem f p, fun r => ⟨p, by rw [sub_self, valuation_zero hf]; exact WithTop.coe_lt_top r⟩⟩

/-- The elements of the completion are closed under sums. -/
theorem add (hf : IsStronglyHughesFree f) {x y : D} (hx : IsNovikov f φ x)
    (hy : IsNovikov f φ y) : IsNovikov f φ (x + y) := by
  obtain ⟨v, hv⟩ := exists_addValuation hf φ
  refine ⟨add_mem hx.1 hy.1, fun r => ?_⟩
  obtain ⟨p, hp⟩ := hx.2 r
  obtain ⟨q, hq⟩ := hy.2 r
  refine ⟨p + q, ?_⟩
  have e : x + y - f (p + q) = x - f p + (y - f q) := by rw [map_add, add_sub_add_comm]
  have := v.map_add ⟨_, sub_mem hx.1 (map_mem f p)⟩ ⟨_, sub_mem hy.1 (map_mem f q)⟩
  rw [hv, hv, hv] at this
  exact e ▸ (lt_min hp hq).trans_le this

/-- The elements of the completion are closed under products. -/
theorem mul (hf : IsStronglyHughesFree f) {x y : D} (hx : IsNovikov f φ x)
    (hy : IsNovikov f φ y) : IsNovikov f φ (x * y) := by
  obtain ⟨v, hv⟩ := exists_addValuation hf φ
  refine ⟨mul_mem hx.1 hy.1, fun r => ?_⟩
  have key (a : divisionClosure f ⊤) : ∃ c : ℝ, ∀ b : WithTop ℝ, c < b → r < v a + b := by
    cases h : v a using WithTop.recTopCoe with
    | top => exact ⟨0, fun b _ => by rw [top_add]; exact WithTop.coe_lt_top r⟩
    | coe s =>
      refine ⟨r - s, fun b hb => ?_⟩
      cases b using WithTop.recTopCoe with
      | top => exact WithTop.coe_lt_top r
      | coe b => exact_mod_cast sub_lt_iff_lt_add'.1 (WithTop.coe_lt_coe.1 hb)
  obtain ⟨c, hc⟩ := key ⟨x, hx.1⟩
  obtain ⟨q, hq⟩ := hy.2 c
  obtain ⟨d, hd⟩ := key ⟨f q, map_mem f q⟩
  obtain ⟨p, hp⟩ := hx.2 d
  refine ⟨p * q, ?_⟩
  let y' : divisionClosure f ⊤ := ⟨_, sub_mem hy.1 (map_mem f q)⟩
  let x' : divisionClosure f ⊤ := ⟨_, sub_mem hx.1 (map_mem f p)⟩
  have e : x * y - f (p * q) =
      ↑(⟨x, hx.1⟩ * y' + x' * ⟨f q, map_mem f q⟩ : divisionClosure f ⊤) := by
    rw [map_mul]
    change _ = x * (y - f q) + (x - f p) * f q
    noncomm_ring
  rw [e, ← hv]
  refine (lt_min ?_ ?_).trans_le (v.map_add _ _)
  · rw [v.map_mul]
    exact hc _ (hv y' ▸ hq)
  · rw [v.map_mul, add_comm]
    exact hd _ (hv x' ▸ hp)

/-- The geometric series: if `p` has a positive value, then the inverse of `1 - p` belongs to the
completion. -/
theorem inv_one_sub (hf : IsStronglyHughesFree f) {p : MonoidAlgebra K G}
    (hp : 0 < valuation f φ (f p)) : IsNovikov f φ (1 - f p)⁻¹ := by
  obtain ⟨v, hv⟩ := exists_addValuation hf φ
  let P : divisionClosure f ⊤ := ⟨f p, map_mem f p⟩
  have hP : 0 < v P := hv P ▸ hp
  have hne : 1 - P ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, v.map_one] at hP
    exact hP.false
  refine ⟨((1 - P)⁻¹).2, fun r => ?_⟩
  have key : ∃ n : ℕ, r < n • v P + v (1 - P)⁻¹ := by
    cases h : v (1 - P)⁻¹ using WithTop.recTopCoe with
    | top => exact ⟨0, by rw [add_top]; exact WithTop.coe_lt_top r⟩
    | coe s =>
      cases h' : v P using WithTop.recTopCoe with
      | top => exact ⟨1, by rw [one_smul, top_add]; exact WithTop.coe_lt_top r⟩
      | coe c =>
        have hc : 0 < c := WithTop.coe_lt_coe.1 (h' ▸ hP)
        obtain ⟨n, hn⟩ := Archimedean.arch (r - s + 1) hc
        refine ⟨n, ?_⟩
        rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_lt_coe]
        linarith
  obtain ⟨n, hn⟩ := key
  refine ⟨∑ i ∈ Finset.range n, p ^ i, ?_⟩
  have e : (1 - f p)⁻¹ - f (∑ i ∈ Finset.range n, p ^ i) = ↑(P ^ n * (1 - P)⁻¹) := by
    have h : P ^ n * (1 - P)⁻¹ = (1 - P)⁻¹ - ∑ i ∈ Finset.range n, P ^ i := by
      rw [← mul_left_inj' hne, sub_mul, geom_sum_mul_neg, mul_assoc, inv_mul_cancel₀ hne, mul_one,
        sub_sub_cancel]
    rw [h, map_sum]
    simp only [map_pow]
    push_cast
    rfl
  rw [e, ← hv, v.map_mul, v.map_pow]
  exact hn

/-- The inverse of `1 - g`, for an element `g` of the group, belongs to the completion if the
character does not vanish at `g`. -/
theorem inv_one_sub_single (hf : IsStronglyHughesFree f) {g : G} (hφ : φ g ≠ 1) :
    IsNovikov f φ (1 - f (.single g 1))⁻¹ := by
  have key {h : G} (hφ : 1 < φ h) : IsNovikov f φ (1 - f (.single h 1))⁻¹ := inv_one_sub hf (by
    rw [valuation_single hf]
    exact WithTop.coe_lt_coe.2 hφ)
  rcases hφ.lt_or_gt with h0 | h0
  · have h1 : f (.single g (-1)) * f (.single g⁻¹ (-1)) = 1 := by
      rw [← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, neg_mul_neg, one_mul,
        ← MonoidAlgebra.one_def, map_one]
    have h2 : 1 - f (.single g 1) = (1 - f (.single g⁻¹ 1)) * f (.single g (-1)) := by
      rw [sub_mul, one_mul, ← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
        MonoidAlgebra.single_neg, MonoidAlgebra.single_neg, ← MonoidAlgebra.one_def, map_neg,
        map_neg, map_one, sub_neg_eq_add, neg_add_eq_sub]
    rw [h2, mul_inv_rev, inv_eq_of_mul_eq_one_right h1]
    exact (IsNovikov.map hf φ _).mul hf (key (by rwa [map_inv, one_lt_inv']))
  · exact key h0

end Published2.IsNovikov
