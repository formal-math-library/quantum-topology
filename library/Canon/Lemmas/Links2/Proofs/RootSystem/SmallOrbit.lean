import Canon.Lemmas.LieSuper.Kac.SmallOrbit
import Canon.Published2.SmallOrbit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Root systems with a small orbit

The proofs describe root systems with a small orbit of weights by the shapes of the two finite sets
of vectors, `SmallOrbit.IsFrameShapeD` and others.  They are the official types, up to small cases
which only one of the two sides allows.

## Main results

* `Published2.Links.RootSystem.isTypeD_iff`, `Published2.Links.RootSystem.isTypeG₂_iff`: the types
  `D` and `G₂`.
* `Published2.Links.RootSystem.isSimplexShape_iff`: the type `A` with at least three weights.
* `Published2.Links.RootSystem.isRankOne_iff`: rank one.
-/

open Set

namespace Published2.Links.RootSystem

open Published2.SmallOrbit ClassicalRoots

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] {Φ X : Finset V}

/-- Officially a pair of a root set and an orbit has rank one exactly when it has the shape of the
proofs and zero is not a root. -/
theorem isRankOne_iff :
    IsRankOne k (Φ : Set V) (X : Set V) ↔ SmallOrbit.IsRankOneShape k Φ X ∧ (0 : V) ∉ Φ := by
  constructor
  · rintro ⟨α, c, h0, hc, h1, h2⟩
    refine ⟨⟨α, c, hc, Set.ext_iff.1 h1, Set.ext_iff.1 h2⟩, fun h => ?_⟩
    rcases (Set.ext_iff.1 h1 0).1 h with h | h
    · exact h0 h.symm
    · exact h0 (neg_eq_zero.1 h.symm)
  · rintro ⟨⟨g, c, hc, h1, h2⟩, h0⟩
    exact ⟨g, c, fun h => h0 ((h1 0).2 (.inl h.symm)), hc, Set.ext h1, Set.ext h2⟩

variable {B : LinearMap.BilinForm k V}

/-- The shape of a simplex is the official type `A` with at least three weights. -/
theorem isSimplexShape_iff :
    SmallOrbit.IsSimplexShape B Φ X ↔ IsTypeA B (Φ : Set V) (X : Set V) ∧ 3 ≤ X.card := by
  classical
  constructor
  · rintro ⟨n, x, a, hn, ha, hx, hs, -, hB, hX, hΦ⟩
    have hX' : X = Finset.univ.map ⟨x, hx⟩ := by
      ext v
      simpa [eq_comm] using hX v
    refine ⟨⟨n, x, -a, by omega, neg_ne_zero.2 ha, hs, hB, Set.ext hΦ, ?_⟩, ?_⟩
    · simp [hX']
    · simpa [hX'] using hn
  · rintro ⟨⟨n, e, c, -, hc, hs, hB, hΦ, hX⟩, h3⟩
    have hn : 2 ≤ n := by
      have hX' : X = Finset.univ.image e := by
        rw [← Finset.coe_inj, hX]
        simp
      have := hX' ▸ Finset.card_image_le (s := Finset.univ) (f := e)
      simp at this
      omega
    have hself (i) : B (e i) (e i) = n * -c := by
      have h0 : ∑ j, B (e i) (e j) = 0 := by rw [← map_sum, hs, map_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Finset.sum_congr rfl fun j hj => hB i j (Finset.ne_of_mem_erase hj).symm] at h0
      simp at h0
      linear_combination h0
    refine ⟨n, e, -c, hn, neg_ne_zero.2 hc, fun i j hij => ?_, hs, hself, fun i j hij => ?_, ?_, ?_⟩
    · by_contra h
      have h1 := hself i
      have h2 := hB i j h
      rw [← hij, h1] at h2
      have h3 : ((n : k) + 1) * c = 0 := by linear_combination -h2
      exact (mul_ne_zero (by exact_mod_cast n.succ_ne_zero) hc) h3
    · rw [hB i j hij, neg_neg]
    · exact fun v => (Set.ext_iff.1 hX v).trans (exists_congr fun i => eq_comm)
    · exact Set.ext_iff.1 hΦ

/-- The frames with the roots `±x_i ± x_j` are the official type `D`. -/
theorem isTypeD_iff : IsTypeD B (Φ : Set V) (X : Set V) ↔ SmallOrbit.IsFrameShapeD B Φ X := by
  have hu (v w : V) : (∃ s : ℤˣ, v = s • w) ↔ v = w ∨ v = -w := by
    constructor
    · rintro ⟨s, rfl⟩
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  have hD {n : ℕ} (x : Fin n → V) (v : V) : v ∈ typeD x ↔ SmallOrbit.IsFrameRoot x v := by
    constructor
    · rintro ⟨i, j, hij, s, t, rfl⟩
      rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
      · exact ⟨i, j, hij, .inl (by simp)⟩
      · exact ⟨i, j, hij, .inr (.inl (by simp [sub_eq_add_neg]))⟩
      · exact ⟨j, i, hij.symm, .inr (.inl (by simp [sub_eq_add_neg, add_comm]))⟩
      · exact ⟨i, j, hij, .inr (.inr (by simp [add_comm]))⟩
    · rintro ⟨i, j, hij, rfl | rfl | rfl⟩
      exacts [⟨i, j, hij, 1, 1, by simp⟩, ⟨i, j, hij, 1, -1, by simp [sub_eq_add_neg]⟩,
        ⟨i, j, hij, -1, -1, by simp [add_comm]⟩]
  refine exists_congr fun n => exists_congr fun x => exists_congr fun a => ?_
  rw [SmallOrbit.IsFrame, Set.ext_iff, Set.ext_iff]
  simp only [hD, hu, mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨hn, ha, h1, h2, hΦ, hX⟩
    exact ⟨hn, ⟨ha, h1, fun i j hij => h2 hij, hX⟩, hΦ⟩
  · rintro ⟨hn, ⟨ha, h1, h2, hX⟩, hΦ⟩
    exact ⟨hn, ha, h1, fun i j hij => h2 i j hij, hΦ, hX⟩

/-- The hexagons with their twelve roots are the official type `G₂`, for symmetric forms. -/
theorem isTypeG₂_iff (hB : B.IsSymm) :
    IsTypeG₂ B (Φ : Set V) (X : Set V) ↔ SmallOrbit.IsHexagonShape B Φ X := by
  have hA (e : Fin 3 → V) (v : V) : v ∈ typeA e ↔ v = e 0 - e 1 ∨ v = -(e 0 - e 1) ∨
      v = e 0 - e 2 ∨ v = -(e 0 - e 2) ∨ v = (e 0 - e 1) - (e 0 - e 2) ∨
        v = -((e 0 - e 1) - (e 0 - e 2)) := by
    rw [sub_sub_sub_cancel_left, neg_sub, neg_sub, neg_sub]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, 1, by decide, rfl⟩, ⟨1, 0, by decide, rfl⟩, ⟨0, 2, by decide, rfl⟩,
        ⟨2, 0, by decide, rfl⟩, ⟨2, 1, by decide, rfl⟩, ⟨1, 2, by decide, rfl⟩]
  have hL (e : Fin 3 → V) (v : V) : (∃ i, ∃ s : ℤˣ, v = s • (3 • e i)) ↔
      v = 3 • e 0 ∨ v = -(3 • e 0) ∨ v = -(3 • e 1) ∨ v = 3 • e 1 ∨ v = -(3 • e 2) ∨
        v = 3 • e 2 := by
    constructor
    · rintro ⟨i, s, rfl⟩
      fin_cases i <;> rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, 1, by simp⟩, ⟨0, -1, by simp⟩, ⟨1, -1, by simp⟩, ⟨1, 1, by simp⟩,
        ⟨2, -1, by simp⟩, ⟨2, 1, by simp⟩]
  constructor
  · rintro ⟨e, c, hc, hs, hB', hX, hΦ⟩
    rw [Fin.sum_univ_three] at hs
    have h0 : B (e 0) (e 0) = -2 * c := by
      have h := congrArg (B (e 0)) hs
      rw [map_add, map_add, hB' 0 1 (by decide), hB' 0 2 (by decide), map_zero] at h
      linear_combination h
    have h1 : B (e 1) (e 1) = -2 * c := by
      have h := congrArg (B (e 1)) hs
      rw [map_add, map_add, hB' 1 0 (by decide), hB' 1 2 (by decide), map_zero] at h
      linear_combination h
    have h2 : B (e 2) (e 2) = -2 * c := by
      have h := congrArg (B (e 2)) hs
      rw [map_add, map_add, hB' 2 0 (by decide), hB' 2 1 (by decide), map_zero] at h
      linear_combination h
    have hX' (v : V) := (Set.ext_iff.1 hX v).trans (hA e v)
    refine ⟨e 0 - e 1, e 0 - e 2, -6 * c, by simpa using hc, ?_, ?_, ?_, hX', fun v => ?_⟩
    · simp only [map_sub, LinearMap.sub_apply, h0, h1, hB' 0 1 (by decide), hB' 1 0 (by decide)]
      ring
    · simp only [map_sub, LinearMap.sub_apply, h0, h2, hB' 0 2 (by decide), hB' 2 0 (by decide)]
      ring
    · simp only [map_sub, LinearMap.sub_apply, h0, hB' 0 2 (by decide), hB' 1 0 (by decide),
        hB' 1 2 (by decide)]
      ring
    · refine (Set.ext_iff.1 hΦ v).trans (or_congr Iff.rfl ((hL e v).trans ?_))
      have h3 : 3 • e 0 = (e 0 - e 1) + (e 0 - e 2) := by
        rw [← sub_eq_zero, ← hs]
        abel
      have h4 : -(3 • e 1) = 2 • (e 0 - e 1) - (e 0 - e 2) := by
        rw [← sub_eq_zero, ← neg_eq_zero, ← hs]
        abel
      have h5 : -(3 • e 2) = 2 • (e 0 - e 2) - (e 0 - e 1) := by
        rw [← sub_eq_zero, ← neg_eq_zero, ← hs]
        abel
      rw [← h3, ← h4, ← h5, neg_neg, neg_neg]
  · rintro ⟨x, y, a, ha, hx, hy, hxy, hX, hΦ⟩
    have hxy' : B x y = a / 2 := by linear_combination hxy / 2
    have hyx : B y x = a / 2 := (hB.eq y x).trans hxy'
    let e : Fin 3 → V := ![(3 : k)⁻¹ • (x + y), (3 : k)⁻¹ • (y - 2 • x), (3 : k)⁻¹ • (x - 2 • y)]
    have e1 : e 0 - e 1 = x := by
      show (3 : k)⁻¹ • (x + y) - (3 : k)⁻¹ • (y - 2 • x) = x
      module
    have e2 : e 0 - e 2 = y := by
      show (3 : k)⁻¹ • (x + y) - (3 : k)⁻¹ • (x - 2 • y) = y
      module
    have hs : ∑ i, e i = 0 := by
      rw [Fin.sum_univ_three]
      show (3 : k)⁻¹ • (x + y) + (3 : k)⁻¹ • (y - 2 • x) + (3 : k)⁻¹ • (x - 2 • y) = 0
      module
    refine ⟨e, -a / 6, by simpa using ha, hs, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [e, hx, hy, hxy', hyx] <;> ring
    · ext v
      rw [Finset.mem_coe, hX, hA, e1, e2]
    · ext v
      rw [Finset.mem_coe, hΦ]
      refine or_congr Iff.rfl (Iff.trans ?_ (hL e v).symm)
      have h3 : 3 • e 0 = x + y := by
        show 3 • (3 : k)⁻¹ • (x + y) = _
        module
      have h4 : 3 • e 1 = -(2 • x - y) := by
        show 3 • (3 : k)⁻¹ • (y - 2 • x) = _
        module
      have h5 : 3 • e 2 = -(2 • y - x) := by
        show 3 • (3 : k)⁻¹ • (x - 2 • y) = _
        module
      rw [h3, h4, h5, neg_neg, neg_neg]

end Published2.Links.RootSystem
