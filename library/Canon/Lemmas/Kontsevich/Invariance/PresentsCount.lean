/-
A picture that presents a knot has as many edges as the knot has critical points.
-/
import Canon.Lemmas.Kontsevich.Invariance.Picture
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The number of edges of a picture that presents a knot

A picture presents a knot through parameters `s 0 < s 1 < ⋯ < s c = s 0 + 2π` whose first `c`
members are the critical points of the height up to the period.  Reduced to the period
`[0, 2π)` they are pairwise different and exhaust the critical parameters counted by
`Kontsevich.numCritical`, so the picture has as many edges as the height has critical points
(`Kontsevich.Invariance.Picture.Presents.numCritical_eq`).
-/

open scoped ContDiff Topology
open Set Filter

namespace Kontsevich.Invariance

/-- Two members of a strictly increasing list `s 0 < ⋯ < s c = s 0 + 2π`, the last one excepted,
that differ by a multiple of `2π` are the same member. -/
theorem eq_of_castSucc_sub_eq_zsmul_two_pi {c : ℕ} {s : Fin (c + 1) → ℝ} (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi) {e e' : Fin c} {k : ℤ}
    (h : s e.castSucc - s e'.castSucc = k • (2 * Real.pi)) : e = e' := by
  have hpi := Real.two_pi_pos
  have h0 : ∀ f : Fin c, s 0 ≤ s f.castSucc := fun f => hs.monotone (Fin.zero_le _)
  have h1 : ∀ f : Fin c, s f.castSucc < s 0 + 2 * Real.pi := fun f => by
    rw [← hlast]
    exact hs (Fin.castSucc_lt_last f)
  have hk : k = 0 := by
    rw [zsmul_eq_mul] at h
    have hlt : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [h0 e', h1 e]
    have hgt : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by linarith [h0 e, h1 e']
    have hlt' : (k : ℝ) < 1 := lt_of_mul_lt_mul_right hlt hpi.le
    have hgt' : (-1 : ℝ) < k := lt_of_mul_lt_mul_right hgt hpi.le
    have hlt'' : k < 1 := by exact_mod_cast hlt'
    have hgt'' : -1 < k := by exact_mod_cast hgt'
    omega
  rw [hk, zero_smul, sub_eq_zero] at h
  exact Fin.castSucc_injective c (hs.injective h)

/-- A picture that presents a knot has as many edges as the height of the knot has critical
points. -/
theorem Picture.Presents.numCritical_eq {K : Knot3} {M : Picture} (h : M.Presents K) :
    numCritical K 0 = M.c := by
  obtain ⟨s, hs, hlast, hcrit, -⟩ := h
  have hpi := Real.two_pi_pos
  have hinj : Function.Injective fun e : Fin M.c => toIcoMod hpi 0 (s e.castSucc) := by
    intro e e' hee
    have hee' : toIcoMod hpi 0 (s e.castSucc) = toIcoMod hpi 0 (s e'.castSucc) := hee
    rw [toIcoMod, toIcoMod] at hee'
    refine eq_of_castSucc_sub_eq_zsmul_two_pi hs hlast
      (k := toIcoDiv hpi 0 (s e.castSucc) - toIcoDiv hpi 0 (s e'.castSucc)) ?_
    rw [sub_smul]
    linarith
  have hset : {x : ℝ | (0 ≤ x ∧ x < 2 * Real.pi) ∧ deriv (K.height 0) x = 0} =
      Set.range fun e : Fin M.c => toIcoMod hpi 0 (s e.castSucc) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hx⟩
      obtain ⟨e, k, rfl⟩ := (hcrit x).1 hx
      refine ⟨e, (toIcoMod_eq_iff hpi).2 ⟨⟨hx0, by rwa [zero_add]⟩, -k, ?_⟩⟩
      rw [neg_smul, zsmul_eq_mul]
      ring
    · rintro ⟨e, rfl⟩
      have hmem := toIcoMod_mem_Ico hpi 0 (s e.castSucc)
      rw [zero_add] at hmem
      refine ⟨⟨hmem.1, hmem.2⟩, (hcrit _).2 ⟨e, -toIcoDiv hpi 0 (s e.castSucc), ?_⟩⟩
      rw [toIcoMod, zsmul_eq_mul]
      push_cast
      ring
  unfold numCritical
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end Kontsevich.Invariance
