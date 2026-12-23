import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# Collars of the edge that keep a function

A function transversal to the edge of a piece at its zeros there can be flattened off its zeros so
that it is constant along the orbits of a collar of the edge.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsEdgeCollar`

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isEdgeCollar`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Up to the height `T` the orbits from the edge are a collar, and `f` is constant along them. -/
structure IsEdgeCollar (C : Piece N) (f : N → ℝ) (Φ : ℝ → N → N)
    (X : N → EuclideanSpace ℝ (Fin 3)) (T : ℝ) : Prop where
  isFlowOf : IsFlowOf Φ X
  pos : 0 < T
  height_flow : ∀ p ∈ C.edge, ∀ t, |t| ≤ T → C.height (Φ t p) = t
  apply_flow : ∀ p ∈ C.edge, ∀ t, |t| ≤ T → f (Φ t p) = f p
  foot_mem : ∀ z, 0 ≤ C.height z → C.height z ≤ T → Φ (-C.height z) z ∈ C.edge

variable [T2Space N] [SigmaCompactSpace N]

/-- A function transversal to the edge at its zeros there, flattened off its zeros, is constant
along the orbits of a collar. -/
theorem exists_isEdgeCollar (C : Piece N) {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (htr : ∀ x ∈ C.edge, f x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (C.height y, f y)) x)) :
    ∃ (c : ℝ) (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (T : ℝ), 0 < c ∧
      IsEdgeCollar C (fun x => softSign (c * f x)) Φ X T := by
  obtain ⟨B, hB⟩ := C.isCompact_edge.exists_bound_of_continuousOn hf.continuous.continuousOn
  set a : ℝ := 1 / (2 * (|B| + 1))
  have ha : 0 < a := by positivity
  have hsmall : ∀ x ∈ C.edge, |a * f x| < 1 := fun x hx => by
    have h1 : |f x| ≤ |B| := (hB x hx).trans (le_abs_self B)
    rw [abs_mul, abs_of_pos ha, show a = (2 * (|B| + 1))⁻¹ from one_div _,
      inv_mul_lt_iff₀ (by positivity)]
    linarith [abs_nonneg B]
  have hΘ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => a * f x := contMDiff_const.mul hf
  obtain ⟨b⟩ := nonempty_crossingBand (U := univ) (G := C.height) isOpen_univ
    C.isCompactSide.contMDiff hΘ (by simpa using C.isCompactSide.isCompact_zeros)
    (fun x _ hx => C.isCompactSide.regular x hx) fun x _ hx n hn => by
      have hn0 : n = 0 := by
        have := hsmall x hx
        rw [hn, ← Int.cast_abs] at this
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      rw [hn0, Int.cast_zero, mul_eq_zero, or_iff_right ha.ne'] at hn
      have h1 := (hf x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      exact surjective_mfderiv_pair_comp
        ((C.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) h1 (htr x hx hn)
        ((hasDerivAt_id _).const_mul a) (by simpa using ha.ne')
  obtain ⟨δ, hδ, hslab⟩ := C.isCompactSide.exists_pos_sub b.isOpen_band
    fun x hx => (b.mem_band_zero (mem_univ x) hx).1
  have hm := b.margin_pos
  refine ⟨2 / b.margin * a, b.flow, b.field, min δ (b.radius / 2), by positivity, b.isFlowOf,
    lt_min hδ (half_pos b.radius_pos), fun p hp t ht => ?_, fun p hp t ht => ?_,
    fun z h0 h1 => ?_⟩
  · exact (b.mem_band p (mem_univ p) hp t (by
      linarith [ht.trans (min_le_right _ _), b.radius_pos])).2
  · have htr : |t| < b.radius := by linarith [ht.trans (min_le_right _ _), b.radius_pos]
    obtain ⟨hz, -⟩ := b.mem_band p (mem_univ p) hp t htr
    have hfoot : levelFoot b.flow C.height (b.flow t p) = p := b.foot_flow (mem_univ p) hp htr
    have h1 := b.eq_of_small _ hz 0
    have h2 := b.same_sign _ hz 0
    have h3 := b.half_margin_le _ hz 0
    rw [hfoot] at h1 h2 h3
    simp only [Int.cast_zero, add_zero] at h1 h2 h3
    have hk : ∀ y, 2 / b.margin * a * f y = a * f y / (b.margin / 2) := fun y => by
      field_simp
    show softSign (2 / b.margin * a * f (b.flow t p)) = softSign (2 / b.margin * a * f p)
    rw [hk, hk]
    rcases lt_or_ge |a * f p| b.margin with hs | hs
    · rw [h1 hs]
    have h4 := h3 hs
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos (h2 hs) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [abs_of_pos hx] at h4
      rw [abs_of_pos hy] at hs
      rw [softSign_of_one_le ((one_le_div (half_pos hm)).2 h4),
        softSign_of_one_le ((one_le_div (half_pos hm)).2 (by linarith))]
    · rw [abs_of_neg hx] at h4
      rw [abs_of_neg hy] at hs
      rw [softSign_of_le_neg_one ((div_le_iff₀ (half_pos hm)).2 (by linarith)),
        softSign_of_le_neg_one ((div_le_iff₀ (half_pos hm)).2 (by linarith))]
  · exact (b.foot_mem z ((hslab _ (le_min hδ.le (half_pos b.radius_pos).le)
      (min_le_left _ _)).2 ⟨h0, h1⟩)).2

end FurtherTheorems.ZeroSurgery

end
