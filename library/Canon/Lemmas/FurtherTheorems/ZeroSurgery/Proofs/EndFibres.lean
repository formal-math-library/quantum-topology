/-
The fibres of the band at the ends of the climb of a turned pair of sheets.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurnedRim

/-!
# The ends of the climb

The lift of a turned pair climbs on each fibre of the band from below `0` to above `k + l`.  It
passes each of these two numbers once, where the first rim runs along the fibre.  So the parts of
the first rim beyond them are connected, and none of its circles there bounds a disc.

## Main results

* `FurtherTheorems.ZeroSurgery.IsCountPair.exists_end`
* `FurtherTheorems.ZeroSurgery.IsCountPair.isPreconnected_end`
* `FurtherTheorems.ZeroSurgery.IsCountPair.boundsNoDisc_end`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

section

variable {δ ζ η o : ℝ} {k l : ℕ}

/-- The lift seen from the other side of the band. -/
theorem edgeLift_one_sub (hδ : 0 < δ) (ζ η : ℝ) (k l : ℕ) (o t : ℝ) :
    edgeLift δ ζ η k l (1 - o) (-t) = k + l - edgeLift δ ζ (-η) k l o t := by
  have hc {ρ : ℝ} (hρ : 0 < ρ) : bandClimb ρ (1 - o) (-t) = 1 - bandClimb ρ o t := by
    have h1 := smoothTransition_one_sub ((t + ρ / 8) / (ρ / 16))
    have h2 := smoothTransition_one_sub ((t - ρ / 16) / (ρ / 16))
    rw [show 1 - (t + ρ / 8) / (ρ / 16) = (-t - ρ / 16) / (ρ / 16) by field_simp; ring] at h1
    rw [show 1 - (t - ρ / 16) / (ρ / 16) = (-t + ρ / 8) / (ρ / 16) by field_simp; ring] at h2
    simp only [bandClimb, h1, h2]
    ring
  have h1 := bandStep_neg δ (t + δ / 32)
  have h2 := bandStep_neg δ (t - δ / 32)
  rw [edgeLift, edgeLift, hc hδ, hc (show 0 < 2 * δ by linarith), bandTurn, bandTurn,
    show -t - δ / 32 = -(t + δ / 32) by ring, show -t + δ / 32 = -(t - δ / 32) by ring, h1, h2]
  ring

/-- The lift crosses zero once, off the suture and where the first climb rests. -/
theorem exists_edgeLift_eq_zero (hδ : 0 < δ) (hζ : ζ ∈ Ioo (0 : ℝ) (1 / 4))
    (hη : |η| < ζ * bandStep 1 (1 / 32)) (k : ℕ) (hl : 0 < l) (ho : o = 0 ∨ o = 1) :
    ∃ t₀, (t₀ ∈ Ioo 0 (δ / 16) ∨ t₀ ∈ Ioo (-(δ / 4)) (-(δ / 8))) ∧
      ∀ t, (edgeLift δ ζ η k l o t < 0 ↔ t < t₀) ∧ (edgeLift δ ζ η k l o t = 0 ↔ t = t₀) := by
  have hoI : o ∈ Icc (0 : ℝ) 1 := by rcases ho with rfl | rfl <;> simp
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨hη1, hη2⟩ := abs_lt.1 hη
  have hm := monotone_edgeLift hδ hζ.1.le η k l hoI
  have hc : Continuous (edgeLift δ ζ η k l o) :=
    (contDiff_edgeLift δ ζ η k l).continuous.comp (continuous_const.prodMk continuous_id)
  have hstrict : StrictMonoOn (edgeLift δ ζ η k l o) (Icc (-(δ / 4)) (δ / 4)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun t ht =>
      deriv_edgeLift_pos hδ hζ.1 η k l ho (abs_le.2 (mem_Icc.1 (interior_subset ht)))
  obtain ⟨t₀, ht₀, h0⟩ : ∃ t₀, (t₀ ∈ Ioo 0 (δ / 16) ∨ t₀ ∈ Ioo (-(δ / 4)) (-(δ / 8))) ∧
      edgeLift δ ζ η k l o t₀ = 0 := by
    have hself {ρ t : ℝ} (hρ : 0 < ρ) (ht : |t| ≤ ρ / 16) := bandClimb_eq_self hρ o ht
    rcases ho with rfl | rfl
    · have h1 : edgeLift δ ζ η k l 0 0 < 0 := by
        rw [edgeLift, hself hδ (by rw [abs_zero]; linarith),
          hself (show 0 < 2 * δ by linarith) (by rw [abs_zero]; linarith), bandTurn, zero_sub,
          bandStep_neg, bandStep_div hδ]
        linarith
      have h2 : 0 < edgeLift δ ζ η k l 0 (δ / 16) := by
        rw [edgeLift, hself hδ (by rw [abs_of_pos (by linarith)]),
          hself (show 0 < 2 * δ by linarith) (by rw [abs_of_pos (by linarith)]; linarith), bandTurn,
          show δ / 16 - δ / 32 = δ / 32 by ring, bandStep_div hδ]
        linarith
      obtain ⟨t, ht, h⟩ := intermediate_value_Ioo (show 0 ≤ δ / 16 by linarith) hc.continuousOn
        ⟨h1, h2⟩
      exact ⟨t, .inl ht, h⟩
    · have h1 := edgeLift_le_neg hδ hζ.1.le (η := η) k l (right_mem_Icc.2 zero_le_one) le_rfl
      have h2 : 0 < edgeLift δ ζ η k l 1 (-(δ / 8)) := by
        have hb := abs_le.1 (abs_bandTurn_le δ (-(δ / 8)) (right_mem_Icc.2 zero_le_one))
        have hs := le_of_abs_le (abs_bandStep_le 1 (1 / 32))
        rw [edgeLift, bandClimb_eq_zero hδ 1 le_rfl, hself (show 0 < 2 * δ by linarith)
          (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)]
        nlinarith [hζ.1, hζ.2, hb.1]
      obtain ⟨t, ht, h⟩ := intermediate_value_Ioo (show -(δ / 4) ≤ -(δ / 8) by linarith)
        hc.continuousOn ⟨h1.trans_lt (by linarith), h2⟩
      exact ⟨t, .inr ht, h⟩
  have hI : t₀ ∈ Ioo (-(δ / 4)) (δ / 4) :=
    ht₀.elim (fun h => ⟨by linarith [h.1], by linarith [h.2]⟩) fun h => ⟨h.1, by linarith [h.2]⟩
  have hlt {t} (ht : t < t₀) : edgeLift δ ζ η k l o t < 0 := by
    rw [← h0]
    exact (hm (le_max_left t (-(δ / 4)))).trans_lt (hstrict
      ⟨le_max_right _ _, max_le (ht.le.trans hI.2.le) (by linarith)⟩ (Ioo_subset_Icc_self hI)
        (max_lt ht hI.1))
  have hgt {t} (ht : t₀ < t) : 0 < edgeLift δ ζ η k l o t := by
    rw [← h0]
    exact (hstrict (Ioo_subset_Icc_self hI) ⟨le_min (hI.1.le.trans ht.le) (by linarith),
      min_le_right _ _⟩ (lt_min ht hI.2)).trans_le (hm (min_le_left t (δ / 4)))
  refine ⟨t₀, ht₀, fun t => ?_⟩
  rcases lt_trichotomy t t₀ with h | rfl | h
  · exact ⟨iff_of_true (hlt h) h, iff_of_false (hlt h).ne h.ne⟩
  · exact ⟨iff_of_false h0.not_lt (lt_irrefl _), iff_of_true h0 rfl⟩
  · exact ⟨iff_of_false (hgt h).not_gt h.not_gt, iff_of_false (hgt h).ne' h.ne'⟩

end

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ φ' ψ' : N → ℂ} {v : N → ℝ} {δ ζ η ρ m : ℝ} {o : N → ℝ} {e : N × ℝ → N}
  {k l : ℕ}

/-- On each fibre of the band the lift crosses `0` and `k + l` once, off the suture.  From there to
the suture, or else to the end of the band, the first rim runs along the fibre. -/
theorem IsCountPair.exists_end (h : IsCountPair P δ o e k l φ ψ) (hζ : ζ ∈ Ioo (0 : ℝ) (1 / 4))
    (hη : η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32))) (hT : IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v)
    (hρ : ρ = -1 ∧ m = 0 ∨ ρ = 1 ∧ m = k + l) {y : N} (hy : y ∈ P.sutures) :
    ∃ a b, a ≠ 0 ∧ a < b ∧ -δ ≤ a ∧ b ≤ δ ∧ (a < 0 → 0 ≤ b) ∧
      (∀ t ∈ Icc a b, φ' (e (y, ρ * t)) = φ' y) ∧ ∀ t ∈ Icc (-δ) δ,
        (0 < ρ * (v (e (y, ρ * t)) - m) ↔ a < t) ∧ (v (e (y, ρ * t)) = m ↔ t = a) := by
  have hδ := h.left.isBanded.pos
  have he := h.left.isBanded.chart
  have hρ1 : |ρ| = 1 := by rcases hρ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hρI {t : ℝ} (ht : t ∈ Icc (-δ) δ) : ρ * t ∈ Icc (-δ) δ := by
    rw [mem_Icc, ← abs_le] at ht ⊢
    rwa [abs_mul, hρ1, one_mul]
  have hoy := h.isSideChoice.eq_zero_or_one hy.1 (by rw [hy.2, abs_zero]; exact hδ.le)
  -- both ends are zeros of a lift
  obtain ⟨o', η', ho', hη', hv⟩ : ∃ o' η', (o' = 0 ∨ o' = 1) ∧ |η'| < ζ * bandStep 1 (1 / 32) ∧
      ∀ t ∈ Icc (-δ) δ, ρ * (v (e (y, ρ * t)) - m) = -edgeLift δ ζ η' k l o' (-t) := by
    have hlift {t : ℝ} (ht : t ∈ Icc (-δ) δ) : v (e (y, t)) = edgeLift δ ζ η k l (o y) t := by
      rw [hT.lift _ (he.bijOn.mapsTo (mk_mem_prod hy ht)).1, he.sign y hy t ht,
        sideChoice_apply_band hδ.le he h.isSideChoice hy (mem_connectedComponentIn hy) ht]
    have hη0 : |η| < ζ * bandStep 1 (1 / 32) := by rw [abs_of_pos hη.1]; exact hη.2
    rcases hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨o y, η, hoy, hη0, fun t ht => by
        rw [hlift (hρI ht), neg_one_mul, neg_one_mul, sub_zero]⟩
    · refine ⟨1 - o y, -η, hoy.symm.imp (fun h => by rw [h, sub_self]) fun h => by rw [h, sub_zero],
        by rwa [abs_neg], fun t ht => ?_⟩
      rw [hlift (hρI ht), edgeLift_one_sub hδ, _root_.neg_neg, one_mul, one_mul]
      ring
  obtain ⟨t₀, ht₀, hall⟩ := exists_edgeLift_eq_zero hδ hζ hη' k h.right_pos ho'
  have hm {t : ℝ} (ht : t ∈ Icc (-δ) δ) :
      (0 < ρ * (v (e (y, ρ * t)) - m) ↔ -t₀ < t) ∧ (v (e (y, ρ * t)) = m ↔ t = -t₀) := by
    refine ⟨by rw [hv t ht, neg_pos, (hall _).1, neg_lt], ?_⟩
    rw [← sub_eq_zero, ← mul_eq_zero_iff_left (a := ρ) (abs_pos.1 (by rw [hρ1]; exact one_pos)),
      hv t ht, neg_eq_zero, (hall _).2, neg_eq_iff_eq_neg]
  have hrest {t : ℝ} (ht : t ∈ Icc (-δ) δ) (h' : |t| ≤ δ / 16 ∨ δ / 8 ≤ |t|) :
      φ' (e (y, ρ * t)) = φ' y := by
    rw [hT.left (he.bijOn.mapsTo (mk_mem_prod hy (hρI ht))).1, hT.left hy.1,
      h.straight_left hy (hρI ht) (by rwa [abs_mul, hρ1, one_mul])]
  rcases ht₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨-t₀, 0, by linarith, by linarith, by linarith, hδ.le, fun _ => le_rfl,
      fun t ht => hrest ⟨by linarith [ht.1], ht.2.trans hδ.le⟩
        (.inl (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)), fun t ht => hm ht⟩
  · exact ⟨-t₀, δ, by linarith, by linarith, by linarith, le_rfl, fun _ => hδ.le,
      fun t ht => hrest ⟨by linarith [ht.1], ht.2⟩ (.inr (le_abs.2 (.inl (by linarith [ht.1])))),
      fun t ht => hm ht⟩

/-- The points of the edge where the lift is `0` or `k + l` lie in the band. -/
theorem IsCountPair.exists_fibre_of_lift_eq (h : IsCountPair P δ o e k l φ ψ) (hζ : 0 ≤ ζ)
    (hη : η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32))) (hT : IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v)
    (hρ : ρ = -1 ∧ m = 0 ∨ ρ = 1 ∧ m = k + l) {x : N} (hx : x ∈ P.edge) (hv : v x = m) :
    ∃ y ∈ P.sutures, ∃ t ∈ Icc (-δ) δ, e (y, ρ * t) = x := by
  have hδ := h.left.isBanded.pos
  have hs : |P.sign x| ≤ δ := by
    have hkl : (0 : ℝ) ≤ k + l := by positivity
    have hm : 0 ≤ m ∧ m ≤ k + l := by rcases hρ with ⟨-, hm⟩ | ⟨-, hm⟩ <;> rw [hm] <;> simp [hkl]
    have ho := h.isSideChoice.mem_Icc x
    rw [hT.lift x hx] at hv
    rw [abs_le]
    constructor <;> by_contra! hlt
    · have := edgeLift_le_neg hδ hζ k l (η := η) ho (show P.sign x ≤ -(δ / 4) by linarith)
      linarith [hη.2, hm.1]
    · have := add_le_edgeLift hδ hζ k l (η := η) ho (show δ / 4 ≤ P.sign x by linarith)
      linarith [hη.1, hm.2]
  obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := h.left.isBanded.chart.bijOn.surjOn ⟨hx, hs⟩
  rcases hρ with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨y, hy, -t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [neg_one_mul, _root_.neg_neg]⟩
  · exact ⟨y, hy, t, ht, by rw [one_mul]⟩

/-- The part of the first rim where the lift is not above `0`, and that where it is not below
`k + l`, are connected. -/
theorem IsCountPair.isPreconnected_end (h : IsCountPair P δ o e k l φ ψ)
    (hζ : ζ ∈ Ioo (0 : ℝ) (1 / 4)) (hη : η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32)))
    (hT : IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v) (hρ : ρ = -1 ∧ m = 0 ∨ ρ = 1 ∧ m = k + l) :
    IsPreconnected {x ∈ P.rim φ' | 0 ≤ ρ * (v x - m)} := by
  have he := h.left.isBanded.chart
  have hρ0 : ρ ≠ 0 := by rcases hρ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  obtain ⟨w₀, hw₀, hw⟩ : ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀,
      IsPreconnected {x ∈ P.rim φ' | w ≤ ρ * (v x - m)} := by
    rcases hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [le_neg] using h.isPreconnected_below ⟨hζ.1, by linarith [hζ.2]⟩ hη hT
    · simpa [le_sub_iff_add_le'] using h.isPreconnected_above ⟨hζ.1, by linarith [hζ.2]⟩ hη hT
  have hpos : IsPreconnected {x ∈ P.rim φ' | 0 < ρ * (v x - m)} :=
    isPreconnected_of_forall_pair fun x hx y hy => by
      obtain ⟨w, hw', hlt⟩ := exists_between (lt_min hw₀ (lt_min hx.2 hy.2))
      simp only [lt_min_iff] at hlt
      exact ⟨{x ∈ P.rim φ' | w ≤ ρ * (v x - m)}, fun z hz => ⟨hz.1, hw'.trans_le hz.2⟩,
        ⟨hx.1, hlt.2.1.le⟩, ⟨hy.1, hlt.2.2.le⟩, hw w ⟨hw', hlt.1⟩⟩
  refine hpos.subset_closure (fun x hx => ⟨hx.1, hx.2.le⟩) fun x ⟨hx, hxv⟩ => ?_
  rcases hxv.lt_or_eq with h0 | h0
  · exact subset_closure ⟨hx, h0⟩
  have hv : v x = m := by linarith [(mul_eq_zero.1 h0.symm).resolve_left hρ0]
  obtain ⟨y, hy, t, ht, rfl⟩ := h.exists_fibre_of_lift_eq hζ.1.le hη hT hρ hx.1 hv
  obtain ⟨a, b, -, hab, haδ, hbδ, -, hrest, hcross⟩ := h.exists_end hζ hη hT hρ hy
  obtain rfl := (hcross t ht).2.1 hv
  have hρI {s : ℝ} (hs : s ∈ Icc (-δ) δ) : ρ * s ∈ Icc (-δ) δ := by
    rcases hρ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · simpa using hs
  have hc : ContinuousOn (fun s => e (y, ρ * s)) (Icc (-δ) δ) :=
    he.continuousOn.comp (by fun_prop) fun s hs => mk_mem_prod hy (hρI hs)
  have hev : ∀ᶠ s in 𝓝[>] t, s ∈ Ioc t b := Ioc_mem_nhdsGT hab
  have hI {s : ℝ} (hs : s ∈ Ioc t b) : s ∈ Icc (-δ) δ := ⟨haδ.trans hs.1.le, hs.2.trans hbδ⟩
  refine mem_closure_of_tendsto (b := 𝓝[>] t) ((hc t ht).tendsto.mono_left
    (nhdsWithin_le_iff.2 (hev.mono fun s => hI))) (hev.mono fun s hs => ?_)
  refine ⟨⟨(he.bijOn.mapsTo (mk_mem_prod hy (hρI (hI hs)))).1, ?_⟩, (hcross s (hI hs)).1.2 hs.1⟩
  rw [hrest s (Ioc_subset_Icc_self hs), ← hrest t ⟨le_rfl, hab.le⟩]
  exact hx.2

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- Where the lift is below `0` or above `k + l` no circle of the first rim bounds a disc. -/
theorem IsCountPair.boundsNoDisc_end (h : IsCountPair P δ o e k l φ ψ)
    (hN : IsOrientableManifold 3 N) (hP : P.IsTaut) (hne : P.sutures.Nonempty)
    (hφ' : P.IsSheet φ') (hζ : ζ ∈ Ioo (0 : ℝ) (1 / 4)) (hη : η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32)))
    (hT : IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v) (hρ : ρ = -1 ∧ m = 0 ∨ ρ = 1 ∧ m = k + l) :
    BoundsNoDisc P {x ∈ P.rim φ' | 0 < ρ * (v x - m)} := by
  intro f hf hfs hfi hfr
  have hδ := h.left.isBanded.pos
  have he := h.left.isBanded.chart
  have hcm (w : Circle) : (w : ℂ) ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe w)
  have hrange := hφ'.range_eq_component (γ := fun w : Circle => f w)
    (hf.comp_continuous continuous_subtype_val fun w => sphere_subset_closedBall (hcm w))
    (fun w w' hw => Subtype.ext (hfi (sphere_subset_closedBall (hcm w))
      (sphere_subset_closedBall (hcm w')) hw)) (range_subset_iff.2 fun w => (hfr (hcm w)).1)
  refine hP.not_mapsTo_rim_sdiff_sutures hN hne h.left.not_hasTrivialCircle hf hfs
    (hfi.mono sphere_subset_closedBall) fun z hz => ⟨?_, fun hy => ?_⟩
  · obtain ⟨h1, h2⟩ := (hfr hz).1
    exact ⟨h1, by rwa [← hT.left h1]⟩
  obtain ⟨a, b, -, hab, haδ, hbδ, hneg, hrest, hcross⟩ := h.exists_end hζ hη hT hρ hy
  have h0 : e (f z, ρ * 0) = f z := by rw [mul_zero, he.zero _ hy]
  have ha := (hcross 0 ⟨by linarith, hδ.le⟩).1.1 (by rw [h0]; exact (hfr hz).2)
  have hI {t : ℝ} (ht : t ∈ Icc a 0) : t ∈ Icc (-δ) δ := ⟨haδ.trans ht.1, ht.2.trans hδ.le⟩
  have hρI {t : ℝ} (ht : t ∈ Icc (-δ) δ) : ρ * t ∈ Icc (-δ) δ := by
    rcases hρ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · simpa using ht
  have hmem : e (f z, ρ * a) ∈ connectedComponentIn (P.rim φ') (f z) := by
    refine (isPreconnected_Icc.image (fun t => e (f z, ρ * t)) (he.continuousOn.comp (by fun_prop)
      fun t ht => mk_mem_prod hy (hρI (hI ht)))).subset_connectedComponentIn
        ⟨0, ⟨ha.le, le_rfl⟩, h0⟩ ?_ ⟨a, ⟨le_rfl, ha.le⟩, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(he.bijOn.mapsTo (mk_mem_prod hy (hρI (hI ht)))).1,
      (hrest t ⟨ht.1, ht.2.trans (hneg ha)⟩).trans (hfr hz).1.2⟩
  rw [← connectedComponentIn_eq (hrange ▸ mem_range_self (⟨z, hz⟩ : Circle)), ← hrange] at hmem
  obtain ⟨w, hw⟩ := hmem
  have hpos := (hfr (hcm w)).2
  rw [show f w = _ from hw, (hcross a (hI ⟨le_rfl, ha.le⟩)).2.2 rfl, sub_self, mul_zero] at hpos
  exact lt_irrefl _ hpos

end FurtherTheorems.ZeroSurgery

end
