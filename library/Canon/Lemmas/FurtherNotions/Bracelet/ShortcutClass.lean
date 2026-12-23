/-
A closed curve with a contractible segment is homotopic to the shortcut that leaves it out.
-/
import Canon.Lemmas.FurtherNotions.Bracelet.ClosedCurve
import Canon.Lemmas.FurtherNotions.Bracelet.Shortcut

/-!
# The homotopy class of a shortcut

A closed curve is freely homotopic to its shortcut at a double point if the part that the shortcut
leaves out contracts.

* `FurtherNotions.Bracelet.IsCrossBox.track_shortcut`: the class of the shortcut.
-/

open Set Filter Topology Metric Function Path.Homotopic.Quotient
open scoped Manifold ContDiff

namespace FurtherNotions.Bracelet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {c : ℝ → S} {s t ε : ℝ} {O U : Set S} {Q : ℝ × ℝ → S}

namespace IsCrossBox

/-- One turn of the shortcut, in terms of the time `w` since the double point. -/
theorem shortcut_div (h : IsCrossBox I c s t ε O Q) (hper : Periodic c 1) {w : ℝ} :
    (|w| ≤ ε → shortcut c s t ε Q ((w + ε) / (s + 1 - t)) = turnIn Q ε w) ∧
      (w ∈ Icc ε (s + 1 - t - ε) → shortcut c s t ε Q ((w + ε) / (s + 1 - t)) = c (t + w)) := by
  have hε := h.pos
  have hT := h.le
  have hT0 : s + 1 - t ≠ 0 := by linarith
  have hw : (s + 1 - t) * ((w + ε) / (s + 1 - t) - (0 : ℤ)) - ε = w := by
    rw [Int.cast_zero, sub_zero, mul_div_cancel₀ _ hT0]
    ring
  have h1 : |w| ≤ ε → shortcut c s t ε Q ((w + ε) / (s + 1 - t)) = turnIn Q ε w := fun h1 => by
    rw [h.shortcut_eq_turnIn hper 0 (by rw [hw]; linarith), hw]
  refine ⟨h1, fun h2 => ?_⟩
  rcases h2.1.eq_or_lt with h3 | h3
  · rw [h1 (by rw [← h3, abs_of_pos hε]), (h.turnIn_eq (by rw [← h3, abs_of_pos hε]; linarith)).2
      h2.1]
  rcases h2.2.eq_or_lt with h4 | h4
  · have h5 : (w + ε) / (s + 1 - t) = (-ε + ε) / (s + 1 - t) + 1 := by
      rw [h4]
      field_simp
      ring
    have h6 : |(s + 1 - t) * ((-ε + ε) / (s + 1 - t) - (0 : ℤ)) - ε| < 2 * ε := by
      simp [abs_of_pos hε]
      linarith
    rw [h5, periodic_shortcut, h.shortcut_eq_turnIn hper 0 h6, (h.turnIn_eq h6).1 (by simp), h4,
      show t + (s + 1 - t - ε) = s - ε + 1 by ring, hper]
    congr 1
    simp [sub_eq_add_neg]
  · rw [h.shortcut_eq_curve 0 (by rw [hw]; exact ⟨h3, h4⟩), hw]

/-- **The class of the shortcut.** If the part of the closed curve that is left out contracts, then
the shortcut has the class of the curve. -/
theorem track_shortcut (h : IsCrossBox I c s t ε O Q) {f g : C(ℝ, U)} (hf : ∀ r, (f r : S) = c r)
    (hg : ∀ r, (g r : S) = shortcut c s t ε Q r) (hper : Periodic c 1) (hOU : O ⊆ U)
    {x y : U} (hs : f s = x) (ht : f t = x)
    (hnull : track f s t hs ht = Path.Homotopic.Quotient.refl x)
    (h1 : f (s - ε) = y) (h2 : f (s - ε + 1) = y) (h3 : g 0 = y) (h4 : g (0 + 1) = y) :
    track f (s - ε) (s - ε + 1) h1 h2 = track g 0 (0 + 1) h3 h4 := by
  have hε := h.pos
  have hT := h.le
  have hT0 : s + 1 - t ≠ 0 := by linarith
  -- the box as a map of the plane
  let p : ℝ → ℝ := fun v => (projIcc (-ε) ε (by linarith) v : ℝ)
  have hp : ∀ z : ℝ × ℝ, (p z.1, p z.2) ∈ ball (0 : ℝ × ℝ) (2 * ε) := fun z => by
    have h5 : ∀ v, |p v| < 2 * ε := fun v =>
      (abs_le.2 (projIcc (-ε) ε (by linarith) v).2).trans_lt (by linarith)
    simpa [Prod.norm_def] using ⟨h5 z.1, h5 z.2⟩
  have hpc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  let B : C(ℝ × ℝ, U) := ⟨fun z => ⟨Q (p z.1, p z.2), hOU (h.mapsTo (hp z))⟩,
    (h.contMDiffOn.continuousOn.comp_continuous (by fun_prop) hp).subtype_mk _⟩
  have hB : ∀ v w : ℝ, |v| ≤ ε → |w| ≤ ε → (B (v, w) : S) = Q (v, w) := fun v w hv hw => by
    change Q (p v, p w) = Q (v, w)
    simp only [p]
    rw [projIcc_of_mem _ (abs_le.1 hv), projIcc_of_mem _ (abs_le.1 hw)]
  have hB1 : ∀ v, |v| ≤ ε → (B (v, 0) : S) = c (s + v) := fun v hv => by
    rw [hB v 0 hv (by simpa using hε.le), h.apply_left v (by linarith)]
  have hB2 : ∀ v, |v| ≤ ε → (B (0, v) : S) = c (t + v) := fun v hv => by
    rw [hB 0 v (by simpa using hε.le) hv, h.apply_right v (by linarith)]
  have hε' : |ε| ≤ ε := (abs_of_pos hε).le
  have hb1 : B (-ε, 0) = y := by
    rw [← h1]
    exact Subtype.ext ((hB1 _ (by rwa [abs_neg])).trans (by rw [hf, sub_eq_add_neg]))
  have hb2 : B (0, 0) = x := by
    rw [← hs]
    exact Subtype.ext ((hB1 0 (by simpa using hε.le)).trans (by rw [hf, add_zero]))
  have hb3 : B (0, ε) = f (t + ε) := Subtype.ext ((hB2 _ hε').trans (hf _).symm)
  have hg2 : g (2 * ε / (s + 1 - t)) = f (t + ε) := Subtype.ext (by
    rw [hg, hf, ← (h.shortcut_div hper).2 ⟨le_rfl, by linarith⟩]
    congr 2
    ring)
  -- the four pieces
  have e1 : track f (s - ε) s h1 hs = track B (-ε, 0) (0, 0) hb1 hb2 :=
    track_eq_of_forall (φ := fun u => s - ε + u * ε) (ψ := fun u => (-ε + u * ε, 0))
      (by fun_prop) (by fun_prop) (by simp) (by simp) (by simp) (by simp) _ _ _ _ fun u hu => by
        refine Subtype.ext ((hf _).trans (Eq.trans ?_ (hB1 _ ?_).symm))
        · congr 1
          ring
        · rw [abs_le]
          constructor <;> nlinarith [hu.1, hu.2]
  have e2 : track f t (t + ε) ht rfl = track B (0, 0) (0, ε) hb2 hb3 :=
    track_eq_of_forall (φ := fun u => t + u * ε) (ψ := fun u => (0, u * ε))
      (by fun_prop) (by fun_prop) (by simp) (by simp) (by simp) (by simp) _ _ _ _ fun u hu => by
        refine Subtype.ext ((hf _).trans (hB2 _ ?_).symm)
        rw [abs_le]
        constructor <;> nlinarith [hu.1, hu.2]
  have e3 : track g 0 (2 * ε / (s + 1 - t)) h3 hg2 = track B (-ε, 0) (0, ε) hb1 hb3 :=
    track_eq_of_forall (φ := fun u => (-ε + 2 * ε * u + ε) / (s + 1 - t))
      (ψ := fun u => (-ε + 2 * ε * u - turn ε (-ε + 2 * ε * u), turn ε (-ε + 2 * ε * u)))
      (by fun_prop) (by have := (contDiff_turn (ε := ε)).continuous; fun_prop)
      (by simp) (by congr 1; ring)
      (by rw [turn_of_le hε (by simp)]; simp)
      (by rw [turn_of_ge hε (by linarith)]; ext <;> simp; ring) _ _ _ _ fun u hu => by
        have hw : |-ε + 2 * ε * u| ≤ ε := by
          rw [abs_le]
          constructor <;> nlinarith [hu.1, hu.2]
        exact Subtype.ext (((hg _).trans ((h.shortcut_div hper).1 hw)).trans
          (hB _ _ (abs_turn_le.2.trans hw) (abs_turn_le.1.trans hw)).symm)
  have e4 : track g (2 * ε / (s + 1 - t)) (0 + 1) hg2 h4 = track f (t + ε) (s - ε + 1) rfl h2 :=
    track_eq_of_forall (φ := fun u => (ε + u * (s + 1 - t - 2 * ε) + ε) / (s + 1 - t))
      (ψ := fun u => t + (ε + u * (s + 1 - t - 2 * ε))) (by fun_prop) (by fun_prop)
      (by congr 1; ring) (by field_simp; ring) (by simp) (by ring) _ _ _ _ fun u hu => by
        refine Subtype.ext ((hg _).trans (((h.shortcut_div hper).2 ?_).trans (hf _).symm))
        constructor <;> nlinarith [hu.1, hu.2]
  rw [← track_trans f h1 hs h2, ← track_trans f hs ht h2, hnull, refl_trans,
    ← track_trans f ht rfl h2, e1, e2, ← trans_assoc, track_trans, ← e3, ← e4, track_trans]

end IsCrossBox

end FurtherNotions.Bracelet
