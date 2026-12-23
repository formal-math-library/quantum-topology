/-
Maps near the cylinder over a chord, and the chords at their ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.UnitCovectors
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.SmoothCalculus

/-!
# Maps near a cylinder

Where a map tends to the cylinder over a chord, its unit covectors on the real line tend to the ends
of the chord.  So if the map is near the cylinder over another chord, the two chords have near ends.
Cotangent lifts near the identity keep a map near a cylinder.

## Main results

* `KnotContact.IsAsymptoticToCylinder.norm_sub_le`: near chords.
* `KnotContact.eventually_relDist_cotangentLift`: lifts near the identity.
-/

open Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

/-- The unit covector on the ray of a point that is near a multiple of a unit covector. -/
theorem norm_unitCovector_sub_le {x y : Phase} {s : ℝ} (hy : ‖y.2‖ = 1) (hs : 0 < s) :
    ‖unitCovector x - y‖ ≤ 2 * relDist x (scaleFibre s y) := by
  have h1 : unitCovector (scaleFibre s y) = y := by
    rw [unitCovector_scaleFibre hs, unitCovector, hy, inv_one, one_smul]
  have h2 := dist_unitCovector_le_relDist (x := x) (y := scaleFibre s y)
    (smul_ne_zero hs.ne' (norm_ne_zero_iff.1 (hy ▸ one_ne_zero)))
  rwa [h1, dist_eq_norm] at h2

/-- Along the lines of the strip the unit covectors of a map tend to points of its chord. -/
theorem IsAsymptoticToCylinder.tendsto_reebFlow {u : ℂ → Phase} {a σ A θ : ℝ} {x : Phase}
    (h : IsAsymptoticToCylinder u a σ (flowCylinder x A)) (hx : ‖x.2‖ = 1) (hθ : θ ∈ Icc 0 Real.pi)
    {l : Filter ℝ} (hl : Tendsto (fun r => σ * r) l atTop) :
    Tendsto (fun r : ℝ => unitCovector (u (a + Complex.exp (r + θ * Complex.I)))) l
      (𝓝 (reebFlow (θ / Real.pi * A) x)) := by
  obtain ⟨s, hs, h1⟩ := exists_tendsto_relDist h
  have h2 : Tendsto (fun r : ℝ => (r + θ * Complex.I : ℂ)) l (stripEnd σ) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 (hl.congr fun r => by simp), tendsto_principal.2
      (.of_forall fun r => by simpa [endStrip] using hθ)⟩
  have h3 := (h1.comp h2).const_mul 2
  rw [mul_zero] at h3
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) h3)
  have h4 : scaleFibre s (flowCylinder x A (r + θ * Complex.I)) =
      scaleFibre (s * Real.exp (A / Real.pi * r)) (reebFlow (θ / Real.pi * A) x) := by
    simp [flowCylinder, scaleFibre, reebFlow, smul_smul]
  rw [Function.comp_apply, h4]
  exact norm_unitCovector_sub_le (y := reebFlow (θ / Real.pi * A) x) hx
    (mul_pos hs (Real.exp_pos _))

/-- Cotangent lifts near the identity keep points near multiples of unit covectors. -/
theorem eventually_relDist_cotangentLift {ψ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}
    (hψ : TendstoSmoothlyOn univ univ (fun n => ⇑(ψ n)) id) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (x y : Phase) (s : ℝ), 0 < s → ‖y.1‖ ≤ B → ‖y.2‖ = 1 →
      relDist x (scaleFibre s y) ≤ ε →
        relDist (cotangentLift (ψ n) x) (scaleFibre s y) ≤ 2 * ε := by
  have h1 := (tendstoSmoothlyOn_cotangentLift hψ).tendstoLocallyUniformlyOn
  rw [inter_univ, tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at h1
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h1 _ (subset_univ _)
    (isCompact_closedBall (0 : Phase) (|B| + 1 + ε))) _ (half_pos hε)] with n hn x y s hs hyB hy h
  rw [← relDist_scaleFibre (inv_pos.2 hs), scaleFibre_inv_scaleFibre hs.ne'] at h ⊢
  rw [← cotangentLift_scaleFibre]
  set x' := scaleFibre s⁻¹ x
  have h2 (a : Phase) : relDist a y = ‖a.1 - y.1‖ + ‖a.2 - y.2‖ := by
    rw [relDist, hy, inv_one, one_mul]
  rw [h2] at h ⊢
  have h3 := norm_nonneg (x'.1 - y.1)
  have h4 := norm_nonneg (x'.2 - y.2)
  have h5 : x' ∈ closedBall (0 : Phase) (|B| + 1 + ε) := by
    rw [mem_closedBall_zero_iff]
    refine max_le ?_ ?_
    · linarith [norm_sub_norm_le x'.1 y.1, le_abs_self B]
    · linarith [norm_sub_norm_le x'.2 y.2, abs_nonneg B]
  have h6 := hn x' h5
  rw [dist_comm, dist_eq_norm] at h6
  have h7 : ‖(cotangentLift (ψ n) x').1 - x'.1‖ < ε / 2 := (_root_.norm_fst_le _).trans_lt h6
  have h8 : ‖(cotangentLift (ψ n) x').2 - x'.2‖ < ε / 2 := (_root_.norm_snd_le _).trans_lt h6
  linarith [norm_sub_le_norm_sub_add_norm_sub (cotangentLift (ψ n) x').1 x'.1 y.1,
    norm_sub_le_norm_sub_add_norm_sub (cotangentLift (ψ n) x').2 x'.2 y.2]

/-- If a map is near multiples of two unit covectors on the two sides of a real point, then these
are near the ends of the chord at an end of the map. -/
theorem IsAsymptoticToCylinder.norm_sub_le {u : ℂ → Phase} {a q σ A ε : ℝ} {x y y' : Phase}
    (h : IsAsymptoticToCylinder u a σ (flowCylinder x A)) (hx : ‖x.2‖ = 1)
    (hσ : σ = 1 ∨ σ = -1 ∧ a = q) (hy : ‖y.2‖ = 1) (hy' : ‖y'.2‖ = 1)
    (hright : ∀ t : ℝ, q < t → ∃ s > 0, relDist (u t) (scaleFibre s y) ≤ ε)
    (hleft : ∀ t : ℝ, t < q → ∃ s > 0, relDist (u t) (scaleFibre s y') ≤ ε) :
    ‖x - y‖ ≤ 2 * ε ∧ ‖reebFlow A x - y'‖ ≤ 2 * ε := by
  obtain ⟨l, hl0, hl, hlq⟩ : ∃ l : Filter ℝ, l.NeBot ∧ Tendsto (fun r => σ * r) l atTop ∧
      ∀ᶠ r in l, q < a + Real.exp r ∧ a - Real.exp r < q := by
    rcases hσ with rfl | ⟨rfl, rfl⟩
    · refine ⟨atTop, inferInstance, tendsto_id.congr fun r => (one_mul r).symm, ?_⟩
      filter_upwards [Real.tendsto_exp_atTop.eventually_gt_atTop |q - a|] with r hr
      constructor <;> linarith [le_abs_self (q - a), neg_abs_le (q - a)]
    · refine ⟨atBot, inferInstance, by simpa using tendsto_neg_atBot_atTop, .of_forall fun r => ?_⟩
      constructor <;> linarith [Real.exp_pos r]
  have h1 := h.tendsto_reebFlow hx ⟨le_rfl, Real.pi_pos.le⟩ hl
  have h2 := h.tendsto_reebFlow hx ⟨Real.pi_pos.le, le_rfl⟩ hl
  have e1 : reebFlow (0 / Real.pi * A) x = x := by simp [reebFlow]
  have e2 (r : ℝ) : (a + Complex.exp (r + (0 : ℝ) * Complex.I) : ℂ) = (a + Real.exp r : ℝ) := by
    simp
  have e3 (r : ℝ) : (a + Complex.exp (r + Real.pi * Complex.I) : ℂ) = (a - Real.exp r : ℝ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    simp [sub_eq_add_neg]
  rw [e1] at h1
  rw [div_self Real.pi_ne_zero, one_mul] at h2
  simp only [e2] at h1
  simp only [e3] at h2
  constructor
  · refine le_of_tendsto (h1.sub_const y).norm (hlq.mono fun r hr => ?_)
    obtain ⟨s, hs, h3⟩ := hright _ hr.1
    linarith [norm_unitCovector_sub_le (x := u (a + Real.exp r : ℝ)) hy hs]
  · refine le_of_tendsto (h2.sub_const y').norm (hlq.mono fun r hr => ?_)
    obtain ⟨s, hs, h3⟩ := hleft _ hr.2
    linarith [norm_unitCovector_sub_le (x := u (a - Real.exp r : ℝ)) hy' hs]

end KnotContact

end
