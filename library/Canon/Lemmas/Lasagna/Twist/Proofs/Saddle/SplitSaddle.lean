/-
The lower half of the split has one saddle of the radius.
-/
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.MergeShell
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.SplitShells

/-!
# The saddle of the split

Scaled to the shell between the radii `1/2` and `1` the lower half of the split is the trace of
the split along a time that rises once.  So the cobordism of this half is also the one of a
diagram with one saddle of the radius.

## Main results

* `Lasagna.Saddle.exists_split_radiusSaddle`: that diagram.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric
open Lasagna.LevelSheet (Slice)
open Lasagna.TwistModel (rise)

noncomputable section

namespace Lasagna.Saddle

open SphereLink (IsLevelMove)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- The time of the lower half over the doubled radius. -/
def halfTime : ℝ → ℝ := rise (7 / 8) (1 / 16)

/-- It is the time of the split at half the radius. -/
theorem halfTime_eq {t : ℝ} (h : t ≤ 9 / 8) : halfTime t = splitTime (t / 2) := by
  rw [splitTime_of_le (by linarith)]
  simp only [halfTime, rise]
  congr 1
  ring

theorem halfTime_eq_zero {t : ℝ} (h : t ≤ 7 / 8) : halfTime t = 0 :=
  TwistModel.rise_eq_zero (by norm_num) h

theorem halfTime_eq_one {t : ℝ} (h : 15 / 16 ≤ t) : halfTime t = 1 :=
  TwistModel.rise_eq_one (by norm_num) (by linarith)

theorem isTimeProfile_halfTime : IsTimeProfile (1 / 2) 1 halfTime where
  contDiff := TwistModel.contDiff_rise
  mem_Icc _ := TwistModel.rise_mem_Icc
  flat t hd := by
    by_contra hne
    push Not at hne
    have h1 : 7 / 8 < t := lt_of_not_ge fun h => hne.1 (halfTime_eq_zero h)
    have h2 : t < 15 / 16 := lt_of_not_ge fun h => hne.2 (halfTime_eq_one h)
    exact (TwistModel.deriv_rise_pos (by norm_num) h1 (by linarith)).ne' hd
  rest := ⟨7 / 8, 15 / 16, by norm_num, by norm_num, fun _ => halfTime_eq_zero,
    fun _ => halfTime_eq_one⟩

/-- Every time strictly between the ends is taken at one radius. -/
theorem exists_halfTime_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ ∈ Ioo (7 / 8 : ℝ) (15 / 16), halfTime ρ = s ∧ ∀ ρ', halfTime ρ' = s → ρ' = ρ := by
  have hmem : ∀ {ρ : ℝ}, halfTime ρ = s → ρ ∈ Ioo (7 / 8 : ℝ) (15 / 16) := fun e =>
    ⟨lt_of_not_ge fun h => hs.1.ne' (e.symm.trans (halfTime_eq_zero h)),
      lt_of_not_ge fun h => hs.2.ne (e.symm.trans (halfTime_eq_one h))⟩
  obtain ⟨ρ, -, hρ⟩ := intermediate_value_Icc (show (7 / 8 : ℝ) ≤ 15 / 16 by norm_num)
    (f := halfTime) TwistModel.contDiff_rise.continuous.continuousOn
    (show s ∈ Icc _ _ by
      rw [halfTime_eq_zero le_rfl, halfTime_eq_one le_rfl]
      exact ⟨hs.1.le, hs.2.le⟩)
  refine ⟨ρ, hmem hρ, hρ, fun ρ' hρ' => (strictMonoOn_of_deriv_pos (convex_Icc _ _)
    TwistModel.contDiff_rise.continuous.continuousOn fun σ hσ => ?_).injOn
      (Ioo_subset_Icc_self (hmem hρ')) (Ioo_subset_Icc_self (hmem hρ)) (hρ'.trans hρ.symm)⟩
  rw [interior_Icc] at hσ
  exact TwistModel.deriv_rise_pos (by norm_num) hσ.1 (by linarith [hσ.2])

variable {q : Slice → S3} {V : Set Slice} {K L : SphereLink}

/-- **The saddle of the lower half.**  A shell that is the lower half of the trace of the split
is over a cobordism that has also a shell with one saddle of the radius. -/
theorem exists_split_radiusSaddle (h : IsLevelMove q V splitFn K L)
    (hsq : ∀ w : ℂ, |w.re| ≤ 1 → |w.im| ≤ 9 → ((w, 0) : Slice) ∈ V)
    {E : Diagram (fun _ : Unit => K) K}
    (hEc : E.surface.carrier = traceCarrier K q V (1 / 4) fun s => splitFn (splitTime s.2, s.1))
    {D₁ : Diagram (fun _ : Unit => K) L}
    (hc₁ : (fun x : E4 => (1 / 2 : ℝ) • x) '' D₁.surface.carrier =
      {x | x ∈ E.surface.carrier ∧ ‖x‖ ≤ 1 / 2})
    {m m' : ℕ} {X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {Y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism X Y}
    (hS : D₁.IsShellOf S) :
    ∃ (D : Diagram (fun _ : Unit => K) L) (y₀ : E4),
      D.IsShellOf S ∧ D.surface.IsRadiusSaddle y₀ := by
  obtain ⟨D, hb, hc, hf, -⟩ := exists_timedDiagram h (r := 1 / 2) (by norm_num) (by norm_num)
    isTimeProfile_halfTime h.target fun v hv => ⟨(h.mem_iff v hv).1.symm, (h.mem_iff v hv).2.symm⟩
  have hcar : D.surface.carrier = D₁.surface.carrier := by
    have key : ∀ {p : S3} {t : ℝ}, t ∈ Icc (1 / 2 : ℝ) 1 →
        (t • (p : E4) ∈ D.surface.carrier ↔ (t / 2) • (p : E4) ∈ E.surface.carrier) :=
      fun ht => by
      rw [hc, hEc]
      exact smul_mem_timed_congr (by norm_num) (by norm_num) ht
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (halfTime_eq (by linarith [ht.2]))
    have hnorm : ∀ {p : S3} {t : ℝ}, 0 ≤ t → ‖t • (p : E4)‖ = t := fun ht => by
      simp [norm_smul, abs_of_nonneg ht]
    ext x
    rw [← (smul_right_injective E4 (show (1 / 2 : ℝ) ≠ 0 by norm_num)).mem_set_image
      (s := D₁.surface.carrier), hc₁]
    constructor
    · intro hx
      have hx' := hx
      rw [hc] at hx'
      obtain ⟨p, t, ht, rfl⟩ := exists_smul_of_mem_traceCarrier hx'
      rw [smul_smul, show (1 / 2 : ℝ) * t = t / 2 by ring]
      exact ⟨(key ht).1 hx, by rw [hnorm (by linarith [ht.1])]; linarith [ht.2]⟩
    · rintro ⟨hx, hn⟩
      have hx' := hx
      rw [hEc] at hx'
      obtain ⟨p, t, ht, e⟩ := exists_smul_of_mem_traceCarrier hx'
      obtain rfl : x = (2 * t) • (p : E4) := by
        rw [mul_smul, ← e, smul_smul]
        norm_num
      rw [show (1 / 2 : ℝ) • (2 * t) • (p : E4) = (2 * t / 2) • (p : E4) by
        rw [smul_smul]; congr 1; ring] at hx hn
      rw [hnorm (by linarith [ht.1])] at hn
      exact (key ⟨by linarith [ht.1], by linarith⟩).2 hx
  obtain ⟨s₀, hs₀, w₀, hre, h0, -, hiff, a, b, ha, hb', hhess⟩ := exists_split_saddle
  obtain ⟨ρ₀, hρ₀I, hρ₀, huρ⟩ := exists_halfTime_eq hs₀
  have hw₀ : ((w₀, 0) : Slice) ∈ V := hsq _ hre (abs_im_le_of_splitFn_eq_zero h0)
  have hcrit := (hiff _ _ h0).2 ⟨rfl, rfl⟩
  set y₀ := ρ₀ • (q (w₀, 0) : E4) with hy₀
  have hny : ‖y₀‖ = ρ₀ := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hρ₀I.1])]
  refine ⟨D, y₀, ⟨fun p _ => hb p, hcar.trans hS.2⟩, ?_, ?_, ?_, ?_⟩
  · rw [hc]
    refine Or.inr ⟨(w₀, ρ₀), ⟨hw₀, ⟨by linarith [hρ₀I.1], by linarith [hρ₀I.2]⟩, ?_⟩,
      coneChart_lift w₀ ρ₀⟩
    show splitFn (halfTime ρ₀, w₀) = 0
    rw [hρ₀]
    exact h0
  · rw [hny]
    exact ⟨by linarith [hρ₀I.1], by linarith [hρ₀I.2]⟩
  · exact fun y hy _ hne => exists_frame_radial h (by norm_num) isTimeProfile_halfTime huρ
      (fun s _ w _ hz hd => (hiff s w hz).1 hd) hc hf hy hne
  · obtain ⟨U, w, g, hU, hyU, hw, hg, hwy, hmem, hker, hFρ⟩ := exists_saddleLevel h
      (r := 1 / 2) (by norm_num) isTimeProfile_halfTime hs₀ hρ₀ hw₀ h0 hcrit (by linarith [hρ₀I.1])
    refine ⟨U, w, g, fun p => splitFn (halfTime p.1, p.2), hU, hyU, hw, hg,
      contDiff_splitFn.comp ((TwistModel.contDiff_rise.comp contDiff_fst).prodMk contDiff_snd),
      fun y hy => hmem y ⟨hc ▸ hy.1, hy.2⟩, hker, ?_⟩
    rw [hny, hwy]
    refine ⟨hFρ, ?_⟩
    simp only [hρ₀]
    exact ⟨hcrit, Complex.I, 1, by rw [hhess]; simp; linarith, by rw [hhess]; simp; linarith⟩

end Lasagna.Saddle

end
