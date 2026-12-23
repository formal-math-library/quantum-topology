/-
The actions at the ends of the discs of a cobordism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Levels
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismGauge

/-!
# Actions at the ends of the discs of a cobordism

A cobordism with a weight is a target with two ends.  At the negative punctures of a disc the
actions of small half circles tend to the lengths of the chords, at infinity those of large half
circles tend to the length of the chord times the factor of the upper end.

## Main results

* `KnotContact.Cobordism.Disc.tendsto_halfAction_puncture`
* `KnotContact.Cobordism.Disc.tendsto_halfAction_top`
-/

open Bornology Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

/-- What holds far out in the strip holds on the half circles near the end. -/
theorem eventually_halfCircle {P : ℂ → Prop} {x σ R : ℝ} {l : Filter ℝ} (hl : ∀ᶠ r in l, 0 < r)
    (hl' : Tendsto (fun r => σ * Real.log r) l atTop)
    (h : ∀ w ∈ endStrip, R ≤ σ * w.re → P (x + Complex.exp w)) :
    ∀ᶠ r : ℝ in l, ∀ t ∈ Icc 0 Real.pi, P (x + r * Complex.exp (t * Complex.I)) := by
  filter_upwards [hl, hl'.eventually_ge_atTop R] with r hr h1 t ht
  have h2 := h (Real.log r + t * Complex.I) (by simpa [endStrip] using ht) (by simpa using h1)
  rwa [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr] at h2

theorem eventually_stripEnd {P : ℂ → Prop} {σ R : ℝ} (h : ∀ w ∈ endStrip, R ≤ σ * w.re → P w) :
    ∀ᶠ w in stripEnd σ, P w := by
  filter_upwards [mem_inf_of_right (mem_principal_self _),
    (tendsto_comap.mono_left inf_le_left).eventually_ge_atTop R] with w hw hr using h w hw hr

namespace Cobordism.Disc

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {f : Phase → ℝ} {κ : ℝ} {A₀ A₁ : Set Phase}

/-- **Actions at the negative punctures.** -/
theorem tendsto_halfAction_puncture (hf : Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) A₀ A₁) (D : C.Disc) {i : Fin D.arity}
    {b : LinkChord K₀ p₀} (hb : D.chord i = .inl b) :
    Tendsto (Target.halfAction ⟨C.acs, f⟩ D.toFun (D.puncture i)) (𝓝[>] 0) (𝓝 b.length) := by
  have h := D.isDisc.asymptotic i
  rw [hb] at h
  have hu := D.isDisc.isCurve
  obtain ⟨r, r', hr, hA⟩ := hf.exists_size
  obtain ⟨R, hR⟩ := IsAsymptoticToCylinder.exists_norm_lt h hr
  obtain ⟨R', hR'⟩ := exists_mem_puncturedHalf D.puncture (D.puncture i) (σ := -1) (by simp)
  have hlog : Tendsto (fun r => -1 * Real.log r) (𝓝[>] 0) atTop := by
    simpa using Real.tendsto_log_nhdsGT_zero
  refine (tendsto_halfAction_end (T := ⟨J₀, fun x => ‖x.2‖⁻¹⟩) (J := J₀)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hu.contDiffOn hu.isOpen hu.mapsTo b.norm_start
    (eventually_stripEnd fun w hw hr => (hR' w hw hr).2) h self_mem_nhdsWithin hlog).congr' ?_
  filter_upwards [eventually_halfCircle (P := fun z => ‖(D.toFun z).2‖ < r) self_mem_nhdsWithin
    hlog hR, eventually_halfCircle self_mem_nhdsWithin hlog hR'] with ρ h1 h2
  exact Target.halfAction_congr fun t ht =>
    (hf.lower.2 ((hA _ (D.isDisc.fibre_ne_zero _ (h2 t ht))).1 (h1 t ht).le)).symm

/-- The diffeomorphism of the cobordism carries a disc to a map that tends at infinity to the
cylinder over its chord. -/
theorem isAsymptoticToCylinder_top (D : C.Disc) :
    IsAsymptoticToCylinder (cotangentLift C.map ∘ D.toFun) 0 1 (D.top.cylinder false) :=
  let ⟨_, _, hs⟩ := D.isDisc.exists_contDiffOn_exp 0 one_ne_zero
  (isAsymptoticToCylinder_lift_iff C.map (.inl rfl)
    (norm_ne_zero_iff.1 (D.top.norm_start ▸ one_ne_zero)) hs).1 D.isDisc.asymptotic_top

/-- **The action at infinity.** -/
theorem tendsto_halfAction_top (hf : Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) A₀ A₁) (D : C.Disc) :
    Tendsto (Target.halfAction ⟨C.acs, f⟩ D.toFun 0) atTop (𝓝 (κ * D.top.length)) := by
  have hu := D.isDisc.isCurve
  obtain ⟨r, r', hr, hA⟩ := hf.exists_size
  obtain ⟨R', hR'⟩ := exists_mem_puncturedHalf D.puncture 0 one_ne_zero
  have h := D.isAsymptoticToCylinder_top
  obtain ⟨R, hR⟩ := h.exists_lt_norm rfl (C.ratio * r')
  have hlog : Tendsto (fun r => 1 * Real.log r) atTop atTop := by
    simpa using Real.tendsto_log_atTop
  have h1 := (tendsto_halfAction_end (T := ⟨J₁, fun x => ‖x.2‖⁻¹⟩) (J := J₁)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ ((contDiff_cotangentLift C.map).comp_contDiffOn hu.contDiffOn)
    hu.isOpen (fun z hz => cotangentLift_snd_ne_zero C.map (hu.mapsTo hz)) D.top.norm_start
    (eventually_stripEnd fun w hw hr => (hR' w hw hr).2) h (eventually_gt_atTop 0) hlog).const_mul κ
  refine h1.congr' ?_
  filter_upwards [eventually_halfCircle (P := fun z => C.ratio * r' < ‖(cotangentLift C.map
    (D.toFun z)).2‖) (eventually_gt_atTop 0) hlog hR, eventually_halfCircle (eventually_gt_atTop 0)
    hlog hR'] with ρ h1 h2
  rw [← Target.halfAction_pullBack C.map (fun t ht => hu.differentiableWithinAt
    ⟨(h2 t ht).2, (h2 t ht).1⟩) fun t ht => (h2 t ht).1]
  refine Target.halfAction_congr fun t ht => ?_
  have h3 := D.isDisc.fibre_ne_zero _ (h2 t ht)
  have h4 := (h1 t ht).trans (norm_cotangentLift_lt C h3)
  exact (hf.upper.2 ((hA _ h3).2 (lt_of_mul_lt_mul_left h4 C.ratio_pos.le).le)).symm

end Cobordism.Disc

end KnotContact

end
