/-
Strips of cobordisms with their puncture at the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismActions
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearTrivial
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.AffineDiscs

/-!
# Normalised strips

An affine map of the half plane carries the puncture of a strip to the origin, and makes its
covector at one point a unit covector.

## Main results

* `KnotContact.Cobordism.Disc.IsStrip.exists_normal`: strips are moved to such strips.
* `KnotContact.Cobordism.Disc.IsStrip.exists_tendsto_zero`,
  `KnotContact.Cobordism.Disc.IsStrip.exists_tendsto_top`: the ends of these strips.
-/

open Filter Set Topology Bornology

noncomputable section

namespace KnotContact.Cobordism.Disc

open Compactness

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {D D' : C.Disc} {a : LinkChord K₁ p₁} {b : LinkChord K₀ p₀}

/-- Discs that agree up to an affine map of the half plane agree up to its symmetries. -/
theorem isMoved_of_eq {t : ℝ} (ht : 0 < t) (q : ℝ)
    (h : ∀ z : ℂ, 0 < z.im → D'.toFun z = D.toFun (t * z + q)) :
    HalfMap.IsMoved ⊥ D.isDisc.halfMap D'.isDisc.halfMap := by
  let w : UpperHalfPlane := ⟨q + t * Complex.I, by simpa using ht⟩
  refine ⟨w.toSL2R, 1, Subgroup.one_mem _, ContinuousMap.ext fun z => ?_⟩
  have h1 : ((w.toSL2R • z : UpperHalfPlane) : ℂ) = t * z + q := by
    rw [coe_toSL2R_smul]
    simp [w, UpperHalfPlane.im, UpperHalfPlane.re]
  have h2 := h z z.im_pos
  rw [← h1] at h2
  have h3 : HalfMap.move w.toSL2R (1 : ℝˣ) D.isDisc.halfMap z = D.toFun ↑(w.toSL2R • z) :=
    Prod.ext rfl (one_smul ℝ _)
  exact h3.trans h2.symm

namespace IsStrip

/-- A strip has one puncture. -/
theorem exists_puncture (h : D.IsStrip a b) : ∃ i : Fin D.arity, ∀ j, j = i :=
  ⟨⟨0, h.2.1.symm ▸ one_pos⟩, fun j => Fin.ext (Nat.lt_one_iff.1 (j.2.trans_eq h.2.1))⟩

/-- **Strips in affine coordinates.** -/
theorem exists_comp_affine (h : D.IsStrip a b) {t : ℝ} (ht : 0 < t) :
    ∃ D' : C.Disc, D'.IsStrip a b ∧ (∀ i, D'.puncture i = 0) ∧
      ∃ q : ℝ, (∀ i, D.puncture i = q) ∧ ∀ z, D'.toFun z = D.toFun (t * z + q) := by
  obtain ⟨i, hi⟩ := h.exists_puncture
  refine ⟨⟨D.arity, fun j => (D.puncture j - D.puncture i) / t, fun z => D.toFun
    (t * z + D.puncture i), D.top, D.chord, D.isDisc.comp_affine C.apply_apply
      ⟨_, (D.top.isCylinderMap false).lift C.map.symm⟩ (fun j => ?_) ht _⟩, h, fun j => ?_,
        D.puncture i, fun j => congrArg _ (hi j), fun z => rfl⟩
  · rw [h.2.2 j]
    exact ⟨_, b.isCylinderMap false⟩
  · simp [hi j]

/-- **Normalised strips.**  Each strip is moved to one with its puncture at the origin and with a
unit covector at `I`. -/
theorem exists_normal (h : D.IsStrip a b) : ∃ D' : C.Disc, D'.IsStrip a b ∧
    (∀ i, D'.puncture i = 0) ∧ ‖(D'.toFun Complex.I).2‖ = 1 ∧
      HalfMap.IsMoved ⊥ D.isDisc.halfMap D'.isDisc.halfMap := by
  obtain ⟨E, hE, hE0, q, -, hq⟩ := h.exists_comp_affine one_pos
  obtain ⟨i, -⟩ := hE.exists_puncture
  have hcont : ContinuousOn (fun t : ℝ => ‖(E.toFun (t * Complex.I)).2‖) (Ioi 0) := by
    refine (E.isDisc.contDiffOn.continuousOn.comp (by fun_prop) fun t ht => ?_).snd.norm
    exact ⟨by simpa [upperHalf] using le_of_lt ht, fun j h0 => by
      simp [hE0 j, (mem_Ioi.1 ht).ne'] at h0⟩
  have hexp (r : ℝ) : ((Real.exp r : ℝ) : ℂ) * Complex.I =
      Complex.exp (r + (Real.pi / 2 : ℝ) * Complex.I) := by
    rw [Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  have hmem (r : ℝ) : (r + (Real.pi / 2 : ℝ) * Complex.I : ℂ) ∈ endStrip := by
    constructor <;> simp <;> linarith [Real.pi_pos]
  -- small covectors near the origin
  have h1 : IsAsymptoticToCylinder E.toFun 0 (-1) (b.cylinder false) := by
    have h2 := E.isDisc.asymptotic i
    rwa [hE0, hE.2.2 i] at h2
  obtain ⟨r, hr⟩ := h1.exists_norm_lt one_pos
  have h2 := hr _ (hmem (-r)) (by simp)
  -- large covectors near infinity
  obtain ⟨r', hr'⟩ := E.isAsymptoticToCylinder_top.exists_lt_norm rfl C.ratio
  have h3 := hr' _ (hmem r') (by simp)
  rw [← hexp, Complex.ofReal_zero, zero_add] at h2 h3
  have h4 : 1 < ‖(E.toFun (Real.exp r' * Complex.I)).2‖ :=
    not_le.1 fun h => (C.lift_lt _ h).not_gt h3
  obtain ⟨t, ht, ht1⟩ := isPreconnected_Ioi.intermediate_value (mem_Ioi.2 (Real.exp_pos _))
    (mem_Ioi.2 (Real.exp_pos _)) hcont ⟨h2.le, h4.le⟩
  obtain ⟨D', hD', h0, q', hq', hD⟩ := hE.exists_comp_affine ht
  have h5 : q' = 0 := (hq' i).symm.trans (hE0 i)
  refine ⟨D', hD', h0, by rw [hD, h5, Complex.ofReal_zero, add_zero]; exact ht1,
    isMoved_of_eq ht q fun z _ => ?_⟩
  rw [hD, hq, h5, Complex.ofReal_zero, add_zero, Complex.ofReal_one, one_mul]

variable (h : D.IsStrip a b) (h0 : ∀ i, D.puncture i = 0)
include h

/-- **The end at infinity.** -/
theorem exists_tendsto_top : ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (cotangentLift C.map
    (D.toFun z)) (scaleFibre s (a.cylinder false (halfLog z)))) (cobounded ℂ ⊓ 𝓟 upperHalf)
      (𝓝 0) := by
  have h1 := D.isAsymptoticToCylinder_top
  rw [h.1] at h1
  obtain ⟨s, hs, h2⟩ := exists_tendsto_relDist h1
  refine ⟨s, hs, ?_⟩
  have h3 := tendsto_relDist_map (c := (Chord.ofLinkChord a, false)) h2
    (l := cobounded ℂ ⊓ 𝓟 upperHalf) (by simpa using tendsto_log_infinity)
      ((eventually_inf_principal.2 (.of_forall fun _ => id)).and
        (by simpa using (eventually_ne_cobounded 0).filter_mono inf_le_left))
  simpa using! h3

include h0

/-- A strip with its puncture at the origin is a curve on the half plane without this point. -/
theorem isCurve :
    IsCurve C.acs (conormalCone K₀ ∪ fibreCone p₀) upperHalf {0}ᶜ D.toFun := by
  obtain ⟨i, hi⟩ := h.exists_puncture
  have h1 : {z : ℂ | ∀ i, z ≠ (D.puncture i : ℂ)} = {0}ᶜ := by
    ext z
    exact ⟨fun h => by simpa [h0] using h i, fun h j => by simpa [h0] using h⟩
  exact h1 ▸ D.isDisc.isCurve

/-- **The end at the puncture.** -/
theorem exists_tendsto_zero : ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (D.toFun z)
    (scaleFibre s (b.cylinder false (halfLog z)))) (𝓝[upperHalf \ {0}] 0) (𝓝 0) := by
  obtain ⟨i, -⟩ := h.exists_puncture
  have h1 := D.isDisc.asymptotic i
  rw [h.2.2 i, h0 i] at h1
  obtain ⟨s, hs, h2⟩ := exists_tendsto_relDist h1
  refine ⟨s, hs, ?_⟩
  have h3 := tendsto_relDist_map (c := (Chord.ofLinkChord b, false)) h2 (tendsto_log_sub 0)
    eventually_mem_nhdsWithin
  simpa using! h3

end IsStrip

end KnotContact.Cobordism.Disc

end
