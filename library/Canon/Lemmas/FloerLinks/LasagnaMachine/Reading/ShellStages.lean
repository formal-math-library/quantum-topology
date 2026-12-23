/-
The lasagna machine without quantum degrees: values of readings of diagrams
(Reading, ShellStages).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Straighten
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.Agree
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.Untwisted
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellStages

/-!
# Without quantum degrees: values of readings of diagrams

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Reading.ShellStages`,
whose other lemmas are used as they are.

## Main definitions and results

* `BendBounds.sphereValue_maps`
* `BendBounds.sphereValue_maps_zero`
* `IsShellOver.sphereValue_rescaled`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

open private along from Canon.Lemmas.Lasagna.GlTwo.Reading.ShellStages

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace IsShellOver

open Lasagna.GlTwo.IsShellOver

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2} (h : IsShellOver E r S)

variable {c η s : ℝ}

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)
  {d : Unit → ℤ} {m : ℤ}

/-- At the start of the first stage the value is that of the reading of the shell. -/
theorem sphereValue_rescaled (hc : c < 0) (hη : 0 < η) (hηc : η ≤ -c) (hs : 0 < s)
    (e : ∑ i, d i = m) : Reading.sphereValue ((h.rescaled hc hη hηc hs).reading) B Bp 0 e =
      Reading.sphereValue (h.reading ℝ) B Bp 0 e := by
  set R₁ := h.rescaled hc hη hηc hs
  have ha : ∀ a b, along a b 0 = a := fun a b => by
    rw [along, Real.smoothTransition.zero, zero_mul, add_zero]
  have hmap : ∀ z : R3 × ℝ, R₁.reading.toFun (0, z) = shellMap r z := fun z => by
    show shellSpot r ((along 1 s 0 / shellScale (z.2 / -along (-1) c 0)) • z.1,
      shellTime (z.2 / along 1 η 0)) = _
    rw [ha, ha, ha, neg_neg, div_one, one_div]
    rfl
  refine Reading.sphereValue_congr (Ψ := h.reading ℝ) (Ψ' := R₁.reading) B Bp ?_ ?_ ?_ ?_ ?_ e
  · exact fun _ => Prod.ext rfl (ha (-1) c).symm
  · intro z
    rw [hmap]
    show -1 < z.2 ∧ _ ↔ along (-1) c 0 < z.2 ∧ _
    rw [ha]
    exact Iff.rfl
  · exact fun z _ _ => Eventually.of_forall fun w => hmap w
  · intro i
    have : R₁.input 0 = Diffeomorph.refl (𝓡 3) S3 ∞ :=
      (similarity_congr rfl (by rw [ha, ha]; norm_num)).trans (similarity_zero_one one_pos)
    show AgreeRound (Diffeomorph.refl (𝓡 3) S3 ∞) (R₁.input 0) (R₁.input 0 ⁻¹' K.carrier)
    rw [this]
    exact .refl_preimage_carrier _ K
  · have : R₁.output 0 = Diffeomorph.refl (𝓡 3) S3 ∞ :=
      (similarity_congr rfl (ha 1 s)).trans (similarity_zero_one one_pos)
    show AgreeRound (Diffeomorph.refl (𝓡 3) S3 ∞) (R₁.output 0) (R₁.output 0 ⁻¹' T.carrier)
    rw [this]
    exact .refl_preimage_carrier _ T

end IsShellOver

open IsShellOver (surfaceBound)

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2} {h : IsShellOver E r S}

namespace BendBounds

open Lasagna.GlTwo.BendBounds

variable {W : ShellWidths h} (G : BendBounds W)

variable {Λ : ℝ} (hΛ : 0 < Λ) (hL : G.IsLarge Λ)

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)
  {d : Unit → ℤ} {m : ℤ} (e : ∑ i, d i = m)

/-- At the start of the second stage the value is that of the reading of the shell. -/
theorem sphereValue_maps_zero :
    Reading.sphereValue ((G.maps hΛ hL).reading) B Bp 0 e = Reading.sphereValue ((h.rescaled
        centreHeight_neg G.rise_pos'
      G.rise_le' (mul_pos hΛ bendStretch_pos)).reading) B Bp 1 e := by
  set R₁ := h.rescaled centreHeight_neg G.rise_pos' G.rise_le' (mul_pos hΛ bendStretch_pos)
  have hs1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hs0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero
  have ha : ∀ a b, along a b 1 = b := fun a b => by
    rw [along, hs1, one_mul, add_sub_cancel]
  have htime : ∀ z : R3 × ℝ, R₁.time (1, z) = shellTime (z.2 / G.rise) := fun z => by
    show shellTime (z.2 / along 1 G.rise 1) = _
    rw [ha]
  have hspot : ∀ z : R3 × ℝ,
      R₁.spot (1, z) = (Λ * bendStretch / shellScale (z.2 / -centreHeight)) • z.1 := fun z => by
    show (along 1 (Λ * bendStretch) 1 /
      shellScale (z.2 / -along (-1) centreHeight 1)) • z.1 = _
    rw [ha, ha]
  have hmap : ∀ z : R3 × ℝ, (G.maps hΛ hL).reading.toFun (0, z) = R₁.reading.toFun (1, z) :=
    fun z => by
      show shellSpot r (Λ • W.bendPlace (Real.smoothTransition 0, z),
        W.bendTime G.rise (Real.smoothTransition 0, z)) =
          shellSpot r (R₁.spot (1, z), R₁.time (1, z))
      rw [hs0, htime, hspot, ShellWidths.bendPlace, ShellWidths.bendFactor, ShellWidths.bendTime]
      simp only [sub_zero, one_mul, zero_mul, add_zero, smul_smul, mul_div_assoc]
  refine Reading.sphereValue_congr (Ψ := R₁.reading) (Ψ' := (G.maps hΛ hL).reading) B Bp ?_ ?_ ?_
    ?_ ?_ e
  · exact fun _ => Prod.ext rfl (ha (-1) centreHeight)
  · intro z
    rw [hmap]
    refine ⟨fun ⟨hz, hm⟩ => ⟨?_, hm⟩, fun ⟨hz, hm⟩ => ⟨?_, hm⟩⟩
    · have hz' : centreHeight < z.2 :=
        (ha (-1) centreHeight).symm.trans_lt (R₁.depth_lt' (1, z) hz)
      refine (G.maps hΛ hL).mem_dom' (0, z) hz' ?_
      have hsp : 0 < shellScale (z.2 / -centreHeight) := shellScale_pos (by
        rw [lt_div_iff₀ (neg_pos.2 centreHeight_neg)]; linarith)
      have hb := IsShellOver.norm_le_of_carrier (R₁.time_mem' (1, z) hz)
        ((R₁.mem_surface_iff hz).1 hm)
      rw [hspot, norm_smul, norm_div, Real.norm_of_nonneg (mul_pos hΛ bendStretch_pos).le,
        Real.norm_of_nonneg hsp.le, div_mul_eq_mul_div, div_le_iff₀ hsp] at hb
      have hS := shellScale_div_le centreHeight_neg hz'
      have hm' : 0 < min (-centreHeight) 1 := lt_min (neg_pos.2 centreHeight_neg) one_pos
      set mz := min (z.2 - centreHeight) 1
      show ‖z.1‖ ≤ G.slope * mz
      refine le_of_mul_le_mul_left ?_ (mul_pos hΛ bendStretch_pos)
      calc Λ * bendStretch * ‖z.1‖
          ≤ surfaceBound S * (8 / min (-centreHeight) 1 * mz) :=
            hb.trans (mul_le_mul_of_nonneg_left hS (IsShellOver.surfaceBound_nonneg S))
        _ ≤ Λ * (bendStretch * G.slope * min (-centreHeight) 1 / 8) *
            (8 / min (-centreHeight) 1 * mz) :=
            mul_le_mul_of_nonneg_right hL.start (mul_nonneg (by positivity)
              (le_min (sub_pos.2 hz').le zero_le_one))
        _ = _ := by field_simp
    · show along (-1) centreHeight 1 < z.2
      rw [ha]
      exact hz.1
  · exact fun z _ _ => Eventually.of_forall fun w => hmap w
  · intro i
    have hi : R₁.input 1 = similarity 0 (Λ * bendStretch * -centreHeight)
        (mul_pos (mul_pos hΛ bendStretch_pos) (neg_pos.2 centreHeight_neg)) :=
      similarity_congr rfl (by rw [ha, ha])
    have he : similarity 0 (Λ * bendStretch * -centreHeight)
          (mul_pos (mul_pos hΛ bendStretch_pos) (neg_pos.2 centreHeight_neg)) =
        (similarity 0 centreRate⁻¹ (inv_pos.2 centreRate_pos)).trans
          (similarity 0 (Λ / (1 + √2)) (div_pos hΛ (by positivity))) := by
      rw [similarity_trans]
      refine similarity_congr (by simp) ?_
      have := centreRate_pos.ne'
      have := centreHeight_neg.ne
      have : (0 : ℝ) < 1 + √2 := by positivity
      rw [bendStretch]
      field_simp
    have : (G.maps hΛ hL).input 0 = R₁.input 1 := by
      rw [hi, he]
      exact Diffeomorph.ext fun x => congrArg (fun y => similarity 0 (Λ / (1 + √2))
        (div_pos hΛ (by positivity)) y) (radialBlend_spec.2.2.2.2.2.2 0 le_rfl _)
    show AgreeRound (R₁.input 1) ((G.maps hΛ hL).input 0) ((G.maps hΛ hL).input 0 ⁻¹' K.carrier)
    rw [this]
    exact .refl_preimage_carrier (R₁.input 1) K
  · have : (G.maps hΛ hL).output 0 = R₁.output 1 :=
      similarity_congr rfl (by rw [ha, topFactor, hs0]; ring)
    show AgreeRound (R₁.output 1) ((G.maps hΛ hL).output 0) ((G.maps hΛ hL).output 0 ⁻¹' T.carrier)
    rw [this]
    exact .refl_preimage_carrier (R₁.output 1) T

/-- **At the end of the second stage the value is that of the reading of the shell.** -/
theorem sphereValue_maps :
    Reading.sphereValue ((G.maps hΛ hL).reading) B Bp 1 e = Reading.sphereValue (h.reading ℝ) B Bp
        0 e := by
  rw [Reading.sphereValue_eq _ B Bp 1 0 e, sphereValue_maps_zero,
    Reading.sphereValue_eq _ B Bp 1 0 e, IsShellOver.sphereValue_rescaled h]

end BendBounds

end FloerLinks.LasagnaMachine

end
