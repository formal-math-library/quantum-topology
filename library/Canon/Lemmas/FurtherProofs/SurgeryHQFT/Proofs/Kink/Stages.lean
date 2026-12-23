/-
The twist along a swept strand through the stages of a kink.
-/
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.TwistMove
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.Standing

/-!
# Twists through the stages

A field along a curve that runs along a strand is carried through isotopies that keep the strands
braided, or that pull a kink out of one of them.  At the ends the strand stands, the isotopies
translate the verticals there, and so the field stays upright.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.Exact.IsTwistedField g W m`: a field with the twist `m`, nowhere parallel
  to the curve.

## Main results

* `FieldTheoryResults.SurgeryHQFT.Exact.IsTwistedField.map_swept`: the stages that keep the strands braided.
* `FieldTheoryResults.SurgeryHQFT.Exact.IsTwistedField.map_pull`: the stage of the kink.
* `FieldTheoryResults.SurgeryHQFT.Exact.upright_of_standing`: the condition at the ends.
-/

open Set Filter Function IsotopyExtension
open Braid Braid.ClosedBraid
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.Exact

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev eZ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
private abbrev 𝕀 : Set ℝ := Icc (0 : ℝ) 1

/-- The field `W` along the smooth curve `g` has the twist `m` and is nowhere parallel to it. -/
def IsTwistedField (g W : ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℤ) : Prop :=
  ContDiff ℝ ∞ g ∧ ContinuousOn W (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, W t ≠ r • deriv g t) ∧ IsTwist g W m

/-- The moved field of a twisted field is a twisted field, once its twist is known. -/
theorem IsTwistedField.moved {g W : ℝ → E3} {m m' : ℤ} (h : IsTwistedField g W m)
    {H : ℝ → E3 → E3} (hH : IsAmbientIsotopyRel ∅ H)
    (ht : IsTwist (H 1 ∘ g) (fun t => fderiv ℝ (H 1) (g t) (W t)) m') :
    IsTwistedField (H 1 ∘ g) (fun t => fderiv ℝ (H 1) (g t) (W t)) m' := by
  obtain ⟨hg, hW, hWc, -⟩ := h
  obtain ⟨-, h2, h3⟩ := moved_facts hH (fun t _ => (hg.of_le (by simp)).contDiffAt) hW hWc
  exact ⟨(hH.1.comp (contDiff_prodMk_right 1)).comp hg,
    h2.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩,
    fun t ht => h3 1 t ht, ht⟩

/-- Where the velocity is horizontal, an upright vector stays upright under a linear map that
fixes the vertical and keeps the velocity horizontal. -/
theorem upright_map {v W : E3} {L : E3 →L[ℝ] E3} (hv : v 2 = 0) (hLv : L v 2 = 0) (hL : L eZ = eZ)
    (h : (‖normalCoord v eZ W‖ : ℂ) = normalCoord v eZ W) :
    (‖normalCoord (L v) eZ (L W)‖ : ℂ) = normalCoord (L v) eZ (L W) := by
  by_cases h0 : v 0 = 0 ∧ v 1 = 0
  · have e : v = 0 := by ext i; fin_cases i <;> simp [h0.1, h0.2, hv]
    simp [e, normalCoord, Knot.inner_eq_three, Knot.cross, Complex.ext_iff]
  rw [norm_eq_iff] at h ⊢
  have hsq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    rcases not_and_or.1 h0 with h0 | h0
    · nlinarith [pow_two_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · nlinarith [pow_two_pos_of_ne_zero h0, sq_nonneg (v 0)]
  have him : W 0 * v 1 = W 1 * v 0 := by
    have := h.1
    simp [normalCoord, Knot.inner_eq_three, Knot.cross] at this
    linarith
  have hre : 0 ≤ W 2 := by
    have := h.2
    simp [normalCoord, Knot.inner_eq_three, Knot.cross, hv] at this
    by_contra hn
    nlinarith [mul_pos (neg_pos.2 (not_le.1 hn)) hsq]
  set β := (W 0 * v 0 + W 1 * v 1) / (v 0 ^ 2 + v 1 ^ 2) with hβ
  have hW : W = W 2 • eZ + β • v := by
    have e0 : β * v 0 = W 0 := by
      rw [hβ, div_mul_eq_mul_div, div_eq_iff hsq.ne']
      linear_combination (-v 1) * him
    have e1 : β * v 1 = W 1 := by
      rw [hβ, div_mul_eq_mul_div, div_eq_iff hsq.ne']
      linear_combination v 0 * him
    ext i
    fin_cases i <;> simp [e0, e1, hv]
  have hLW : L W = W 2 • eZ + β • L v := by
    conv_lhs => rw [hW]
    rw [map_add, map_smul, map_smul, hL]
  rw [hLW]
  constructor
  · simp [normalCoord, Knot.inner_eq_three, Knot.cross]
    ring
  · simp [normalCoord, Knot.inner_eq_three, Knot.cross, hLv]
    nlinarith [mul_nonneg hre (add_nonneg (sq_nonneg (L v 0)) (sq_nonneg (L v 1)))]

/-- **Upright ends.**  A field upright at a time at which the curve runs along a standing strand
stays upright under a map that translates the verticals through this strand. -/
theorem upright_of_standing {g W : ℝ → E3} (hg : ContDiff ℝ ∞ g) {t x₀ x₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousAt φ t) {r : ℤ} (hφt : |φ t - r * (2 * Real.pi)| < 5 * Real.pi / 16)
    (hgt : ∀ᶠ s in 𝓝 t, g s = cyl (x₀, 0) (φ s)) {h : E3 → E3} (hh : Differentiable ℝ h)
    (hst : ∀ y θ, |y| ≤ 1 / 4 → |θ| ≤ 5 * Real.pi / 16 → h (cyl (x₀, y) θ) = cyl (x₁, y) θ)
    (hW : (‖normalCoord (deriv g t) eZ (W t)‖ : ℂ) = normalCoord (deriv g t) eZ (W t)) :
    (‖normalCoord (deriv (h ∘ g) t) eZ (fderiv ℝ h (g t) (W t))‖ : ℂ) =
      normalCoord (deriv (h ∘ g) t) eZ (fderiv ℝ h (g t) (W t)) := by
  set θ₀ := φ t - r * (2 * Real.pi)
  have hshift : ∀ (p : ℝ × ℝ) (x : ℝ), cyl p (x - r * (2 * Real.pi)) = cyl p x := fun p x => by
    conv_rhs => rw [← sub_add_cancel x (r * (2 * Real.pi)), cyl_add_int_mul_two_pi]
  have hgd : HasDerivAt g (deriv g t) t := ((hg.differentiable (by simp)) t).hasDerivAt
  have hcomp : HasDerivAt (h ∘ g) (fderiv ℝ h (g t) (deriv g t)) t :=
    (hh (g t)).hasFDerivAt.comp_hasDerivAt t hgd
  have hconst : ∀ {f : ℝ → E3} {d : E3} {y : ℝ}, HasDerivAt f d t →
      (∀ᶠ s in 𝓝 t, f s 2 = y) → d 2 = 0 := fun {f d y} hf he => by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hf
    exact h1.unique ((hasDerivAt_const t y).congr_of_eventuallyEq he)
  have hnear : ∀ᶠ s in 𝓝 t, |φ s - r * (2 * Real.pi)| ≤ 5 * Real.pi / 16 :=
    ((hφ.sub continuousAt_const).abs.eventually_lt continuousAt_const hφt).mono fun s hs => hs.le
  have hv : deriv g t 2 = 0 := hconst hgd (hgt.mono fun s hs => by rw [hs, cyl_apply_two])
  have hLv : fderiv ℝ h (g t) (deriv g t) 2 = 0 :=
    hconst hcomp ((hgt.and hnear).mono fun s hs => by
      rw [comp_apply, hs.1, ← hshift, hst 0 _ (by norm_num) hs.2, cyl_apply_two])
  have hadd : ∀ (x y θ : ℝ), cyl (x, y) θ = cyl (x, 0) θ + y • eZ := fun x y θ => by
    ext i
    fin_cases i <;> simp [cyl_apply_zero, cyl_apply_one, cyl_apply_two]
  have hg0 : g t = cyl (x₀, 0) θ₀ := by rw [hgt.self_of_nhds, hshift]
  have hL : fderiv ℝ h (g t) eZ = eZ := by
    have h1 : HasDerivAt (fun s : ℝ => h (g t + s • eZ)) (fderiv ℝ h (g t) eZ) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => g t + s • eZ) eZ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eZ).const_add (g t)
      exact (hh (g t)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
    refine h1.unique (HasDerivAt.congr_of_eventuallyEq
      (f := fun s : ℝ => cyl (x₁, 0) θ₀ + s • eZ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eZ).const_add (cyl (x₁, 0) θ₀)) ?_)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)]
      with s hs
    rw [hg0, ← hadd, hst s θ₀ (by simpa using hs) hφt.le, hadd]
  rw [hcomp.deriv]
  exact upright_map hv hLv hL hW

variable {g W : ℝ → E3} {m : ℤ} {H : ℝ → E3 → E3}

/-- **Braided stages keep the twist.** -/
theorem IsTwistedField.map_swept (h : IsTwistedField g W m) (hH : IsAmbientIsotopyRel ∅ H)
    {p : ℝ → ℝ × ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, deriv φ t ≠ 0)
    (hg : ∀ t, g t = cyl (p (φ t)) (φ t))
    (hmove : ∀ u, ∃ P : ℝ → ℝ × ℝ, ContDiff ℝ ∞ P ∧ (∀ θ, 0 < (P θ).1) ∧
      ∀ t ∈ 𝕀, ∀ᶠ θ in 𝓝 (φ t), H u (cyl (p θ) θ) = cyl (P θ) θ)
    (hends : ∀ u, ∀ t : ℝ, t = 0 ∨ t = 1 →
      (‖normalCoord (deriv g t) eZ (W t)‖ : ℂ) = normalCoord (deriv g t) eZ (W t) →
      (‖normalCoord (deriv (H u ∘ g) t) eZ (fderiv ℝ (H u) (g t) (W t))‖ : ℂ) =
        normalCoord (deriv (H u ∘ g) t) eZ (fderiv ℝ (H u) (g t) (W t))) :
    IsTwistedField (H 1 ∘ g) (fun t => fderiv ℝ (H 1) (g t) (W t)) m := by
  obtain ⟨hgs, hW, hWc, hk⟩ := id h
  refine h.moved hH (hk.map hH (fun t _ => (hgs.of_le (by simp)).contDiffAt) hW hWc
    (fun u _ t ht => ?_) (fun u _ => hends u 0 (Or.inl rfl) hk.real_ends.1)
    fun u _ => hends u 1 (Or.inr rfl) hk.real_ends.2)
  obtain ⟨P, hP, hPp, hPe⟩ := hmove u
  have hev : H u ∘ g =ᶠ[𝓝 t] fun t => cyl (P (φ t)) (φ t) :=
    (hφ.continuous.continuousAt.eventually (hPe t ht)).mono fun x hx => by rw [comp_apply, hg, hx]
  rw [hev.deriv_eq]
  exact deriv_sweep_horizontal hP hPp hφ (hφd t)

/-- The angular part repeats after full turns. -/
theorem angularPart_add_int_mul (θ : ℝ) (j : ℤ) (v : E3) :
    angularPart (θ + j * (2 * Real.pi)) v = angularPart θ v := by
  simp [angularPart]

/-- **The stage of the kink.**  The strand keeps its height `p θ` and is at rest outside the
window `[l, h]` of angles, through which the curve runs backwards; in the end its angle is `Φ`,
which has gained a turn above the window.  The twist falls by the direction of the height. -/
theorem IsTwistedField.map_pull (h : IsTwistedField g W m) (hH : IsAmbientIsotopyRel ∅ H)
    {p : ℝ → ℝ × ℝ} (hp : ContDiff ℝ ∞ p) (hpp : ∀ θ, 0 < (p θ).1) {φ Φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, deriv φ t < 0) (hg : ∀ t, g t = cyl (p (φ t)) (φ t))
    (hΦ : ContDiff ℝ ∞ Φ) (hΦd : ∀ θ, 0 < deriv Φ θ) {l hi : ℝ} (hl : φ 1 < l) (hlh : l < hi)
    (hh : hi < φ 0) (s : ℤˣ) (hz : ∀ θ ∈ Icc l hi, 0 < ((s : ℤ) : ℝ) * deriv (fun x => (p x).2) θ)
    (hheight : ∀ u θ, H u (cyl (p θ) θ) 2 = (p θ).2)
    (hrest : ∀ u, ∀ θ ∈ Icc (φ 1) (φ 0), θ ∉ Icc l hi →
      ∀ᶠ x in 𝓝 θ, H u (cyl (p x) x) = cyl (p x) x)
    (hend : ∀ θ, H 1 (cyl (p θ) θ) = cyl (p θ) (Φ θ)) {S : ℝ → ℝ} (hS : ContinuousOn S (univ : Set ℝ))
    (hS0 : ∀ θ ≤ l, S θ = 0) (hS1 : ∀ θ, hi ≤ θ → S θ = 1)
    (hΦS : ∀ θ ∈ Icc (φ 1) (φ 0), ∃ j : ℤ, Φ θ = θ + 2 * Real.pi * S θ + j * (2 * Real.pi))
    (hends : ∀ u, ∀ t : ℝ, t = 0 ∨ t = 1 →
      (‖normalCoord (deriv g t) eZ (W t)‖ : ℂ) = normalCoord (deriv g t) eZ (W t) →
      (‖normalCoord (deriv (H u ∘ g) t) eZ (fderiv ℝ (H u) (g t) (W t))‖ : ℂ) =
        normalCoord (deriv (H u ∘ g) t) eZ (fderiv ℝ (H u) (g t) (W t))) :
    IsTwistedField (H 1 ∘ g) (fun t => fderiv ℝ (H 1) (g t) (W t)) (m - (s : ℤ)) := by
  obtain ⟨hgs, hW, hWc, hk⟩ := id h
  have hanti : StrictAnti φ := strictAnti_of_deriv_neg hφd
  have hφc := hφ.continuous
  obtain ⟨a, ha, hae⟩ := intermediate_value_Icc' zero_le_one hφc.continuousOn
    (show hi ∈ Icc (φ 1) (φ 0) from ⟨(hl.trans hlh).le, hh.le⟩)
  obtain ⟨b, hb, hbe⟩ := intermediate_value_Icc' zero_le_one hφc.continuousOn
    (show l ∈ Icc (φ 1) (φ 0) from ⟨hl.le, (hlh.trans hh).le⟩)
  have ha0 : 0 < a := ha.1.lt_of_ne fun e => hh.ne (by rw [← hae, ← e])
  have hb1 : b < 1 := hb.2.lt_of_ne fun e => hl.ne (by rw [← hbe, e])
  have hdφ : ∀ t, DifferentiableAt ℝ φ t := fun t => (hφ.differentiable (by simp)) t
  have hang : ∀ t, ∀ f : ℝ → E3, f =ᶠ[𝓝 t] g → angularPart (φ t) (deriv f t) ≠ 0 := fun t f hf => by
    rw [angularPart_deriv (hf.trans (Eventually.of_forall hg))
      (((hp.comp hφ).differentiable (by simp)) t) (hdφ t)]
    exact mul_ne_zero (hpp _).ne' (hφd t).ne
  have hmem : ∀ t ∈ 𝕀, φ t ∈ Icc (φ 1) (φ 0) := fun t ht =>
    ⟨hanti.antitone ht.2, hanti.antitone ht.1⟩
  set θ' : ℝ → ℝ := fun t => φ t + 2 * Real.pi * (S (φ t) - 1) with hθ'
  refine h.moved hH ?_
  have key := hk.map_kink hH (fun t _ => (hgs.of_le (by simp)).contDiffAt) hW hWc
    (θ := φ) (θ' := θ') hφc.continuousOn ?_ (fun t _ => hang t g EventuallyEq.rfl) ?_ ha0 hb1 (-s)
    (j := -1) ?_ ?_ ?_ ?_ (fun u _ => hends u 0 (Or.inl rfl) hk.real_ends.1)
    fun u _ => hends u 1 (Or.inr rfl) hk.real_ends.2
  · rwa [show m - ((-s : ℤˣ) : ℤ) * -1 = m - (s : ℤ) by push_cast; ring] at key
  · exact hφc.continuousOn.add (continuousOn_const.mul
      ((hS.comp hφc.continuousOn (mapsTo_univ _ _)).sub continuousOn_const))
  · intro t ht
    obtain ⟨j, hj⟩ := hΦS _ (hmem t ht)
    rw [show θ' t = Φ (φ t) + ((-1 - j : ℤ) : ℝ) * (2 * Real.pi) by
      simp only [hθ', hj]; push_cast; ring, angularPart_add_int_mul]
    rw [angularPart_deriv (p := fun x => p (φ x)) (θ := fun x => Φ (φ x))
      (Eventually.of_forall fun x => by rw [comp_apply, hg, hend])
      (((hp.comp hφ).differentiable (by simp)) t)
      (((hΦ.comp hφ).differentiable (by simp)) t),
      show (fun x => Φ (φ x)) = Φ ∘ φ from rfl,
      deriv_comp t ((hΦ.differentiable (by simp)) _) (hdφ t)]
    exact mul_ne_zero (hpp _).ne' (mul_ne_zero (hΦd _).ne' (hφd t).ne)
  · intro u _ t ht
    have hθ : φ t ∈ Icc l hi := ⟨hbe ▸ hanti.antitone ht.2, hae ▸ hanti.antitone ht.1⟩
    have hg' : HasDerivAt (H u ∘ g) (deriv (H u ∘ g) t) t :=
      ((((hH.1.comp (contDiff_prodMk_right u)).comp hgs).differentiable (by simp)) t).hasDerivAt
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hg'
    have hz2 : HasDerivAt (fun x => (p x).2) (deriv (fun x => (p x).2) (φ t)) (φ t) :=
      ((hp.snd.differentiable (by simp)) _).hasDerivAt
    have e := h1.unique ((hz2.comp t (hdφ t).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp [hg, hheight]))
    simp only [PiLp.proj_apply] at e
    rw [e]
    have := mul_pos (hz _ hθ) (neg_pos.2 (hφd t))
    push_cast
    linarith
  · intro u _ t ht hn
    have hθ : φ t ∉ Icc l hi := fun hθ =>
      hn ⟨hanti.le_iff_ge.1 (hae ▸ hθ.2), hanti.le_iff_ge.1 (hbe ▸ hθ.1)⟩
    exact hang t _ ((hφc.continuousAt.eventually (hrest u _ (hmem t ht) hθ)).mono fun x hx => by
      rw [comp_apply, hg, hx])
  · intro t ht
    simp [hθ', hS1 _ (hae ▸ hanti.antitone ht.2)]
  · intro t ht
    simp [hθ', hS0 _ (hbe ▸ hanti.antitone ht.1)]

end FieldTheoryResults.SurgeryHQFT.Exact

end
