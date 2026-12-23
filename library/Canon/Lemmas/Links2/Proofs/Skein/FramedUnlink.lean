/-
The closed crossing of the proofs, its smoothings, and rows of circles: framed unknots and unlinks.
-/
import Canon.Lemmas.Knot.ConeTrick
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Links2.Proofs.Skein.VerticalField
import Canon.Other.Proofs.Lemmas.Skein.ClosedCrossing
import Canon.Published2.FramedUnlink.Basic
import Canon.Published2.FramedUnlink.Curl

/-!
# The closed crossing, its smoothings, and rows of circles

The proofs draw a figure eight with one crossing (`Canon.Skein.Closure.kink`), smooth the crossing
to get one closed curve (`Canon.Skein.Closure.oneCircle`), and turn this curve into a round circle
(`Canon.Skein.Closure.circle`), one of the rows of circles `Canon.Skein.Closure.circles`.  All of
them have the vertical framing.  Up to isotopy of framed links the figure eight is the official
unknot with one positive curl, and the others are official zero-framed unlinks.

## Main results

* `Published2.Links.Skein.isZeroFramedUnlink_circles`
* `Published2.Links.Skein.isZeroFramedUnlink_circle`
* `Published2.Links.Skein.isZeroFramedUnlink_oneCircle`
* `Published2.Links.Skein.isotopicB_kink_curledUnknot`
-/

open Real
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Skein

open Canon.Skein.Closure Published2.FramedUnlink

/-- The official framed link given by curves in the tangent bundle of space. -/
def bandLink {n : ℕ} {b : Fin n → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : Canon.IsFramedLinkBand b) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  (spaceLinkEquiv ⟨n, b, h⟩).2

/-- A smooth family of vertically framed links, given by its coordinates, is an official isotopy of
framed links. -/
theorem isotopicB_of_vband {n : ℕ} {u w z : Fin n → ℝ × ℝ → ℝ} (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (h : ∀ s, Canon.IsFramedLinkBand fun i =>
      vband (fun t => u i (s, t)) (fun t => w i (s, t)) fun t => z i (s, t)) :
    (bandLink (h 0)).IsotopicB (bandLink (h 1)) := by
  refine ⟨fun s => bandLink (h s), fun i => ?_, fun i => contDiff_const, rfl, rfl⟩
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, (2 * π)⁻¹ * p.2) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact (((hu i).comp ht).add ((hw i).comp ht)).div_const 2
  · exact (((hw i).comp ht).sub ((hu i).comp ht)).div_const 2
  · exact (hz i).comp ht

/-- A smooth family of vertically framed links, given by its coordinates, is an official isotopy
between its ends. -/
theorem isotopicB_of_vband_ends {n : ℕ} {u w z : Fin n → ℝ × ℝ → ℝ} (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (h : ∀ s, Canon.IsFramedLinkBand fun i =>
      vband (fun t => u i (s, t)) (fun t => w i (s, t)) fun t => z i (s, t))
    {u₀ w₀ z₀ u₁ w₁ z₁ : Fin n → ℝ → ℝ}
    (h₀ : Canon.IsFramedLinkBand fun i => vband (u₀ i) (w₀ i) (z₀ i))
    (h₁ : Canon.IsFramedLinkBand fun i => vband (u₁ i) (w₁ i) (z₁ i))
    (e₀ : ∀ i t, u i (0, t) = u₀ i t ∧ w i (0, t) = w₀ i t ∧ z i (0, t) = z₀ i t)
    (e₁ : ∀ i t, u i (1, t) = u₁ i t ∧ w i (1, t) = w₁ i t ∧ z i (1, t) = z₁ i t) :
    (bandLink h₀).IsotopicB (bandLink h₁) := by
  obtain rfl : (fun i t => u i (0, t)) = u₀ := funext fun i => funext fun t => (e₀ i t).1
  obtain rfl : (fun i t => w i (0, t)) = w₀ := funext fun i => funext fun t => (e₀ i t).2.1
  obtain rfl : (fun i t => z i (0, t)) = z₀ := funext fun i => funext fun t => (e₀ i t).2.2
  obtain rfl : (fun i t => u i (1, t)) = u₁ := funext fun i => funext fun t => (e₁ i t).1
  obtain rfl : (fun i t => w i (1, t)) = w₁ := funext fun i => funext fun t => (e₁ i t).2.1
  obtain rfl : (fun i t => z i (1, t)) = z₁ := funext fun i => funext fun t => (e₁ i t).2.2
  exact isotopicB_of_vband hu hw hz h

/-- The linear map `(x, y, z) ↦ ((x - y) / 4, -(x + y) / 4, -z)`.  It takes the point with the
coordinates `u = x - y`, `w = x + y` and `z` of the closed crossing to `(u / 4, -w / 4, -z)`: these
coordinates are turned over, and the plane shrinks but the height does not. -/
def turnOver : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[(p 0 - p 1) / 4, -(p 0 + p 1) / 4, -p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }

/-- The map `turnOver` in the coordinates of the closed crossing. -/
theorem turnOver_pt (u w z : ℝ) : turnOver (pt u w z) = !₂[u / 4, -w / 4, -z] := by
  show !₂[_, _, _] = _
  ext i
  fin_cases i <;> simp <;> ring

/-- The map `turnOver` is injective. -/
theorem turnOver_injective : Function.Injective turnOver := fun p q h => by
  have h0 : (p 0 - p 1) / 4 = (q 0 - q 1) / 4 := congrArg (· 0) h
  have h1 : -(p 0 + p 1) / 4 = -(q 0 + q 1) / 4 := congrArg (· 1) h
  have h2 : -p 2 = -q 2 := congrArg (· 2) h
  ext i
  fin_cases i
  · show p 0 = q 0
    linarith
  · show p 1 = q 1
    linarith
  · exact neg_injective h2

/-- The map `turnOver` preserves orientation. -/
theorem det_turnOver_pos : 0 < turnOver.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, turnOver]
  norm_num

/-- Each component of a link in the plane `z = 0` with the vertical field has framing number `0`:
its copy shifted along the field lies in a parallel plane. -/
theorem linkingIntegral_pushoff_eq_zero {n : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hL : ∀ i t, L.toFun i t 2 = 0)
    (hb : L.IsBlackboard) {ε : ℝ} (hε : 0 < ε) (i : Fin n) :
    Knot.linkingIntegral (L.toFun i) (L.pushoff i ε) = 0 := by
  have h2 : ContDiff ℝ 2 (L.toFun i) := (L.toLink.contDiff i).of_le ENat.LEInfty.out
  refine Knot.linkingIntegral_eq_zero_of_apply_two_lt (a := ε / 2) h2
    (h2.add (((L.contDiff_framing i).of_le ENat.LEInfty.out).const_smul ε))
    (L.toLink.periodic i) (L.periodic_pushoff i ε) (fun s => by rw [hL]; exact half_pos hε)
    fun t => ?_
  have e : L.pushoff i ε t 2 = ε := by simp [Knot.FramedLink.pushoff, hb i t, hL]
  rw [e]
  exact half_lt_self hε

/-- **Every row of circles is a zero-framed unlink**: it is isotopic, as a framed link, to the
official `zeroFramedUnlink n` with the same number of components, for all centres and starting
points of the circles. -/
theorem isZeroFramedUnlink_circles {n : ℕ} {a δ : Fin n → ℝ} (h : ∀ i j, i ≠ j → 8 < |a i - a j|) :
    IsZeroFramedUnlink (n := n) (spaceLinkEquiv (circles a δ h)).2 := by
  let L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n := (spaceLinkEquiv (circles a δ h)).2
  have hd : ∀ c t : ℝ, HasDerivAt (fun t => t + c) 1 t := fun c t => (hasDerivAt_id t).add_const c
  let K := L.toLink.reparam (fun i t => t + (π / 2 - 2 * π * δ i))
    (fun _ => contDiff_id.add contDiff_const) (fun _ t => by rw [(hd _ t).deriv]; exact one_pos)
    fun _ _ => by ring
  have hK : ∀ i t, K i t = pt (a i + 4 * cos t) (-(4 * sin t)) 0 := fun i t => by
    have e : 2 * π * ((2 * π)⁻¹ * (t + (π / 2 - 2 * π * δ i)) + δ i) = t + π / 2 := by
      field_simp
      ring
    have h1 : K i t =
        pt (a i + 4 * sin (2 * π * ((2 * π)⁻¹ * (t + (π / 2 - 2 * π * δ i)) + δ i)))
          (4 * cos (2 * π * ((2 * π)⁻¹ * (t + (π / 2 - 2 * π * δ i)) + δ i))) 0 := rfl
    rw [h1, e, sin_add_pi_div_two, cos_add_pi_div_two, mul_neg]
  let M := K.mapAffine turnOver turnOver_injective 0
  have hM : M.IsotopicB K := Knot.Link.isotopic_of_injective_of_det_pos turnOver.contDiff
    turnOver_injective (fun x => by rw [turnOver.fderiv]; exact det_turnOver_pos) K M
    fun i t => by rw [Knot.Link.mapAffine_apply, add_zero]
  have hM' : M.IsotopicB (Knot.unlink n) :=
    Knot.Link.isotopic_of_xyCircle M (Knot.unlink n) (fun i => a i / 4) (fun i => 3 * (i : ℝ))
      (fun i t => by
        rw [Knot.Link.mapAffine_apply, add_zero]
        refine (congrArg turnOver (hK i t)).trans ?_
        rw [turnOver_pt]
        ext j
        fin_cases j <;> simp [Knot.xyCircle]
        ring) fun _ _ => rfl
  exact Knot.FramedLink.isotopic_iff_toLink_and_linkingIntegral_eq.2
    ⟨(Knot.Link.isotopic_shift _ fun _ _ => rfl).trans (hM.symm.trans (hM'.trans
      (Knot.unlink_isotopic_trivialLink n))), 1, one_pos, fun ε hε _ i =>
    (linkingIntegral_pushoff_eq_zero (L := L) (fun _ _ => rfl) (fun _ _ => rfl) hε i).trans
      (linkingIntegral_pushoff_eq_zero (fun _ _ => rfl) (fun _ _ => rfl) hε i).symm⟩

/-- **A single circle is a zero-framed unknot**: it is isotopic, as a framed link, to the official
`zeroFramedUnlink 1`. -/
theorem isZeroFramedUnlink_circle (a δ : ℝ) :
    IsZeroFramedUnlink (n := 1) (spaceLinkEquiv (circle a δ)).2 :=
  isZeroFramedUnlink_circles fun i j h => absurd (Subsingleton.elim i j) h

/-- **The closed curve that smoothing the closed crossing gives is a zero-framed unknot.** -/
theorem isZeroFramedUnlink_oneCircle :
    IsZeroFramedUnlink (n := 1) (spaceLinkEquiv oneCircle).2 := by
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine Knot.FramedLink.IsotopicB.trans (isotopicB_of_vband_ends
    (u := fun _ p => oneU (Real.smoothTransition p.1) p.2)
    (w := fun _ p => oneW (Real.smoothTransition p.1) p.2) (z := fun _ _ => 0)
    (fun _ => ((contDiff_const.sub hsm).mul (contDiff_ucoord.comp contDiff_snd)).add
      (hsm.mul (contDiff_const.mul (contDiff_sn.comp contDiff_snd))))
    (fun _ => (contDiff_cn.comp contDiff_snd).mul (((contDiff_const.sub hsm).mul
        (contDiff_mcoord.comp contDiff_snd)).add (hsm.mul contDiff_const)))
    (fun _ => contDiff_const)
    (fun s =>
      isFramedLinkBand_one (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s))
    oneCircle.isFramedLinkBand (circle 0 0).isFramedLinkBand (fun _ t => ?_) fun _ t => ?_)
    (isZeroFramedUnlink_circle 0 0)
  · simp
  · simp [oneU, oneW, mul_comm]

/-- The figure eight with its height changed to the cosine. -/
theorem isFramedLinkBand_kink {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) :
    Canon.IsFramedLinkBand fun _ : Fin 1 =>
      vband (oneU σ) wcoord fun t => (1 - σ) * zcoord t + σ * cn t := by
  refine isFramedLinkBand_vband
    (fun _ => (contDiff_const.mul contDiff_ucoord).add
      (contDiff_const.mul (contDiff_const.mul contDiff_sn)))
    (fun _ => contDiff_wcoord)
    (fun _ => (contDiff_const.mul contDiff_zcoord).add (contDiff_const.mul contDiff_cn))
    (fun _ t => by simp [oneU, wcoord, zcoord, ucoord_add_one, sn_add_one, cn_add_one])
    (fun i j s t hu hw hz => ⟨Subsingleton.elim i j, ?_⟩) fun _ t => ?_
  · have hS : sn s = sn t := by
      rcases lt_trichotomy (sn s) (sn t) with h | h | h
      · exact absurd hu (oneU_lt h₀ h₁ h).ne
      · exact h
      · exact absurd hu (oneU_lt h₀ h₁ h).ne'
    refine exists_eq_add_int hS ?_
    have hz1 : ∀ {t}, sn t = 0 → cn t = 1 → 0 < zcoord t := fun h h' => by
      rw [zcoord, wcoord, h, h', Real.smoothTransition.one_of_one_le (by norm_num)]
      simpa using Canon.Skein.bend_pos (show (0 : ℝ) < 1 / 4 by norm_num)
    have hz2 : ∀ {t}, cn t = -1 → zcoord t = 0 := fun h => by
      rw [zcoord, h, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
    have hz3 : ∀ {x}, 0 < x → (1 - σ) * x + σ * 1 ≠ (1 - σ) * 0 + σ * -1 := fun {x} hx h => by
      have h1 := mul_nonneg (sub_nonneg.2 h₁) hx.le
      obtain rfl : σ = 0 := by linarith
      linarith
    by_cases h0 : sn t = 0
    · have hs := sn_sq_add_cn_sq s
      have ht := sn_sq_add_cn_sq t
      rw [hS, h0] at hs
      rw [h0] at ht
      rcases sq_eq_one_iff.1 (show cn s ^ 2 = 1 by linarith) with h | h <;>
        rcases sq_eq_one_iff.1 (show cn t ^ 2 = 1 by linarith) with h' | h'
      · rw [h, h']
      · rw [hz2 h', h, h'] at hz
        exact absurd hz (hz3 (hz1 (hS.trans h0) h))
      · rw [hz2 h, h, h'] at hz
        exact absurd hz.symm (hz3 (hz1 h0 h'))
      · rw [h, h']
    · simp only [wcoord, hS] at hw
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) h0) hw
  · by_cases h0 : cn t = 0
    · right
      have hw : HasDerivAt wcoord _ t := ((hasDerivAt_sn t).const_mul 8).mul (hasDerivAt_cn t)
      rw [hw.deriv, h0]
      have : sn t ^ 2 = 1 := by have := sn_sq_add_cn_sq t; rw [h0] at this; linarith
      intro h
      nlinarith [pi_pos]
    · left
      obtain ⟨a, ha, hd⟩ := deriv_ucoord t
      have hu : HasDerivAt (oneU σ) _ t :=
        ((contDiff_ucoord.differentiable (by simp) t).hasDerivAt.const_mul (1 - σ)).add
          (((hasDerivAt_sn t).const_mul 4).const_mul σ)
      rw [hu.deriv, hd]
      have h4 : 0 < (1 - σ) * a + σ * 4 := by
        rcases h₀.lt_or_eq with h | h
        · nlinarith
        · rw [← h]; linarith
      intro h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) h0) h4.ne'
        (by linear_combination h)

/-- The figure eight turned in the plane. -/
theorem isFramedLinkBand_turn (s : ℝ) : Canon.IsFramedLinkBand fun _ : Fin 1 =>
    vband (fun t => (1 - 5 * s) * cn (t + s / 4) - (1 - s) * (2 * sn (t + s / 4) * cn (t + s / 4)))
      (fun t => (1 - s) * cn (t + s / 4) + (1 - 5 * s) * (2 * sn (t + s / 4) * cn (t + s / 4)))
      fun t => sn (t + s / 4) := by
  have hs : ContDiff ℝ ∞ fun t => sn (t + s / 4) :=
    contDiff_sn.comp (contDiff_id.add contDiff_const)
  have hc : ContDiff ℝ ∞ fun t => cn (t + s / 4) :=
    contDiff_cn.comp (contDiff_id.add contDiff_const)
  have hdet : 0 < (1 - 5 * s) ^ 2 + (1 - s) ^ 2 := by nlinarith [sq_nonneg (3 * s - 1)]
  -- the two horizontal coordinates determine each other
  have key : ∀ {x y : ℝ}, (1 - 5 * s) * x - (1 - s) * y = 0 → (1 - s) * x + (1 - 5 * s) * y = 0 →
      x = 0 ∧ y = 0 := fun {x y} h1 h2 =>
    ⟨(mul_eq_zero.1 (show ((1 - 5 * s) ^ 2 + (1 - s) ^ 2) * x = 0 by
      linear_combination (1 - 5 * s) * h1 + (1 - s) * h2)).resolve_left hdet.ne',
    (mul_eq_zero.1 (show ((1 - 5 * s) ^ 2 + (1 - s) ^ 2) * y = 0 by
      linear_combination (1 - 5 * s) * h2 - (1 - s) * h1)).resolve_left hdet.ne'⟩
  refine isFramedLinkBand_vband
    (fun _ => (contDiff_const.mul hc).sub (contDiff_const.mul ((contDiff_const.mul hs).mul hc)))
    (fun _ => (contDiff_const.mul hc).add (contDiff_const.mul ((contDiff_const.mul hs).mul hc)))
    (fun _ => hs) (fun _ t => by
      simp [show t + 1 + s / 4 = t + s / 4 + 1 by ring, sn_add_one, cn_add_one])
    (fun i j a b hu hw hz => ⟨Subsingleton.elim i j, ?_⟩) fun _ t => ?_
  · obtain ⟨h1, -⟩ := key
      (x := cn (a + s / 4) - cn (b + s / 4))
      (y := 2 * sn (a + s / 4) * cn (a + s / 4) - 2 * sn (b + s / 4) * cn (b + s / 4))
      (by linear_combination hu) (by linear_combination hw)
    obtain ⟨k, hk⟩ := exists_eq_add_int hz (sub_eq_zero.1 h1)
    exact ⟨k, by linarith⟩
  · have h1 := (hasDerivAt_sn (t + s / 4)).comp_add_const t (s / 4)
    have h2 := (hasDerivAt_cn (t + s / 4)).comp_add_const t (s / 4)
    have h3 := (h1.const_mul 2).mul h2
    by_contra! h
    have hu := ((h2.const_mul (1 - 5 * s)).sub (h3.const_mul (1 - s))).deriv
    have hw := ((h2.const_mul (1 - s)).add (h3.const_mul (1 - 5 * s))).deriv
    obtain ⟨e1, e2⟩ := key (hu.symm.trans h.1) (hw.symm.trans h.2)
    have e := sn_sq_add_cn_sq (t + s / 4)
    have h0 : sn (t + s / 4) = 0 := by simpa [pi_ne_zero] using e1
    rw [h0] at e e2
    nlinarith [pi_pos]

/-- The turned figure eight is at first the official unknot with one positive curl. -/
theorem bandLink_turn_zero (h : Canon.IsFramedLinkBand fun _ : Fin 1 =>
      vband (fun t => cn t - 2 * sn t * cn t) (fun t => cn t + 2 * sn t * cn t) sn) :
    bandLink h = curledUnknot 1 := by
  refine Knot.FramedLink.ext' (fun i t => ?_) fun i t => rfl
  have e : 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity) t
  have e' : (bandLink h).toFun i t = pt
      (cos (2 * π * ((2 * π)⁻¹ * t)) - 2 * sin (2 * π * ((2 * π)⁻¹ * t)) *
        cos (2 * π * ((2 * π)⁻¹ * t)))
      (cos (2 * π * ((2 * π)⁻¹ * t)) + 2 * sin (2 * π * ((2 * π)⁻¹ * t)) *
        cos (2 * π * ((2 * π)⁻¹ * t))) (sin (2 * π * ((2 * π)⁻¹ * t))) := rfl
  rw [e', e]
  show _ = !₂[cos t, sin (2 * t), (((1 : ℤˣ) : ℤ) : ℝ) * sin t]
  rw [sin_two_mul]
  ext j
  fin_cases j <;> simp

/-- **The closed crossing is the unknot with one positive curl**: it is isotopic, as a framed knot,
to the official `curledUnknot 1`. -/
theorem isotopicB_kink_curledUnknot :
    Knot.FramedLink.IsotopicB (n := 1) (spaceLinkEquiv kink).2 (curledUnknot 1) := by
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hsn : ∀ t, sn (t + 1 / 4) = cn t := fun t => by
    rw [sn, cn, show 2 * π * (t + 1 / 4) = 2 * π * t + π / 2 by ring, sin_add_pi_div_two]
  have hcn : ∀ t, cn (t + 1 / 4) = -sn t := fun t => by
    rw [sn, cn, show 2 * π * (t + 1 / 4) = 2 * π * t + π / 2 by ring, cos_add_pi_div_two]
  have h1 : Canon.IsFramedLinkBand fun _ : Fin 1 =>
      vband (fun t => 4 * sn t) (fun t => 8 * sn t * cn t) cn := by
    have e1 : oneU 1 = fun t => 4 * sn t := funext fun t => by simp [oneU]
    have e2 : (fun t => (1 - 1) * zcoord t + 1 * cn t) = cn := funext fun t => by simp
    have h := isFramedLinkBand_kink zero_le_one le_rfl
    rwa [e1, e2] at h
  have h2 : Canon.IsFramedLinkBand fun _ : Fin 1 =>
      vband (fun t => cn t - 2 * sn t * cn t) (fun t => cn t + 2 * sn t * cn t) sn := by
    have h := isFramedLinkBand_turn 0
    simpa only [mul_zero, sub_zero, one_mul, zero_div, add_zero] using h
  rw [← bandLink_turn_zero h2]
  refine Knot.FramedLink.IsotopicB.trans (L' := bandLink h1) (isotopicB_of_vband_ends
    (u := fun _ p => oneU (Real.smoothTransition p.1) p.2) (w := fun _ p => wcoord p.2)
    (z := fun _ p => (1 - Real.smoothTransition p.1) * zcoord p.2 +
      Real.smoothTransition p.1 * cn p.2)
    (fun _ => ((contDiff_const.sub hsm).mul (contDiff_ucoord.comp contDiff_snd)).add
      (hsm.mul (contDiff_const.mul (contDiff_sn.comp contDiff_snd))))
    (fun _ => contDiff_wcoord.comp contDiff_snd)
    (fun _ => ((contDiff_const.sub hsm).mul (contDiff_zcoord.comp contDiff_snd)).add
      (hsm.mul (contDiff_cn.comp contDiff_snd)))
    (fun s => isFramedLinkBand_kink (Real.smoothTransition.nonneg s)
      (Real.smoothTransition.le_one s)) kink.isFramedLinkBand h1 (fun _ t => ?_) fun _ t => ?_)
    (Knot.FramedLink.IsotopicB.symm ?_)
  · simp [oneU]
  · simp [oneU, wcoord]
  · have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + p.1 / 4 :=
      contDiff_snd.add (contDiff_fst.div_const 4)
    have hx := contDiff_cn.comp ht
    have hy := (contDiff_const (c := (2 : ℝ))).mul (contDiff_sn.comp ht) |>.mul hx
    have hs1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.1 := contDiff_const.sub contDiff_fst
    have hs5 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - 5 * p.1 :=
      contDiff_const.sub (contDiff_const.mul contDiff_fst)
    refine isotopicB_of_vband_ends (fun _ => (hs5.mul hx).sub (hs1.mul hy))
      (fun _ => (hs1.mul hx).add (hs5.mul hy)) (fun _ => contDiff_sn.comp ht)
      isFramedLinkBand_turn h2 h1 (fun _ t => ?_) fun _ t => ?_
    · simp
    · simp only [Function.comp_apply, hsn, hcn]
      exact ⟨by ring, by ring, trivial⟩

end Published2.Links.Skein
