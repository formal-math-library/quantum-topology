/-
The squeeze of a square less a disc through embeddings.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.ModelChart
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Squeeze

/-!
# The squeeze as a family of embeddings

The two factors of the squeeze of a square less a disc onto a graph, mixed with the identity, are
injective immersions, so the squeeze is the end of a family of embeddings of space which never
moves a point outside the region or near the circle and the horizontal segment.

## Main results

* `HandleCalculus.exists_squeeze_family`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Detour

private abbrev Model := (ℝ × ℝ) × ℝ

/-- A continuous injective function of a line which has two values in increasing order is strictly
increasing. -/
theorem strictMono_of_injective_of_lt {f : ℝ → ℝ} (hc : Continuous f) (hi : Injective f) {a b : ℝ}
    (hab : a < b) (h : f a < f b) : StrictMono f :=
  (hc.strictMono_of_inj hi).resolve_right fun ha => (ha hab).not_gt h

/-- A mixture of a strictly increasing function with the identity is strictly increasing. -/
theorem strictMono_mix {f : ℝ → ℝ} (hf : StrictMono f) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    StrictMono fun x => (1 - θ) * x + θ * f x := by
  intro x y hxy
  rcases eq_or_lt_of_le h1 with rfl | h
  · simpa using hf hxy
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (by linarith))
      (mul_le_mul_of_nonneg_left (hf.monotone hxy.le) h0)

/-- A smooth map with injective differentials, mixed with the identity. -/
theorem hasFDerivAt_mix {E : Model → Model} (hE : ContDiff ℝ ∞ E) (θ : ℝ) (p : Model) :
    HasFDerivAt (fun q => (1 - θ) • q + θ • E q)
      ((1 - θ) • ContinuousLinearMap.id ℝ Model + θ • fderiv ℝ E p) p :=
  ((hasFDerivAt_id p).const_smul (1 - θ)).add
    ((hE.differentiable (by simp) p).hasFDerivAt.const_smul θ)

/-- The mixture of an injective immersion along horizontal lines with the identity is one. -/
theorem injective_mix_horizontal {H : Model → Model} (hH : ContDiff ℝ ∞ H) (hi : Injective H)
    (hd : ∀ p, Injective (fderiv ℝ H p)) (hfib : ∀ p, (H p).1.2 = p.1.2 ∧ (H p).2 = p.2)
    {B : ℝ} (hB : ∀ p : Model, B < |p.1.1| → H p = p) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Injective (fun q => (1 - θ) • q + θ • H q) ∧
      ∀ p, Injective (fderiv ℝ (fun q => (1 - θ) • q + θ • H q) p) := by
  have hline : ∀ y z, StrictMono fun x => (H ((x, y), z)).1.1 := fun y z => by
    refine strictMono_of_injective_of_lt (by have := hH.continuous; fun_prop) (fun a b e => ?_)
      (show |B| + 1 < |B| + 2 by linarith) ?_
    · exact congrArg (fun p : Model => p.1.1) (hi (Prod.ext (Prod.ext e
        ((hfib ((a, y), z)).1.trans (hfib ((b, y), z)).1.symm))
        ((hfib ((a, y), z)).2.trans (hfib ((b, y), z)).2.symm)))
    · have hfar : ∀ x, |B| < x → (H ((x, y), z)).1.1 = x := fun x hx => by
        rw [hB ((x, y), z) (lt_of_le_of_lt (le_abs_self B)
          (hx.trans_le (le_abs_self x)))]
      rw [hfar _ (by linarith), hfar _ (by linarith)]
      linarith
  have hform : ∀ p : Model, (1 - θ) • p + θ • H p =
      (((1 - θ) * p.1.1 + θ * (H p).1.1, p.1.2), p.2) := fun p => by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
        (hfib p).1, (hfib p).2] <;> ring
  refine ⟨fun p q e => ?_, fun p => ?_⟩
  · obtain ⟨⟨x, y⟩, z⟩ := p
    obtain ⟨⟨x', y'⟩, z'⟩ := q
    simp only [hform, Prod.mk.injEq] at e
    obtain ⟨⟨e1, rfl⟩, rfl⟩ := e
    simp only [(strictMono_mix (hline y z) h0 h1).injective e1]
  rcases eq_or_lt_of_le h1 with rfl | hθ
  · simpa using hd p
  rw [(hasFDerivAt_mix hH θ p).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set D := fderiv ℝ H p
  have hD : HasFDerivAt H D p := (hH.differentiable (by simp) p).hasFDerivAt
  have hy : (D v).1.2 = v.1.2 := DFunLike.congr_fun
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp
      p hD |>.unique ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun q => (hfib q).1))) v
  have hz : (D v).2 = v.2 := DFunLike.congr_fun
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp p hD |>.unique
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun q => (hfib q).2))) v
  simp [Prod.ext_iff, hy, hz] at hv
  obtain ⟨⟨e1, e2⟩, e3⟩ := hv
  have h2 : v.1.2 = 0 := by linarith [e2]
  have h3 : v.2 = 0 := by linarith [e3]
  have hslope : 0 ≤ (D ((1, 0), 0)).1.1 := by
    have hd1 : HasDerivAt (fun x : ℝ => (H ((x, p.1.2), p.2)).1.1) (D ((1, 0), 0)).1.1 p.1.1 := by
      have hl : HasDerivAt (fun x : ℝ => (((x, p.1.2), p.2) : Model)) ((1, 0), 0) p.1.1 :=
        ((hasDerivAt_id' p.1.1).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt p.1.1
          (hD.comp_hasDerivAt_of_eq p.1.1 hl rfl)
    exact hd1.deriv ▸ (hline p.1.2 p.2).monotone.deriv_nonneg
  have hv : v = v.1.1 • (((1, 0), 0) : Model) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [h2, h3]
  rw [hv, map_smul] at e1
  simp at e1
  have : v.1.1 * ((1 - θ) + θ * (D ((1, 0), 0)).1.1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · rw [hv, h, zero_smul]
  · nlinarith [mul_nonneg h0 hslope]

/-- The mixture of an injective immersion along the rays with the identity is one. -/
theorem injective_mix_radial {R : Model → Model} (hR : ContDiff ℝ ∞ R) (hi : Injective R)
    (hd : ∀ p, Injective (fderiv ℝ R p)) (hray : ∀ p, ∃ g ∈ Ioc (0 : ℝ) 1, R p = (g • p.1, p.2))
    {c : ℝ} (hc : 0 < c) (hfix : ∀ p : Model, p.1.1 ^ 2 + p.1.2 ^ 2 < c → R p = p)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Injective (fun q => (1 - θ) • q + θ • R q) ∧
      ∀ p, Injective (fderiv ℝ (fun q => (1 - θ) • q + θ • R q) p) := by
  -- along a ray
  have hline : ∀ (a b z : ℝ), a ^ 2 + b ^ 2 ≠ 0 →
      StrictMono fun s => (R ((s * a, s * b), z)).1.1 * a + (R ((s * a, s * b), z)).1.2 * b := by
    intro a b z hab
    have hab' : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    refine strictMono_of_injective_of_lt (by have := hR.continuous; fun_prop) (fun s t e => ?_)
      one_pos ?_
    · obtain ⟨g, -, hg⟩ := hray ((s * a, s * b), z)
      obtain ⟨g', -, hg'⟩ := hray ((t * a, t * b), z)
      simp only [hg, hg', Prod.smul_mk, smul_eq_mul] at e
      have hgs : g * s = g' * t :=
        mul_right_cancel₀ hab'.ne' (by linear_combination e)
      have := congrArg (fun p : Model => p.1) (hi (show R ((s * a, s * b), z) =
          R ((t * a, t * b), z) by
        simp only [hg, hg', Prod.smul_mk, smul_eq_mul, ← mul_assoc, hgs]))
      simp only [Prod.mk.injEq] at this
      exact mul_right_cancel₀ hab'.ne' (by linear_combination a * this.1 + b * this.2)
    · obtain ⟨g, hg, hg'⟩ := hray ((1 * a, 1 * b), z)
      simp only [zero_mul, one_mul] at hg' ⊢
      rw [hfix ((0, 0), z) (by simpa using hc), hg']
      simp only [zero_mul, add_zero, Prod.smul_mk, smul_eq_mul]
      nlinarith [hg.1]
  refine ⟨fun p q e => ?_, fun p => ?_⟩
  · obtain ⟨g, hg, hgp⟩ := hray p
    obtain ⟨g', hg', hgq⟩ := hray q
    simp only [hgp, hgq, Prod.smul_mk, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
    have hk : 0 < 1 - θ + θ * g := by
      rcases eq_or_lt_of_le h1 with rfl | h
      · linarith [hg.1]
      · nlinarith [hg.1]
    have hk' : 0 < 1 - θ + θ * g' := by
      rcases eq_or_lt_of_le h1 with rfl | h
      · linarith [hg'.1]
      · nlinarith [hg'.1]
    have hz : p.2 = q.2 := by linarith
    obtain ⟨s, hqs⟩ : ∃ s, q.1 = s • p.1 := by
      refine ⟨(1 - θ + θ * g) / (1 - θ + θ * g'), Prod.ext ?_ ?_⟩ <;>
        rw [div_eq_mul_inv] <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp <;> linarith
    obtain ⟨⟨a, b⟩, z⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    simp only [Prod.smul_mk, smul_eq_mul] at hqs hz
    subst hqs hz
    by_cases hab : a ^ 2 + b ^ 2 = 0
    · have ha : a = 0 := by nlinarith [sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a]
      simp [ha, hb]
    have hs : s = 1 := by
      refine (strictMono_mix (θ := θ) (f := fun s => ((R ((s * a, s * b), z)).1.1 * a +
        (R ((s * a, s * b), z)).1.2 * b) / (a ^ 2 + b ^ 2))
        (fun _ _ h => (div_lt_div_iff_of_pos_right
          (lt_of_le_of_ne (by positivity) (Ne.symm hab))).2 (hline a b z hab h)) h0 h1).injective ?_
      simp only [one_mul, hgp, hgq, Prod.smul_mk, smul_eq_mul] at e1 e2 ⊢
      have hkey : 1 - θ + θ * g = s * (1 - θ + θ * g') :=
        mul_right_cancel₀ hab (by linear_combination a * e1 + b * e2)
      have hval : ∀ k t : ℝ, (k * (t * a) * a + k * (t * b) * b) / (a ^ 2 + b ^ 2) = k * t :=
        fun k t => by field_simp
      have h1' := hval g 1
      simp only [one_mul, mul_one] at h1'
      rw [hval, h1']
      linear_combination -hkey
    simp [hs]
  rcases eq_or_lt_of_le h1 with rfl | hθ
  · simpa using hd p
  rw [(hasFDerivAt_mix hR θ p).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set D := fderiv ℝ R p
  have hD : HasFDerivAt R D p := (hR.differentiable (by simp) p).hasFDerivAt
  by_cases hin : p.1.1 ^ 2 + p.1.2 ^ 2 < c
  · have he : R =ᶠ[𝓝 p] id := by
      filter_upwards [(isOpen_lt (f := fun q : Model => q.1.1 ^ 2 + q.1.2 ^ 2) (by fun_prop)
        continuous_const).mem_nhds hin] with q hq
      exact hfix q hq
    simp only [D, he.fderiv_eq, fderiv_id, ← add_smul, sub_add_cancel, one_smul] at hv
    exact hv
  obtain ⟨g, hg, hgp⟩ := hray p
  obtain ⟨⟨a, b⟩, z⟩ := p
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by
    simp only [not_lt] at hin
    linarith
  let X : Model →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let Z : Model →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  have hz : (D v).2 = v.2 := DFunLike.congr_fun
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp _ hD |>.unique
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun q => by
          obtain ⟨g, -, hg⟩ := hray q
          simp [hg]))) v
  have hcross : (D v).1.1 * b + g * a * v.1.2 - ((D v).1.2 * a + g * b * v.1.1) = 0 := by
    have h := ((X.hasFDerivAt.comp _ hD).fun_mul (Z.hasFDerivAt (x := ((a, b), z)))).fun_sub
      ((Z.hasFDerivAt.comp _ hD).fun_mul (X.hasFDerivAt (x := ((a, b), z))))
    have h0' := h.unique ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq
      (Eventually.of_forall fun q => by
        obtain ⟨g, -, hg⟩ := hray q
        simp [X, Z, hg]
        ring))
    have := DFunLike.congr_fun h0' v
    simp [X, Z, hgp] at this
    linarith
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.ext_iff, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hv
  obtain ⟨⟨e1, e2⟩, e3⟩ := hv
  rw [hz] at e3
  have h3 : v.2 = 0 := by linarith
  have hk : 0 < 1 - θ + θ * g := by nlinarith [hg.1]
  have hpar : v.1.1 * b = v.1.2 * a :=
    mul_left_cancel₀ hk.ne' (by linear_combination b * e1 - a * e2 - θ * hcross)
  set w := (v.1.1 * a + v.1.2 * b) / (a ^ 2 + b ^ 2)
  have hv : v = w • (((a, b), 0) : Model) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [w, Prod.smul_mk, smul_eq_mul]
      field_simp
      linear_combination b * hpar
    · simp only [w, Prod.smul_mk, smul_eq_mul]
      field_simp
      linear_combination -a * hpar
    · simp [h3]
  have hslope : 0 ≤ (D ((a, b), 0)).1.1 * a + (D ((a, b), 0)).1.2 * b := by
    have hl : HasDerivAt (fun s : ℝ => (((s * a, s * b), z) : Model)) ((a, b), 0) 1 := by
      simpa using (((hasDerivAt_id' (1 : ℝ)).mul_const a).prodMk
        ((hasDerivAt_id' (1 : ℝ)).mul_const b)).prodMk (hasDerivAt_const (1 : ℝ) z)
    have hc := hD.comp_hasDerivAt_of_eq 1 hl (by simp)
    have hd1 : HasDerivAt (fun s : ℝ => (R ((s * a, s * b), z)).1.1 * a +
        (R ((s * a, s * b), z)).1.2 * b) ((D ((a, b), 0)).1.1 * a + (D ((a, b), 0)).1.2 * b) 1 :=
      ((X.hasFDerivAt.comp_hasDerivAt 1 hc).mul_const a).add
        ((Z.hasFDerivAt.comp_hasDerivAt 1 hc).mul_const b)
    exact hd1.deriv ▸ (hline a b z hab).monotone.deriv_nonneg
  rw [hv, map_smul] at e1 e2
  simp at e1 e2
  have : w * ((1 - θ) * (a ^ 2 + b ^ 2) +
      θ * ((D ((a, b), 0)).1.1 * a + (D ((a, b), 0)).1.2 * b)) = 0 := by
    linear_combination a * e1 + b * e2
  have hpos : 0 < (1 - θ) * (a ^ 2 + b ^ 2) +
      θ * ((D ((a, b), 0)).1.1 * a + (D ((a, b), 0)).1.2 * b) :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith)
      (lt_of_le_of_ne (by positivity) (Ne.symm hab))) (mul_nonneg h0 hslope)
  rw [hv, (mul_eq_zero.1 this).resolve_right hpos.ne', zero_smul]

/-- **The squeeze through embeddings.** A smooth family of injective immersions of space moves
only points of the region, none of them near the circle and the horizontal segment, and ends by
carrying a thin thickening inwards of the square less the unit disc into the open set about the
graph. -/
theorem exists_squeeze_family {O : Set Model} (hO : IsOpen O) (hS : squeezeGraph ⊆ O) :
    ∃ (E : ℝ → Model → Model) (η : ℝ), 0 < η ∧ η ≤ 1 / 4 ∧ ContDiff ℝ ∞ (uncurry E) ∧
      (∀ p, E 0 p = p) ∧ (∀ u, Injective (E u) ∧ ∀ p, Injective (fderiv ℝ (E u) p)) ∧
      (∀ u p, p ∉ squeezeRegion → E u p = p) ∧
      (∀ u, ∀ p : Model, (|p.1.2 + 3| ≤ η ∨ p.1.1 ^ 2 + p.1.2 ^ 2 ≤ 1 + η) → E u p = p) ∧
      ∀ P ∈ plate η, E 1 (P, 0) ∈ O := by
  obtain ⟨H, R, η, hη, hfib, hray, hout, hnear, hin⟩ := exists_squeeze_factors hO hS
  have hHs : ContDiff ℝ ∞ (H : Model → Model) := H.contMDiff.contDiff
  have hRs : ContDiff ℝ ∞ (R : Model → Model) := R.contMDiff.contDiff
  have hdinj : ∀ (D : Model ≃ₘ[ℝ] Model) (p : Model), Injective (fderiv ℝ (D : Model → Model) p) :=
    fun D p => by
      rw [← mfderiv_eq_fderiv]
      exact (D.mfderivToContinuousLinearEquiv (by simp) p).injective
  set θ := smoothTransition
  set hor : ℝ → Model → Model := fun u q => (1 - θ u) • q + θ u • H q
  set rad : ℝ → Model → Model := fun u q => (1 - θ u) • q + θ u • R q
  have hθ : ∀ u, 0 ≤ θ u ∧ θ u ≤ 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hHmix : ∀ u, Injective (hor u) ∧ ∀ p, Injective (fderiv ℝ (hor u) p) := fun u =>
    injective_mix_horizontal hHs H.injective (hdinj H) hfib (B := 15 / 2)
      (fun p hp => (hout p fun h => hp.not_ge h.2.1).1) (hθ u).1 (hθ u).2
  have hRmix : ∀ u, Injective (rad u) ∧ ∀ p, Injective (fderiv ℝ (rad u) p) := fun u =>
    injective_mix_radial hRs R.injective (hdinj R) hray one_pos
      (fun p hp => (hnear p (.inr (by linarith))).2) (hθ u).1 (hθ u).2
  have hfix : ∀ u p, H p = p → R p = p → rad u (hor u p) = p := fun u p h h' => by
    simp [hor, rad, h, h', ← add_smul]
  have hHmixs : ContDiff ℝ ∞ fun q : ℝ × Model => hor q.1 q.2 :=
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).smul contDiff_snd).add
      ((smoothTransition.contDiff.comp contDiff_fst).smul (hHs.comp contDiff_snd))
  have hRmixs : ContDiff ℝ ∞ fun q : ℝ × Model => rad q.1 q.2 :=
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).smul contDiff_snd).add
      ((smoothTransition.contDiff.comp contDiff_fst).smul (hRs.comp contDiff_snd))
  refine ⟨fun u p => rad u (hor u p), min η (1 / 4), lt_min hη (by norm_num), min_le_right _ _,
    hRmixs.comp (contDiff_fst.prodMk hHmixs), fun p => ?_, fun u => ⟨(hRmix u).1.comp (hHmix u).1, fun p => ?_⟩,
    fun u p hp => hfix u p (hout p hp).1 (hout p hp).2, fun u p hp => ?_, fun P hP => ?_⟩
  · simp [hor, rad, θ, smoothTransition.zero]
  · have h1 : DifferentiableAt ℝ (hor u) p :=
      (hasFDerivAt_mix hHs (θ u) p).differentiableAt
    show Injective (fderiv ℝ (rad u ∘ hor u) p)
    rw [fderiv_comp p (hasFDerivAt_mix hRs (θ u) _).differentiableAt h1]
    exact ((hRmix u).2 _).comp ((hHmix u).2 p)
  · have hp' := hnear p (hp.imp (fun h => h.trans (min_le_left _ _))
      fun h => h.trans (by linarith [min_le_left η (1 / 4)]))
    exact hfix u p hp'.1 hp'.2
  · show rad 1 (hor 1 (P, 0)) ∈ O
    simp only [hor, rad, θ, smoothTransition.one, sub_self, zero_smul, zero_add, one_smul]
    exact hin (P, 0) rfl (by linarith [hP.1, min_le_left η (1 / 4)]) hP.2.1 hP.2.2

end HandleCalculus

end
