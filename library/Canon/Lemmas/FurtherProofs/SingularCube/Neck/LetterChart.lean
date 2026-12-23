/-
Surfaces through the strands of a crossing, with columns over them which lead to the core.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CorePoint
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.InnerPlace
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.LetterCurve
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Planes through the pictures

The two strands of each picture of a crossing lie on a surface, together with two arcs outside of
the ball which make them two circles.  Over the surface a narrow strip leads along the tongue from
the strands to the core of the solid torus.

## Main definition

* `FurtherProofs.SingularCube.IsLetterChart`: coordinates over the surface.

## Main result

* `FurtherProofs.SingularCube.exists_isLetterChart`
-/

open scoped ContDiff Topology
open Filter Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample

/-- The map `κ` gives coordinates of a part of the place of size `M`.  The zeros of `f` in the plane
are the circles `C i`, and in the ball of radius `m + 1` they are the picture `j`.  The core and the
radii which leave it opposite to the tongue lie over the plane.  Over the strip `O` in the plane, in
which the circles have the points `a i`, the map `κ` leads to the core, which lies at the height `η`
over the curve `g = 0` near `w`. -/
structure IsLetterChart (j : ZMod 3) (ε m M δ : ℝ) (κ : ℂ × ℝ → Circle × ℂ) (f : ℂ → ℝ)
    (C : Bool → Set ℂ) (a : Bool → ℂ) (O : Set ℂ) (w : ℂ) (g η : ℂ → ℝ) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ κ
  injective : Injective κ
  mem_place (p : ℂ × ℝ) : κ p ∈ place ε M
  re_pos (p : ℂ × ℝ) : 0 < ((κ p).1 : ℂ).re
  isPicture : IsPicture f f
  eventually_ne_zero : ∀ᶠ z in cocompact ℂ, f z ≠ 0
  injective_circle : Injective C
  isCircleOf_iff {D : Set ℂ} : IsCircleOf (f ⁻¹' {0}) D ↔ D ∈ range C
  mem_circle (i : Bool) : a i ∈ C i
  turnEquation_eq_zero_iff {q : EuclideanSpace ℝ (Fin 3)} : ‖q‖ < m + 1 →
    (turnEquation j (0, q) = 0 ↔ ∃ z, f z = 0 ∧ κ (z, 0) = tonguePoint ε q)
  mem_closedBall {z : ℂ} : f z = 0 → κ (z, 0) ∈ place ε m →
    κ (z, 0) ∈ tonguePoint ε '' closedBall 0 m
  pos : 0 < δ
  disjoint_closure : Disjoint (closure (κ '' {p | p.2 ≤ δ})) {x | ∃ r : ℝ, 0 ≤ r ∧ x.2 = r}
  isOpen : IsOpen O
  isPreconnected : IsPreconnected O
  mem (i : Bool) : a i ∈ O
  mem_core : w ∈ O
  contDiffAt : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ g z ∧ ContDiffAt ℝ ∞ η z
  apply_eq_zero : g w = 0
  fderiv_ne_zero : fderiv ℝ g w ≠ 0
  eq_zero_iff : ∀ᶠ z in 𝓝 w, ∀ u, (κ (z, u)).2 = 0 ↔ g z = 0 ∧ u = η z
  exists_lt_im : ∃ b > 0, ∀ᶠ z in 𝓝 w, ∀ u, b < ((κ (z, u)).1 : ℂ).im
  mem_innerPlace {z : ℂ} {u : ℝ} : z ∈ O → -δ < u → κ (z, u) ∈ innerPlace ε

/-- A box in the product of the plane and the line. -/
private def box (R K U : ℝ) : Set (ℂ × ℝ) :=
  {p | |p.1.re| ≤ R + 1 ∧ p.1.im ∈ Icc (-K - 1) (R + 1) ∧ p.2 ∈ Icc (-(1 / 4)) (U + 1 / 8)}

private theorem isCompact_box (R K U : ℝ) : IsCompact (box R K U) := by
  refine .of_isClosed_subset ((isCompact_closedBall (0 : ℂ) (|R + 1| + (|K + 1| + |R + 1|))).prod
    isCompact_Icc) ?_ (t := box R K U) fun p hp => ⟨?_, hp.2.2⟩
  · exact (isClosed_le (Complex.continuous_re.comp continuous_fst).abs continuous_const).inter
      ((isClosed_Icc.preimage (Complex.continuous_im.comp continuous_fst)).inter
        (isClosed_Icc.preimage continuous_snd))
  · refine mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
      (hp.1.trans (le_abs_self _)) (abs_le.2 ⟨?_, ?_⟩)))
    · linarith [hp.2.1.1, le_abs_self (K + 1), abs_nonneg (R + 1)]
    · linarith [hp.2.1.2, le_abs_self (R + 1), abs_nonneg (K + 1)]

/-- An increasing smooth function which is less than `1`, and the identity up to `0`. -/
private theorem exists_squeeze_one : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
    (∀ t, φ t < 1) ∧ ∀ t ≤ 0, φ t = t := by
  have h0 (t : ℝ) : 0 ≤ t * expNegInvGlue t := by
    rcases le_or_gt t 0 with h | h
    · rw [expNegInvGlue.zero_of_nonpos h, mul_zero]
    · exact mul_nonneg h.le (expNegInvGlue.nonneg t)
  have h1 (t : ℝ) : 0 < 1 + t * expNegInvGlue t := by linarith [h0 t]
  have h2 {t : ℝ} (ht : 0 < t) : expNegInvGlue t = Real.exp (-t⁻¹) := by
    rw [expNegInvGlue, if_neg (not_le.2 ht)]
  have hc : ContDiff ℝ ∞ fun t : ℝ => 1 + t * expNegInvGlue t :=
    contDiff_const.add (contDiff_id.mul expNegInvGlue.contDiff)
  refine ⟨fun t => t / (1 + t * expNegInvGlue t), contDiff_id.div hc fun t => (h1 t).ne',
    fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · have h3 : HasDerivAt expNegInvGlue ((t ^ 2)⁻¹ * expNegInvGlue t) t := by
      simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
    have h4 : HasDerivAt (fun t => t / (1 + t * expNegInvGlue t))
        ((1 * (1 + t * expNegInvGlue t) -
          t * (1 * expNegInvGlue t + t * ((t ^ 2)⁻¹ * expNegInvGlue t))) /
            (1 + t * expNegInvGlue t) ^ 2) t :=
      (hasDerivAt_id' t).div (((hasDerivAt_id' t).mul h3).const_add 1) (h1 t).ne'
    refine (div_pos ?_ (pow_pos (h1 t) 2)).trans_eq h4.deriv.symm
    rcases le_or_gt t 0 with ht | ht
    · rw [expNegInvGlue.zero_of_nonpos ht]
      norm_num
    · have h5 : t * (t * ((t ^ 2)⁻¹ * expNegInvGlue t)) = expNegInvGlue t := by
        rw [← mul_assoc, ← mul_assoc, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 ht.ne'), one_mul]
      have h6 : expNegInvGlue t < 1 := (h2 ht).trans_lt
        ((Real.exp_lt_exp.2 (neg_lt_zero.2 (inv_pos.2 ht))).trans_eq Real.exp_zero)
      rw [mul_add t, h5]
      linarith
  · show t / (1 + t * expNegInvGlue t) < 1
    rw [div_lt_one (h1 t)]
    rcases le_or_gt t 0 with ht | ht
    · linarith [h1 t]
    · have h3 := Real.add_one_lt_exp (neg_ne_zero.2 (inv_ne_zero ht.ne'))
      rw [← h2 ht] at h3
      have h4 := mul_lt_mul_of_pos_left h3 ht
      rw [mul_add, mul_neg, mul_inv_cancel₀ ht.ne'] at h4
      linarith
  · show t / (1 + t * expNegInvGlue t) = t
    rw [expNegInvGlue.zero_of_nonpos ht, mul_zero, add_zero, div_one]

/-- An increasing smooth function which is less than `r + c`, and the identity up to `r`. -/
private theorem exists_squeeze_right (r : ℝ) {c : ℝ} (hc : 0 < c) : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧
    (∀ t, 0 < deriv τ t) ∧ (∀ t, τ t < r + c) ∧ ∀ t ≤ r, τ t = t := by
  obtain ⟨φ, hφ, hφ', hφ1, hφ0⟩ := exists_squeeze_one
  refine ⟨fun t => r + c * φ ((t - r) / c), contDiff_const.add (contDiff_const.mul
    (hφ.comp ((contDiff_id.sub contDiff_const).div_const c))), fun t => ?_, fun t => ?_,
    fun t ht => ?_⟩
  · have h1 : HasDerivAt (fun t => r + c * φ ((t - r) / c))
        (c * (deriv φ ((t - r) / c) * (1 / c))) t :=
      (((hφ.differentiable (by simp) ((t - r) / c)).hasDerivAt.comp t
        (((hasDerivAt_id' t).sub_const r).div_const c)).const_mul c).const_add r
    exact (mul_pos hc (mul_pos (hφ' _) (one_div_pos.2 hc))).trans_eq h1.deriv.symm
  · show r + c * φ ((t - r) / c) < r + c
    have h1 := mul_lt_mul_of_pos_left (hφ1 ((t - r) / c)) hc
    linarith
  · show r + c * φ ((t - r) / c) = t
    rw [hφ0 _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hc.le), ← mul_div_assoc,
      mul_div_cancel_left₀ _ hc.ne', add_sub_cancel]

/-- The squeezed product of the plane and the line. -/
private theorem exists_squeeze (R K U : ℝ) (hR : 0 < R) (hK : 0 < K) (hU : 1 / 8 < U) :
    ∃ S : ℂ × ℝ → ℂ × ℝ, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ S ∧ Injective S ∧
      (∀ p, S p ∈ box R K U ∧ (p.2 ≤ 1 / 8 → (S p).2 ≤ 1 / 8)) ∧
      ∃ s : ℝ → ℝ, Injective s ∧ (∀ u ∈ Icc (-(1 / 8)) U, s u = u) ∧
      ∀ z u, |z.re| ≤ R → z.im ∈ Icc (-K) R → S (z, u) = (z, s u) := by
  have h1 {l r c : ℝ} (h : l < r) (hc : 0 < c) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, 0 < deriv τ t) ∧ (∀ t, τ t ∈ Ioo (l - c) (r + c)) ∧
      ∀ t ∈ Icc l r, τ t = t := by
    obtain ⟨p, hp, hp', hpc, hpi⟩ := exists_squeeze_right r hc
    obtain ⟨q, hq, hq', hqc, hqi⟩ := exists_squeeze_right (-l) hc
    refine ⟨fun t => -q (-p t), (hq.comp hp.neg).neg, fun t => ?_, fun t => ⟨?_, ?_⟩,
      fun t ht => ?_⟩
    · have h1 : HasDerivAt (fun t => -q (-p t)) (-(deriv q (-p t) * -deriv p t)) t :=
        ((hq.differentiable (by simp) (-p t)).hasDerivAt.comp t
          (hp.differentiable (by simp) t).hasDerivAt.neg).neg
      refine lt_of_lt_of_eq ?_ h1.deriv.symm
      rw [mul_neg, neg_neg]
      exact mul_pos (hq' _) (hp' t)
    · show l - c < -q (-p t)
      linarith [hqc (-p t)]
    · show -q (-p t) < r + c
      have h1 := strictMono_of_deriv_pos hq' (neg_lt_neg (hpc t))
      rw [hqi (-(r + c)) (by linarith)] at h1
      linarith
    · show -q (-p t) = t
      rw [hpi t ht.2, hqi (-t) (neg_le_neg ht.1), neg_neg]
  obtain ⟨a, ha, ha', hab, hai⟩ := h1 (l := -R) (r := R) (by linarith) one_pos
  obtain ⟨b, hb, hb', hbb, hbi⟩ := h1 (l := -K) (r := R) (by linarith) one_pos
  obtain ⟨c, hc, hc', hcb, hci⟩ :=
    h1 (l := -(1 / 8)) (r := U) (c := 1 / 8) (by linarith) (by norm_num)
  have hc0 := strictMono_of_deriv_pos hc'
  refine ⟨fun p => (⟨a p.1.re, b p.1.im⟩, c p.2), fun p => ?_, fun p q h => ?_,
    fun p => ⟨⟨?_, ?_, ?_⟩, fun hp => ?_⟩, c, hc0.injective, hci, fun z u hz hz' => ?_⟩
  · have h2 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (L : ℂ × ℝ →L[ℝ] ℝ) :
        ContDiff ℝ ∞ (f ∘ L) ∧ HasFDerivAt (f ∘ L) (deriv f (L p) • L) p :=
      ⟨hf.comp L.contDiff, (hf.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
        L.hasFDerivAt⟩
    obtain ⟨h3, h3'⟩ := h2 ha (Complex.reCLM.comp (.fst ℝ ℂ ℝ))
    obtain ⟨h4, h4'⟩ := h2 hb (Complex.imCLM.comp (.fst ℝ ℂ ℝ))
    obtain ⟨h5, h5'⟩ := h2 hc (.snd ℝ ℂ ℝ)
    obtain ⟨D, hD, h6⟩ : ∃ D : ℂ × ℝ →L[ℝ] ℂ × ℝ, HasFDerivAt
        (fun p : ℂ × ℝ => ((⟨a p.1.re, b p.1.im⟩ : ℂ), c p.2)) D p ∧ ∀ v, D v =
          (⟨deriv a p.1.re * v.1.re, deriv b p.1.im * v.1.im⟩, deriv c p.2 * v.2) :=
      ⟨_, (Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (h3'.prodMk h4')).prodMk h5',
        fun _ => rfl⟩
    have h7 : Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [h6, Prod.mk_eq_zero, Complex.ext_iff] at hv
      exact Prod.ext (Complex.ext ((mul_eq_zero.1 hv.1.1).resolve_left (ha' _).ne')
        ((mul_eq_zero.1 hv.1.2).resolve_left (hb' _).ne'))
          ((mul_eq_zero.1 hv.2).resolve_left (hc' _).ne')
    exact isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun q =>
      ((Complex.equivRealProdCLM.symm.contDiff.comp (h3.prodMk h4)).prodMk h5).contDiffAt) hD
        ⟨h7, (LinearMap.injective_iff_surjective (f := (D : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ))).1 h7⟩
  · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
    obtain ⟨h4, h5⟩ := Complex.ext_iff.1 h2
    exact Prod.ext (Complex.ext ((strictMono_of_deriv_pos ha').injective h4)
      ((strictMono_of_deriv_pos hb').injective h5)) (hc0.injective h3)
  · have h2 := hab p.1.re
    exact abs_le.2 ⟨by linarith [h2.1], h2.2.le⟩
  · exact Ioo_subset_Icc_self (hbb p.1.im)
  · have h2 := hcb p.2
    exact ⟨by linarith [h2.1], h2.2.le⟩
  · exact (hc0.monotone hp).trans_eq (hci _ ⟨by norm_num, hU.le⟩)
  · exact Prod.ext (Complex.ext (hai _ (abs_le.1 hz)) (hbi _ hz')) rfl

/-- Coordinates `Λ` of space, in which the picture `j` is part of the curve `f = 0` in a plane.  The
core lies at the depth `h` under the picture.  Over the strip `O` one gets to it. -/
private structure IsPictureSpace (j : ZMod 3) (m R K U B h : ℝ) (f : ℂ → ℝ)
    (Λ : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ)) (O : Set ℂ) (w : ℂ) (g η : ℂ → ℝ) :
    Prop where
  bounds {p : ℂ × ℝ} (hp : p ∈ box R K U) : |(Λ p).1| ≤ B ∧ |(Λ p).2.im| ≤ B ∧ (Λ p).2.re ≤ B
  neg_le_re {z : ℂ} (hz : f z = 0) : -B ≤ (Λ (z, 0)).2.re
  turnEquation_eq_zero_iff {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ < m + 1) :
    turnEquation j (0, q) = 0 ↔ ∃ z, f z = 0 ∧ Λ (z, 0) = (q 0, ⟨q 1, q 2⟩)
  sq_le {z : ℂ} (hz : f z = 0) (h0 : (Λ (z, 0)).2.re ≤ 0)
    (hm : (Λ (z, 0)).1 ^ 2 + (Λ (z, 0)).2.im ^ 2 ≤ m + |(Λ (z, 0)).2.re|) :
    (Λ (z, 0)).1 ^ 2 + (Λ (z, 0)).2.re ^ 2 + (Λ (z, 0)).2.im ^ 2 ≤ m ^ 2
  im_ne_zero {p : ℂ × ℝ} (hp : p ∈ box R K U) (hp' : p.2 ≤ 1 / 8) (h0 : (Λ p).2.re ≤ -h) :
    (Λ p).2.im ≠ 0
  isOpen : IsOpen O
  isPreconnected : IsPreconnected O
  mem_core : w ∈ O
  le {z : ℂ} (hz : z ∈ O) : |z.re| ≤ R ∧ z.im ∈ Icc (-K) R
  sq_add_sq_lt {p : ℂ × ℝ} (hp : p ∈ box R K U) (hz : p.1 ∈ O) :
    (Λ p).1 ^ 2 + (Λ p).2.im ^ 2 < 2 ∧ (Λ p).2.re < 2
  contDiffAt : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ g z ∧ ContDiffAt ℝ ∞ η z
  apply_eq_zero : g w = 0
  fderiv_ne_zero : fderiv ℝ g w ≠ 0
  eq_iff : ∀ᶠ z in 𝓝 w, η z ∈ Icc (-(1 / 8)) U ∧
    ∀ u, 1 / 40 < (Λ (z, u)).1 ∧ ((Λ (z, u)).2 = -h ↔ g z = 0 ∧ u = η z)

/-- A smooth function which is the sign off a small interval. -/
private def signMap (y : ℝ) : ℝ := saddleTime (1 / 2 + 3 / 2 * y)

private theorem contDiff_signMap : ContDiff ℝ ∞ signMap :=
  contDiff_saddleTime.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

private theorem signMap_of_le {y : ℝ} (h : y ≤ -(1 / 4)) : signMap y = -1 :=
  saddleTime_of_le (by linarith)

private theorem signMap_of_ge {y : ℝ} (h : 1 / 4 ≤ y) : signMap y = 1 :=
  saddleTime_of_ge (by linarith)

/-- The three coordinates of the points of a strand. -/
private theorem strand_iff (x y t : ℝ) : (3 * (y ^ 2 - x ^ 2) = bend (2 - 3 * (x ^ 2 + y ^ 2)) ∧
    t ^ 2 = x ^ 2 ∧ 0 ≤ y * t * x) ↔
      3 * (y ^ 2 - x ^ 2) = bend (2 - 3 * (x ^ 2 + y ^ 2)) ∧ t = signMap y * x := by
  refine and_congr_right fun h => ?_
  have h1 : 1 / 4 ≤ |y| := by
    by_contra! h1
    have h2 := abs_lt.1 h1
    have h3 := bend_nonneg (2 - 3 * (x ^ 2 + y ^ 2))
    rw [bend_of_ge (by nlinarith)] at h
    nlinarith
  rcases le_abs.1 h1 with h1 | h1
  · rw [signMap_of_ge h1, one_mul]
    constructor
    · rintro ⟨h2, h3⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h4 | h4
      · exact h4
      · rw [h4] at h3 ⊢
        have h5 : x = 0 := by nlinarith [sq_nonneg x]
        rw [h5, neg_zero]
    · rintro rfl
      exact ⟨rfl, by nlinarith [sq_nonneg t]⟩
  · rw [signMap_of_le (by linarith), neg_one_mul]
    constructor
    · rintro ⟨h2, h3⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h4 | h4
      · rw [h4] at h3 ⊢
        have h5 : x = 0 := by nlinarith [sq_nonneg x]
        rw [h5, neg_zero]
      · exact h4
    · rintro rfl
      exact ⟨neg_sq x, by nlinarith [sq_nonneg x]⟩

private theorem ballEquation_iff (p : EuclideanSpace ℝ (Fin 3)) : ballEquation (0, p) = 0 ↔
    3 * (p 0 ^ 2 - p 2 ^ 2) = bend (2 - 3 * (p 2 ^ 2 + p 0 ^ 2)) ∧ p 1 ^ 2 = p 2 ^ 2 ∧
      0 ≤ p 0 * p 1 * p 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : √3 * p 0 * (√3 * p 1) * (√3 * p 2) = √3 ^ 3 * (p 0 * p 1 * p 2) := by ring
  rw [ballEquation, saddleEquation_eq_zero_iff_first (by norm_num)]
  simp only [radSq, PiLp.smul_apply, smul_eq_mul, mul_pow, h3]
  rw [h4, mul_nonneg_iff_of_pos_left (by positivity), mul_right_inj' (by norm_num), ← mul_sub,
    mul_add, add_comm (3 * p 2 ^ 2)]

/-- The pictures. -/
private theorem turnEquation_iff (q : EuclideanSpace ℝ (Fin 3)) :
    (turnEquation 0 (0, q) = 0 ↔ 3 * (q 1 ^ 2 - q 0 ^ 2) = bend (2 - 3 * (q 0 ^ 2 + q 1 ^ 2)) ∧
      q 2 = signMap (q 1) * q 0) ∧
    (turnEquation 1 (0, q) = 0 ↔ 3 * (q 2 ^ 2 - q 0 ^ 2) = bend (2 - 3 * (q 0 ^ 2 + q 2 ^ 2)) ∧
      q 1 = signMap (q 2) * q 0) ∧
    (turnEquation 2 (0, q) = 0 ↔ 3 * (q 0 ^ 2 - q 2 ^ 2) = bend (2 - 3 * (q 2 ^ 2 + q 0 ^ 2)) ∧
      q 1 = signMap (q 0) * q 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← strand_iff]
    exact ballEquation_iff _
  · rw [← strand_iff]
    refine (ballEquation_iff !₂[q 2, q 0, q 1]).trans ?_
    show 3 * (q 2 ^ 2 - q 1 ^ 2) = bend (2 - 3 * (q 1 ^ 2 + q 2 ^ 2)) ∧ q 0 ^ 2 = q 1 ^ 2 ∧
      0 ≤ q 2 * q 0 * q 1 ↔ _
    rw [mul_right_comm (q 2), eq_comm (a := q 0 ^ 2)]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by rwa [h2] at h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ =>
      ⟨by rwa [h2], h2, h3⟩⟩
  · rw [← strand_iff]
    exact ballEquation_iff _

/-- A pair of smooth functions is a smooth complex function. -/
private theorem contDiff_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => (⟨f x, g x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)

/-- A plane under the strands which run to the tongue. -/
private def sideSpace : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) where
  toFun p := (p.1.re, ⟨signMap p.1.im * p.1.re - p.2, p.1.im⟩)
  invFun q := (⟨q.1, q.2.im⟩, signMap q.2.im * q.1 - q.2.re)
  left_inv p := Prod.ext rfl (sub_sub_cancel _ _)
  right_inv q := Prod.ext rfl (Complex.ext (sub_sub_cancel _ _) rfl)
  contMDiff_toFun := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    exact (h1.prodMk (contDiff_complex (((contDiff_signMap.comp h2).mul h1).sub contDiff_snd)
      h2)).contMDiff
  contMDiff_invFun := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    exact ((contDiff_complex contDiff_fst h2).prodMk
      (((contDiff_signMap.comp h2).mul contDiff_fst).sub h1)).contMDiff

/-- The sign is bounded. -/
private theorem abs_signMap_mul_le (x y : ℝ) : |signMap y * x| ≤ |x| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg x) (abs_saddleTime_le _)

/-- A strip in the plane. -/
private def strip (l : ℝ) : Set ℂ := {z | z.re ∈ Ioo (-(1 / 10)) (1 / 10) ∧ z.im ∈ Ioo l 1}

private theorem isOpen_strip (l : ℝ) : IsOpen (strip l) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

private theorem isPreconnected_strip (l : ℝ) : IsPreconnected (strip l) :=
  (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected

variable {j : ZMod 3} {ε m R K U B h : ℝ} {f : ℂ → ℝ} {C : Bool → Set ℂ} {a : Bool → ℂ}
  {Λ : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ)} {O : Set ℂ} {w : ℂ} {g η : ℂ → ℝ}

/-- The picture `1`. -/
private theorem isPictureSpace_one (hm : 5 ≤ m) (hR : m + 1 ≤ R) (hh : R + 3 ≤ h)
    (hfR : ∀ z, f z = 0 → |z.re| < R ∧ |z.im| < R)
    (hfm : ∀ z : ℂ, |z.re| ≤ m + 1 → |z.im| ≤ m + 1 →
      (f z = 0 ↔ 3 * (z.im ^ 2 - z.re ^ 2) = bend (2 - 3 * (z.re ^ 2 + z.im ^ 2)))) :
    IsPictureSpace 1 m R R (h + 1) (R + 3) h f sideSpace (strip (-1)) ⟨1 / 20, 0⟩
      Complex.im (fun z => h + signMap z.im * z.re) where
  bounds {p} hp := by
    have h1 := abs_le.1 ((abs_signMap_mul_le p.1.re p.1.im).trans hp.1)
    refine ⟨hp.1.trans (by linarith), (abs_le.2 ⟨?_, hp.2.1.2⟩).trans (by linarith), ?_⟩
    · linarith [hp.2.1.1]
    · show signMap p.1.im * p.1.re - p.2 ≤ _
      linarith [hp.2.2.1]
  neg_le_re {z} hz := by
    have h1 := abs_le.1 (abs_signMap_mul_le z.re z.im)
    show _ ≤ signMap z.im * z.re - 0
    linarith [(hfR z hz).1]
  turnEquation_eq_zero_iff {q} hq := by
    rw [(turnEquation_iff q).2.1]
    have h1 (i) : |q i| ≤ m + 1 := (PiLp.norm_apply_le q i).trans hq.le
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨⟨q 0, q 2⟩, (hfm _ (h1 0) (h1 2)).2 h2, ?_⟩
      show (q 0, (⟨signMap (q 2) * q 0 - 0, q 2⟩ : ℂ)) = _
      rw [h3, sub_zero]
    · rintro ⟨z, hz, h2⟩
      obtain ⟨h3, h4, h5⟩ : z.re = q 0 ∧ signMap z.im * z.re - 0 = q 1 ∧ z.im = q 2 := by
        obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
        exact ⟨h3, Complex.ext_iff.1 h4⟩
      rw [← h3, ← h5, ← h4]
      exact ⟨(hfm z (h3 ▸ h1 0) (h5 ▸ h1 2)).1 hz, sub_zero _⟩
  sq_le {z} _ _ h1 := by
    have h2 := (abs_signMap_mul_le z.re z.im)
    have h3 : z.re ^ 2 + z.im ^ 2 ≤ m + |signMap z.im * z.re - 0| := h1
    show z.re ^ 2 + (signMap z.im * z.re - 0) ^ 2 + z.im ^ 2 ≤ m ^ 2
    rw [sub_zero] at h3 ⊢
    have h4 : |z.re| ≤ m - 2 := by
      by_contra! h4
      nlinarith [sq_abs z.re, sq_nonneg z.im]
    nlinarith [sq_abs z.re, sq_abs (signMap z.im * z.re), abs_nonneg (signMap z.im * z.re),
      sq_nonneg z.im]
  im_ne_zero {p} hp hp' h0 := by
    have h1 := abs_le.1 ((abs_signMap_mul_le p.1.re p.1.im).trans hp.1)
    have h2 : signMap p.1.im * p.1.re - p.2 ≤ -h := h0
    linarith
  isOpen := isOpen_strip _
  isPreconnected := isPreconnected_strip _
  mem_core := by norm_num [strip]
  le {z} hz := ⟨abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
    by linarith [hz.2.2]⟩
  sq_add_sq_lt {p} hp hz := by
    have h1 := abs_le.1 ((abs_signMap_mul_le p.1.re p.1.im).trans (abs_lt.2 hz.1).le)
    refine ⟨?_, ?_⟩
    · show p.1.re ^ 2 + p.1.im ^ 2 < 2
      nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    · show signMap p.1.im * p.1.re - p.2 < _
      linarith [hp.2.2.1]
  contDiffAt := .of_forall fun z => ⟨Complex.imCLM.contDiff.contDiffAt, (contDiff_const.add
    ((contDiff_signMap.comp Complex.imCLM.contDiff).mul Complex.reCLM.contDiff)).contDiffAt⟩
  apply_eq_zero := rfl
  fderiv_ne_zero h0 := by
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.imCLM.fderiv.symm.trans h0)
    simp at h1
  eq_iff := by
    filter_upwards [(isOpen_strip (-1)).mem_nhds (x := ⟨1 / 20, 0⟩) (by norm_num [strip]),
      (Complex.continuous_re.tendsto ⟨1 / 20, 0⟩).eventually_const_lt (u := 1 / 40) (by norm_num)]
      with z hz hz0
    have h1 := abs_le.1 ((abs_signMap_mul_le z.re z.im).trans (abs_lt.2 hz.1).le)
    refine ⟨⟨by linarith, by linarith⟩, fun u => ⟨hz0, ?_⟩⟩
    rw [Complex.ext_iff]
    show signMap z.im * z.re - u = -h ∧ z.im = -0 ↔ _
    rw [neg_zero, and_comm]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- The exchange of two coordinates. -/
private def swapSpace : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
  have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.2.im, (⟨q.2.re, q.1⟩ : ℂ)) :=
    (Complex.imCLM.contDiff.comp contDiff_snd).prodMk
      (contDiff_complex (Complex.reCLM.contDiff.comp contDiff_snd) contDiff_fst)
  ⟨⟨_, _, fun _ => rfl, fun _ => rfl⟩, h.contMDiff, h.contMDiff⟩

/-- The picture `2`. -/
private theorem isPictureSpace_two (hm : 5 ≤ m) (hR : m + 1 ≤ R) (hh : R + 3 ≤ h)
    (hfR : ∀ z, f z = 0 → |z.re| < R ∧ |z.im| < R)
    (hfm : ∀ z : ℂ, |z.re| ≤ m + 1 → |z.im| ≤ m + 1 →
      (f z = 0 ↔ 3 * (z.im ^ 2 - z.re ^ 2) = bend (2 - 3 * (z.re ^ 2 + z.im ^ 2)))) :
    IsPictureSpace 2 m R R (h + 1) (R + 3) h f (sideSpace.trans swapSpace) (strip (-1))
      ⟨0, 1 / 2⟩ Complex.re (fun z => h + signMap z.im * z.re) :=
  have H := isPictureSpace_one hm hR hh hfR hfm
  { bounds hp := ⟨(H.bounds hp).2.1, (H.bounds hp).1, (H.bounds hp).2.2⟩
    neg_le_re := H.neg_le_re
    turnEquation_eq_zero_iff {q} hq := by
      have h1 : ‖(!₂[q 2, q 1, q 0] : EuclideanSpace ℝ (Fin 3))‖ = ‖q‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three,
          add_right_comm, add_rotate]
        rfl
      exact (turnEquation_iff q).2.2.trans ((turnEquation_iff !₂[q 2, q 1, q 0]).2.1.symm.trans
        ((H.turnEquation_eq_zero_iff (h1.trans_lt hq)).trans (exists_congr fun z =>
          and_congr_right fun _ => ⟨congrArg swapSpace, fun h => swapSpace.injective h⟩)))
    sq_le {z} hz h0 h1 := by
      have h2 := H.sq_le hz h0 ((add_comm _ _).trans_le h1)
      show (sideSpace (z, 0)).2.im ^ 2 + (sideSpace (z, 0)).2.re ^ 2 + (sideSpace (z, 0)).1 ^ 2 ≤ _
      linarith
    im_ne_zero {p} hp hp' h0 := by
      have h1 := abs_le.1 ((abs_signMap_mul_le p.1.re p.1.im).trans hp.1)
      have h2 : signMap p.1.im * p.1.re - p.2 ≤ -h := h0
      linarith
    isOpen := H.isOpen
    isPreconnected := H.isPreconnected
    mem_core := by norm_num [strip]
    le := H.le
    sq_add_sq_lt hp hz :=
      ⟨(add_comm _ _).trans_lt (H.sq_add_sq_lt hp hz).1, (H.sq_add_sq_lt hp hz).2⟩
    contDiffAt := .of_forall fun z => ⟨Complex.reCLM.contDiff.contDiffAt, (contDiff_const.add
      ((contDiff_signMap.comp Complex.imCLM.contDiff).mul Complex.reCLM.contDiff)).contDiffAt⟩
    apply_eq_zero := rfl
    fderiv_ne_zero h0 := by
      have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.reCLM.fderiv.symm.trans h0)
      simp at h1
    eq_iff := by
      filter_upwards [(isOpen_strip (-1)).mem_nhds (x := ⟨0, 1 / 2⟩) (by norm_num [strip]),
        (Complex.continuous_im.tendsto ⟨0, 1 / 2⟩).eventually_const_lt (u := 1 / 40) (by norm_num)]
        with z hz hz0
      have h1 := abs_le.1 ((abs_signMap_mul_le z.re z.im).trans (abs_lt.2 hz.1).le)
      refine ⟨⟨by linarith, by linarith⟩, fun u => ⟨hz0, ?_⟩⟩
      rw [Complex.ext_iff]
      show signMap z.im * z.re - u = -h ∧ z.re = -0 ↔ _
      rw [neg_zero, and_comm]
      exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩ }

/-- A plane which leaves the strands and ends under the core. -/
private def farSpace (R : ℝ) : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
  let σ y := Real.smoothTransition (-y - R - 1)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp
    ((contDiff_neg.sub contDiff_const).sub contDiff_const)
  have hσ' : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - σ q.2) * signMap q.2 * q.1 - σ q.2 / 4 :=
    (((contDiff_const.sub hσ).mul contDiff_signMap).comp contDiff_snd |>.mul contDiff_fst).sub
      ((hσ.comp contDiff_snd).div_const 4)
  { toFun p := (p.1.re, ⟨p.1.im,
      p.2 + ((1 - σ p.1.im) * signMap p.1.im * p.1.re - σ p.1.im / 4)⟩)
    invFun q := (⟨q.1, q.2.re⟩, q.2.im - ((1 - σ q.2.re) * signMap q.2.re * q.1 - σ q.2.re / 4))
    left_inv p := Prod.ext rfl (add_sub_cancel_right _ _)
    right_inv q := Prod.ext rfl (Complex.ext rfl (sub_add_cancel _ _))
    contMDiff_toFun := by
      have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
      have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
      exact (h1.prodMk (contDiff_complex h2
        (contDiff_snd.add (hσ'.comp (h1.prodMk h2))))).contMDiff
    contMDiff_invFun := by
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
      have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
      exact ((contDiff_complex contDiff_fst h1).prodMk
        (h2.sub (hσ'.comp (contDiff_fst.prodMk h1)))).contMDiff }

/-- The picture `0`. -/
private theorem isPictureSpace_zero (hm : 5 ≤ m) (hR : m + 1 ≤ R) (hh : R + 3 ≤ h)
    (hfR : ∀ z, f z = 0 → |z.re| < R ∧ |z.im| < R)
    (hfm : ∀ z : ℂ, |z.re| ≤ m + 1 → |z.im| ≤ m + 1 →
      (f z = 0 ↔ 3 * (z.im ^ 2 - z.re ^ 2) = bend (2 - 3 * (z.re ^ 2 + z.im ^ 2))))
    (hfi : ∀ z, f z = 0 → z.im ≤ 0 → 1 ≤ ‖z‖ → |z.im| ≤ |z.re|) :
    IsPictureSpace 0 m R (h + 1) (1 / 2) (R + 3) h f (farSpace R) (strip (-h - 1 / 2)) ⟨1 / 20, -h⟩
      (fun z => z.im + h) (fun _ => 1 / 4) := by
  have h1 (z : ℂ) (u : ℝ) : ∃ s ∈ Icc (0 : ℝ) 1, (-R - 1 ≤ z.im → s = 0) ∧ (z.im ≤ -R - 2 → s = 1) ∧
      farSpace R (z, u) = (z.re, ⟨z.im, u + ((1 - s) * signMap z.im * z.re - s / 4)⟩) :=
    ⟨_, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      fun h => Real.smoothTransition.zero_of_nonpos (by linarith),
      fun h => Real.smoothTransition.one_of_one_le (by linarith), rfl⟩
  have h2 {z : ℂ} (hz : -R ≤ z.im) : farSpace R (z, 0) = (z.re, ⟨z.im, signMap z.im * z.re⟩) := by
    obtain ⟨s, -, h2, -, h3⟩ := h1 z 0
    rw [h3, h2 (by linarith), sub_zero, one_mul, zero_div, sub_zero, zero_add]
  have h3 (z : ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |(1 - s) * signMap z.im * z.re| ≤ |z.re| := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])).trans (abs_signMap_mul_le _ _)
  have h0 : (⟨1 / 20, -h⟩ : ℂ) ∈ strip (-h - 1 / 2) :=
    ⟨by norm_num, by constructor <;> linarith⟩
  refine ⟨fun {p} hp => ?_, fun {z} hz => ?_, fun {q} hq => ?_, fun {z} hz h0 h4 => ?_,
    fun {p} hp hp' h0 => ?_, isOpen_strip _, isPreconnected_strip _, h0,
    fun {z} hz => ⟨abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
      by linarith [hz.2.2]⟩, fun {p} hp hz => ?_, .of_forall fun z =>
    ⟨(Complex.imCLM.contDiff.add contDiff_const).contDiffAt, contDiffAt_const⟩, neg_add_cancel h,
    fun h0 => ?_, ?_⟩
  · obtain ⟨s, hs, -, -, h4⟩ := h1 p.1 p.2
    have h5 := abs_le.1 ((h3 p.1 hs).trans hp.1)
    rw [h4]
    refine ⟨hp.1.trans (by linarith), abs_le.2 ⟨?_, ?_⟩, hp.2.1.2.trans (by linarith)⟩
    · linarith [hp.2.2.1, hs.2]
    · linarith [hp.2.2.2, hs.1]
  · have h4 := abs_lt.1 (hfR z hz).2
    rw [h2 h4.1.le]
    exact (by linarith : _ ≤ -R).trans h4.1.le
  · rw [(turnEquation_iff q).1]
    have h4 (i) : |q i| ≤ m + 1 := (PiLp.norm_apply_le q i).trans hq.le
    constructor
    · rintro ⟨h5, h6⟩
      refine ⟨⟨q 0, q 1⟩, (hfm _ (h4 0) (h4 1)).2 h5, ?_⟩
      rw [h2 (by linarith [(abs_le.1 (h4 1)).1]), h6]
    · rintro ⟨z, hz, h5⟩
      rw [h2 (abs_lt.1 (hfR z hz).2).1.le] at h5
      obtain ⟨h6, h7, h8⟩ : z.re = q 0 ∧ z.im = q 1 ∧ signMap z.im * z.re = q 2 := by
        obtain ⟨h6, h7⟩ := Prod.ext_iff.1 h5
        exact ⟨h6, Complex.ext_iff.1 h7⟩
      rw [← h6, ← h7, ← h8]
      exact ⟨(hfm z (h6 ▸ h4 0) (h7 ▸ h4 1)).1 hz, rfl⟩
  · rw [h2 (abs_lt.1 (hfR z hz).2).1.le] at h0 h4 ⊢
    have h5 : z.im ≤ 0 := h0
    have h6 : z.re ^ 2 + (signMap z.im * z.re) ^ 2 ≤ m + |z.im| := h4
    show z.re ^ 2 + z.im ^ 2 + (signMap z.im * z.re) ^ 2 ≤ m ^ 2
    rcases le_or_gt z.im (-(1 / 4)) with h7 | h7
    · rw [signMap_of_le h7, neg_one_mul, neg_sq] at h6 ⊢
      rcases le_or_gt 1 ‖z‖ with h8 | h8
      · have h9 := hfi z hz h5 h8
        have h10 := sq_le_sq.2 h9
        have h11 : |z.re| ≤ m / 2 := by
          by_contra! h11
          nlinarith [sq_abs z.re]
        nlinarith [sq_abs z.re, abs_nonneg z.re]
      · have h9 : z.re ^ 2 + z.im ^ 2 < 1 := by
          rw [← Complex.sq_norm_sub_sq_re, add_sub_cancel]
          exact pow_lt_one₀ (norm_nonneg z) h8 two_ne_zero
        nlinarith [sq_nonneg z.im]
    · rw [abs_of_nonpos h5] at h6
      nlinarith
  · obtain ⟨s, hs, -, h4, h5⟩ := h1 p.1 p.2
    rw [h5] at h0 ⊢
    have h6 : p.1.im ≤ -h := h0
    rw [h4 (by linarith), sub_self, zero_mul, zero_mul]
    exact (by linarith : p.2 + (0 - 1 / 4) < 0).ne
  · obtain ⟨s, hs, -, -, h4⟩ := h1 p.1 p.2
    have h5 := abs_le.1 ((h3 p.1 hs).trans (abs_lt.2 hz.1).le)
    rw [h4]
    refine ⟨?_, hz.2.2.trans (by norm_num)⟩
    have h6 : |p.2 + ((1 - s) * signMap p.1.im * p.1.re - s / 4)| ≤ 1 :=
      abs_le.2 ⟨by linarith [hp.2.2.1, hs.2], by linarith [hp.2.2.2, hs.1]⟩
    have h7 := (sq_le_one_iff_abs_le_one _).2 h6
    have h8 := (sq_lt_one_iff_abs_lt_one _).2 ((abs_lt.2 hz.1).trans (by norm_num))
    show p.1.re ^ 2 + _ ^ 2 < 2
    linarith
  · rw [fderiv_add_const] at h0
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.imCLM.fderiv.symm.trans h0)
    simp at h1
  · filter_upwards [(Complex.continuous_re.tendsto ⟨1 / 20, -h⟩).eventually_const_lt (u := 1 / 40)
      (by norm_num)] with z hz0
    refine ⟨by norm_num, fun u => ?_⟩
    obtain ⟨s, hs, -, h4, h5⟩ := h1 z u
    rw [h5, Complex.ext_iff]
    refine ⟨hz0, ?_⟩
    show z.im = -h ∧ u + ((1 - s) * signMap z.im * z.re - s / 4) = -0 ↔ z.im + h = 0 ∧ _
    rw [← eq_neg_iff_add_eq_zero]
    refine and_congr_right fun h6 => ?_
    rw [h4 (by linarith), sub_self, zero_mul, zero_mul]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- The coordinates lead to the tongue. -/
private theorem IsPictureSpace.exists_isLetterChart
    (H : IsPictureSpace j m R K U B (2 / ε) f Λ O w g η) (hm : 0 < m) (hR : 0 < R) (hK : R ≤ K)
    (hU : 1 / 8 < U) (hε : 0 < ε) (hεB : ε * B ≤ 1 / 4) (hεm : ε * (m + 1) ≤ 1 / 4)
    (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ z, f z = 0 → fderiv ℝ f z ≠ 0) (hC : Injective C)
    (hCf : ∀ D, IsCircleOf (f ⁻¹' {0}) D ↔ D ∈ range C)
    (hfR : ∀ z, f z = 0 → |z.re| < R ∧ |z.im| < R) (ha : ∀ i, a i ∈ C i) (haO : ∀ i, a i ∈ O) :
    ∃ κ, IsLetterChart j ε m (2 * B ^ 2 + 2 * B + m) (1 / 8) κ f C a O w g η := by
  obtain ⟨S, hS, hSi, hSb, s, hsi, hs, hSs⟩ := exists_squeeze R K U hR (hR.trans_le hK) hU
  have hbd (p : ℂ × ℝ) : |ε * (Λ (S p)).1| ≤ 1 / 4 ∧ |ε * (Λ (S p)).2.im| ≤ 1 / 4 ∧
      ε * (Λ (S p)).2.re ≤ 1 / 4 := by
    obtain ⟨h1, h2, h3⟩ := H.bounds (hSb p).1
    rw [abs_mul, abs_mul, abs_of_pos hε]
    exact ⟨(mul_le_mul_of_nonneg_left h1 hε.le).trans hεB,
      (mul_le_mul_of_nonneg_left h2 hε.le).trans hεB,
      (mul_le_mul_of_nonneg_left h3 hε.le).trans hεB⟩
  have hπ := Real.pi_gt_three
  have hin (p : ℂ × ℝ) :
      Λ (S p) ∈ {p : ℝ × ℂ | |ε * p.1| < Real.pi ∧ |ε * p.2.im| < Real.pi / 2} := by
    obtain ⟨h1, h2, -⟩ := hbd p
    exact ⟨by linarith, by linarith⟩
  -- the tongue
  have htongue {q : EuclideanSpace ℝ (Fin 3)} (hq : -1 ≤ ε * q 1) :
      corePoint ε (q 0, ⟨q 1, q 2⟩) = tonguePoint ε q := by
    rw [corePoint_eq_tonguePoint hq]
    congr
    ext i
    fin_cases i <;> rfl
  have htongue' {q : ℝ × ℂ} (hq : -1 ≤ ε * q.2.re) :
      corePoint ε q = tonguePoint ε !₂[q.1, q.2.re, q.2.im] := corePoint_eq_tonguePoint hq
  have hnorm (q : EuclideanSpace ℝ (Fin 3)) :
      ‖(tonguePoint ε q).2‖ = Real.exp (1 / 2 + ε * q 1) := by
    rw [← tonguePoint_smul, norm_tonguePoint]
    rfl
  -- the curve
  have hS0 {z : ℂ} (hz : f z = 0) : S (z, 0) = (z, 0) := by
    obtain ⟨h1, h2⟩ := hfR z hz
    rw [hSs z 0 h1.le ⟨by linarith [(abs_lt.1 h2).1], (abs_lt.1 h2).2.le⟩,
      hs 0 ⟨by norm_num, by linarith⟩]
  have hεm' : ε * m ≤ 1 / 4 := by linarith
  have hεε : ε ≤ 1 / 4 := by nlinarith
  refine ⟨fun p => corePoint ε (Λ (S p)), fun p => ?_, fun p q hpq => ?_, fun p => ?_, fun p => ?_,
    ⟨hf, fun hz => hf' _ hz, .rfl, (finite_range C).subset fun D hD => (hCf D).1 hD⟩, ?_, hC, hCf _,
    ha, fun {q} hq => ?_, fun {z} hz h => ?_, by norm_num, ?_, H.isOpen, H.isPreconnected, haO,
    H.mem_core, H.contDiffAt, H.apply_eq_zero, H.fderiv_ne_zero, ?_, ?_, fun {z u} hz _ => ?_⟩
  · exact IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) (IsLocalDiffeomorphAt.comp
      𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (hS p) (Λ.isLocalDiffeomorph (S p)))
        (isLocalDiffeomorphAt_corePoint hε.ne' (hin p).2)
  · exact hSi (Λ.injective (injOn_corePoint hε (hin p) (hin q) hpq))
  · obtain ⟨h1, h2, h3⟩ := H.bounds (hSb p).1
    have hB : 0 ≤ B := (abs_nonneg _).trans h1
    rcases le_or_gt (ε * (Λ (S p)).2.re) (-1) with h4 | h4
    · exact .inl ((norm_corePoint_lt h4).le.trans (by norm_num))
    rw [htongue' h4.le]
    set q := Λ (S p)
    rcases le_or_gt (ε * q.2.re) (-(1 / 2)) with h5 | h5
    · refine .inl ?_
      show ‖(tonguePoint ε _).2‖ ≤ 1
      rw [hnorm, Real.exp_le_one_iff]
      show 1 / 2 + ε * q.2.re ≤ 0
      linarith
    · refine .inr ⟨_, ?_, rfl⟩
      have h6 := sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)
      have h7 := sq_le_sq' (neg_le_of_abs_le h2) (le_of_abs_le h2)
      rcases le_or_gt q.2.re 0 with h8 | h8
      · refine .inr ⟨h8, ?_, ?_⟩
        · show -1 ≤ 2 * ε * q.2.re
          linarith
        · show q.1 ^ 2 + q.2.im ^ 2 ≤ _ + |q.2.re|
          nlinarith [abs_nonneg q.2.re]
      · refine .inl ?_
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        show q.1 ^ 2 + q.2.re ^ 2 + q.2.im ^ 2 ≤ _
        nlinarith
  · have h1 := abs_le.1 (hbd p).1
    rw [corePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  · filter_upwards [(isCompact_closedBall (0 : ℂ) (2 * R)).compl_mem_cocompact] with z hz h0
    obtain ⟨h1, h2⟩ := hfR z h0
    exact hz (mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)))
  · rw [H.turnEquation_eq_zero_iff hq]
    refine exists_congr fun z => and_congr_right fun hz => ?_
    have h1 (i) : |ε * q i| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le q i).trans hq.le) hε.le).trans hεm
    rw [← htongue (by linarith [(abs_le.1 (h1 1)).1]), hS0 hz]
    exact ⟨congrArg _, fun h => injOn_corePoint hε (hS0 hz ▸ hin (z, 0))
      ⟨(h1 0).trans_lt (by linarith), (h1 2).trans_lt (by linarith)⟩ h⟩
  · rw [hS0 hz] at h ⊢
    have h0 : -1 / 4 ≤ ε * (Λ (z, 0)).2.re := by
      nlinarith [mul_le_mul_of_nonneg_left (H.neg_le_re hz) hε.le]
    rcases h with h | ⟨q, hq, h⟩
    · have h1 : ‖(corePoint ε (Λ (z, 0))).2‖ ≤ 1 := h
      rw [htongue' (by linarith), hnorm, Real.exp_le_one_iff] at h1
      have h2 : 1 / 2 + ε * (Λ (z, 0)).2.re ≤ 0 := h1
      linarith
    · refine ⟨q, ?_, h⟩
      have h1 : |ε * q 0| ≤ 1 ∧ -1 ≤ ε * q 1 ∧ |ε * q 2| ≤ 1 := by
        rcases hq with hq | ⟨h1, h2, h3⟩
        · have h1 (i) : |ε * q i| ≤ 1 := by
            rw [abs_mul, abs_of_pos hε]
            exact (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le q i).trans hq) hε.le).trans
              (by linarith)
          exact ⟨h1 0, (abs_le.1 (h1 1)).1, h1 2⟩
        · rw [abs_of_nonpos h1] at h3
          have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)
          rw [← sq_le_one_iff_abs_le_one, ← sq_le_one_iff_abs_le_one, mul_pow, mul_pow]
          have h5 := mul_nonneg (sq_nonneg ε) (sq_nonneg (q 0))
          have h6 := mul_nonneg (sq_nonneg ε) (sq_nonneg (q 2))
          have h7 : ε ^ 2 * (m + -q 1) ≤ 1 := by nlinarith
          exact ⟨by linarith, by linarith, by linarith⟩
      rw [← htongue h1.2.1] at h
      have h2 := injOn_corePoint hε ⟨by linarith, by linarith⟩ (hS0 hz ▸ hin (z, 0)) h
      have h3 := H.sq_le hz
      rw [← h2] at h3
      rcases hq with hq | ⟨h4, -, h5⟩
      · exact mem_closedBall_zero_iff.2 hq
      · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left hm.le,
          Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        exact h3 h4 h5
  · have h1 : IsCompact {p | p ∈ box R K U ∧ p.2 ≤ 1 / 8} := (isCompact_box R K U).inter_right
      (isClosed_le continuous_snd continuous_const)
    have h2 := (h1.image ((continuous_corePoint ε).comp Λ.continuous)).isClosed
    refine disjoint_left.2 fun x hx h3 => ?_
    obtain ⟨p, ⟨hp, hp'⟩, rfl⟩ := closure_minimal (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨S p, ⟨(hSb p).1, (hSb p).2 hp⟩, rfl⟩) h2 hx
    obtain ⟨r, hr, h4⟩ := h3
    have h5 : |ε * (Λ p).2.im| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (H.bounds hp).2.1 hε.le).trans hεB
    obtain ⟨h6, h7⟩ := im_eq_zero_of_corePoint_eq hε (h5.trans_lt (by linarith)) hr h4
    exact H.im_ne_zero hp hp' h7 h6
  · filter_upwards [H.eq_iff, H.isOpen.mem_nhds H.mem_core] with z hz hzO u
    have h1 := hin (z, u)
    rw [hSs z u (H.le hzO).1 (H.le hzO).2] at h1 ⊢
    rw [corePoint_eq_zero_iff hε (by linarith [h1.2]), (hz.2 (s u)).2]
    exact and_congr_right fun _ => ⟨fun h => hsi (h.trans (hs _ hz.1).symm), fun h => by
      rw [h, hs _ hz.1]⟩
  · refine ⟨Real.sin (ε * (1 / 40)), Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith), ?_⟩
    filter_upwards [H.eq_iff, H.isOpen.mem_nhds H.mem_core] with z hz hzO u
    have h1 := (abs_le.1 (hbd (z, u)).1).2
    rw [hSs z u (H.le hzO).1 (H.le hzO).2] at h1 ⊢
    rw [corePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) (by linarith)
      (mul_lt_mul_of_pos_left (hz.2 (s u)).1 hε)
  · have h1 := (hSb (z, u)).1
    have h2 := H.sq_add_sq_lt h1 ?_
    · rcases le_or_gt (ε * (Λ (S (z, u))).2.re) (-1) with h3 | h3
      · exact .inl (norm_corePoint_lt h3)
      · exact .inr ⟨_, h2, (htongue' h3.le).symm⟩
    · rwa [hSs z u (H.le hz).1 (H.le hz).2]

/-- **Planes through the pictures** exist, with strips over them which lead to the core. -/
theorem exists_isLetterChart (j : ZMod 3) {m : ℝ} (hm : 5 ≤ m) :
    ∃ M ≥ m, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ δ κ f C a O w g η,
      IsLetterChart j ε m M δ κ f C a O w g η := by
  obtain ⟨R, f, C, hR, hf, hf', hC, hCf, hfR, hfm, hfi, ha⟩ :=
    exists_letterCurve (by linarith : 1 ≤ m + 1)
  have h0 : 0 < R + m + 3 := by linarith
  refine ⟨2 * (R + 3) ^ 2 + 2 * (R + 3) + m, by nlinarith, 1 / 4 / (R + m + 3),
    div_pos (by norm_num) h0, fun ε hε hε' => ?_⟩
  rw [le_div_iff₀ h0] at hε'
  have hεR : ε * (R + 3) ≤ 1 / 4 := by nlinarith
  have hh : R + 3 ≤ 2 / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hl {l : ℝ} (hl : l ≤ -1) (i : Bool) : (⟨0, (bif i then 1 else -1) / √3⟩ : ℂ) ∈ strip l := by
    have h3 : 1 / √3 < 1 := (div_lt_one (by positivity)).2 (Real.lt_sqrt_of_sq_lt (by norm_num))
    have h4 : 0 < 1 / √3 := by positivity
    refine ⟨by norm_num, ?_⟩
    cases i
    · show -1 / √3 ∈ _
      rw [neg_div]
      constructor <;> linarith
    · exact ⟨by linarith [show (bif true then 1 else -1) / √3 = 1 / √3 from rfl], h3⟩
  obtain ⟨K, U, Λ, O, w, g, η, hK, hU, H, haO⟩ : ∃ K U Λ O w g η, R ≤ K ∧ 1 / 8 < U ∧
      IsPictureSpace j m R K U (R + 3) (2 / ε) f Λ O w g η ∧
        ∀ i : Bool, ⟨0, (bif i then 1 else -1) / √3⟩ ∈ O := by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by decide +revert
    · exact ⟨_, _, _, _, _, _, _, by linarith, by norm_num,
        isPictureSpace_zero hm hR hh hfR hfm hfi, hl (by linarith)⟩
    · exact ⟨_, _, _, _, _, _, _, le_rfl, by linarith, isPictureSpace_one hm hR hh hfR hfm,
        hl le_rfl⟩
    · exact ⟨_, _, _, _, _, _, _, le_rfl, by linarith, isPictureSpace_two hm hR hh hfR hfm,
        hl le_rfl⟩
  obtain ⟨κ, hκ⟩ := H.exists_isLetterChart (by linarith) (by linarith) hK hU hε hεR (by nlinarith)
    hf hf' hC hCf hfR ha haO
  exact ⟨_, κ, _, _, _, _, _, _, _, hκ⟩

end FurtherProofs.SingularCube
