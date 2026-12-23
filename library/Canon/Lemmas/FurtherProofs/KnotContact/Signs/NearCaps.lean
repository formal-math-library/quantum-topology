/-
Coefficients that are near a problem with punctures are near its ends at all small scales.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Building
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Coefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FamilyBounds

/-!
# Near the ends

A linear problem tends at each puncture to an operator that is invariant under scaling.  So
coefficients that are near the problem, up to a translation of its punctures, are near this operator
there, in a coordinate of any small scale.

## Main results

* `KnotContact.DiscProblem.HasEnds.exists_isNearBy_cap`: near the punctures.
* `KnotContact.DiscProblem.HasEnd.exists_isNearBy_top`: far out.

Role: lemma.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (IsMarking scale scale_le exists_norm_sub_le)

/-- The norm of a multiple of a difference. -/
private theorem mul_norm_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b a' b' : V}
    {t : ℝ} (ht : 0 ≤ t) (ha : t • a = a') (hb : t • b = b') : t * ‖a - b‖ = ‖a' - b'‖ := by
  rw [← ha, ← hb, ← smul_sub, norm_smul, Real.norm_of_nonneg ht]

namespace EndOperator.IsStatic

variable {C : EndOperator} {R : ℝ}

/-- The boundary condition does not change far out. -/
theorem deriv_frame_eq_zero (h : C.IsStatic R) {s : ℝ} (hs : R < |s|) : deriv C.frame s = 0 := by
  rcases lt_or_ge s 0 with h0 | h0
  · rw [abs_of_neg h0] at hs
    have h1 : C.frame =ᶠ[nhds s] fun _ => C.frame (-R) := by
      filter_upwards [eventually_lt_nhds (show s < -R by linarith)] with x hx
      exact h.2.2.1 x hx.le
    rw [h1.deriv_eq, deriv_const]
  · rw [abs_of_nonneg h0] at hs
    have h1 : C.frame =ᶠ[nhds s] fun _ => C.frame R := by
      filter_upwards [eventually_gt_nhds hs] with x hx
      exact h.2.1 x hx.le
    rw [h1.deriv_eq, deriv_const]

/-- Far out the term of order zero changes little when the point moves by little, at the scale. -/
theorem exists_norm_potential_sub_le (h : C.IsStatic R) (hC : ContinuousOn C.potential upperHalf)
    {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ z ∈ upperHalf, ∀ w ∈ upperHalf, 2 * R ≤ ‖z‖ →
      ‖w - z‖ ≤ ε * ‖z‖ → ‖z‖ * ‖C.potential w - C.potential z‖ ≤ η := by
  have hR := h.1
  have hK : IsCompact (upperHalf ∩ Metric.closedBall 0 (3 * R)) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hC.mono inter_subset_left)) (η / (2 * R)) (by positivity)
  refine ⟨min (1 / 2) (δ / (4 * R)), by positivity, fun z hz w hw hzR hwz => ?_⟩
  set t := ‖z‖ / (2 * R)
  have ht : 1 ≤ t := (one_le_div (by positivity)).2 hzR
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have ht' : t * (2 * R) = ‖z‖ := div_mul_cancel₀ _ (by positivity)
  have hc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
  have hmem {x : ℂ} (hx : x ∈ upperHalf) : x / t ∈ upperHalf := by
    show 0 ≤ (x / t).im
    rw [Complex.div_ofReal_im]
    exact div_nonneg hx ht0.le
  have hnorm (x : ℂ) : ‖x / t‖ = ‖x‖ / t := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have h1 : ‖z / t‖ = 2 * R := by
    rw [hnorm, ← ht', mul_div_cancel_left₀ _ ht0.ne']
  have h2 : ‖w / t - z / t‖ ≤ min (1 / 2) (δ / (4 * R)) * (2 * R) := by
    rw [← sub_div, hnorm, div_le_iff₀ ht0, mul_assoc, mul_comm (2 * R), ht']
    exact hwz
  have h3 : ‖w / t - z / t‖ ≤ R := h2.trans (by nlinarith [min_le_left (1 / 2) (δ / (4 * R))])
  have h4 := norm_sub_norm_le (z / t) (w / t)
  rw [norm_sub_rev] at h4
  have h5 := norm_le_norm_add_norm_sub' (w / t) (z / t)
  have hs {x : ℂ} (hx : x ∈ upperHalf) (hx' : R ≤ ‖x / t‖) :
      t • C.potential x = C.potential (x / t) := by
    have := h.2.2.2 (x / t) (hmem hx) hx' t ht
    rwa [mul_div_cancel₀ _ hc] at this
  have h6 := mul_norm_sub (V := Vec →L[ℝ] Vec) ht0.le (hs hw (by linarith)) (hs hz (by linarith))
  have h7 := hu (w / t) ⟨hmem hw, by rw [mem_closedBall_zero_iff]; linarith⟩ (z / t)
    ⟨hmem hz, by rw [mem_closedBall_zero_iff]; linarith⟩ (by
      rw [dist_eq_norm]
      refine h2.trans_lt ?_
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (δ / (4 * R)))
        (show 0 ≤ 2 * R by positivity)
      refine this.trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith)
  rw [dist_eq_norm, ← h6, lt_div_iff₀ (by positivity)] at h7
  rw [← ht']
  linarith

/-- The boundary condition is the same at two points on one side. -/
theorem frame_eq_of_abs_sub_lt (h : C.IsStatic R) {s u : ℝ} (hs : R ≤ |s|) (hu : R ≤ |u|)
    (hus : |u - s| < |s|) : C.frame u = C.frame s := by
  rcases lt_or_ge s 0 with h0 | h0
  · rw [abs_of_neg h0, abs_lt] at hus
    rw [abs_of_neg h0] at hs
    rw [abs_of_neg (by linarith)] at hu
    rw [h.2.2.1 s (by linarith), h.2.2.1 u (by linarith)]
  · rw [abs_of_nonneg h0, abs_lt] at hus
    rw [abs_of_nonneg h0] at hs
    rw [abs_of_pos (by linarith)] at hu
    rw [h.2.1 s hs, h.2.1 u hu]

end EndOperator.IsStatic

namespace DiscProblem

variable {P : DiscProblem} {C : EndOperator} {p η : ℝ}

/-- Near a puncture the problem is near the operator there, in a coordinate of any small scale and
up to a small change of the point. -/
private theorem HasEnd.exists_near_moved (h : P.HasEnd p (-1) C)
    (hC : ContinuousOn C.potential upperHalf) (hη : 0 < η) : ∃ r > 0, ∃ ε > 0, ∃ R > 0, ε ≤ 1 / 2 ∧
    (∀ lam > 0, ∀ s s' : ℝ, R ≤ |s| → lam * |s| ≤ r → |s' - p - lam * s| ≤ ε * (lam * |s|) →
      ‖P.frame s' - C.frame s‖ ≤ η ∧ lam * |s| * ‖deriv P.frame s'‖ ≤ η ∧ deriv C.frame s = 0) ∧
    ∀ lam > 0, ∀ ζ ∈ upperHalf, ∀ z ∈ upperHalf, R ≤ ‖ζ‖ → lam * ‖ζ‖ ≤ r →
      ‖z - p - lam * ζ‖ ≤ ε * (lam * ‖ζ‖) →
        lam * ‖ζ‖ * ‖P.potential z - lam⁻¹ • C.potential ζ‖ ≤ η := by
  obtain ⟨r, hr, h1, h2⟩ := h.exists_near_puncture (η := η / 4) (by positivity)
  obtain ⟨R, hR, -⟩ := h
  obtain ⟨ε, hε, h3⟩ := hR.exists_norm_potential_sub_le hC (η := η / 4) (by positivity)
  have hR0 := hR.1
  refine ⟨r / 2, by positivity, min ε (1 / 2), by positivity, 4 * R, by positivity,
    min_le_right _ _, fun lam hl s s' hs hsr hss => ?_, fun lam hl ζ hζ z hz hζR hζr hzζ => ?_⟩
  · have hx : 0 < lam * |s| := mul_pos hl (by linarith)
    have hx' : |lam * s| = lam * |s| := by rw [abs_mul, abs_of_pos hl]
    have he : min ε (1 / 2) * (lam * |s|) ≤ 1 / 2 * (lam * |s|) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le
    have h4 := abs_sub_abs_le_abs_sub (lam * s) (s' - p)
    have h5 := abs_sub_abs_le_abs_sub (s' - p) (lam * s)
    rw [abs_sub_comm (lam * s)] at h4
    rw [hx'] at h4 h5
    have h6 : 0 < |s' - p| := by linarith
    obtain ⟨h7, h8⟩ := h1 s' (sub_ne_zero.1 (abs_pos.1 h6)) (by linarith)
    have h9 : R ≤ lam⁻¹ * |s' - p| := by
      rw [le_inv_mul_iff₀ hl]
      nlinarith
    have h10 := h8 lam⁻¹ (hR.mono h9)
    have h11 : |lam⁻¹ * (s' - p) - s| < |s| := by
      rw [show lam⁻¹ * (s' - p) - s = lam⁻¹ * (s' - p - lam * s) by field_simp, abs_mul,
        abs_of_pos (inv_pos.2 hl), inv_mul_lt_iff₀ hl]
      linarith
    rw [hR.frame_eq_of_abs_sub_lt (by linarith) (by rwa [abs_mul, abs_of_pos (inv_pos.2 hl)])
      h11] at h10
    exact ⟨by linarith, (mul_le_mul_of_nonneg_right (show lam * |s| ≤ 2 * |s' - p| by linarith)
      (norm_nonneg _)).trans (by linarith), hR.deriv_frame_eq_zero (by linarith)⟩
  · have hx : 0 < lam * ‖ζ‖ := mul_pos hl (by linarith)
    have hx' : ‖(lam * ζ : ℂ)‖ = lam * ‖ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    have he : min ε (1 / 2) * (lam * ‖ζ‖) ≤ 1 / 2 * (lam * ‖ζ‖) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le
    have h4 := norm_sub_norm_le (lam * ζ : ℂ) (z - p)
    have h5 := norm_sub_norm_le (z - p) (lam * ζ : ℂ)
    rw [norm_sub_rev (lam * ζ : ℂ)] at h4
    rw [hx'] at h4 h5
    have h6 : 0 < ‖z - p‖ := by linarith
    have h9 : R ≤ lam⁻¹ * ‖z - p‖ := by
      rw [le_inv_mul_iff₀ hl]
      nlinarith
    have h10 := h2 z hz (sub_ne_zero.1 (norm_pos_iff.1 h6)) (by linarith) lam⁻¹ (hR.mono h9)
    have h11 : ‖((lam⁻¹ : ℝ) * (z - p) : ℂ) - ζ‖ ≤ ε * ‖ζ‖ := by
      have hl' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
      rw [show ((lam⁻¹ : ℝ) * (z - p) : ℂ) - ζ = (lam⁻¹ : ℝ) * (z - p - lam * ζ) by
        push_cast
        field_simp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hl).le,
        inv_mul_le_iff₀ hl]
      exact hzζ.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le).trans_eq (by ring))
    have h12 := h3 ζ hζ ((lam⁻¹ : ℝ) * (z - p)) (by
      show 0 ≤ ((lam⁻¹ : ℝ) * (z - p) : ℂ).im
      rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact mul_nonneg (inv_pos.2 hl).le hz) (by linarith) h11
    have h13 := mul_norm_sub (V := Vec →L[ℝ] Vec) (a := C.potential ((lam⁻¹ : ℝ) * (z - p)))
      (b := C.potential ζ) (inv_pos.2 hl).le rfl rfl
    calc lam * ‖ζ‖ * ‖P.potential z - lam⁻¹ • C.potential ζ‖
        ≤ lam * ‖ζ‖ * (‖P.potential z - lam⁻¹ • C.potential ((lam⁻¹ : ℝ) * (z - p))‖ +
          lam⁻¹ * ‖C.potential ((lam⁻¹ : ℝ) * (z - p)) - C.potential ζ‖) := by
          rw [h13]
          exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) hx.le
      _ = lam * ‖ζ‖ * ‖P.potential z - lam⁻¹ • C.potential ((lam⁻¹ : ℝ) * (z - p))‖ +
          ‖ζ‖ * ‖C.potential ((lam⁻¹ : ℝ) * (z - p)) - C.potential ζ‖ := by
          field_simp
      _ ≤ 2 * ‖z - p‖ * ‖P.potential z - lam⁻¹ • C.potential ((lam⁻¹ : ℝ) * (z - p))‖ + η / 4 :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) h12
      _ ≤ η := by
          rw [mul_assoc]
          linarith

/-- There is a positive lower bound of finitely many positive numbers. -/
private theorem exists_pos_le {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ r > 0, ∀ i, r ≤ f i := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r ≤ f i :=
    eventually_all.2 fun i => nhdsWithin_le_nhds (eventually_le_nhds (hf i))
  exact (eventually_mem_nhdsWithin.and h).exists

/-- Near a marked point the scale is comparable to the distance. -/
private theorem norm_sub_le_scale {X : Finset ℂ} {a z : ℂ} {r : ℝ} (ha : a ∈ X) (hz : z ∉ X)
    (hr : ∀ x ∈ X, x ≠ a → 2 * r ≤ ‖x - a‖) (hza : ‖z - a‖ ≤ r) :
    ‖z - a‖ ≤ √X.card * scale X z := by
  obtain ⟨x, hx, h⟩ := exists_norm_sub_le ⟨a, ha⟩ hz
  by_cases hxa : x = a
  · rwa [hxa] at h
  · have h1 := hr x hx hxa
    have h2 := norm_sub_le_norm_sub_add_norm_sub x z a
    rw [norm_sub_rev x z] at h2
    linarith

variable {top : EndOperator} {C : Fin P.arity → EndOperator} {X : Finset ℂ} {O : Set ℂ}
  {a : Fin P.arity → ℝ} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}

/-- Coefficients near a problem are near it about a puncture, up to a small translation. -/
private theorem IsNearOn.exists_shift {t ε κ : ℝ} (h : P.IsNearOn X O t η a F B)
    (hX : P.IsMarkedBy X) (i : Fin P.arity)
    (hκ : ∀ x ∈ X, x ≠ P.puncture i → 8 * κ ≤ ‖x - P.puncture i‖) (ht0 : 0 < t) (ht : η ≤ t)
    (hε : η ≤ 2 * t * ε) {w : ℂ} (hw : w ≠ 0) (hwκ : ‖w‖ ≤ 2 * κ) (hwO : w + a i ∈ O) :
    ∃ b : ℝ, |b| ≤ ε * ‖w‖ ∧
      (∀ s : ℝ, w = s → ‖F (s + a i) - P.frame (s + P.puncture i + b)‖ ≤ η ∧
        ‖w‖ * ‖deriv F (s + a i) - deriv P.frame (s + P.puncture i + b)‖ ≤ 2 * √X.card * η) ∧
      (w ∈ upperHalf →
        ‖w‖ * ‖B (w + a i) - P.potential (w + P.puncture i + b)‖ ≤ 2 * √X.card * η) := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (h.abs_sub_le i)
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hc : 1 ≤ √X.card := Real.one_le_sqrt.2 (by exact_mod_cast hX.1.1.card_pos)
  have hη' : η ≤ 2 * √X.card * η := by nlinarith
  have hε0 : 0 ≤ ε := by
    by_contra h2
    nlinarith [mul_pos ht0 (neg_pos.2 (not_le.1 h2))]
  rcases le_or_gt ‖w‖ (2 * t) with hwt | hwt
  · have h1 := h.near i
    have hs : scale {0} w = ‖w‖ := by rw [scale_singleton, sub_zero]
    refine ⟨0, by rw [abs_zero]; positivity, fun s hws => ⟨?_, ?_⟩, fun hwU => ?_⟩
    · subst hws
      rw [add_zero]
      exact h1.frame s ⟨⟨hwt, hwO⟩, by simpa using hw⟩
    · subst hws
      have h2 := h1.deriv s ⟨⟨hwt, hwO⟩, by simpa using hw⟩
      rw [deriv_comp_add_const, deriv_comp_add_const, hs] at h2
      rw [add_zero]
      exact h2.trans hη'
    · have h2 := h1.potential w ⟨⟨⟨hwt, hwO⟩, hwU⟩, by simpa using hw⟩
      rw [hs] at h2
      rw [Complex.ofReal_zero, add_zero]
      exact h2.trans hη'
  · have hb := h.abs_sub_le i
    have h1 : ‖w‖ ≤ ‖w + a i - P.puncture i‖ + η := by
      have h2 := norm_sub_le_norm_sub_add_norm_sub (w + a i) (P.puncture i : ℂ) (a i : ℂ)
      rw [add_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm] at h2
      linarith
    have h1' : ‖w + a i - P.puncture i‖ ≤ ‖w‖ + η := by
      have h2 := norm_add_le w ((a i : ℂ) - P.puncture i)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_sub,
        ← add_sub_assoc] at h2
      linarith
    have hp : (P.puncture i : ℂ) ∈ X := (hX.2 _).2 ⟨i, rfl⟩
    have hzX : w + a i ∉ X := fun hz => by
      have h2 := hκ _ hz fun h3 => by
        rw [h3, sub_self, norm_zero] at h1
        linarith
      linarith
    have hs := norm_sub_le_scale (r := 4 * κ) hp hzX
      (fun x hx hxp => by linarith [hκ x hx hxp]) (by linarith)
    have hz : w + a i ∈ O ∩ {z | ∀ j, t ≤ ‖z - P.puncture j‖} := ⟨hwO, fun j => by
      by_cases hj : (P.puncture j : ℂ) = P.puncture i
      · rw [hj]
        linarith
      · have h2 := hκ _ ((hX.2 _).2 ⟨j, rfl⟩) hj
        have h3 := norm_sub_le_norm_sub_add_norm_sub (P.puncture j : ℂ) (w + a i) (P.puncture i : ℂ)
        rw [norm_sub_rev (P.puncture j : ℂ) (w + a i)] at h3
        linarith⟩
    have hws : ‖w‖ ≤ 2 * √X.card * scale X (w + a i) := by linarith
    have hm {x : ℝ} (hx : 0 ≤ x) (h2 : scale X (w + a i) * x ≤ η) : ‖w‖ * x ≤ 2 * √X.card * η :=
      (mul_le_mul_of_nonneg_right hws hx).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (by positivity))
    refine ⟨a i - P.puncture i, by nlinarith, fun s hs' => ?_, fun hwU => ?_⟩
    · subst hs'
      rw [add_add_sub_cancel]
      have hz' : ((s + a i : ℝ) : ℂ) ∈ (O ∩ {z | ∀ j, t ≤ ‖z - P.puncture j‖}) \ X := by
        push_cast
        exact ⟨hz, hzX⟩
      refine ⟨h.away.frame _ hz', hm (norm_nonneg _) ?_⟩
      have h2 := h.away.deriv _ hz'
      push_cast at h2
      exact h2
    · have e : w + P.puncture i + (a i - P.puncture i : ℝ) = w + a i := by
        push_cast
        ring
      rw [e]
      exact hm (norm_nonneg _) (h.away.potential _ ⟨⟨hz, by
        have : 0 ≤ w.im := hwU
        simpa [upperHalf] using this⟩, hzX⟩)

/-- **Coefficients near a problem are near its ends** about the punctures, in a coordinate of any
small scale. -/
theorem HasEnds.exists_isNearBy_cap (h : P.HasEnds top C)
    (hC : ∀ i, ContinuousOn (C i).potential upperHalf) (hX : P.IsMarkedBy X) (hη : 0 < η) :
    ∃ κ > 0, (∀ i, ∀ x ∈ X, x ≠ P.puncture i → 8 * κ ≤ ‖x - P.puncture i‖) ∧ ∃ R > 0, ∀ t > 0,
      ∃ η' > 0, ∀ (O : Set ℂ) (a : Fin P.arity → ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec)
        (B : ℂ → Vec →L[ℝ] Vec), P.IsNearOn X O t η' a F B → ∀ i, ∀ lam > 0,
          IsNearBy (‖·‖) {ζ | R ≤ ‖ζ‖ ∧ lam * ‖ζ‖ ≤ 2 * κ ∧ (a i + lam * ζ : ℂ) ∈ O} η
            ((C i).frame, (C i).potential) (Coefficients.zoom (F, B) (a i) lam) := by
  choose r hr ε hε R hR hε' h1 h2 using fun i => (h.hasEnd i).exists_near_moved (hC i) (half_pos hη)
  obtain ⟨r₀, hr₀, hr'⟩ := exists_pos_le hr
  obtain ⟨ε₀, hε₀, hε''⟩ := exists_pos_le hε
  obtain ⟨κ₀, hκ₀, hκ'⟩ := exists_pos_le (ι := Fin P.arity × X)
    (f := fun x => if (x.2 : ℂ) = P.puncture x.1 then 1 else ‖(x.2 : ℂ) - P.puncture x.1‖)
    fun x => by
      split_ifs with h
      exacts [one_pos, norm_pos_iff.2 (sub_ne_zero.2 h)]
  obtain ⟨R₀, hR₀⟩ := (finite_range R).bddAbove
  have hc : 0 < √X.card := Real.sqrt_pos.2 (by exact_mod_cast hX.1.1.card_pos)
  have hκ : 0 < min (r₀ / 2) (κ₀ / 8) := by positivity
  refine ⟨min (r₀ / 2) (κ₀ / 8), hκ, fun i x hx hxi => ?_, max R₀ 1, by positivity, fun t ht =>
    ⟨min t (min (2 * t * ε₀) (η / (4 * √X.card))), by positivity, fun O a F B hN i lam hl => ?_⟩⟩
  · have := hκ' (i, ⟨x, hx⟩)
    rw [if_neg hxi] at this
    linarith [min_le_right (r₀ / 2) (κ₀ / 8)]
  set κ := min (r₀ / 2) (κ₀ / 8)
  set η' := min t (min (2 * t * ε₀) (η / (4 * √X.card)))
  have hη1 : η' ≤ 2 * t * ε i :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (by have := hε'' i; gcongr)
  have hη2 : 2 * √X.card * η' ≤ η / 2 := by
    have : η' ≤ η / (4 * √X.card) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hη3 : η' ≤ η / 2 := by
    have : 1 ≤ √X.card := Real.one_le_sqrt.2 (by exact_mod_cast hX.1.1.card_pos)
    have : 0 < η' := by positivity
    nlinarith
  have hr1 : 2 * κ ≤ r i := by linarith [min_le_left (r₀ / 2) (κ₀ / 8), hr' i]
  have hR1 {x : ℝ} (hx : max R₀ 1 ≤ x) : R i ≤ x :=
    (hR₀ ⟨i, rfl⟩).trans ((le_max_left _ _).trans hx)
  have hn (ζ : ℂ) : ‖(lam * ζ : ℂ)‖ = lam * ‖ζ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have hsh {ζ : ℂ}
      (hζ : ζ ∈ {ζ : ℂ | max R₀ 1 ≤ ‖ζ‖ ∧ lam * ‖ζ‖ ≤ 2 * κ ∧ (a i + lam * ζ : ℂ) ∈ O}) :=
    hN.exists_shift (ε := ε i) (κ := κ) hX i (fun x hx hxi => by
      have := hκ' (i, ⟨x, hx⟩)
      rw [if_neg hxi] at this
      linarith [min_le_right (r₀ / 2) (κ₀ / 8)]) ht (min_le_left _ _) hη1 (w := lam * ζ)
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hl.ne')
        (norm_pos_iff.1 (one_pos.trans_le ((le_max_right _ _).trans hζ.1))))
      ((hn ζ).trans_le hζ.2.1) (add_comm (a i : ℂ) _ ▸ hζ.2.2)
  have hP (s b : ℝ) : lam * s + P.puncture i + b - P.puncture i - lam * s = b := by ring
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩
  · obtain ⟨b, hb, hF, -⟩ := hsh hs
    rw [hn, Complex.norm_real] at hb
    obtain ⟨h3, -⟩ := hF (lam * s) (by push_cast; rfl)
    obtain ⟨h4, -⟩ := h1 i lam hl s (lam * s + P.puncture i + b) (hR1 (by simpa using hs.1))
      ((by simpa using hs.2.1 : lam * |s| ≤ 2 * κ).trans hr1) (by rw [hP]; exact hb)
    rw [add_comm] at h3
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h3 h4).trans (by linarith))
  · obtain ⟨b, hb, hF, -⟩ := hsh hs
    rw [hn, Complex.norm_real] at hb
    obtain ⟨-, h3⟩ := hF (lam * s) (by push_cast; rfl)
    obtain ⟨-, h4, h5⟩ := h1 i lam hl s (lam * s + P.puncture i + b) (hR1 (by simpa using hs.1))
      ((by simpa using hs.2.1 : lam * |s| ≤ 2 * κ).trans hr1) (by rw [hP]; exact hb)
    have h6 : deriv (fun s => F (a i + lam * s)) s = lam • deriv F (a i + lam * s) := by
      rw [deriv_comp_mul_left lam (fun x => F (a i + x)) s, deriv_comp_const_add]
    change ‖(s : ℂ)‖ * ‖deriv (fun s => F (a i + lam * s)) s - deriv (C i).frame s‖ ≤ η
    rw [h5, sub_zero, h6, norm_smul, Real.norm_of_nonneg hl.le, ← mul_assoc, mul_comm _ lam,
      Complex.norm_real, Real.norm_eq_abs, add_comm (a i)]
    rw [hn, Complex.norm_real, Real.norm_eq_abs] at h3
    have h7 := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (deriv F (lam * s + a i))
      (deriv P.frame (lam * s + P.puncture i + b))) (mul_nonneg hl.le (abs_nonneg s))
    linarith
  · obtain ⟨b, hb, -, hB⟩ := hsh hz.1
    have hz' : (lam * z : ℂ) ∈ upperHalf := by
      show 0 ≤ (lam * z : ℂ).im
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg hl.le hz.2
    have h3 := hB hz'
    rw [hn] at hb h3
    have h4 := h2 i lam hl z hz.2 (lam * z + P.puncture i + b) (by
      show 0 ≤ (lam * z + P.puncture i + b : ℂ).im
      have : 0 ≤ (lam * z : ℂ).im := hz'
      simpa using this) (hR1 hz.1.1) (hz.1.2.1.trans hr1) (by
        rw [show (lam * z + P.puncture i + b - P.puncture i - lam * z : ℂ) = b by ring,
          Complex.norm_real]
        exact hb)
    have h5 := mul_norm_sub (V := Vec →L[ℝ] Vec) (a := B (a i + lam * z))
      (b := lam⁻¹ • (C i).potential z) (b' := (C i).potential z) hl.le rfl (smul_inv_smul₀ hl.ne' _)
    change ‖z‖ * ‖lam • B (a i + lam * z) - (C i).potential z‖ ≤ η
    rw [← h5, ← mul_assoc, mul_comm _ lam, add_comm (a i : ℂ)]
    have h7 := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (B (lam * z + a i))
      (P.potential (lam * z + P.puncture i + b)) (lam⁻¹ • (C i).potential z))
      (mul_nonneg hl.le (norm_nonneg z))
    linarith

/-- **Far out a problem is near its end.** -/
theorem HasEnd.exists_isNearBy_top {C : EndOperator} (h : P.HasEnd 0 1 C) (hη : 0 < η) :
    ∃ R > 0, IsNearBy (‖·‖) {z | R ≤ ‖z‖} η (C.frame, C.potential) (P.frame, P.potential) := by
  obtain ⟨R, hR, h1, h2⟩ := h.exists_near_top hη
  have hR0 := hR.1
  have hs {s : ℝ} (h : (s : ℂ) ∈ {z : ℂ | R + 1 ≤ ‖z‖}) : R < |s| := by
    have : R + 1 ≤ ‖(s : ℂ)‖ := h
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  refine ⟨R + 1, by positivity, fun s h => (h1 s (hs h).le).2, fun s h => ?_,
    fun z hz => h2 z hz.2 ?_⟩
  · change ‖(s : ℂ)‖ * ‖deriv P.frame s - deriv C.frame s‖ ≤ η
    rw [hR.deriv_frame_eq_zero (hs h), sub_zero, Complex.norm_real]
    exact (h1 s (hs h).le).1
  · have : R + 1 ≤ ‖z‖ := hz.1
    linarith

end DiscProblem

end KnotContact

end
