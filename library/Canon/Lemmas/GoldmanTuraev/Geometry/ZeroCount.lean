/-
Zeros of a map of a rectangle to the plane, counted by the turning of its boundary.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Topology.CircleHasTurns
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Data.Sign.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Counting zeros in a rectangle

Let a map of a rectangle to the plane have finitely many zeros, all of them in the interior and
with invertible derivatives.  Divided by the product of its linearisations it has no zero, so it
has a continuous logarithm; hence the angle of its values grows along the boundary by `2π` times
the sum of the signs of the determinants at the zeros.

## Main definitions and results

* `GoldmanTuraev.IsAngleOn θ f s`: `θ` is a continuous angle of the plane curve `f` on `s`.
* `GoldmanTuraev.exists_isAngleOn`, `GoldmanTuraev.IsAngleOn.sub_eq_sub`: angles exist on
  intervals, and their change over an interval does not depend on the choice.
* `GoldmanTuraev.boundary_angle_eq_sum_sign`: the count of the zeros.
-/

open Set Filter Topology
open scoped Real
open Diagram (planeDet)

noncomputable section

namespace GoldmanTuraev

/-- The plane read as the complex numbers. -/
abbrev planeComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- The function `θ` is a continuous angle of the plane curve `f` on the set `s`. -/
def IsAngleOn (θ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : Set ℝ) : Prop :=
  ContinuousOn θ s ∧ ∀ t ∈ s, f t = ‖f t‖ • !₂[Real.cos (θ t), Real.sin (θ t)]

/-- An angle read in the complex plane. -/
theorem eq_norm_smul_iff (x : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    x = ‖x‖ • !₂[Real.cos φ, Real.sin φ] ↔
      planeComplex x = ‖planeComplex x‖ * (Circle.exp φ : ℂ) := by
  have h : planeComplex (‖x‖ • (!₂[Real.cos φ, Real.sin φ] : EuclideanSpace ℝ (Fin 2))) =
      ‖planeComplex x‖ * (Circle.exp φ : ℂ) := by
    rw [LinearIsometryEquiv.map_smul, LinearIsometryEquiv.norm_map, Complex.real_smul,
      Circle.coe_exp, Complex.exp_mul_I, Complex.orthonormalBasisOneI_repr_symm_apply]
    simp
  rw [← h]
  exact planeComplex.injective.eq_iff.symm

/-- An angle composed with a change of parameter is an angle. -/
theorem IsAngleOn.comp {θ : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (h : IsAngleOn θ f s) {g : ℝ → ℝ} {s' : Set ℝ} (hg : ContinuousOn g s') (hm : MapsTo g s' s) :
    IsAngleOn (fun t => θ (g t)) (fun t => f (g t)) s' :=
  ⟨h.1.comp hg hm, fun _ ht => h.2 _ (hm ht)⟩

/-- Angles of a curve without zeros change alike over an interval. -/
theorem IsAngleOn.sub_eq_sub {θ θ' : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, f t ≠ 0) (h : IsAngleOn θ f (Icc a b))
    (h' : IsAngleOn θ' f (Icc a b)) : θ b - θ a = θ' b - θ' a := by
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨m, hm⟩ := Circle.exists_lift_sub_const (X := Icc a b)
    h.1.domRestrict h'.1.domRestrict fun t => by
      have h1 := (eq_norm_smul_iff _ _).1 (h.2 t t.2)
      have h2 := (eq_norm_smul_iff _ _).1 (h'.2 t t.2)
      have h0 : (‖planeComplex (f t)‖ : ℂ) ≠ 0 := by
        simpa [-Complex.orthonormalBasisOneI_repr_symm_apply] using hf t t.2
      exact Subtype.ext (mul_left_cancel₀ h0 (h1.symm.trans h2))
  have ha := hm ⟨a, left_mem_Icc.2 hab⟩
  have hb := hm ⟨b, right_mem_Icc.2 hab⟩
  simp only [Set.domRestrict_apply] at ha hb
  linarith

/-- A continuous logarithm gives an angle. -/
theorem isAngleOn_im_of_exp_eq {f : ℝ → EuclideanSpace ℝ (Fin 2)} {X : ℝ → ℂ} {s : Set ℝ}
    (hX : ContinuousOn X s) (h : ∀ t ∈ s, planeComplex (f t) = Complex.exp (X t)) :
    IsAngleOn (fun t => (X t).im) f s := by
  refine ⟨Complex.continuous_im.comp_continuousOn hX, fun t ht => (eq_norm_smul_iff _ _).2 ?_⟩
  rw [h t ht, Complex.norm_exp, Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add,
    Complex.re_add_im]

/-- A curve without zeros on a closed interval has an angle. -/
theorem exists_isAngleOn {f : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ t ∈ Icc a b, f t ≠ 0) :
    ∃ θ, IsAngleOn θ f (Icc a b) := by
  let d : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨planeComplex (f (projIcc a b hab t)),
    (LinearIsometryEquiv.map_eq_zero_iff _).not.2 (h0 _ (projIcc a b hab t).2)⟩,
    (planeComplex.continuous.comp (hf.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc)
        fun t => (projIcc a b hab t).2)).subtype_mk _⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℂ, Complex.exp e₀ = d a := ⟨Complex.log (d a), Complex.exp_log (d a).2⟩
  obtain ⟨W, ⟨-, hW⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts d a e₀
    (Subtype.ext he₀)
  refine ⟨_, isAngleOn_im_of_exp_eq W.continuous.continuousOn fun t ht => ?_⟩
  have := congrArg Subtype.val (congrFun hW t)
  simpa [d, projIcc_of_mem _ ht] using this.symm

/-- The determinant of two vectors in complex coordinates. -/
theorem planeDet_eq_im (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet u v = (starRingEnd ℂ (planeComplex u) * planeComplex v).im := by
  simp [planeDet]
  ring

variable {L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- A linear map scales the determinant of two vectors. -/
theorem planeDet_map (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v w : ℝ × ℝ) :
    planeDet (L v) (L w) = planeDet (L (1, 0)) (L (0, 1)) * (v.1 * w.2 - v.2 * w.1) := by
  have h : ∀ u : ℝ × ℝ, L u = u.1 • L (1, 0) + u.2 • L (0, 1) := fun u => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [h v, h w]
  simp [planeDet]
  ring

/-- A linear map with non-zero determinant has no kernel. -/
theorem map_ne_zero_of_planeDet_ne_zero (hL : planeDet (L (1, 0)) (L (0, 1)) ≠ 0) {v : ℝ × ℝ}
    (hv : v ≠ 0) : L v ≠ 0 := by
  intro h
  have h1 := planeDet_map L v (1, 0)
  have h2 := planeDet_map L v (0, 1)
  simp [h, planeDet] at h1 h2 hL
  exact hv (Prod.ext (h2.resolve_left hL) (h1.resolve_left hL))

/-- The imaginary part of the ratio of two values of a linear map. -/
theorem im_map_div (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v w : ℝ × ℝ) :
    (planeComplex (L w) / planeComplex (L v)).im =
      planeDet (L (1, 0)) (L (0, 1)) * (v.1 * w.2 - v.2 * w.1) /
        Complex.normSq (planeComplex (L v)) := by
  rw [← planeDet_map, planeDet_eq_im, Complex.div_im]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- A linear map turns once around a rectangle about the origin, in the sense of its
determinant. -/
theorem sum_arg_map_div (hL : planeDet (L (1, 0)) (L (0, 1)) ≠ 0) {a b c d : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    Complex.arg (planeComplex (L (b, c)) / planeComplex (L (a, c))) +
        Complex.arg (planeComplex (L (b, d)) / planeComplex (L (b, c))) +
        Complex.arg (planeComplex (L (a, d)) / planeComplex (L (b, d))) +
        Complex.arg (planeComplex (L (a, c)) / planeComplex (L (a, d))) =
      2 * π * ((SignType.sign (planeDet (L (1, 0)) (L (0, 1))) : ℤ) : ℝ) := by
  set D := planeDet (L (1, 0)) (L (0, 1))
  have hne : ∀ v : ℝ × ℝ, v.1 ≠ 0 → planeComplex (L v) ≠ 0 := fun v hv => by
    rw [ne_eq, LinearIsometryEquiv.map_eq_zero_iff]
    exact map_ne_zero_of_planeDet_ne_zero hL fun e => hv (by simp [e])
  set c₁ := planeComplex (L (a, c)) with hc₁
  set c₂ := planeComplex (L (b, c)) with hc₂
  set c₃ := planeComplex (L (b, d)) with hc₃
  set c₄ := planeComplex (L (a, d)) with hc₄
  have n₁ : c₁ ≠ 0 := hne _ ha.ne
  have n₂ : c₂ ≠ 0 := hne _ hb.ne'
  have n₃ : c₃ ≠ 0 := hne _ hb.ne'
  have n₄ : c₄ ≠ 0 := hne _ ha.ne
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Complex.arg (c₂ / c₁) + Complex.arg (c₃ / c₂) + Complex.arg (c₄ / c₃) +
      Complex.arg (c₁ / c₄) = 2 * π * k := by
    have h1 : Complex.exp (Complex.log (c₂ / c₁) + Complex.log (c₃ / c₂) + Complex.log (c₄ / c₃) +
        Complex.log (c₁ / c₄)) = 1 := by
      simp only [Complex.exp_add, Complex.exp_log (div_ne_zero n₂ n₁),
        Complex.exp_log (div_ne_zero n₃ n₂), Complex.exp_log (div_ne_zero n₄ n₃),
        Complex.exp_log (div_ne_zero n₁ n₄)]
      field_simp
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    exact ⟨k, by simpa [Complex.log_im, mul_comm, mul_left_comm] using congrArg Complex.im hk⟩
  -- each of the four arguments lies in the half circle of the sign of `D`
  have key : ∀ v w : ℝ × ℝ, v.1 ≠ 0 → 0 < v.1 * w.2 - v.2 * w.1 →
      (0 < D → 0 < Complex.arg (planeComplex (L w) / planeComplex (L v)) ∧
        Complex.arg (planeComplex (L w) / planeComplex (L v)) < π) ∧
      (D < 0 → -π < Complex.arg (planeComplex (L w) / planeComplex (L v)) ∧
        Complex.arg (planeComplex (L w) / planeComplex (L v)) < 0) := by
    intro v w hv hvw
    have hn := Complex.normSq_pos.2 (hne v hv)
    refine ⟨fun hD => ?_, fun hD => ?_⟩
    · have him : 0 < (planeComplex (L w) / planeComplex (L v)).im := by
        rw [im_map_div]; exact div_pos (mul_pos hD hvw) hn
      exact ⟨(Complex.arg_nonneg_iff.2 him.le).lt_of_ne fun e =>
        him.ne' (Complex.arg_eq_zero_iff.1 e.symm).2, Complex.arg_lt_pi_iff.2 (Or.inr him.ne')⟩
    · have him : (planeComplex (L w) / planeComplex (L v)).im < 0 := by
        rw [im_map_div]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hD hvw) hn
      exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 him⟩
  have k₁ := key (a, c) (b, c) ha.ne (by nlinarith)
  have k₂ := key (b, c) (b, d) hb.ne' (by nlinarith)
  have k₃ := key (b, d) (a, d) hb.ne' (by nlinarith)
  have k₄ := key (a, d) (a, c) ha.ne (by nlinarith)
  simp only [← hc₁, ← hc₂, ← hc₃, ← hc₄] at k₁ k₂ k₃ k₄
  rw [hk]
  congr 2
  rcases hL.lt_or_gt with hD | hD
  · obtain ⟨⟨l₁, u₁⟩, ⟨l₂, u₂⟩, ⟨l₃, u₃⟩, l₄, u₄⟩ :=
      And.intro (k₁.2 hD) (And.intro (k₂.2 hD) (And.intro (k₃.2 hD) (k₄.2 hD)))
    have e₁ : (k : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
    have e₂ : ((-2 : ℤ) : ℝ) < k := by push_cast; nlinarith [Real.pi_pos]
    rw [Int.cast_lt] at e₁ e₂
    simp [sign_neg hD]
    omega
  · obtain ⟨⟨l₁, u₁⟩, ⟨l₂, u₂⟩, ⟨l₃, u₃⟩, l₄, u₄⟩ :=
      And.intro (k₁.1 hD) (And.intro (k₂.1 hD) (And.intro (k₃.1 hD) (k₄.1 hD)))
    have e₁ : (k : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
    have e₂ : ((0 : ℤ) : ℝ) < k := by push_cast; nlinarith [Real.pi_pos]
    rw [Int.cast_lt] at e₁ e₂
    simp [sign_pos hD]
    omega

/-- **Zeros in a rectangle.**  The angle of a map of a rectangle to the plane changes along the
boundary by `2π` times the sum of the signs of the determinants at its zeros. -/
theorem boundary_angle_eq_sum_sign {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hG : ContinuousOn G (Icc a b ×ˢ Icc c d))
    (Z : Finset (ℝ × ℝ)) {G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hZ : ∀ z ∈ Z, z ∈ Ioo a b ×ˢ Ioo c d)
    (hzero : ∀ v ∈ Icc a b ×ˢ Icc c d, G v = 0 ↔ v ∈ Z)
    (hder : ∀ z ∈ Z, HasFDerivAt G (G' z) z)
    (hdet : ∀ z ∈ Z, planeDet (G' z (1, 0)) (G' z (0, 1)) ≠ 0)
    {θb θt θl θr : ℝ → ℝ} (hb : IsAngleOn θb (fun s => G (s, c)) (Icc a b))
    (ht : IsAngleOn θt (fun s => G (s, d)) (Icc a b))
    (hl : IsAngleOn θl (fun t => G (a, t)) (Icc c d))
    (hr : IsAngleOn θr (fun t => G (b, t)) (Icc c d)) :
    (θb b - θb a) + (θr d - θr c) - (θt b - θt a) - (θl d - θl c) =
      2 * π * ((∑ z ∈ Z, (SignType.sign (planeDet (G' z (1, 0)) (G' z (0, 1))) : ℤ) : ℤ) : ℝ) := by
  classical
  set R := Icc a b ×ˢ Icc c d
  let ell : ℝ × ℝ → ℝ × ℝ → ℂ := fun z v => planeComplex (G' z (v - z))
  have hell : ∀ z ∈ Z, ∀ v, v ≠ z → ell z v ≠ 0 := fun z hz v hv =>
    (LinearIsometryEquiv.map_eq_zero_iff _).not.2
      (map_ne_zero_of_planeDet_ne_zero (hdet z hz) (sub_ne_zero.2 hv))
  -- the quotient by the linearisations
  let Q : ℝ × ℝ → ℂ := fun v =>
    if v ∈ Z then (∏ z ∈ Z.erase v, ell z v)⁻¹ else planeComplex (G v) / ∏ z ∈ Z, ell z v
  have hQ0 : ∀ v ∈ R, Q v ≠ 0 := by
    intro v hv
    simp only [Q]
    split_ifs with h
    · exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun z hz =>
        hell z (Finset.mem_of_mem_erase hz) v (Finset.ne_of_mem_erase hz).symm)
    · exact div_ne_zero
        ((LinearIsometryEquiv.map_eq_zero_iff _).not.2 fun e => h ((hzero v hv).1 e))
        (Finset.prod_ne_zero_iff.2 fun z hz => hell z hz v fun e => h (e ▸ hz))
  have hQc : ContinuousOn Q R := by
    intro v hv
    by_cases h : v ∈ Z
    · refine (continuousWithinAt_compl_self.1 ?_).continuousWithinAt
      have hG0 : G v = 0 := (hzero v hv).2 h
      have h1 : Tendsto (fun w => planeComplex (G w) / ell v w) (𝓝[≠] v) (𝓝 1) := by
        obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith
          ((G' v : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
          (LinearMap.ker_eq_bot'.2 fun u hu => by_contra fun hu0 =>
            map_ne_zero_of_planeDet_ne_zero (hdet v h) hu0 hu)
        have hO : (fun w => w - v) =O[𝓝 v] fun w => ell v w :=
          Asymptotics.IsBigO.of_bound K (Eventually.of_forall fun w => by
            simp only [ell, LinearIsometryEquiv.norm_map]
            simpa using hK.le_mul_dist (w - v) 0)
        have ho : (fun w => planeComplex (G w) - ell v w) =o[𝓝 v] fun w => ell v w := by
          refine Asymptotics.IsLittleO.trans_isBigO ?_ hO
          rw [← Asymptotics.isLittleO_norm_left]
          refine (hder v h).isLittleO.norm_left.congr_left fun w => ?_
          simp only [ell]
          rw [← map_sub, LinearIsometryEquiv.norm_map]
          simp [hG0]
        have h2 := (ho.tendsto_div_nhds_zero.mono_left (nhdsWithin_le_nhds (s := {v}ᶜ))).add_const 1
        rw [zero_add] at h2
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        rw [sub_div, div_self (hell v h w hw), sub_add_cancel]
      have h2 : ContinuousAt (fun w => (∏ z ∈ Z.erase v, ell z w)⁻¹) v :=
        ContinuousAt.inv₀ (by fun_prop) (Finset.prod_ne_zero_iff.2 fun z hz =>
          hell z (Finset.mem_of_mem_erase hz) v (Finset.ne_of_mem_erase hz).symm)
      have h3 := h1.mul (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := {v}ᶜ)))
      rw [one_mul] at h3
      have hv' : Q v = (∏ z ∈ Z.erase v, ell z v)⁻¹ := by simp [Q, h]
      rw [ContinuousWithinAt, hv']
      refine h3.congr' ?_
      have hev : ∀ᶠ w in 𝓝 v, ∀ z ∈ Z.erase v, w ≠ z :=
        (Finset.eventually_all _).2 fun z hz => eventually_ne_nhds (Finset.ne_of_mem_erase hz).symm
      filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with w hwv hw
      have hwZ : w ∉ Z := fun hZ' => hw w (Finset.mem_erase.2 ⟨hwv, hZ'⟩) rfl
      simp only [Q, if_neg hwZ]
      rw [← Finset.mul_prod_erase Z (fun z => ell z w) h, div_mul_eq_div_div, div_eq_mul_inv _
        (∏ z ∈ Z.erase v, ell z w)]
    · refine ((planeComplex.continuous.continuousAt.comp_continuousWithinAt (hG v hv)).div
        (g := fun w => ∏ z ∈ Z, ell z w) (Continuous.continuousWithinAt (by fun_prop))
        (Finset.prod_ne_zero_iff.2
          fun z hz => hell z hz v fun e => h (e ▸ hz))).congr_of_eventuallyEq
        ?_ (by simp [Q, h])
      have : ∀ᶠ w in 𝓝 v, w ∉ Z := Z.finite_toSet.isClosed.isOpen_compl.mem_nhds h
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with w hw
      simp [Q, hw]
  -- its logarithm
  let clamp : ℝ × ℝ → ℝ × ℝ := fun v => (projIcc a b hab v.1, projIcc c d hcd v.2)
  have hclamp : Continuous clamp := by fun_prop
  have hclampR : ∀ v, clamp v ∈ R := fun v => ⟨Subtype.coe_prop _, Subtype.coe_prop _⟩
  have hid : ∀ v ∈ R, clamp v = v := fun v hv => by
    simp [clamp, projIcc_of_mem _ hv.1, projIcc_of_mem _ hv.2]
  let q : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun v => ⟨Q (clamp v), hQ0 _ (hclampR v)⟩,
    (hQc.comp_continuous hclamp hclampR).subtype_mk _⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℂ, Complex.exp e₀ = q (a, c) :=
    ⟨Complex.log (q (a, c)), Complex.exp_log (q (a, c)).2⟩
  obtain ⟨W, ⟨-, hW⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts q (a, c) e₀
    (Subtype.ext he₀)
  have hexp : ∀ v ∈ R, Complex.exp (W v) = Q v := fun v hv =>
    (congrArg Subtype.val (congrFun hW v)).trans (congrArg Q (hid v hv))
  -- along a side
  have hside : ∀ p ∈ R, ∀ p' ∈ R, (∀ z ∈ Z, (p - z).1 * (p' - z).2 - (p - z).2 * (p' - z).1 ≠ 0) →
      ∀ θ, IsAngleOn θ (fun t => G (p + t • (p' - p))) (Icc (0 : ℝ) 1) →
        θ 1 - θ 0 = (W p' - W p).im + ∑ z ∈ Z, Complex.arg (ell z p' / ell z p) := by
    intro p hp p' hp' hcross θ hθ
    let γ : ℝ → ℝ × ℝ := fun t => p + t • (p' - p)
    have hγR : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ R := fun t ht' =>
      ((convex_Icc a b).prod (convex_Icc c d)).add_smul_sub_mem hp hp' ht'
    have hell0 : ∀ z ∈ Z, ell z p ≠ 0 := fun z hz => hell z hz p fun e => hcross z hz (by simp [e])
    have hslit : ∀ z ∈ Z, ∀ t : ℝ, ell z (γ t) / ell z p ∈ Complex.slitPlane := by
      intro z hz t
      rcases eq_or_ne t 0 with rfl | h0
      · rw [show γ 0 = p by simp [γ], div_self (hell0 z hz)]
        exact Complex.one_mem_slitPlane
      · refine Or.inr ?_
        show (planeComplex (G' z (γ t - z)) / planeComplex (G' z (p - z))).im ≠ 0
        rw [im_map_div]
        refine div_ne_zero (mul_ne_zero (hdet z hz) ?_) (Complex.normSq_pos.2 (hell0 z hz)).ne'
        have : (p - z).1 * (γ t - z).2 - (p - z).2 * (γ t - z).1 =
            t * ((p - z).1 * (p' - z).2 - (p - z).2 * (p' - z).1) := by
          simp [γ]; ring
        rw [this]
        exact mul_ne_zero h0 (hcross z hz)
    have hγZ : ∀ t, γ t ∉ Z := fun t hZ' => by
      have := Complex.slitPlane_ne_zero (hslit _ hZ' t)
      simp [ell] at this
    let X : ℝ → ℂ := fun t =>
      W (γ t) + ∑ z ∈ Z, (Complex.log (ell z (γ t) / ell z p) + Complex.log (ell z p))
    have hXc : Continuous X := (W.continuous.comp (by fun_prop)).add
      (continuous_finsetSum _ fun z hz => (Continuous.clog (by fun_prop) (hslit z hz)).add
        continuous_const)
    have hXe : ∀ t ∈ Icc (0 : ℝ) 1, planeComplex (G (γ t)) = Complex.exp (X t) := by
      intro t ht'
      simp only [X, Complex.exp_add, Complex.exp_sum, hexp _ (hγR t ht'), Q, if_neg (hγZ t)]
      have hterm : ∀ z ∈ Z, Complex.exp (Complex.log (ell z (γ t) / ell z p)) *
          Complex.exp (Complex.log (ell z p)) = ell z (γ t) := fun z hz => by
        rw [Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz t)),
          Complex.exp_log (hell0 z hz),
          div_mul_cancel₀ _ (hell0 z hz)]
      rw [Finset.prod_congr rfl hterm]
      rw [div_mul_cancel₀]
      exact Finset.prod_ne_zero_iff.2 fun z hz => hell z hz _ fun e => hγZ t (e ▸ hz)
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, G (γ t) ≠ 0 := fun t ht' e =>
      hγZ t ((hzero _ (hγR t ht')).1 e)
    rw [hθ.sub_eq_sub zero_le_one hne (isAngleOn_im_of_exp_eq hXc.continuousOn hXe)]
    simp only [X, show γ 0 = p by simp [γ], show γ 1 = p' by simp [γ], Complex.add_im,
      Complex.im_sum, Complex.sub_im, Complex.log_im, Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero (f := fun z => Complex.arg (ell z p / ell z p)) fun z hz => by
      rw [div_self (hell0 z hz), Complex.arg_one]]
    ring
  -- the four sides
  have hcov : ∀ {p q : ℝ}, p ≤ q → MapsTo (fun t : ℝ => p + t * (q - p)) (Icc 0 1) (Icc p q) :=
    fun {p q} h t ht' => ⟨by nlinarith [ht'.1], by nlinarith [ht'.2]⟩
  have ab := hcov hab
  have cd := hcov hcd
  have ma := left_mem_Icc.2 hab
  have mb := right_mem_Icc.2 hab
  have mc := left_mem_Icc.2 hcd
  have md := right_mem_Icc.2 hcd
  have e₁ := hside (a, c) ⟨ma, mc⟩ (b, c) ⟨mb, mc⟩
    (fun z hz => by obtain ⟨⟨_, _⟩, _, _⟩ := hZ z hz; simp; nlinarith)
    (fun t => θb (a + t * (b - a))) (by
      have := hb.comp (g := fun t => a + t * (b - a)) (by fun_prop) ab
      simpa [Prod.smul_mk] using this)
  have e₂ := hside (b, c) ⟨mb, mc⟩ (b, d) ⟨mb, md⟩
    (fun z hz => by obtain ⟨⟨_, _⟩, _, _⟩ := hZ z hz; simp; nlinarith)
    (fun t => θr (c + t * (d - c))) (by
      have := hr.comp (g := fun t => c + t * (d - c)) (by fun_prop) cd
      simpa [Prod.smul_mk] using this)
  have e₃ := hside (a, d) ⟨ma, md⟩ (b, d) ⟨mb, md⟩
    (fun z hz => by obtain ⟨⟨_, _⟩, _, _⟩ := hZ z hz; simp; nlinarith)
    (fun t => θt (a + t * (b - a))) (by
      have := ht.comp (g := fun t => a + t * (b - a)) (by fun_prop) ab
      simpa [Prod.smul_mk] using this)
  have e₄ := hside (a, c) ⟨ma, mc⟩ (a, d) ⟨ma, md⟩
    (fun z hz => by obtain ⟨⟨_, _⟩, _, _⟩ := hZ z hz; simp; nlinarith)
    (fun t => θl (c + t * (d - c))) (by
      have := hl.comp (g := fun t => c + t * (d - c)) (by fun_prop) cd
      simpa [Prod.smul_mk] using this)
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at e₁ e₂ e₃ e₄
  rw [e₁, e₂, e₃, e₄, Int.cast_sum, Finset.mul_sum]
  -- the linear maps
  have hlin : ∀ z ∈ Z, Complex.arg (ell z (b, c) / ell z (a, c)) +
      Complex.arg (ell z (b, d) / ell z (b, c)) - Complex.arg (ell z (b, d) / ell z (a, d)) -
      Complex.arg (ell z (a, d) / ell z (a, c)) =
      2 * π * ((SignType.sign (planeDet (G' z (1, 0)) (G' z (0, 1))) : ℤ) : ℝ) := by
    intro z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hZ z hz
    have hcr : ∀ v w : ℝ × ℝ, (v - z).1 * (w - z).2 - (v - z).2 * (w - z).1 ≠ 0 →
        Complex.arg (ell z v / ell z w) = -Complex.arg (ell z w / ell z v) := by
      intro v w hvw
      have him : (ell z w / ell z v).im ≠ 0 := by
        show (planeComplex (G' z (w - z)) / planeComplex (G' z (v - z))).im ≠ 0
        rw [im_map_div]
        refine div_ne_zero (mul_ne_zero (hdet z hz) hvw) (Complex.normSq_pos.2 ?_).ne'
        exact hell z hz v fun e => hvw (by simp [e])
      rw [← inv_div, Complex.arg_inv, if_neg fun e => him (Complex.arg_eq_pi_iff.1 e).2]
    rw [← sum_arg_map_div (hdet z hz) (sub_neg.2 h1) (sub_pos.2 h2) (sub_neg.2 h3) (sub_pos.2 h4),
      hcr (b, d) (a, d) (by simp; nlinarith), hcr (a, d) (a, c) (by simp; nlinarith)]
    simp only [ell, sub_neg_eq_add]
    rfl
  rw [← Finset.sum_congr rfl hlin]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Complex.sub_im]
  ring

end GoldmanTuraev

end
