/-
The angle of the phase at a point near a zero of the combing.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CircleTurns
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StartSetPath

/-!
# The angle of the phase at one point

A framing is turned at a point of a surface by a loop of unit quaternions, and the phases at the
normal of the surface have an angle along this loop. The angle returns to its start if the turned
framings have the same planes as framings whose first vector is never a sum of a normal vector and a
multiple of one tangent vector.

## Main results

* `FurtherProofs.KuperbergFramed.phase_eq_zero_iff`: the zeros of the phase.
* `FurtherProofs.KuperbergFramed.angle_eq_of_path`: the angle returns to its start.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion ComplexConjugate

namespace FurtherProofs.KuperbergFramed

/-- A continuous family of unit quaternions that act trivially is constant. -/
theorem eq_one_of_rotor_eq_one {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {q : X → ℍ[ℝ]} (hq : ContinuousOn q s) (hq1 : ∀ x ∈ s, Quaternion.normSq (q x) = 1)
    (hr : ∀ x ∈ s, rotor (q x) = 1) {x y : X} (hx : x ∈ s) (hy : y ∈ s) (h : q x = 1) :
    q y = 1 := by
  have h1 := hs.constant_of_mapsTo ((finite_singleton (-1 : ℍ[ℝ])).insert 1).isDiscrete hq
    (fun z hz => eq_one_or_of_rotor_eq_one (hq1 z hz) (hr z hz)) hy hx
  exact h1.trans h

/-- An angle returns to its start if its direction is, up to a constant one, the product of two
loops in the slit plane. -/
theorem angle_eq_of_slitPlane {θ : unitInterval → ℝ} (hθ : Continuous θ) {a b : unitInterval → ℂ}
    (ha : Continuous a) (hb : Continuous b) (ha' : ∀ t, a t ∈ Complex.slitPlane)
    (hb' : ∀ t, b t ∈ Complex.slitPlane) {z : ℂ}
    (e : ∀ t, ∃ c : ℝ, 0 < c ∧ a t * b t = c * (z * Complex.exp (θ t * Complex.I)))
    (ha1 : a 1 = a 0) (hb1 : b 1 = b 0) : θ 1 = θ 0 := by
  have hω : Continuous fun t => (a t).arg + (b t).arg - θ t :=
    ((continuous_iff_continuousAt.2 fun t => (Complex.continuousAt_arg (ha' t)).comp
      ha.continuousAt).add (continuous_iff_continuousAt.2 fun t =>
        (Complex.continuousAt_arg (hb' t)).comp hb.continuousAt)).sub hθ
  have h1 (t) : ((Circle.exp ((a t).arg + (b t).arg - θ t) : Circle) : ℂ) = z / ‖z‖ := by
    obtain ⟨c, hc, h⟩ := e t
    have h2 := congrArg norm h
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hc.le] at h2
    have h3 : ‖a t‖ * ‖b t‖ ≠ 0 := mul_ne_zero
      (norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero (ha' t)))
      (norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero (hb' t)))
    have h4 : ‖z‖ ≠ 0 := fun h => h3 (by rw [h2, h, mul_zero])
    have h5 : ((Circle.exp ((a t).arg + (b t).arg - θ t) : Circle) : ℂ) *
        Complex.exp (θ t * Complex.I) =
          Complex.exp ((a t).arg * Complex.I) * Complex.exp ((b t).arg * Complex.I) := by
      rw [Circle.coe_exp, ← Complex.exp_add, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 h4)]
    refine mul_right_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne')
      (Complex.exp_ne_zero (θ t * Complex.I))) ?_
    have h6 : (‖a t‖ * ‖b t‖ : ℂ) = c * ‖z‖ := by exact_mod_cast h2
    calc _ = (‖a t‖ * ‖b t‖ : ℂ) * (((Circle.exp ((a t).arg + (b t).arg - θ t) : Circle) : ℂ) *
          Complex.exp (θ t * Complex.I)) := by rw [h6]; ring
      _ = (‖a t‖ * Complex.exp ((a t).arg * Complex.I)) *
          (‖b t‖ * Complex.exp ((b t).arg * Complex.I)) := by rw [h5]; ring
      _ = _ := by
        rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I, h]
        ring
  have h2 := Circle.isCoveringMap_exp.const_of_comp hω
    (fun t t' => Circle.ext ((h1 t).trans (h1 t').symm)) 1 0
  rw [ha1, hb1] at h2
  linarith

section Point

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {p : M} {q : ℍ[ℝ]} {σ : ℝ}

/-- The coordinates of a differential vanish in all frames at once. -/
theorem gradVec_ne_zero_iff : gradVec F h p ≠ 0 ↔ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0 := by
  refine not_congr ⟨fun h0 => ContinuousLinearMap.ext fun v => ?_, fun h0 => ?_⟩
  · rw [mfderiv_eq_sum_frameGradient F h p v]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← gradVec_apply, h0]
    exact mul_zero ((F p).symm v i)
  · ext i
    rw [gradVec_apply, frameGradient, h0]
    rfl

/-- **The zeros of the phase** at the normal are those of the combings of the framing and of the
turned framing. -/
theorem phase_eq_zero_iff (hσ : σ = 1 ∨ σ = -1) (hq : Quaternion.normSq q = 1)
    (hG : ∀ v, G p v = F p (rotor q v)) (hN : gradVec F h p ≠ 0) :
    phase q (-σ • unitNormal F h p) = 0 ↔ unitNormal F h p 0 = σ ∨ unitNormal G h p 0 = σ := by
  have h1 : inner ℝ (unitNormal F h p) (rotor q (EuclideanSpace.single 0 1)) =
      unitNormal G h p 0 := by
    rw [real_inner_comm, inner_rotor_left hq, ← unitNormal_of_rotor hq hG,
      EuclideanSpace.inner_single_left]
    simp
  have h2 := norm_sq_three (unitNormal F h p)
  rw [norm_unitNormal hN] at h2
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h3 (x : ℝ) : 1 + -σ * x = 0 ↔ x = σ :=
    ⟨fun h => by linear_combination -σ * h - x * hσ2, fun h => by rw [h]; linear_combination -hσ2⟩
  rw [← Complex.normSq_eq_zero, normSq_phase (by
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination hσ2 - σ * σ * h2), hq, inner_smul_left, h1, mul_eq_zero]
  exact or_congr (h3 _) (h3 _)

/-- If the first vector is not in the plane of the normal and of a tangent vector of the surface,
then the number of this tangent vector is not real. -/
theorem im_turnVector_ne_zero (hN : gradVec F h p ≠ 0) {v : TangentSpace (𝓡 3) p} (hv : v ≠ 0)
    (hv0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p v = 0) (hrad : ∀ a b : ℝ,
      a • gradVec F h p + b • ((F p).symm v : VecThree) ≠ EuclideanSpace.single 0 1) :
    (turnVector F h p v).im ≠ 0 := by
  intro hD
  set V : VecThree := (F p).symm v with hV
  set n : VecThree := gradVec F h p with hn
  have h1 : V 0 * n 0 + V 1 * n 1 + V 2 * n 2 = 0 := by
    have := (mfderiv_eq_sum_frameGradient F h p v).symm.trans hv0
    rwa [Fin.sum_univ_three] at this
  replace hD : V 1 * n 2 - V 2 * n 1 = 0 := hD
  have h2 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 ≠ 0 := by
    rw [← norm_sq_three]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hN)
  have h3 : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 ≠ 0 := by
    rw [← norm_sq_three]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 fun h => hv ((F p).symm.map_eq_zero_iff.1 h))
  refine hrad (n 0 / (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) (V 0 / (V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2)) ?_
  ext i
  fin_cases i
  · simp
    field_simp
    linear_combination (2 * V 0 * n 0 - (V 0 * n 0 + V 1 * n 1 + V 2 * n 2)) * h1 -
      (V 1 * n 2 - V 2 * n 1) * hD
  · simp
    field_simp
    linear_combination (n 1 * V 0 + V 1 * n 0) * h1 + (V 0 * n 2 - n 0 * V 2) * hD
  · simp
    field_simp
    linear_combination (n 2 * V 0 + V 2 * n 0) * h1 - (V 0 * n 1 - n 0 * V 1) * hD

/-- A change of a framing which keeps the plane of the last two vectors and its side keeps the
number of a tangent vector off a half line. -/
theorem mem_slitPlane_of_plane {T : EndThree} (hT : 0 < T.det) {c : ℝ} (hc : 0 < c)
    (hTc : ∀ w, T w 0 = c * w 0) (hG : ∀ w, G p w = F p (T w)) {v : TangentSpace (𝓡 3) p}
    (hv0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p v = 0) (hN : gradVec G h p ≠ 0) {s : ℝ}
    (hs : 0 < s * (turnVector F h p v).im) :
    -(s * Complex.I) * turnVector G h p v ∈ Complex.slitPlane := by
  set x : VecThree := (G p).symm v with hx
  have hy : (F p).symm v = T x := by
    rw [LinearEquiv.symm_apply_eq, ← hG, LinearEquiv.apply_symm_apply]
  have hTx : T x = x 0 • T (EuclideanSpace.single 0 1) + x 1 • T (EuclideanSpace.single 1 1) +
      x 2 • T (EuclideanSpace.single 2 1) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  have hgrad (i) : frameGradient G h p i = T (EuclideanSpace.single i 1) 0 * frameGradient F h p 0 +
      T (EuclideanSpace.single i 1) 1 * frameGradient F h p 1 +
        T (EuclideanSpace.single i 1) 2 * frameGradient F h p 2 := by
    rw [frameGradient, hG, mfderiv_eq_sum_frameGradient F, Fin.sum_univ_three,
      LinearEquiv.symm_apply_apply]
  have h1 : x 0 * frameGradient G h p 0 + x 1 * frameGradient G h p 1 +
      x 2 * frameGradient G h p 2 = 0 := by
    have := (mfderiv_eq_sum_frameGradient G h p v).symm.trans hv0
    rwa [Fin.sum_univ_three] at this
  rw [Complex.mem_slitPlane_iff]
  have hre : (-(s * Complex.I) * turnVector G h p v).re = s * (turnVector G h p v).im := by simp
  have him : (-(s * Complex.I) * turnVector G h p v).im = -(s * (turnVector G h p v).re) := by simp
  rw [hre, him]
  refine or_iff_not_imp_right.2 fun h2 => ?_
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hx0 : x 0 = 0 := by
    rw [not_not, neg_eq_zero] at h2
    refine (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hs0)).resolve_right ?_
    rw [← norm_gradVec]
    exact norm_ne_zero_iff.2 hN
  have hdet := hT
  rw [det_eq_basis_det, Module.Basis.det_apply, Matrix.det_fin_three] at hdet
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hTc] at hdet
  simp only [hTc] at hgrad
  have hF1 : (turnVector F h p v).im = T x 1 * frameGradient F h p 2 -
      T x 2 * frameGradient F h p 1 := by
    rw [← hy]
    rfl
  have hG1 : (turnVector G h p v).im = x 1 * frameGradient G h p 2 -
      x 2 * frameGradient G h p 1 := rfl
  rw [hTx, hx0] at hF1
  rw [hF1] at hs
  rw [hG1]
  simp [hgrad, hx0] at h1 hdet hs ⊢
  generalize T (EuclideanSpace.single 1 1) = t₁, T (EuclideanSpace.single 2 1) = t₂ at *
  generalize frameGradient F h p 1 = n₁, frameGradient F h p 2 = n₂ at *
  have h3 : 0 < t₁ 1 * t₂ 2 - t₂ 1 * t₁ 2 := by
    refine pos_of_mul_pos_right ?_ hc.le
    linarith
  have h4 : 0 < x 1 ^ 2 + x 2 ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h => ?_
    have h5 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h6 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    simp [h5, h6] at hs
  refine pos_of_mul_pos_left (b := (x 1 * t₁ 1 + x 2 * t₂ 1) ^ 2 + (x 1 * t₁ 2 + x 2 * t₂ 2) ^ 2) ?_
    (by positivity)
  have h5 := mul_pos (mul_pos h3 h4) hs
  refine h5.trans_eq ?_
  linear_combination (-s) * ((x 1 * t₁ 1 + x 2 * t₂ 1) * (t₂ 1 * x 1 - t₁ 1 * x 2) +
    (x 1 * t₁ 2 + x 2 * t₂ 2) * (t₂ 2 * x 1 - t₁ 2 * x 2)) * h1

/-- The number of a tangent vector depends continuously on the frame. -/
theorem continuous_turnVector {X : Type*} [TopologicalSpace X]
    {K : X → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {k : X → EndThree} (hk : Continuous k)
    (hdet : ∀ x, 0 < (k x).det) (hK : ∀ x w, K x p w = F p (k x w)) (v : TangentSpace (𝓡 3) p) :
    Continuous fun x => turnVector (K x) h p v := by
  have h1 (x) : ((K x p).symm v : VecThree) = Ring.inverse (k x) ((F p).symm v) := by
    have h2 : (F p).symm v = k x ((K x p).symm v) := by
      rw [LinearEquiv.symm_apply_eq, ← hK, LinearEquiv.apply_symm_apply]
    rw [h2]
    exact (ringInverse_apply (isUnit_of_det_pos (hdet x)) _).symm
  have h2 (i : Fin 3) : Continuous fun x => ((K x p).symm v : VecThree) i := by
    simp only [h1]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((continuous_ringInverse hk hdet).clm_apply continuous_const)
  have h3 (i : Fin 3) : Continuous fun x => frameGradient (K x) h p i := by
    have h4 (x) : frameGradient (K x) h p i =
        ∑ j, k x (EuclideanSpace.single i 1) j * frameGradient F h p j := by
      rw [frameGradient, hK, mfderiv_eq_sum_frameGradient F, LinearEquiv.symm_apply_apply]
    simp only [h4]
    exact continuous_finsetSum _ fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      (hk.clm_apply continuous_const)).mul continuous_const
  exact continuous_complex_mk ((h2 0).mul (continuous_finsetSum _ fun i _ => (h3 i).pow 2).sqrt)
    (((h2 1).mul (h3 2)).sub ((h2 2).mul (h3 1)))

/-- **The angle of the phase returns to its start** if the framings on the way have the same planes
as framings whose first vector is never in the plane of the normal and one tangent vector of the
surface. -/
theorem angle_eq_of_path (hσ : σ = 1 ∨ σ = -1) {q : unitInterval → ℍ[ℝ]} (hq : Continuous q)
    (hq1 : ∀ t, Quaternion.normSq (q t) = 1) (hq0 : q 0 = 1) (hq' : q 1 = 1)
    {K G : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hG : ∀ t w, G t p w = F p (rotor (q t) w)) {k T : unitInterval → EndThree} (hk : Continuous k)
    (hkdet : ∀ t, 0 < (k t).det) (hK : ∀ t w, K t p w = F p (k t w)) (hT : ∀ t, 0 < (T t).det)
    (hTc : ∀ t, ∃ c : ℝ, 0 < c ∧ ∀ w, T t w 0 = c * w 0) (hGK : ∀ t w, G t p w = K t p (T t w))
    {v : TangentSpace (𝓡 3) p} (hv : v ≠ 0) (hv0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p v = 0)
    (hN : gradVec F h p ≠ 0) (hrad : ∀ (t) (a b : ℝ),
      a • gradVec (K t) h p + b • ((K t p).symm v : VecThree) ≠ EuclideanSpace.single 0 1)
    (hu : ∀ t, 0 < (phase (q t) (σ • unitNormal F h p)).re)
    (hne : ∀ t, phase (q t) (-σ • unitNormal F h p) ≠ 0) {θ : unitInterval → ℝ} (hθ : Continuous θ)
    (e : ∀ t, phase (q t) (-σ • unitNormal F h p) =
      ‖phase (q t) (-σ • unitNormal F h p)‖ * Complex.exp (θ t * Complex.I)) : θ 1 = θ 0 := by
  have hNK (t) : gradVec (K t) h p ≠ 0 := gradVec_ne_zero_iff.2 (gradVec_ne_zero_iff.1 hN)
  have hNG (t) : gradVec (G t) h p ≠ 0 := gradVec_ne_zero_iff.2 (gradVec_ne_zero_iff.1 hN)
  have hD (t) := im_turnVector_ne_zero (hNK t) hv hv0 (hrad t)
  have hDc : Continuous fun t => (turnVector (K t) h p v).im :=
    Complex.continuous_im.comp (continuous_turnVector hk hkdet hK v)
  have hs (t) : 0 < (turnVector (K 0) h p v).im * (turnVector (K t) h p v).im := by
    have h1 : ContinuousOn (fun t => (turnVector (K 0) h p v).im * (turnVector (K t) h p v).im)
        univ := (continuous_const.mul hDc).continuousOn
    by_contra h2
    obtain ⟨t', -, h3⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ 0) h1
      ⟨not_lt.1 h2, mul_self_nonneg _⟩
    exact mul_ne_zero (hD 0) (hD t') h3
  set s := (turnVector (K 0) h p v).im
  have hdet (t) : 0 < (rotor (q t)).det := by
    rw [det_rotor, hq1]
    norm_num
  have hw : Continuous fun t => -(s * Complex.I) * turnVector (G t) h p v :=
    continuous_const.mul (continuous_turnVector (continuous_rotor.comp hq) hdet hG v)
  have hws (t) : -(s * Complex.I) * turnVector (G t) h p v ∈ Complex.slitPlane := by
    obtain ⟨c, hc, h1⟩ := hTc t
    exact mem_slitPlane_of_plane (hT t) hc h1 (hGK t) hv0 (hNG t) (hs t)
  have hw1 : turnVector (G 1) h p v = turnVector (G 0) h p v := by
    have : G 1 p = G 0 p := LinearEquiv.ext fun w => by rw [hG, hG, hq0, hq']
    simp only [turnVector, frameGradient, this]
  have hphase (m : VecThree) : Continuous fun t => phase (q t) m :=
    continuous_phase.comp (hq.prodMk continuous_const)
  have hn := norm_sq_three (unitNormal F h p)
  rw [norm_unitNormal hN] at hn
  have hκ : 0 < 1 - unitNormal F h p 0 ^ 2 := by
    have h1 := hne 0
    have h2 := hu 0
    rw [hq0, phase_one] at h1 h2
    rw [Complex.ofReal_ne_zero] at h1
    rw [Complex.ofReal_re] at h2
    refine lt_of_le_of_ne (by nlinarith) fun h3 => ?_
    simp only [PiLp.smul_apply, smul_eq_mul] at h1 h2
    rcases hσ with rfl | rfl
    · exact mul_ne_zero h1 h2.ne' (by linear_combination -h3)
    · exact mul_ne_zero h1 h2.ne' (by linear_combination -h3)
  set N := unitNormal F h p with hNdef
  have hrel (t) := turnVector_of_rotor (hq1 t) (hG t) hN hv0
  have key (t) (x y a z : ℂ) (h1 : a * (1 - N 0 ^ 2 : ℝ) = x * conj y * z) (h2 : y ≠ 0)
      (h3 : x ≠ 0) (h4 : x = ‖x‖ * Complex.exp (θ t * Complex.I)) :
      ∃ c : ℝ, 0 < c ∧ a * y = c * (z * Complex.exp (θ t * Complex.I)) := by
    refine ⟨Complex.normSq y * ‖x‖ / (1 - N 0 ^ 2), div_pos (mul_pos (Complex.normSq_pos.2 h2)
      (norm_pos_iff.2 h3)) hκ, ?_⟩
    have h5 : ((Complex.normSq y * ‖x‖ / (1 - N 0 ^ 2) : ℝ) : ℂ) * (1 - N 0 ^ 2 : ℝ) =
        conj y * y * ‖x‖ := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hκ.ne', Complex.ofReal_mul,
        Complex.normSq_eq_conj_mul_self]
    refine mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hκ.ne') ?_
    linear_combination y * h1 + conj y * y * z * h4 - z * Complex.exp (θ t * Complex.I) * h5
  rcases hσ with rfl | rfl
  · rw [one_smul] at hu
    simp only [neg_smul, one_smul] at hne e
    refine angle_eq_of_slitPlane hθ hw (hphase N) hws (fun t => .inl (hu t))
      (z := -(s * Complex.I) * turnVector F h p v) (fun t => ?_) (by rw [hw1]) (by rw [hq0, hq'])
    refine key t (phase (q t) (-N)) _ _ _ ?_ (fun h => ?_) (hne t) (e t)
    · linear_combination s * Complex.I * hrel t
    · have := hu t
      simp [h] at this
  · simp only [neg_smul, one_smul, neg_neg] at hne e hu
    refine angle_eq_of_slitPlane hθ (Complex.continuous_conj.comp hw) (hphase (-N)) (fun t => ?_)
      (fun t => .inl (hu t)) (z := conj (-(s * Complex.I) * turnVector F h p v)) (fun t => ?_)
      (by simp only [Function.comp_apply, hw1]) (by rw [hq0, hq'])
    · simpa [Complex.mem_slitPlane_iff] using hws t
    · refine key t (phase (q t) N) _ _ _ ?_ (fun h => ?_) (hne t) (e t)
      · have := congrArg conj (hrel t)
        simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, Function.comp_apply] at this ⊢
        linear_combination -conj (-(s * Complex.I) : ℂ) * this
      · have := hu t
        simp [h] at this

end Point

end FurtherProofs.KuperbergFramed
