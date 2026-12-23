/-
Zero-framed tubes of two knots in sum position and of their sum that agree on the halves.
-/
import Canon.Knot.SphereConnectedSum
import Canon.Lemmas.Knot.CappedSum
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.Solvable.CappedTube
import Canon.Lemmas.Knot.Solvable.RoundCircleMap
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SumPositionWindow

/-!
# Adapted tubes for a connected sum

Two knots of the 3-sphere are isotopic to knots `L₁`, `L₂` that run along the great circle on the
halves `x₀ ≥ 0` and `x₀ ≤ 0` respectively, so that their other halves form a connected sum `K`.
The three knots get zero-framed tubes: those of `L₁` and `L₂` are one standard tube on the round
halves, and that of `K` agrees with them on the two halves (`Knot.exists_sumTubes`).

Each summand tube is turned away from the round half until some circle-valued map that is the
angle of `x₂ + i x₃` on that half does not wind along its parallel.  The two maps glue along
`x₀ = 0` to one that winds once along the meridian of the sum and not along its parallel, so the
tube of the sum is zero-framed as well.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace SumTubes

/-- A zero-framed tube of a capped knot, standard on the cap, with a circle-valued map that is
round on that side and a lift of it on the boundary torus that is periodic along the parallel. -/
theorem exists_framed_capped_tube (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {s η : ℝ}
    (hs : s = 1 ∨ s = -1) (hη : 0 < η)
    (hcap : ∀ t, -η < s * Real.cos t → k 0 t = !₂[Real.cos t, Real.sin t, 0])
    (hside : ∀ t, s * Real.cos t < 0 → s * (k 0 t) 0 < 0) :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ (T : Tube k.toSphere) (u : C(↥(range (k.toSphere 0))ᶜ, Circle)) (L : C(ℝ × ℝ, ℝ)),
        (∀ t (w : ℂ), -c < s * Real.cos t →
          T 0 (t, w) = SphereTube.tubeMap 0 (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w)) ∧
        (∀ t (w : ℂ), s * Real.cos t < 0 → s * (T 0 (t, w)).1 0 < 0) ∧
        T.IsZeroFramed ∧
        (∀ t θ : ℝ, Circle.exp (L (t, θ)) = u ⟨T 0 (t, Complex.exp (θ * Complex.I)),
          T.apply_notMem_range 0 t (Complex.exp_ne_zero _)⟩) ∧
        (∀ t θ, L (t + 2 * Real.pi, θ) = L (t, θ)) ∧
        (∀ t θ, L (t, θ + 2 * Real.pi) = L (t, θ) + 2 * Real.pi) ∧
        (∀ t θ, 0 ≤ s * Real.cos t → L (t, θ) = θ) ∧
        ∀ x : ↥(range (k.toSphere 0))ᶜ, 0 ≤ s * x.1.1 0 →
          u x = Circle.exp (Complex.arg ⟨x.1.1 2, x.1.1 3⟩) := by
  obtain ⟨c, δ, hc, hc4, hδ, hT⟩ := exists_capped_tube k hη hcap hside
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, ∀ t, Real.cos (t - a₀) = s * Real.cos t := by
    rcases hs with rfl | rfl
    · exact ⟨0, fun t => by simp⟩
    · exact ⟨Real.pi, fun t => by simp⟩
  have ha : s * Real.cos a₀ = 1 := by rw [← ha₀, sub_self, Real.cos_zero]
  -- the region where the knot is the great circle
  set K := k.toSphere with hKdef
  have hKc : Continuous (K 0) := (K.contMDiff 0).continuous
  obtain ⟨m₀, hm₀, hle⟩ := Function.Periodic.exists_pos_forall_le_neg Real.two_pi_pos
    (f := fun t => s * (K 0 t).1 0) (g := fun t => s * Real.cos t) (c := -η)
    (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 4)).continuous.comp
      (continuous_subtype_val.comp hKc)))
    (continuous_const.mul Real.continuous_cos) (fun t => by simp only [K.periodic 0 t])
    (fun t => by simp) fun t ht => by
      rw [hKdef, Link.toSphere_apply, stereoInv_apply_zero]
      have h := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 2 / (‖k 0 t‖ ^ 2 + 1))
        (hside t (lt_of_le_of_lt ht (neg_lt_zero.2 hη)))
      linarith
  have hround : ∀ t, -η < s * Real.cos t →
      (K 0 t).1 = !₂[Real.cos t, Real.sin t, 0, 0] := fun t ht => by
    rw [hKdef, Link.toSphere_apply, hcap t ht, stereoInv_of_norm_eq_one]
    · ext i
      fin_cases i <;> simp
    · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp [Fin.sum_univ_three]
  have hK : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, -min η m₀ < s * y.1 0 →
      (y ∈ range (K 0) ↔ y.1 2 = 0 ∧ y.1 3 = 0) := by
    intro y hy
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht : -η < s * Real.cos t
      · rw [hround t ht]
        simp
      · have := hle t (not_lt.1 ht)
        linarith [min_le_right η m₀]
    · rintro ⟨h2, h3⟩
      set z : ℂ := ⟨y.1 0, y.1 1⟩ with hz
      have hz1 : ‖z‖ = 1 := by
        have h : ‖(y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by simp
        rw [norm_sq_eq_sum_four, h2, h3] at h
        rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
        simp only [hz]
        linarith
      have hcs : Real.cos z.arg = y.1 0 ∧ Real.sin z.arg = y.1 1 := by
        have h1 := Complex.norm_mul_cos_arg z
        have h2 := Complex.norm_mul_sin_arg z
        rw [hz1, one_mul] at h1 h2
        exact ⟨h1, h2⟩
      refine ⟨z.arg, Subtype.ext ?_⟩
      rw [hround z.arg (by rw [hcs.1]; linarith [min_le_left η m₀]), hcs.1, hcs.2]
      ext i
      fin_cases i <;> simp [h2, h3]
  refine ⟨c, δ, hc, hc4, hδ, fun ε hε hεδ => ?_⟩
  obtain ⟨T₀, hstd₀, hside₀⟩ := hT ε hε hεδ
  have hnorm : ∀ θ : ℝ, ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hr : 0 < ε / Real.sqrt 2 := by positivity
  obtain ⟨u, hu⟩ := T₀.exists_circleMap_round (lt_min hη hm₀) hK hr (t₀ := a₀)
    (by rw [ha]; exact one_pos) fun θ => by
      rw [hstd₀ a₀ _ (by rw [ha]; linarith), hnorm]
      norm_num
  obtain ⟨L₀, hL₀⟩ := T₀.exists_torus_lift 0 u
  obtain ⟨a, b, haL, hbL⟩ := T₀.exists_periods_lift 0 u L₀ hL₀
  -- on the round half the map is the angle of the disc coordinate
  have hval : ∀ t θ : ℝ, 0 ≤ s * Real.cos t → Circle.exp (L₀ (t, θ)) = Circle.exp θ := by
    intro t θ ht
    have hmem : 0 ≤ s * (T₀ 0 (t, Complex.exp (θ * Complex.I))).1 0 := by
      rw [hstd₀ t _ (by linarith), tubeMap_apply_zero]
      have := mul_nonneg (inv_nonneg.2 (SphereTube.rho_pos (t, (ε / Real.sqrt
        (1 + ‖Complex.exp (θ * Complex.I)‖ ^ 2)) • Complex.exp (θ * Complex.I))).le) ht
      linarith
    rw [hL₀, hu _ hmem]
    refine Subtype.ext ?_
    rw [Circle.coe_exp, Circle.coe_exp]
    set ρ := SphereTube.rho (t, (ε / Real.sqrt 2) • Complex.exp (θ * Complex.I)) with hρ
    set y := (T₀ 0 (t, Complex.exp (θ * Complex.I))).1
    have hz : (⟨y 2, y 3⟩ : ℂ) =
        ((ρ⁻¹ * (ε / Real.sqrt 2) : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
      have hy : y = SphereTube.tubeFun 0 (t, (ε / Real.sqrt 2) • Complex.exp (θ * Complex.I)) := by
        show (T₀ 0 (t, Complex.exp (θ * Complex.I))).1 = _
        rw [hstd₀ t _ (by linarith), hnorm]
        norm_num
        rfl
      rw [hy]
      apply Complex.ext <;>
        simp [SphereTube.tubeFun_apply_two, SphereTube.tubeFun_apply_three, SphereTube.twist,
          hρ, mul_assoc]
    have harg := Complex.norm_mul_exp_arg_mul_I (Complex.exp (θ * Complex.I))
    rw [hnorm, Complex.ofReal_one, one_mul] at harg
    rw [hz, Complex.arg_real_mul _ (mul_pos (inv_pos.2 (SphereTube.rho_pos _)) hr), harg]
  have hb : (b : ℝ) = 1 := by
    obtain ⟨m, hm⟩ := exists_forall_eq_add_int_mul_two_pi (f := fun θ : ℝ => L₀ (a₀, θ))
      (g := fun θ => θ) (by fun_prop) continuous_id fun θ => hval a₀ θ (by rw [ha]; exact zero_le_one)
    have h1 := hm (0 + 2 * Real.pi)
    have h2 := hm 0
    rw [hbL] at h1
    refine mul_right_cancel₀ Real.two_pi_pos.ne' ?_
    linarith
  -- turn the discs away from the round half
  obtain ⟨θs, hθs, hθsp, hθs1⟩ := exists_staircase hc hc4
  set φ : ℝ → ℝ := fun t => (-a : ℤ) * θs (t - a₀) with hφ
  have hφc : ContDiff ℝ ∞ φ := contDiff_const.mul (hθs.comp (contDiff_id.sub contDiff_const))
  have hφp : ∀ t, φ (t + 2 * Real.pi) = φ t + (-a : ℤ) * (2 * Real.pi) := fun t => by
    simp only [hφ]
    rw [show t + 2 * Real.pi - a₀ = t - a₀ + 2 * Real.pi by ring, hθsp]
    ring
  obtain ⟨T, hTval⟩ := exists_tube_rotate T₀ hφc (-a) hφp
  have hφ1 : ∀ t, -c ≤ s * Real.cos t → Complex.exp (φ t * Complex.I) = 1 := fun t ht => by
    simp only [hφ]
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc, Complex.exp_int_mul,
      hθs1 _ (by rwa [ha₀]), one_zpow]
  have hLs : Continuous fun p : ℝ × ℝ => L₀ (p.1, p.2 + φ p.1) := by
    have := hφc.continuous
    fun_prop
  have hper : ∀ t θ (j : ℤ), L₀ (t, θ + j * (2 * Real.pi)) = L₀ (t, θ) + j * (2 * Real.pi) := by
    intro t θ j
    have hp : Function.Periodic (fun θ => L₀ (t, θ) - θ) (2 * Real.pi) := fun θ => by
      simp only [hbL, hb]
      ring
    have : L₀ (t, θ + j * (2 * Real.pi)) - (θ + j * (2 * Real.pi)) = L₀ (t, θ) - θ :=
      hp.int_mul j θ
    linarith
  have hL1 : ∀ t θ, L₀ (t + 2 * Real.pi, θ + φ (t + 2 * Real.pi)) = L₀ (t, θ + φ t) := by
    intro t θ
    rw [hφp, ← add_assoc, haL, hper]
    push_cast
    ring
  have hLexp : ∀ t θ, Circle.exp (L₀ (t, θ + φ t)) = u ⟨T 0 (t, Complex.exp (θ * Complex.I)),
      T.apply_notMem_range 0 t (Complex.exp_ne_zero _)⟩ := fun t θ => by
    rw [hL₀]
    refine congrArg u (Subtype.ext ?_)
    show T₀ 0 (t, Complex.exp ((θ + φ t : ℝ) * Complex.I)) =
      T 0 (t, Complex.exp (θ * Complex.I))
    rw [hTval, ← Complex.exp_add]
    push_cast
    ring_nf
  -- the normalisation of the lift on the round half
  set J : Set (ℝ × ℝ) := Icc (a₀ - Real.pi / 2) (a₀ + Real.pi / 2) ×ˢ univ with hJ
  have : PreconnectedSpace J := Subtype.preconnectedSpace
    (isPreconnected_Icc.prod isPreconnected_univ)
  have : Nonempty J := ⟨⟨(a₀, 0), ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    trivial⟩⟩⟩
  have hJcos : ∀ p ∈ J, 0 ≤ s * Real.cos p.1 := fun p hp => by
    rw [← ha₀]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  obtain ⟨m, hm⟩ := exists_forall_eq_add_int_mul_two_pi
    (f := fun p : J => L₀ (p.1.1, p.1.2 + φ p.1.1)) (g := fun p : J => p.1.2)
    (hLs.comp continuous_subtype_val) (by fun_prop) fun p => by
      rw [hval _ _ (hJcos _ p.2), Circle.exp_add]
      refine mul_eq_left.2 (Subtype.ext ?_)
      rw [Circle.coe_exp, Circle.coe_one, hφ1 _ (by linarith [hJcos _ p.2])]
  let L : C(ℝ × ℝ, ℝ) := ⟨fun p => L₀ (p.1, p.2 + φ p.1) - m * (2 * Real.pi), hLs.sub continuous_const⟩
  have hLlift : ∀ t θ : ℝ, Circle.exp (L (t, θ)) = u ⟨T 0 (t, Complex.exp (θ * Complex.I)),
      T.apply_notMem_range 0 t (Complex.exp_ne_zero _)⟩ := fun t θ => by
    rw [← hLexp]
    show Circle.exp (L₀ (t, θ + φ t) - m * (2 * Real.pi)) = _
    rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
  have hLp : ∀ t θ, L (t + 2 * Real.pi, θ) = L (t, θ) := fun t θ => by
    show L₀ (t + 2 * Real.pi, θ + φ (t + 2 * Real.pi)) - m * (2 * Real.pi) =
      L₀ (t, θ + φ t) - m * (2 * Real.pi)
    rw [hL1]
  have hLq : ∀ t θ, L (t, θ + 2 * Real.pi) = L (t, θ) + 2 * Real.pi := fun t θ => by
    show L₀ _ - _ = L₀ _ - _ + _
    rw [show θ + 2 * Real.pi + φ t = θ + φ t + 2 * Real.pi by ring, hbL, hb]
    ring
  refine ⟨T, u, L, fun t w ht => ?_, fun t w ht => ?_, ?_, hLlift, hLp, hLq, fun t θ ht => ?_,
    hu⟩
  · rw [hTval, hφ1 t ht.le, one_mul, hstd₀ t w ht]
  · rw [hTval]
    exact hside₀ t _ ht
  · refine T.isZeroFramed_of_lift u L hLlift ?_ ?_
    · simpa using hLp 0 0
    · have := hLq 0 0
      rw [zero_add] at this
      linarith [Real.pi_pos]
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, t - a₀ = toIocMod Real.two_pi_pos (-Real.pi) (t - a₀) +
        j * (2 * Real.pi) :=
      ⟨toIocDiv Real.two_pi_pos (-Real.pi) (t - a₀), by
        rw [← zsmul_eq_mul, toIocMod_add_toIocDiv_zsmul]⟩
    have hmem := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (t - a₀)
    generalize toIocMod Real.two_pi_pos (-Real.pi) (t - a₀) = t' at hj hmem
    have hcos : 0 ≤ Real.cos t' := by
      rw [← Real.cos_add_int_mul_two_pi t' j, ← hj, ha₀]
      exact ht
    have hJt : (a₀ + t', θ) ∈ J := by
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · by_contra h
        have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -t') (by linarith) (by linarith [hmem.1])
        rw [Real.cos_neg] at this
        linarith
      · by_contra h
        have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := t') (by linarith) (by linarith [hmem.2])
        linarith
    have hp : Function.Periodic (fun t => L (t, θ)) (2 * Real.pi) := fun t => hLp t θ
    have h1 : L (t, θ) = L (a₀ + t', θ) := by
      have := hp.int_mul j (a₀ + t')
      rwa [show a₀ + t' + j * (2 * Real.pi) = t by linarith] at this
    rw [h1]
    show L₀ (a₀ + t', θ + φ (a₀ + t')) - m * (2 * Real.pi) = θ
    have h2 : L₀ (a₀ + t', θ + φ (a₀ + t')) = θ + m * (2 * Real.pi) := hm ⟨_, hJt⟩
    rw [h2]
    ring

/-- Two tubes that are one standard tube around the points `cos t = 0` and keep to their sides of
`x₀ = 0` elsewhere glue to a tube of the knot made of the two halves. -/
theorem exists_sum_tube {K L₁ L₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T₁ : Tube L₁) (T₂ : Tube L₂) {ε c : ℝ} (hc : 0 < c)
    (hK₁ : ∀ t, Real.cos t ≤ 0 → K 0 t = L₁ 0 t) (hK₂ : ∀ t, 0 ≤ Real.cos t → K 0 t = L₂ 0 t)
    (hstd₁ : ∀ t (w : ℂ), -c < Real.cos t →
      T₁ 0 (t, w) = SphereTube.tubeMap 0 (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w))
    (hstd₂ : ∀ t (w : ℂ), Real.cos t < c →
      T₂ 0 (t, w) = SphereTube.tubeMap 0 (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w))
    (hside₁ : ∀ t (w : ℂ), Real.cos t < 0 → (T₁ 0 (t, w)).1 0 < 0)
    (hside₂ : ∀ t (w : ℂ), 0 < Real.cos t → 0 < (T₂ 0 (t, w)).1 0) :
    ∃ T : Tube K, (∀ t (w : ℂ), Real.cos t ≤ 0 → T 0 (t, w) = T₁ 0 (t, w)) ∧
      ∀ t (w : ℂ), 0 ≤ Real.cos t → T 0 (t, w) = T₂ 0 (t, w) := by
  set F : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    if Real.cos p.1 ≤ 0 then T₁ 0 p else T₂ 0 p with hF
  have hF₁ : ∀ t w, Real.cos t < c → F (t, w) = T₁ 0 (t, w) := fun t w ht => by
    simp only [hF]
    split_ifs with h
    · rfl
    · rw [hstd₂ t w ht, hstd₁ t w (by linarith)]
  have hF₂ : ∀ t w, -c < Real.cos t → F (t, w) = T₂ 0 (t, w) := fun t w ht => by
    simp only [hF]
    split_ifs with h
    · rw [hstd₁ t w ht, hstd₂ t w (by linarith)]
    · rfl
  have hFn : ∀ t w, Real.cos t ≤ 0 → (F (t, w)).1 0 ≤ 0 := fun t w ht => by
    rw [hF₁ t w (by linarith)]
    rcases ht.lt_or_eq with h | h
    · exact (hside₁ t w h).le
    · rw [hstd₁ t w (by linarith), tubeMap_apply_zero, h, mul_zero]
  have hev : ∀ p : ℝ × ℂ, F =ᶠ[𝓝 p] T₁ 0 ∨ F =ᶠ[𝓝 p] T₂ 0 := fun p => by
    rcases lt_or_ge (Real.cos p.1) c with h | h
    · left
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℂ => Real.cos q.1)
        continuous_const).mem_nhds h] with q hq
      exact hF₁ q.1 q.2 hq
    · right
      filter_upwards [(isOpen_lt continuous_const
        (by fun_prop : Continuous fun q : ℝ × ℂ => Real.cos q.1)).mem_nhds
          (show -c < Real.cos p.1 by linarith)] with q hq
      exact hF₂ q.1 q.2 hq
  refine ⟨{ toFun := fun _ => F
            contMDiff' := fun _ p => ?_
            periodic' := fun _ t w => ?_
            mfderiv_injective' := fun _ p => ?_
            injective' := fun i j x y w w' h => ?_
            core' := fun i t => ?_ },
    fun t w ht => hF₁ t w (by linarith), fun t w ht => hF₂ t w (by linarith)⟩
  · rcases hev p with h | h
    · exact (T₁.contMDiff 0 p).congr_of_eventuallyEq h
    · exact (T₂.contMDiff 0 p).congr_of_eventuallyEq h
  · simp only [hF, Real.cos_add_two_pi, T₁.periodic, T₂.periodic]
  · rcases hev p with h | h
    · rw [h.mfderiv_eq]
      exact T₁.mfderiv_injective 0 p
    · rw [h.mfderiv_eq]
      exact T₂.mfderiv_injective 0 p
  · refine ⟨Subsingleton.elim i j, ?_⟩
    rcases le_or_gt (Real.cos x) 0 with hx | hx <;> rcases le_or_gt (Real.cos y) 0 with hy | hy
    · rw [hF₁ x w (by linarith), hF₁ y w' (by linarith)] at h
      exact (T₁.injective h).2
    · exfalso
      have h1 := hFn x w hx
      rw [h, hF₂ y w' (by linarith)] at h1
      linarith [hside₂ y w' hy]
    · exfalso
      have h1 := hFn y w' hy
      rw [← h, hF₂ x w (by linarith)] at h1
      linarith [hside₂ x w hx]
    · rw [hF₂ x w (by linarith), hF₂ y w' (by linarith)] at h
      exact (T₂.injective h).2
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    rcases le_or_gt (Real.cos t) 0 with h | h
    · rw [hF₁ t 0 (by linarith), T₁.core, hK₁ t h]
    · rw [hF₂ t 0 (by linarith), T₂.core, hK₂ t h.le]

/-- A tube that follows two tubes with round circle-valued maps on the two halves is
zero-framed. -/
theorem isZeroFramed_sum_tube {K L₁ L₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Tube K} {T₁ : Tube L₁} {T₂ : Tube L₂}
    (hK₁ : ∀ t, Real.cos t ≤ 0 → K 0 t = L₁ 0 t) (hK₂ : ∀ t, 0 ≤ Real.cos t → K 0 t = L₂ 0 t)
    (hT₁ : ∀ t (w : ℂ), Real.cos t ≤ 0 → T 0 (t, w) = T₁ 0 (t, w))
    (hT₂ : ∀ t (w : ℂ), 0 ≤ Real.cos t → T 0 (t, w) = T₂ 0 (t, w))
    (hpos₁ : ∀ t, 0 < Real.cos t → 0 < (L₁ 0 t).1 0)
    (hneg₂ : ∀ t, Real.cos t < 0 → (L₂ 0 t).1 0 < 0)
    (hle₁ : ∀ t (w : ℂ), Real.cos t ≤ 0 → (T₁ 0 (t, w)).1 0 ≤ 0)
    (hge₂ : ∀ t (w : ℂ), 0 ≤ Real.cos t → 0 ≤ (T₂ 0 (t, w)).1 0)
    {u₁ : C(↥(range (L₁ 0))ᶜ, Circle)} {u₂ : C(↥(range (L₂ 0))ᶜ, Circle)}
    (hu₁ : ∀ x : ↥(range (L₁ 0))ᶜ, 0 ≤ x.1.1 0 →
      u₁ x = Circle.exp (Complex.arg ⟨x.1.1 2, x.1.1 3⟩))
    (hu₂ : ∀ x : ↥(range (L₂ 0))ᶜ, x.1.1 0 ≤ 0 →
      u₂ x = Circle.exp (Complex.arg ⟨x.1.1 2, x.1.1 3⟩))
    {F₁ F₂ : C(ℝ × ℝ, ℝ)}
    (hF₁ : ∀ t θ : ℝ, Circle.exp (F₁ (t, θ)) = u₁ ⟨T₁ 0 (t, Complex.exp (θ * Complex.I)),
      T₁.apply_notMem_range 0 t (Complex.exp_ne_zero _)⟩)
    (hF₂ : ∀ t θ : ℝ, Circle.exp (F₂ (t, θ)) = u₂ ⟨T₂ 0 (t, Complex.exp (θ * Complex.I)),
      T₂.apply_notMem_range 0 t (Complex.exp_ne_zero _)⟩)
    (hagree : ∀ t θ, Real.cos t = 0 → F₁ (t, θ) = F₂ (t, θ))
    (hper : ∀ θ, F₂ (2 * Real.pi, θ) = F₂ (0, θ)) (hmer : F₂ (0, 2 * Real.pi) ≠ F₂ (0, 0)) :
    T.IsZeroFramed := by
  classical
  let U : ∀ {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      C(↥(range (L 0))ᶜ, Circle) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Circle :=
    fun {L} u y => if h : y ∈ (range (L 0))ᶜ then u ⟨y, h⟩ else 1
  have hU : ∀ {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
      (u : C(↥(range (L 0))ᶜ, Circle)), ContinuousOn (U u) (range (L 0))ᶜ := fun {L} u => by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : (range (L 0))ᶜ.domRestrict (U u) = u := funext fun p => dif_pos p.2
    rw [h1]
    exact u.continuous
  have hm₁ : ∀ x ∈ (range (K 0))ᶜ, x.1 0 ≤ 0 → x ∈ (range (L₁ 0))ᶜ := by
    rintro x hx hx0 ⟨t, rfl⟩
    rcases le_or_gt (Real.cos t) 0 with h | h
    · exact hx ⟨t, hK₁ t h⟩
    · linarith [hpos₁ t h]
  have hm₂ : ∀ x ∈ (range (K 0))ᶜ, 0 ≤ x.1 0 → x ∈ (range (L₂ 0))ᶜ := by
    rintro x hx hx0 ⟨t, rfl⟩
    rcases le_or_gt 0 (Real.cos t) with h | h
    · exact hx ⟨t, hK₂ t h⟩
    · linarith [hneg₂ t h]
  set f : ↥(range (K 0))ᶜ → Circle := fun x =>
    if x.1.1 0 ≤ 0 then U u₁ x.1 else U u₂ x.1 with hf
  have heq : ∀ x : ↥(range (K 0))ᶜ, 0 ≤ x.1.1 0 → f x = U u₂ x.1 := fun x hx => by
    simp only [hf]
    split_ifs with h
    · simp only [U, dif_pos (hm₁ x.1 x.2 h), dif_pos (hm₂ x.1 x.2 hx)]
      rw [hu₁ _ hx, hu₂ _ h]
    · rfl
  have hf₁ : ContinuousOn f {x | x.1.1 0 ≤ 0} :=
    ((hU u₁).comp continuous_subtype_val.continuousOn fun x hx => hm₁ x.1 x.2 hx).congr fun x hx => if_pos hx
  have hf₂ : ContinuousOn f {x | 0 ≤ x.1.1 0} :=
    ((hU u₂).comp continuous_subtype_val.continuousOn fun x hx => hm₂ x.1 x.2 hx).congr fun x hx => heq x hx
  have hfc : Continuous f := by
    rw [continuousOn_univ.symm]
    refine (hf₁.union_of_isClosed hf₂ (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le continuous_const (by fun_prop))).mono fun x _ => ?_
    exact le_total (x.1.1 0) 0
  let F : C(ℝ × ℝ, ℝ) := ⟨fun p => if Real.cos p.1 ≤ 0 then F₁ p else F₂ p,
    Continuous.if_le F₁.continuous F₂.continuous (by fun_prop) continuous_const
      fun p hp => hagree p.1 p.2 hp⟩
  refine T.isZeroFramed_of_lift ⟨f, hfc⟩ F (fun t θ => ?_) ?_ ?_
  · show Circle.exp (if Real.cos t ≤ 0 then F₁ (t, θ) else F₂ (t, θ)) = f _
    split_ifs with h
    · have hx : (T 0 (t, Complex.exp (θ * Complex.I))).1 0 ≤ 0 := by
        rw [hT₁ t _ h]; exact hle₁ t _ h
      have hx' := hm₁ _ (T.apply_notMem_range 0 t (Complex.exp_ne_zero _)) hx
      simp only [hf, if_pos hx, U, dif_pos hx', hF₁]
      exact congrArg u₁ (Subtype.ext (hT₁ t _ h).symm)
    · have h' : 0 ≤ Real.cos t := (not_le.1 h).le
      have hx : 0 ≤ (T 0 (t, Complex.exp (θ * Complex.I))).1 0 := by
        rw [hT₂ t _ h']; exact hge₂ t _ h'
      have hx' := hm₂ _ (T.apply_notMem_range 0 t (Complex.exp_ne_zero _)) hx
      rw [heq _ hx]
      simp only [U, dif_pos hx', hF₂]
      exact congrArg u₂ (Subtype.ext (hT₂ t _ h').symm)
  · show (if Real.cos (2 * Real.pi) ≤ 0 then _ else _) = if Real.cos 0 ≤ 0 then _ else _
    rw [if_neg (by simp), if_neg (by simp)]
    exact hper 0
  · show (if Real.cos 0 ≤ 0 then _ else _) ≠ if Real.cos 0 ≤ 0 then _ else _
    rw [if_neg (by simp), if_neg (by simp)]
    exact hmer

end SumTubes

open SumTubes

/-- **Adapted zero-framed tubes for a connected sum.**  Knots isotopic to two given knots of the
3-sphere and a connected sum of them have zero-framed tubes that are one standard tube on the
round halves and agree on the halves of the sum. -/
theorem exists_sumTubes (K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (K L₁ L₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      K₁.IsotopicB L₁ ∧ K₂.IsotopicB L₂ ∧ IsSphereConnectedSum K₁ K₂ K ∧
      ∃ (T : Tube K) (T₁ : Tube L₁) (T₂ : Tube L₂) (ε c : ℝ),
        0 < ε ∧ ε < 1 ∧ 0 < c ∧ c < 1 ∧
        T.IsZeroFramed ∧ T₁.IsZeroFramed ∧ T₂.IsZeroFramed ∧
        (∀ t (w : ℂ), -c < Real.cos t →
          T₁ 0 (t, w) = SphereTube.tubeMap 0 (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w)) ∧
        (∀ t (w : ℂ), Real.cos t < c →
          T₂ 0 (t, w) = SphereTube.tubeMap 0 (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w)) ∧
        (∀ t (w : ℂ), Real.cos t ≤ 0 → T 0 (t, w) = T₁ 0 (t, w)) ∧
        (∀ t (w : ℂ), 0 ≤ Real.cos t → T 0 (t, w) = T₂ 0 (t, w)) ∧
        (∀ t (w : ℂ), Real.cos t < 0 → (T₁ 0 (t, w)).1 0 < 0) ∧
        ∀ t (w : ℂ), 0 < Real.cos t → 0 < (T₂ 0 (t, w)).1 0 := by
  -- knots of `ℝ³` in sum position
  obtain ⟨g₁, hg₁⟩ := K₁.exists_isotopic_toSphere
  obtain ⟨g₂, hg₂⟩ := K₂.exists_isotopic_toSphere
  obtain ⟨k₁, hk₁, h₁⟩ := exists_isotopic_isRightCapped g₁
  obtain ⟨k₂', hk₂', h₂'⟩ := exists_isotopic_isRightCapped g₂
  obtain ⟨k₂, hk₂, h₂⟩ := exists_isotopic_isLeftCapped k₂' h₂'
  obtain ⟨k, -, hsum⟩ := exists_isSumPosition_of_capped k₁ k₂ h₁ h₂
  have hL₁ : K₁.IsotopicB k₁.toSphere := hg₁.trans (Link.IsotopicB.toSphere hk₁.symm)
  have hL₂ : K₂.IsotopicB k₂.toSphere :=
    hg₂.trans (Link.IsotopicB.toSphere (hk₂.trans hk₂').symm)
  obtain ⟨c₁, hc₁, hcap₁, hrest₁⟩ := h₁
  obtain ⟨c₂, hc₂, hcap₂, hrest₂⟩ := h₂
  obtain ⟨d₁, δ₁, hd₁, hd₁', hδ₁, H₁⟩ := exists_framed_capped_tube k₁ (s := 1) (η := -c₁)
    (Or.inl rfl) (neg_pos.2 hc₁) (fun t ht => hcap₁ t (by linarith))
    fun t ht => by linarith [hrest₁ t (by linarith)]
  obtain ⟨d₂, δ₂, hd₂, hd₂', hδ₂, H₂⟩ := exists_framed_capped_tube k₂ (s := -1) (η := c₂)
    (Or.inr rfl) hc₂ (fun t ht => hcap₂ t (by linarith))
    fun t ht => by linarith [hrest₂ t (by linarith)]
  set ε := min (min δ₁ δ₂) (1 / 2) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨T₁, u₁, F₁, hstd₁, hside₁, hz₁, hF₁, hp₁, -, hr₁, hu₁⟩ :=
    H₁ ε hε ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨T₂, u₂, F₂, hstd₂, hside₂, hz₂, hF₂, hp₂, hq₂, hr₂, hu₂⟩ :=
    H₂ ε hε ((min_le_left _ _).trans (min_le_right _ _))
  set c := min d₁ d₂ with hcdef
  have hc : 0 < c := lt_min hd₁ hd₂
  have hK₁ : ∀ t, Real.cos t ≤ 0 → k.toSphere 0 t = k₁.toSphere 0 t := fun t ht =>
    congrArg stereoInv (hsum.2.2.2 t ht)
  have hK₂ : ∀ t, 0 ≤ Real.cos t → k.toSphere 0 t = k₂.toSphere 0 t := fun t ht =>
    congrArg stereoInv (hsum.2.2.1 t ht)
  have hs₁ : ∀ t (w : ℂ), -c < Real.cos t →
      T₁ 0 (t, w) = SphereTube.tubeMap 0 (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w) :=
    fun t w ht => hstd₁ t w (by linarith [min_le_left d₁ d₂])
  have hs₂ : ∀ t (w : ℂ), Real.cos t < c →
      T₂ 0 (t, w) = SphereTube.tubeMap 0 (t, (ε / Real.sqrt (1 + ‖w‖ ^ 2)) • w) :=
    fun t w ht => hstd₂ t w (by linarith [min_le_right d₁ d₂])
  have hn₁ : ∀ t (w : ℂ), Real.cos t < 0 → (T₁ 0 (t, w)).1 0 < 0 := fun t w ht => by
    linarith [hside₁ t w (by linarith)]
  have hn₂ : ∀ t (w : ℂ), 0 < Real.cos t → 0 < (T₂ 0 (t, w)).1 0 := fun t w ht => by
    linarith [hside₂ t w (by linarith)]
  obtain ⟨T, hT₁, hT₂⟩ := exists_sum_tube T₁ T₂ hc hK₁ hK₂ hs₁ hs₂ hn₁ hn₂
  refine ⟨k.toSphere, k₁.toSphere, k₂.toSphere, hL₁, hL₂,
    ⟨k₁, k₂, k, hL₁, hL₂, Link.IsotopicB.refl _, IsConnectedSum.of_isSumPosition hsum⟩,
    T, T₁, T₂, ε, c, hε, (min_le_right _ _).trans_lt (by norm_num), hc,
    (min_le_left _ _).trans_lt (by linarith), ?_, hz₁, hz₂, hs₁, hs₂, hT₁, hT₂, hn₁, hn₂⟩
  have hround : ∀ t (w : ℂ), (SphereTube.tubeMap 0 (t, w)).1 0 =
      (SphereTube.rho (t, w))⁻¹ * Real.cos t := tubeMap_apply_zero
  refine isZeroFramed_sum_tube hK₁ hK₂ hT₁ hT₂ (fun t ht => ?_) (fun t ht => ?_)
    (fun t w ht => ?_) (fun t w ht => ?_) (fun x hx => hu₁ x (by linarith))
    (fun x hx => hu₂ x (by linarith)) hF₁ hF₂ (fun t θ ht => ?_) (fun θ => ?_) ?_
  · rw [← T₁.core, hs₁ t 0 (by linarith), hround]
    exact mul_pos (inv_pos.2 (SphereTube.rho_pos _)) ht
  · rw [← T₂.core, hs₂ t 0 (by linarith), hround]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (SphereTube.rho_pos _)) ht
  · rcases ht.lt_or_eq with h | h
    · exact (hn₁ t w h).le
    · rw [hs₁ t w (by linarith), hround, h, mul_zero]
  · rcases ht.lt_or_eq with h | h
    · exact (hn₂ t w h).le
    · rw [hs₂ t w (by linarith), hround, ← h, mul_zero]
  · rw [hr₁ t θ (by simp [ht]), hr₂ t θ (by simp [ht])]
  · simpa using hp₂ 0 θ
  · have := hq₂ 0 0
    rw [zero_add] at this
    linarith [Real.pi_pos]

end Knot
