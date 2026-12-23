/-
Tubes along the plane of projection.
-/
import Canon.Lemmas.Diagram.BlackboardLift
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Lasagna.CableBraid.Model.Tube

/-!
# Ribbon tubes

A link of space whose velocity is nowhere vertical has tubes whose discs are small boxes: the real
part of the coordinate of the disc leads to the right of the link in the plane of projection, the
imaginary part up.  So the parallels at real points lie beside each other in the plane, in a ribbon
along the link, and the vector `I` is the vertical unit vector at each of them.

## Main definitions

* `Knot.besidePoint`: the points of the tube.
* `Knot.Tube.IsRibbon ε T`: `T` is the ribbon tube of width `ε`.

## Main results

* `Knot.eventually_exists_isRibbon`: a ribbon tube of every small width.
-/

open scoped Manifold ContDiff Topology
open Filter Lasagna.CableBraid.Winding

noncomputable section

namespace Knot

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The point beside `L i t` with the displacement `z` in the disc: to the right in the plane of
projection by its real part and up by its imaginary part. -/
def besidePoint (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (p : ℝ × ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  L i p.1 - p.2.re • Diagram.leftNormal (deriv (L i) p.1) + p.2.im • EuclideanSpace.single 2 1

/-- The tube `T` is **the ribbon tube** of width `ε` of the link. -/
def Tube.IsRibbon (ε : ℝ) (T : Tube L) : Prop :=
  0 < ε ∧ ∀ i t z, T i (t, z) = besidePoint L i (t, tubeOffset ε z)

theorem contDiff_besidePoint (i : Fin n) : ContDiff ℝ ∞ (besidePoint L i) :=
  (((L.contDiff i).comp contDiff_fst).sub ((Complex.reCLM.contDiff.comp contDiff_snd).smul
    ((Diagram.contDiff_leftNormal (contDiff_infty_iff_deriv.1 (L.contDiff i)).2).comp
      contDiff_fst))).add ((Complex.imCLM.contDiff.comp contDiff_snd).smul contDiff_const)

/-- The differential at the points of the link. -/
theorem fderiv_besidePoint (i : Fin n) (t a : ℝ) (w : ℂ) :
    fderiv ℝ (besidePoint L i) (t, 0) (a, w) = a • deriv (L i) t -
      w.re • Diagram.leftNormal (deriv (L i) t) + w.im • EuclideanSpace.single 2 1 := by
  have hn := (Diagram.contDiff_leftNormal (contDiff_infty_iff_deriv.1 (L.contDiff i)).2)
  have hline : HasDerivAt (fun s : ℝ => ((t, 0) : ℝ × ℂ) + s • (a, w)) (a, w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a, w)).const_add ((t, 0) : ℝ × ℂ)
  have hd := (((contDiff_besidePoint (L := L) i).differentiable (by simp) (t, 0)).hasFDerivAt)
  have hc := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((t, 0) : ℝ × ℂ) + s • (a, w)) (0 : ℝ)
    (by simpa using hd) hline
  refine hc.unique ?_
  have h1 : HasDerivAt (fun s : ℝ => t + s * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add t
  have hx (g : ℝ → EuclideanSpace ℝ (Fin 3)) (hg : ContDiff ℝ ∞ g) :
      HasDerivAt (fun s : ℝ => g (t + s * a)) (a • deriv g t) 0 := by
    have h := HasDerivAt.scomp (0 : ℝ) ((hg.differentiable (by simp)) (t + 0 * a)).hasDerivAt h1
    rw [zero_mul, add_zero] at h
    exact h
  have hr : HasDerivAt (fun s : ℝ => s * w.re) w.re 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const w.re
  have hi : HasDerivAt (fun s : ℝ => s * w.im) w.im 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const w.im
  have h := ((hx _ (L.contDiff i)).sub (hr.smul (hx _ hn))).add
    (hi.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · simp
  · simp [besidePoint]

theorem contDiff_tubeOffset (ε : ℝ) : ContDiff ℝ ∞ (tubeOffset ε) := by
  have h : tubeOffset ε = fun z => Complex.equivRealProdCLM.symm
      (ε * Real.arctan z.re, ε * Real.arctan (z.im / ε)) := funext fun z => rfl
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_const.mul
    (Real.contDiff_arctan.comp Complex.reCLM.contDiff)).prodMk (contDiff_const.mul
      (Real.contDiff_arctan.comp (Complex.imCLM.contDiff.div_const ε))))

theorem tubeOffset_injective {ε : ℝ} (hε : 0 < ε) : Function.Injective (tubeOffset ε) :=
  fun _ _ h => Complex.ext (Real.arctan_injective (mul_left_cancel₀ hε.ne' (congrArg Complex.re h)))
    ((div_left_inj' hε.ne').1
      (Real.arctan_injective (mul_left_cancel₀ hε.ne' (congrArg Complex.im h))))

/-- The differential of the displacement has no kernel. -/
theorem fderiv_tubeOffset_eq_zero {ε : ℝ} (hε : 0 < ε) {z v : ℂ}
    (h : fderiv ℝ (tubeOffset ε) z v = 0) : v = 0 := by
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hd := ((contDiff_tubeOffset ε).differentiable (by simp) z).hasFDerivAt
  have hc := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => z + s • v) (0 : ℝ)
    (by simpa using hd) hline
  rw [h] at hc
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have h1 : HasDerivAt (fun s : ℝ => ε * Real.arctan (z.re + s * v.re))
      (ε * (1 / (1 + (z.re + 0 * v.re) ^ 2) * v.re)) 0 :=
    ((by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add z.re :
      HasDerivAt (fun s : ℝ => z.re + s * v.re) v.re 0).arctan).const_mul ε
  have h2 : HasDerivAt (fun s : ℝ => ε * Real.arctan ((z.im + s * v.im) / ε))
      (ε * (1 / (1 + ((z.im + 0 * v.im) / ε) ^ 2) * (v.im / ε))) 0 :=
    (((by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add z.im :
      HasDerivAt (fun s : ℝ => z.im + s * v.im) v.im 0).div_const ε).arctan).const_mul ε
  have e1 := hre.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    simp [tubeOffset]))
  have e2 := him.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    simp [tubeOffset]))
  have hpos : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x =>
    (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne'
  refine Complex.ext ?_ ?_
  · simpa [hε.ne', hpos] using e1.symm
  · simpa [hε.ne', hpos] using e2.symm

/-- The box of width `ε` lies in the disc of radius `4 * ε`. -/
theorem norm_tubeOffset_lt {ε : ℝ} (hε : 0 < ε) (z : ℂ) : ‖tubeOffset ε z‖ < 4 * ε := by
  have h : ∀ x : ℝ, |ε * Real.arctan x| < 2 * ε := fun x => by
    rw [abs_mul, abs_of_pos hε, mul_comm]
    refine mul_lt_mul_of_pos_right ((abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x,
      Real.arctan_lt_pi_div_two x⟩).trans_le ?_) hε
    linarith [Real.pi_le_four]
  have h1 := h z.re
  have h2 := h (z.im / ε)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [tubeOffset]
  linarith

/-- **Ribbon tubes exist**, of every small width, along a link whose velocity is nowhere
vertical. -/
theorem eventually_exists_isRibbon (hL : ∀ i t, deriv (L i) t 0 ≠ 0 ∨ deriv (L i) t 1 ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ T : Tube L, T.IsRibbon ε := by
  have hinv : ∀ i t, ∃ f : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (f : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (besidePoint L i) (t, 0) := by
    intro i t
    have hinj : Function.Injective (fderiv ℝ (besidePoint L i) (t, 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      rw [← Prod.mk.eta (p := p), fderiv_besidePoint] at hp
      have h' := fun j => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x j) hp
      have h0 := h' 0
      have h1 := h' 1
      have h2 := h' 2
      simp at h0 h1 h2
      have hd : deriv (L i) t 0 ^ 2 + deriv (L i) t 1 ^ 2 ≠ 0 := by
        rcases hL i t with h | h <;> positivity
      have ha : p.1 = 0 := mul_right_cancel₀ hd (by
        linear_combination deriv (L i) t 0 * h0 + deriv (L i) t 1 * h1)
      have hb : p.2.re = 0 := mul_right_cancel₀ hd (by
        linear_combination deriv (L i) t 1 * h0 - deriv (L i) t 0 * h1)
      rw [ha, zero_mul, zero_add] at h2
      exact Prod.ext ha (Complex.ext hb h2)
    refine ⟨(LinearMap.linearEquivOfInjective
      (fderiv ℝ (besidePoint L i) (t, 0) : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj
      ?_).toContinuousLinearEquiv, ContinuousLinearMap.ext fun p => rfl⟩
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨R, hR, -, T, hT⟩ := Tube.exists_eq_comp_univBall L (besidePoint L) contDiff_besidePoint
    (fun i t z => by simp only [besidePoint, L.periodic i t, Diagram.periodic_deriv_link L i t])
    (fun i t => by simp [besidePoint]) hinv one_pos
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 4 * ε < R :=
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero _) |>.mono_left
      nhdsWithin_le_nhds).eventually (eventually_lt_nhds hR)
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hεR hε
  rw [Set.mem_Ioi] at hε
  set ψ := OpenPartialHomeomorph.univBall (0 : ℂ) R with hψ
  have htarget : ψ.target = Metric.ball 0 R := OpenPartialHomeomorph.univBall_target _ hR
  have hmem : ∀ z, tubeOffset ε z ∈ Metric.ball (0 : ℂ) R := fun z => by
    rw [mem_ball_zero_iff]
    exact (norm_tubeOffset_lt hε z).trans hεR
  have hψw : ∀ z, ψ (ψ.symm (tubeOffset ε z)) = tubeOffset ε z := fun z =>
    ψ.right_inv (htarget ▸ hmem z)
  have hTw : ∀ i t z, T i (t, ψ.symm (tubeOffset ε z)) = besidePoint L i (t, tubeOffset ε z) :=
    fun i t z => by rw [hT, hψw]
  refine ⟨{
    toFun := fun i p => besidePoint L i (p.1, tubeOffset ε p.2)
    contMDiff' := fun i => Tube.contMDiff_of_contDiff ((contDiff_besidePoint i).comp
      (contDiff_fst.prodMk ((contDiff_tubeOffset ε).comp contDiff_snd)))
    periodic' := fun i t z => by rw [← hTw, ← hTw, T.periodic]
    mfderiv_injective' := fun i p => ?_
    injective' := fun i j s t w w' h => ?_
    core' := fun i t => by simp [besidePoint, tubeOffset_zero] }, hε, fun i t z => rfl⟩
  · rw [Tube.mfderiv_eq_fderiv_of_euclidean]
    obtain ⟨t, z⟩ := p
    refine (injective_iff_map_eq_zero _).2 ?_
    show ∀ v : ℝ × ℂ, fderiv ℝ (fun p => besidePoint L i (p.1, tubeOffset ε p.2)) (t, z) v = 0 →
      v = 0
    intro v hv
    set w : ℂ → ℂ := fun z => ψ.symm (tubeOffset ε z) with hwdef
    have hw : HasFDerivAt w (fderiv ℝ w z) z := DifferentiableAt.hasFDerivAt <|
      (((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1) (c := (0 : ℂ)) (r := R)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hmem z))).differentiableAt one_ne_zero).comp z
          ((contDiff_tubeOffset ε).differentiable (by simp) z)
    have hψd : Differentiable ℝ ψ :=
      (OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero
    have hTd : HasFDerivAt (T i) (fderiv ℝ (T i) (t, w z)) (t, w z) := by
      refine DifferentiableAt.hasFDerivAt ?_
      rw [show T i = fun p : ℝ × ℂ => besidePoint L i (p.1, ψ p.2) from funext (hT i)]
      exact ((contDiff_besidePoint i).differentiable (by simp)).comp
        (differentiable_fst.prodMk (hψd.comp differentiable_snd)) _
    have hg : HasFDerivAt (fun p : ℝ × ℂ => (p.1, (w ∘ Prod.snd) p))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((fderiv ℝ w z).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, z) :=
      hasFDerivAt_fst.prodMk (HasFDerivAt.comp (t, z) hw hasFDerivAt_snd)
    have hc := HasFDerivAt.comp (g := T i) (t, z) hTd hg
    rw [show (fun p : ℝ × ℂ => besidePoint L i (p.1, tubeOffset ε p.2)) =
      T i ∘ fun p : ℝ × ℂ => (p.1, (w ∘ Prod.snd) p) from funext fun p => (hTw i p.1 p.2).symm,
      hc.fderiv] at hv
    have h0 := T.mfderiv_injective i (t, w z)
    rw [Tube.mfderiv_eq_fderiv_of_euclidean] at h0
    have h1 := (injective_iff_map_eq_zero (fderiv ℝ (T i) (t, w z))).1 h0 _ hv
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    refine Prod.ext h2 (fderiv_tubeOffset_eq_zero hε (z := z) ?_)
    rw [show tubeOffset ε = ψ ∘ w from funext fun z => (hψw z).symm,
      ((hψd (w z)).hasFDerivAt.comp z hw).fderiv]
    exact (congrArg (fderiv ℝ ψ (w z)) h3).trans (map_zero _)
  · obtain ⟨hij, hw, hk⟩ := T.injective ((hTw i s w).trans (h.trans (hTw j t w').symm))
    exact ⟨hij, tubeOffset_injective hε (by rw [← hψw, hw, hψw]), hk⟩

end Knot

end
