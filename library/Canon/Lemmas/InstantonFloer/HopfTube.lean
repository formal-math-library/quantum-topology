/-
A cylinder function for the Hopf link with an arc which is not constant.
-/
import Canon.Lemmas.InstantonFloer.GreatHopf
import Canon.Lemmas.InstantonFloer.SobolevSections.OrbifoldSmooth
import Canon.Lemmas.InstantonFloer.TubeCylinder

/-!
# A cylinder function beside the Hopf link with an arc

On the fibres of the Hopf fibration the product `z₁ z₂` of the complex coordinates is constant.  It
is a real number that is not negative on the two great circles and the arc of the Hopf link.  So a
tube of fibres with negative real part of `z₁ z₂` misses them, and its cylinder function is defined
on the singular connections of the Hopf link.

## Main results

* `SingularInstanton.IsCylinder.exists_mem_configurationSpace_eq`: a cylinder function has all its
  values on the singular connections.
* `SingularInstanton.exists_isCylinder_hopfTube`: a cylinder function for the Hopf link with an arc
  that is not constant.
-/

open scoped Quaternion ContDiff Manifold RealInnerProductSpace
open Metric MeasureTheory

noncomputable section

namespace SingularInstanton

/-- Connections with given values on a compact set of the complement of the singular set lie in
each configuration space. -/
private theorem exists_mem_configurationSpace_eqOn {U V K : Set ℍ[ℝ]} {G : Gram} {A₀ B : Form}
    (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (hG : ∀ a d, SmoothOn (fun y => G y a d) V)
    (hdet : ∀ x ∈ V, 0 < (G x).det) (hA : ∀ a, SmoothOn (A₀ a) V)
    (hA0 : ∀ a, ∀ x ∈ V, (A₀ a x).re = 0) (hB : ∀ a, SmoothOn (B a) V)
    (hB0 : ∀ a, ∀ x ∈ V, (B a x).re = 0) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ B' ∈ configurationSpace V G A₀, ∀ a, ∀ x ∈ K, B' a x = B a x := by
  classical
  have hK' : IsCompact (({0} : Set ℝ) ×ˢ K) := isCompact_singleton.prod hK
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK' (isOpen_univ.prod hU)
    (Set.prod_mono (Set.subset_univ _) fun x hx => (hV ▸ hKV hx).1)
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    𝓘(ℝ, ℝ × ℍ[ℝ]) hK'.isClosed hKL
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  let ψ : ℝ → ℍ[ℝ] → ℍ[ℝ] := fun t y => if ‖y‖ = 1 then χ (t, y) • imUnit 0 else 0
  have hψ : ψ ∈ testFunctions V := by
    refine ⟨fun p hp => ContDiffAt.contDiffWithinAt ?_, fun t y => ?_, L ∩ {p | ‖p.2‖ = 1}, ?_,
      fun p hp => hV ▸ ⟨(hLU hp.1).2, mem_sphere_zero_iff_norm.2 hp.2⟩, fun t y hty => ?_⟩
    · refine ((hχ.contDiffAt.comp p (contDiffAt_radial hp)).smul
        (contDiffAt_const (c := imUnit 0))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_snd_ne_zero.mem_nhds hp] with q hq
      exact if_pos (norm_inv_norm_smul hq)
    · dsimp only [ψ]
      split_ifs
      · rw [Quaternion.re_smul, re_imUnit, smul_zero]
      · rfl
    · exact hL.inter_right (isClosed_eq continuous_snd.norm continuous_const)
    · dsimp only [ψ]
      split_ifs with h
      · rw [h0 _ fun h1 => hty ⟨h1, h⟩, zero_smul]
      · rfl
  let g (a : Fin 3) (x : ℍ[ℝ]) : ℍ[ℝ] := if x ∈ V then B a x - A₀ a x else 0
  have hg (a) : SmoothOn (g a) V := ((hB a).sub (hA a)).congr fun x hx => if_pos hx
  have hg0 (a) (x) : (g a x).re = 0 := by
    dsimp only [g]
    split_ifs with hx
    · rw [Quaternion.re_sub, hB0 a x hx, hA0 a x hx, sub_zero]
    · rfl
  have hw (a) : (fun t x => ⟪imUnit 0, ψ t x⟫ • g a x) ∈ testFunctions V :=
    map_mem_testFunctions (F := fun _ x y => ⟪imUnit 0, y⟫ • g a x)
      (fun hp hψ => (contDiffAt_const.inner ℝ hψ).smul ((hg a).contDiffAt_cylinder hU hV _ hp))
      (fun _ _ => by rw [inner_zero_right, zero_smul])
      (fun _ x _ _ => by rw [Quaternion.re_smul, hg0, smul_zero]) hψ
  refine ⟨A₀ + fun a x => ⟪imUnit 0, ψ 0 x⟫ • g a x, ?_, fun a x hx => ?_⟩
  · rw [configurationSpace, Set.mem_ofPred_eq, add_sub_cancel_left]
    exact isOrbifoldSmooth_of_mem_testPairs hU hV hG hdet hA
      (φ := fun t => (0, fun a x => ⟪imUnit 0, ψ t x⟫ • g a x)) ⟨zero_mem_testFunctions, hw⟩ 0
  · have h2 : ψ 0 x = imUnit 0 := by
      have h3 := h1.self_of_nhdsSet (0, x) ⟨rfl, hx⟩
      dsimp only [ψ]
      rw [if_pos (mem_sphere_zero_iff_norm.1 (hV ▸ hKV hx).2), h3, one_smul]
    simp only [Pi.add_apply]
    rw [h2, real_inner_self_eq_norm_sq, norm_imUnit, one_pow, one_smul]
    exact (congrArg (_ + ·) (if_pos (hKV hx))).trans (add_sub_cancel _ _)

/-- **A cylinder function has all its values on the singular connections**: those are any smooth
connections near the curves. -/
theorem IsCylinder.exists_mem_configurationSpace_eq {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram} {A₀ B : Form} {l : ℕ}
    {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} {h : (Fin l → ℍ[ℝ]) → ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : IsCylinder Γ.complement q h μ)
    (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀) (hB : ∀ a, SmoothOn (B a) Γ.complement)
    (hB0 : ∀ a, ∀ x ∈ Γ.complement, (B a x).re = 0) :
    ∃ B' ∈ configurationSpace Γ.complement G A₀,
      cylinderFunctional q h μ B' = cylinderFunctional q h μ B := by
  let K := ⋃ j, (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2) ''
    (Set.Icc 0 (2 * Real.pi) ×ˢ closedBall 0 1)
  have hK : IsCompact K := isCompact_iUnion fun j =>
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image (hq.1 j).continuous
  have hKV : K ⊆ Γ.complement := by
    refine Set.iUnion_subset fun j => ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hq.2.2.1 j p.1 p.2 (mem_closedBall_zero_iff.1 hp.2)).1
  obtain ⟨B', hB', h1⟩ := exists_mem_configurationSpace_eqOn Γ.isClosed_singularSet.isOpen_compl
    Γ.complement_eq_inter (GaugeAnalysis.InstantonChain.smoothOn_of_isOrbifoldMetric hG)
    (fun x hx => (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hx).det_pos) hA.1 hA.2.1
    hB hB0 hK hKV
  refine ⟨B', hB', cylinderFunctional_congr (V := K) ⟨hq.1, hq.2.1, fun j τ y hy =>
    ⟨Set.mem_iUnion_of_mem j ?_, (hq.2.2.1 j τ y hy).2⟩, hq.2.2.2⟩ h1⟩
  obtain ⟨t, ht, h2⟩ := (hq.2.1 j y).exists_mem_Ico₀ Real.two_pi_pos τ
  exact ⟨(t, y), ⟨Set.Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 hy⟩, h2.symm⟩

/-- A unit quaternion on which the real part of `z₁ z₂` is negative lies in the complement of the
two great circles and the arc. -/
theorem mem_complement_greatHopf_of_re_neg {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : (hopfFn x).re < 0) :
    x ∈ greatHopf.complement := by
  refine ⟨hx, ?_⟩
  rintro (h1 | ⟨s, hs, rfl⟩)
  · rw [(exists_eq_greatHopf_link_iff hx).1 h1, Complex.zero_re] at h
    exact h.false
  · have h2 := greatArc_angle_mem hs
    have h3 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [h2.1, Real.pi_pos], h2.2⟩
    have h4 := Real.sin_nonneg_of_mem_Icc ⟨h2.1, by linarith [h2.2, Real.pi_pos]⟩
    have h5 : (hopfFn (toQuaternion (greatHopf.arcCoe s))).re =
        Real.cos (Real.pi / 2 * s) * Real.sin (Real.pi / 2 * s) - 0 * 0 := rfl
    rw [h5] at h
    linarith [mul_nonneg h3 h4]

/-- A tube of great circles on which the real part of `z₁ z₂` is negative. -/
def hopfTube (j : Fin 1) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℍ[ℝ] :=
  tubeCurve j τ (!₂[-2, 0] + y)

/-- On the tube of great circles the real part of `z₁ z₂` is a positive multiple of the first
coordinate of the disc. -/
theorem re_hopfFn_tubeCurve (j : Fin 1) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (hopfFn (tubeCurve j τ y)).re = (‖tubeBase y‖⁻¹) ^ 2 * y 0 := by
  have h1 : coordOne (tubeBase y * (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0)) =
      ⟨Real.cos τ, Real.sin τ⟩ := by
    rw [tubeBase_mul_circle]
    rfl
  have h2 : coordTwo (tubeBase y * (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0)) =
      ⟨y 0 * Real.cos τ + y 1 * Real.sin τ, y 1 * Real.cos τ - y 0 * Real.sin τ⟩ := by
    rw [tubeBase_mul_circle]
    rfl
  rw [hopfFn, tubeCurve, map_smul, map_smul, h1, h2, smul_mul_smul_comm, Complex.smul_re,
    Complex.mul_re, smul_eq_mul]
  linear_combination ‖tubeBase y‖⁻¹ ^ 2 * y 0 * Real.cos_sq_add_sin_sq τ

/-- **A cylinder function beside the Hopf link with an arc**: it takes the value `cos 2πc` at the
connection `c θ`. -/
theorem exists_isCylinder_hopfTube : ∃ μ : EuclideanSpace ℝ (Fin 2) → ℝ,
    IsCylinder greatHopf.complement hopfTube (fun w => (w 0).re) μ ∧ ∀ c : ℝ,
      cylinderFunctional hopfTube (fun w => (w 0).re) μ (fun b _ => c • imUnit b) =
        Real.cos (c * (2 * Real.pi)) := by
  obtain ⟨μ, h1, h2, h3, -, h4, h5, h6, h7, h8, h9⟩ := exists_isCylinder_tube
  have hd (j : Fin 1) : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => hopfTube j p.1 p.2) =
      fun p => (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => tubeCurve j p.1 p.2) ((0, !₂[-2, 0]) + p) :=
    funext fun p => by simp [hopfTube]
  refine ⟨μ, ⟨fun j => ?_, fun j y => h2 j _, fun j τ y hy => ⟨?_, ?_⟩,
    fun j j' y _ => by rw [Subsingleton.elim j j'], h4, h5, h6, h7, h8, h9⟩, fun c => ?_⟩
  · rw [hd]
    exact (h1 j).comp (contDiff_const.add contDiff_id)
  · refine mem_complement_greatHopf_of_re_neg (norm_tubeCurve j τ _) ?_
    rw [hopfTube, re_hopfFn_tubeCurve]
    have h10 : ‖y 0‖ ≤ ‖y‖ := PiLp.norm_apply_le y 0
    refine mul_neg_of_pos_of_neg (pow_pos (inv_pos.2 (norm_pos_iff.2 (tubeBase_ne_zero _))) 2) ?_
    have h11 := (le_abs_self (y 0)).trans (h10.trans hy)
    simp
    linarith
  · have h10 : fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => hopfTube j p.1 p.2) (τ, y) =
        fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => tubeCurve j p.1 p.2)
          ((0, !₂[-2, 0]) + (τ, y)) := by
      rw [hd]
      exact fderiv_comp_add_left (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => tubeCurve j p.1 p.2)
        (0, !₂[-2, 0])
    rw [h10]
    exact injective_fderiv_tubeCurve j _
  · have h10 : ∫ y, μ (y - !₂[-2, 0]) = 1 := (integral_sub_right_eq_self μ _).trans h9
    rw [← cylinderFunctional_tube h10 c]
    refine (integral_congr_ae (.of_forall fun y => ?_)).trans
      (integral_add_left_eq_self _ !₂[-2, 0])
    dsimp only
    rw [add_sub_cancel_left]
    rfl

end SingularInstanton
