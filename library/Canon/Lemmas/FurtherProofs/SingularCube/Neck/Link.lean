/-
The odd neck meets a surface in a link.
-/
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.Manifold.EquationSystem.Exists
import Canon.Lemmas.Manifold.EquationSystem.Pull
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Point

/-!
# The odd neck and a surface

A surface in the line times a solid torus consists of the core and of a surface in the ball at the
end of the tongue.  The odd neck meets it in two fibres and in curves in one small ball.

## Main results

* `FurtherProofs.SingularCube.IsNeckMap.apply_mem_iff`: the link.
* `FurtherProofs.SingularCube.IsNeckMap.isConformalAt_comp`: the neck near the poles.
* `FurtherProofs.SingularCube.IsNeckMap.isEquationSystem`: local equations of the link.
-/

open Function Manifold Metric Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The points of the neck near the ball. -/
def neckBall (K ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ × (Circle × ℂ) :=
  (x 0, tonguePoint ε !₂[x 1, (9 - ‖x‖ ^ 2) / K, x 2])

/-- The last two coordinates as a complex number. -/
private def planeMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm ∘L ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))

/-- The poles of the sphere are its points over zero. -/
private theorem abs_eq_one_iff (n : S2) : |n.1 0| = 1 ↔ planeMap n.1 = 0 := by
  have h1 : n.1 0 ^ 2 + n.1 1 ^ 2 + n.1 2 ^ 2 = 1 := by
    have := mem_sphere_zero_iff_norm.1 n.2
    rwa [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs] at this
  have h2 : planeMap n.1 = 0 ↔ n.1 1 = 0 ∧ n.1 2 = 0 := Complex.ext_iff
  rw [← pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, sq_abs, h2]
  constructor
  · intro h3
    constructor <;> nlinarith [sq_nonneg (n.1 1), sq_nonneg (n.1 2)]
  · rintro ⟨h3, h4⟩
    rw [h3, h4] at h1
    linarith

/-- The plane is tangent to the sphere at the poles. -/
private theorem surjective_planeMap {u : Circle × S2} (h : planeMap u.2.1 = 0) :
    Surjective (mfderiv ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) (fun u : Circle × S2 => planeMap u.2.1) u) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  intro (w : ℂ)
  have h1 : (!₂[0, w.re, w.im] : EuclideanSpace ℝ (Fin 3)) ∈ (mvfderiv (𝓡 2) (Subtype.val :
      S2 → EuclideanSpace ℝ (Fin 3)) u.2).range := by
    have h2 : u.2.1 1 = 0 := congrArg Complex.re h
    have h3 : u.2.1 2 = 0 := congrArg Complex.im h
    rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right,
      PiLp.inner_apply, Fin.sum_univ_three, h2, h3]
    simp
  obtain ⟨v, hv⟩ := h1
  have h2 := (contMDiff_coe_sphere (n := 2) (m := ∞) u.2).mdifferentiableAt (by simp)
  have h3 : HasMFDerivAt ((𝓡 1).prod (𝓡 2)) (𝓡 2) Prod.snd u _ := hasMFDerivAt_snd u
  have h4 := (planeMap.hasMFDerivAt.comp u (h2.hasMFDerivAt.comp u h3)).mfderiv
  exact ⟨(0, v), (congrArg (fun L => L (0, v)) h4).trans (congrArg planeMap hv)⟩

namespace IsNeckMap

variable {K ε : ℝ} {j : Circle × S2 → ℝ × (Circle × ℂ)} {F : ℝ × (Circle × ℂ) → ℝ}
  (hj : IsNeckMap K ε j F) {S : Set (ℝ × (Circle × ℂ))} {ι : Type*}
  {U : ι → Set (ℝ × (Circle × ℂ))} {f : ι → ℝ × (Circle × ℂ) → ℂ}
include hj

/-- The neck meets the core at the poles. -/
theorem apply_snd_snd_eq_zero_iff (u : Circle × S2) : (j u).2.2 = 0 ↔ |u.2.1 0| = 1 := by
  obtain ⟨-, -, c, hc, h, -⟩ := hj.apply u
  rw [h, mul_eq_zero, or_iff_right (by exact_mod_cast hc.ne'), abs_eq_one_iff]
  rfl

/-- The neck meets the surface at the poles or near the ball. -/
private theorem of_apply_mem (hε : 0 < ε)
    (hS0 : ∀ p, F p = 0 → ‖p.2.2‖ ≤ 1 → p ∈ S → p.2.2 = 0)
    (hS1 : ∀ (x : EuclideanSpace ℝ (Fin 3)) (y : ℝ), -1 ≤ 2 * ε * y → K * y ≤ 9 - ‖x‖ ^ 2 →
      (x 0, tonguePoint ε !₂[x 1, y, x 2]) ∈ S → ‖x‖ < 4) {u : Circle × S2} (hu : j u ∈ S) :
    |u.2.1 0| = 1 ∨ ∃ x, IsNeckPoint ε x u ∧ ‖x‖ < 4 ∧ j u = neckBall K ε x := by
  have hF : F (j u) = 0 := by
    have h1 : j u ∈ F ⁻¹' {0} := hj.preimage_zero ▸ mem_range_self u
    exact h1
  obtain ⟨-, h1 | ⟨x, y, hxy, hy, hK⟩⟩ := hj.of_nonpos (j u) hF.le
  · exact .inl ((hj.apply_snd_snd_eq_zero_iff u).1 (hS0 _ hF h1 hu))
  · have hx := hS1 x y hy hK (hxy ▸ hu)
    obtain ⟨h1, h2, c, hc, h3, -⟩ := hj.apply u
    rw [hxy] at h1 h2 h3
    have h4 : IsNeckPoint ε x u := by
      refine ⟨h2.symm, ?_, Real.exp (1 / 2 + ε * y) / c, div_pos (Real.exp_pos _) hc, ?_⟩
      · rw [eq_div_iff hε.ne'] at h1
        linarith
      · have h5 : -Complex.exp (1 / 2 + ε * (y + x 2 * Complex.I)) =
            c * ⟨u.2.1 1, u.2.1 2⟩ := h3
        have h6 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
        rw [← mul_right_inj' h6, ← h5]
        push_cast
        rw [mul_neg, ← mul_assoc, mul_div_cancel₀ _ h6, ← Complex.exp_add]
        ring_nf
    exact .inr ⟨x, h4, hx, hj.apply_of_isNeckPoint u x h4 (by linarith)⟩

/-- The neck meets the surface at the poles and near the ball. -/
theorem apply_mem_iff (hε : 0 < ε) (h0 : ∀ p, |p.1| = 1 / ε → p.2.2 = 0 → p ∈ S)
    (hS0 : ∀ p, F p = 0 → ‖p.2.2‖ ≤ 1 → p ∈ S → p.2.2 = 0)
    (hS1 : ∀ (x : EuclideanSpace ℝ (Fin 3)) (y : ℝ), -1 ≤ 2 * ε * y → K * y ≤ 9 - ‖x‖ ^ 2 →
      (x 0, tonguePoint ε !₂[x 1, y, x 2]) ∈ S → ‖x‖ < 4) (u : Circle × S2) :
    j u ∈ S ↔ |u.2.1 0| = 1 ∨ ∃ x, IsNeckPoint ε x u ∧ ‖x‖ < 4 ∧ neckBall K ε x ∈ S := by
  constructor
  · intro hu
    refine (hj.of_apply_mem hε hS0 hS1 hu).imp_right ?_
    rintro ⟨x, hx, hx4, e⟩
    exact ⟨x, hx, hx4, e ▸ hu⟩
  · rintro (h1 | ⟨x, hx, hx4, h1⟩)
    · refine h0 _ ?_ ((hj.apply_snd_snd_eq_zero_iff u).2 h1)
      rw [(hj.apply u).1, abs_div, h1, abs_of_pos hε]
    · rwa [hj.apply_of_isNeckPoint u x hx (by linarith)]

/-- Near the poles the neck is a graph over the plane. -/
theorem isConformalAt_comp {f : ℝ × (Circle × ℂ) → ℂ} {u : Circle × S2} (hu : |u.2.1 0| = 1)
    (h : IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) f (fun p => p.2.2) (j u)) :
    IsConformalAt ((𝓡 1).prod (𝓡 2)) (f ∘ j) (fun u => ⟨u.2.1 1, u.2.1 2⟩) u := by
  have h1 : ∀ᶠ v : Circle × S2 in 𝓝 u, 1 / 2 < |v.2.1 0| :=
    continuousAt_const.eventually_lt (by fun_prop) (by rw [hu]; norm_num)
  refine (h.comp hj.contMDiff).congr .rfl (h1.mono fun v hv => ?_)
  obtain ⟨-, -, c, -, h2, h3⟩ := hj.apply v
  rw [comp_apply, h2, h3 hv.le, Complex.ofReal_one, one_mul]

/-- The neck is transverse to the surface. -/
theorem isEquationSystem (hε : 0 < ε)
    (h : IsEquationSystem (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) S U f)
    (h0 : ∀ i, ∀ p ∈ U i, |p.1| = 1 / ε → p.2.2 = 0 →
      IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (f i) (fun p => p.2.2) p)
    (hS0 : ∀ p, F p = 0 → ‖p.2.2‖ ≤ 1 → p ∈ S → p.2.2 = 0)
    (hS1 : ∀ (x : EuclideanSpace ℝ (Fin 3)) (y : ℝ), -1 ≤ 2 * ε * y → K * y ≤ 9 - ‖x‖ ^ 2 →
      (x 0, tonguePoint ε !₂[x 1, y, x 2]) ∈ S → ‖x‖ < 4)
    (hd : ∀ i, ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ < 4 → neckBall K ε x ∈ U i ∩ S →
      Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) (f i ∘ neckBall K ε) x)) :
    IsEquationSystem ((𝓡 1).prod (𝓡 2)) (j ⁻¹' S) (fun i => j ⁻¹' U i) fun i => f i ∘ j := by
  refine h.comp hj.contMDiff fun i u hu hS => ?_
  rcases hj.of_apply_mem hε hS0 hS1 hS with h1 | ⟨x, hx, hx4, e⟩
  · have h2 := h0 i (j u) hu (by rw [(hj.apply u).1, abs_div, h1, abs_of_pos hε])
      ((hj.apply_snd_snd_eq_zero_iff u).2 h1)
    have h3 := (abs_eq_one_iff u.2).1 h1
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    exact (hj.isConformalAt_comp h1 h2).surjective_mfderiv
      (planeMap.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_snd)).contMDiffAt h3
        (surjective_planeMap h3)
  · obtain ⟨h1, rfl⟩ := hx.eq_neckPoint
    have h2 : (f i ∘ j) ∘ neckPoint ε =ᶠ[𝓝 x] f i ∘ neckBall K ε := by
      have h3 : ∀ᶠ y : EuclideanSpace ℝ (Fin 3) in 𝓝 x, |ε * y 0| < 1 :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h1
      have h4 : ∀ᶠ y : EuclideanSpace ℝ (Fin 3) in 𝓝 x, ‖y‖ < 4 :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const hx4
      filter_upwards [h3, h4] with y hy hy4
      exact congrArg (f i) (hj.apply_of_isNeckPoint _ y (isNeckPoint_neckPoint hy) (by linarith))
    have h3 := hd i x hx4 (e ▸ ⟨hu, hS⟩)
    have h4 : ContMDiffAt ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (f i ∘ j) (neckPoint ε x) :=
      ((h.contMDiffOn i).contMDiffAt ((h.isOpen i).mem_nhds hu)).comp _ hj.contMDiff.contMDiffAt
    rw [← h2.mfderiv_eq, mfderiv_comp x (h4.mdifferentiableAt (by simp))
      ((contMDiffAt_neckPoint h1).mdifferentiableAt (by simp))] at h3
    exact Surjective.of_comp h3

end IsNeckMap

end FurtherProofs.SingularCube
