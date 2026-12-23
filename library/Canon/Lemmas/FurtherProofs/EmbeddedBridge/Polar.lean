/-
Space as a shell around the unit sphere without a ray.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.GaugeAnalysis.WebAtlas.LocalCharts
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Shell

/-!
# Coordinates on a shell without a ray

A shell around the unit sphere less the ray through one point of the sphere is a copy of space:
the stereographic projection from that point gives two coordinates and the distance from the
origin the third.

## Main results

* `FurtherProofs.EmbeddedBridge.isDiffeoAt_polar`, `FurtherProofs.EmbeddedBridge.range_polar`:
  the coordinates are smooth and fill the shell without the ray.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Metric GaugeAnalysis.WebAtlas InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.EmbeddedBridge

variable {x : E3} {δ : ℝ}

/-- The distance from the origin as a function of the height. -/
def radius (δ s : ℝ) : ℝ := 1 + 2 * δ / Real.pi * Real.arctan s

/-- Space as the shell of width `δ` without the ray through `x`: the height over the plane
orthogonal to `x` gives the distance from the origin, and the point of that plane the direction. -/
def polar (x : E3) (δ : ℝ) (z : E3) : E3 :=
  radius δ (inner ℝ x z) • stereoInvFunAux x ((ℝ ∙ x)ᗮ.orthogonalProjectionOnto z : E3)

/-- The inverse map on the shell without the ray. -/
def unpolar (x : E3) (δ : ℝ) (y : E3) : E3 :=
  (stereoToFun x (‖y‖⁻¹ • y) : E3) + Real.tan (Real.pi / (2 * δ) * (‖y‖ - 1)) • x

/-- The distance stays within the shell and determines the height. -/
theorem radius_spec (hδ : 0 < δ) (hδ' : δ < 1) (s : ℝ) :
    0 < radius δ s ∧ |radius δ s - 1| < δ ∧
      Real.pi / (2 * δ) * (radius δ s - 1) = Real.arctan s := by
  have hp := Real.pi_pos
  have e : radius δ s - 1 = 2 * δ / Real.pi * Real.arctan s := by rw [radius, add_sub_cancel_left]
  have h : |radius δ s - 1| < δ := by
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc 2 * δ / Real.pi * |Real.arctan s| < 2 * δ / Real.pi * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan s,
            Real.arctan_lt_pi_div_two s⟩) (by positivity)
      _ = δ := by field_simp
  refine ⟨by linarith [(abs_lt.1 h).1], h, ?_⟩
  rw [e]
  field_simp

/-- Every distance within the shell is attained. -/
theorem radius_tan (hδ : 0 < δ) {r : ℝ} (hr : |r - 1| < δ) :
    radius δ (Real.tan (Real.pi / (2 * δ) * (r - 1))) = r := by
  have hp := Real.pi_pos
  have harg : |Real.pi / (2 * δ) * (r - 1)| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc Real.pi / (2 * δ) * |r - 1| < Real.pi / (2 * δ) * δ :=
          mul_lt_mul_of_pos_left hr (by positivity)
      _ = Real.pi / 2 := by field_simp
  rw [radius, Real.arctan_tan (abs_lt.1 harg).1 (abs_lt.1 harg).2]
  field_simp
  ring

/-- A point is the sum of its orthogonal projection and its height. -/
theorem add_orthogonalProjection (hx : ‖x‖ = 1) (z : E3) :
    ((ℝ ∙ x)ᗮ.orthogonalProjectionOnto z : E3) + inner ℝ x z • x = z := by
  have h := (ℝ ∙ x).starProjection_add_starProjection_orthogonal z
  rw [Submodule.starProjection_unit_singleton ℝ hx z, add_comm] at h
  exact h

/-- The distance from the origin depends on the height alone. -/
theorem norm_polar (hx : ‖x‖ = 1) (hδ : 0 < δ) (hδ' : δ < 1) (z : E3) :
    ‖polar x δ z‖ = radius δ (inner ℝ x z) := by
  rw [polar, norm_smul, mem_sphere_zero_iff_norm.1 (stereoInvFunAux_mem hx (Subtype.prop _)),
    mul_one, Real.norm_of_nonneg (radius_spec hδ hδ' _).1.le]

/-- The direction is the inverse of the stereographic projection. -/
theorem inv_norm_smul_polar (hx : ‖x‖ = 1) (hδ : 0 < δ) (hδ' : δ < 1) (z : E3) :
    ‖polar x δ z‖⁻¹ • polar x δ z =
      stereoInvFun hx ((ℝ ∙ x)ᗮ.orthogonalProjectionOnto z) := by
  rw [norm_polar hx hδ hδ', polar, smul_smul, inv_mul_cancel₀ (radius_spec hδ hδ' _).1.ne',
    one_smul]
  rfl

/-- The inverse map undoes the map. -/
theorem unpolar_polar (hx : ‖x‖ = 1) (hδ : 0 < δ) (hδ' : δ < 1) (z : E3) :
    unpolar x δ (polar x δ z) = z := by
  rw [unpolar, inv_norm_smul_polar hx hδ hδ', stereo_right_inv, norm_polar hx hδ hδ',
    (radius_spec hδ hδ' _).2.2, Real.tan_arctan, add_orthogonalProjection hx]

/-- The map undoes the inverse map on the shell off the ray. -/
theorem polar_unpolar (hx : ‖x‖ = 1) (hδ : 0 < δ) (hδ' : δ < 1) {y : E3} (hy : y ∈ shell δ)
    (hy' : y ≠ ‖y‖ • x) : polar x δ (unpolar x δ y) = y := by
  have hy1 : |‖y‖ - 1| < δ := hy
  have hy0 : 0 < ‖y‖ := by linarith [(abs_lt.1 hy1).1]
  set w := stereoToFun x (‖y‖⁻¹ • y) with hw
  have hinner : inner ℝ x (unpolar x δ y) = Real.tan (Real.pi / (2 * δ) * (‖y‖ - 1)) := by
    rw [unpolar, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hx,
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (stereoToFun x (‖y‖⁻¹ • y)).2]
    ring
  have hproj : (ℝ ∙ x)ᗮ.orthogonalProjectionOnto (unpolar x δ y) = w := by
    rw [unpolar, map_add, map_smul,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero,
      add_zero, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hs : ‖y‖⁻¹ • y ∈ sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
  have hne : ‖y‖⁻¹ • y ≠ x := fun h =>
    hy' (by rw [← h, smul_smul, mul_inv_cancel₀ hy0.ne', one_smul])
  have hinv : stereoInvFunAux x (w : E3) = ‖y‖⁻¹ • y :=
    congrArg Subtype.val (stereo_left_inv hx (x := ⟨_, hs⟩) hne)
  rw [polar, hinner, hproj, hinv, radius_tan hδ hy1, smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]

/-- The values lie in the shell and off the ray. -/
theorem polar_mem (hx : ‖x‖ = 1) (hδ : 0 < δ) (hδ' : δ < 1) (z : E3) :
    polar x δ z ∈ shell δ ∧ polar x δ z ≠ ‖polar x δ z‖ • x := by
  refine ⟨?_, fun h => ?_⟩
  · rw [shell, mem_ofPred_eq, norm_polar hx hδ hδ']
    exact (radius_spec hδ hδ' _).2.1
  · have h1 := inv_norm_smul_polar hx hδ hδ' z
    have h0 : ‖polar x δ z‖ ≠ 0 := by
      rw [norm_polar hx hδ hδ']
      exact (radius_spec hδ hδ' _).1.ne'
    rw [h, norm_smul, hx, mul_one, norm_norm, smul_smul, inv_mul_cancel₀ h0, one_smul] at h1
    exact stereoInvFun_ne_north_pole hx _ (Subtype.ext h1.symm)

/-- The map is a local diffeomorphism. -/
theorem isDiffeoAt_polar (hx : ‖x‖ = 1) (hδ : 0 < δ) (hδ' : δ < 1) (z : E3) :
    IsDiffeoAt (polar x δ) z := by
  have hsm : ContDiff ℝ ∞ (polar x δ) := by
    refine ContDiff.smul (contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp
      (contDiff_const.inner ℝ contDiff_id)))) (contDiff_stereoInvFunAux.comp ?_)
    exact ((ℝ ∙ x)ᗮ.subtypeL.comp (ℝ ∙ x)ᗮ.orthogonalProjectionOnto).contDiff
  obtain ⟨hmem, hne⟩ := polar_mem hx hδ hδ' z
  set y := polar x δ z
  have hy0 : y ≠ 0 := fun h => by
    have h1 := norm_polar hx hδ hδ' z
    rw [show polar x δ z = 0 from h, norm_zero] at h1
    exact (radius_spec hδ hδ' _).1.ne h1
  have hn : DifferentiableAt ℝ (fun y : E3 => ‖y‖) y :=
    (contDiffAt_norm ℝ hy0 (n := 1)).differentiableAt (by simp)
  refine IsDiffeoAt.of_leftInverse (g := unpolar x δ) (SmoothNear.of_contDiff hsm) ?_
    (Eventually.of_forall (unpolar_polar hx hδ hδ'))
  have h1 : DifferentiableAt ℝ (fun y : E3 => ‖y‖⁻¹ • y) y :=
    (hn.inv (norm_ne_zero_iff.2 hy0)).smul differentiableAt_id
  have h2 : DifferentiableAt ℝ (stereoToFun x) (‖y‖⁻¹ • y) := by
    have ho : IsOpen {q : E3 | innerSL ℝ x q ≠ (1 : ℝ)} :=
      isOpen_ne_fun (innerSL ℝ x).continuous continuous_const
    refine ContDiffAt.differentiableAt (n := 1)
      (contDiffOn_stereoToFun.contDiffAt (ho.mem_nhds fun h => hne ?_)) (by simp)
    have hy1 : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
    have h4 := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hx hy1).1 h
    exact (by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy0), one_smul] :
      y = ‖y‖ • (‖y‖⁻¹ • y)).trans (congrArg (‖y‖ • ·) h4.symm)
  have h3 : DifferentiableAt ℝ Real.tan (Real.pi / (2 * δ) * (‖y‖ - 1)) := by
    refine Real.differentiableAt_tan.2 (Real.cos_pos_of_mem_Ioo ?_).ne'
    rw [norm_polar hx hδ hδ', (radius_spec hδ hδ' _).2.2]
    exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  exact ((ℝ ∙ x)ᗮ.subtypeL.differentiableAt.comp y
    (h2.comp (f := fun y : E3 => ‖y‖⁻¹ • y) y h1)).add
      ((h3.comp y ((hn.sub_const 1).const_mul _)).smul_const x)

/-- A map of space that is a local diffeomorphism everywhere preserves the orientation after a
sign change of the source. -/
theorem exists_signAct_det_pos {g : E3 → E3} (hg : ∀ z, IsDiffeoAt g z) :
    ∃ s : Fin 3 → ℤˣ, ∀ z, 0 < (jacobian (fun r => g (signAct s r)) z).det := by
  have hsm : ContDiffOn ℝ ∞ g univ := fun z _ => (hg z).smooth.contDiffAt.contDiffWithinAt
  have hcont : Continuous fun z => (jacobian g z).det := by
    have h : ∀ a b, Continuous fun z => jacobian g z a b := fun a b =>
      continuousOn_univ.1 (continuousOn_jacobian isOpen_univ hsm a b)
    simp only [Matrix.det_fin_three]
    fun_prop
  have hcomp : ∀ (s : Fin 3 → ℤˣ) (z : E3), (jacobian (fun r => g (signAct s r)) z).det =
      (jacobian g (signAct s z)).det * ∏ k, ((s k : ℤ) : ℝ) := fun s z => by
    rw [jacobian_comp (hg _).differentiableAt
      ((GaugeAnalysis.contDiff_signAct _).differentiable (by simp) z), Matrix.det_mul,
      GaugeAnalysis.jacobian_signAct, Matrix.det_diagonal]
  by_cases h : ∃ z, 0 < (jacobian g z).det
  · refine ⟨1, fun z => ?_⟩
    rw [hcomp]
    by_contra hz
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hcont (c := 0)
      ⟨signAct 1 z, by simpa using hz⟩ (h.imp fun _ => le_of_lt)
    exact (hg y).det_ne_zero hy
  · push Not at h
    refine ⟨GaugeAnalysis.WebAtlas.flip 1, fun z => ?_⟩
    rw [hcomp]
    refine mul_pos_of_neg_of_neg ((h _).lt_of_ne (hg _).det_ne_zero) ?_
    simp [Fin.prod_univ_three, GaugeAnalysis.WebAtlas.flip]

/-- **Coordinates around a sphere that a set crosses once.**  If a closed set meets an embedded
sphere in one point, at which it is a smooth curve that crosses the sphere, then there are
coordinates of space on a bounded open set off the given one that contains all points off it near
the crossing. -/
theorem exists_chart {f : sphere (0 : E3) 1 → E3} {K : Set E3} (hKc : IsClosed K)
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) {x : sphere (0 : E3) 1}
    (hK : range f ∩ K = {f x}) (hline : HasLocalModel K (f x) {x | x 1 = 0 ∧ x 2 = 0})
    {v : E3} (hv : v ∈ tangentConeAt ℝ K (f x))
    (hcross : ¬ ∃ w : TangentSpace (𝓡 2) x, mfderiv (𝓡 2) (𝓡 3) f x w = v) :
    ∃ g : E3 → E3, (∀ z, IsDiffeoAt g z) ∧ Function.Injective g ∧ (∀ z, 0 < (jacobian g z).det) ∧
      (∀ z, g z ∉ K) ∧ Bornology.IsBounded (range g) ∧
        ∃ N, IsOpen N ∧ f x ∈ N ∧ N \ K ⊆ range g := by
  obtain ⟨δ, Φ, hδ, hδ', hinj, hdiff, hΦ, hΦK, hbdd⟩ :=
    exists_adapted_shell hKc hf hK hline hv hcross
  have hx : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hmem := polar_mem hx hδ hδ'
  have hd : ∀ z, IsDiffeoAt (fun z => Φ (polar (x : E3) δ z)) z := fun z =>
    (hdiff _ (hmem z).1).comp (isDiffeoAt_polar hx hδ hδ' z)
  obtain ⟨s, hs⟩ := exists_signAct_det_pos hd
  refine ⟨fun z => Φ (polar (x : E3) δ (signAct s z)), fun z =>
    (hd _).comp (isDiffeoAt_signAct s z), fun a b hab => ?_, hs, fun z hz =>
      (hmem _).2 ((hΦK _ (hmem _).1).1 hz), hbdd.subset ?_, Φ '' shell δ, ?_, ?_, ?_⟩
  · have h1 := hinj (hmem _).1 (hmem _).1 hab
    exact (signEquiv s).injective ((unpolar_polar hx hδ hδ' _).symm.trans
      ((congrArg (unpolar (x : E3) δ) h1).trans (unpolar_polar hx hδ hδ' _)))
  · rintro _ ⟨z, rfl⟩
    exact mem_image_of_mem _ (hmem _).1
  · have hsh : IsOpen (shell δ) :=
      isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hdiff y hy).image_mem_nhds (hsh.mem_nhds hy)
  · refine ⟨x, ?_, hΦ x⟩
    simp [shell, hδ]
  · rintro _ ⟨⟨y, hy, rfl⟩, hyK⟩
    refine ⟨signAct s (unpolar (x : E3) δ y), ?_⟩
    beta_reduce
    rw [signAct_self, polar_unpolar hx hδ hδ' hy fun h => hyK ((hΦK y hy).2 h)]

end FurtherProofs.EmbeddedBridge

end
