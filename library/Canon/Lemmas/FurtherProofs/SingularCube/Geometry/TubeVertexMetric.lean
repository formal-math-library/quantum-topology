/-
The metric of a system of tubes is an orbifold metric of the 3-sphere when the curves stand still.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeTangent
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeVertex
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.VertexMetric

/-!
# The orbifold metric of a system of tubes at rest

When the curves of a system of tubes stand still and are the components of a link of the 3-sphere,
the metric of the system has cone angle `π` along the link.

## Main results

* `TubeSystem.IsEquation.isDefiningFunction`: a defining function of the link.
* `TubeSystem.isOrbifoldMetric`: the metric is an orbifold metric.
-/

open Set Filter Topology Metric SingularInstanton Matrix
open scoped ContDiff Quaternion ComplexConjugate

namespace FurtherProofs.SingularCube.TubeSystem

variable {ι κ : Type*} [Fintype ι] {T : TubeSystem ι κ} {τ : ι → ℝ} {j : κ} {x : ℍ[ℝ]}

/-- The derivatives of the complex equation of a curve at rest along the frame of the sphere. -/
theorem frameDeriv_zeta (hr : ∀ j x, (T.curve j).rate τ x = 0) (hx : ‖x‖ = 1)
    (h : x.imK < capHeight (T.radius + 1)) (a : Fin 3) :
    frameDeriv a (fun x => (T.curve j).zeta τ (T.chart x)) x =
      T.zetaForm j τ x (Pi.single a.succ 1) := by
  rw [← surfaceDeriv_zeta (isMotion_const hr) j (t := 0) hx h, surfaceDeriv]
  simp [Pi.single_apply, Fin.succ_ne_zero]

variable (T τ) in
/-- The part of the space of quaternions near the curve `j`, for the times `τ`. -/
def around (j : κ) : Set ℍ[ℝ] := {x | x ≠ 0} ∩ Prod.mk 0 ⁻¹' T.near (fun _ => τ) j

/-- The part near a curve is open. -/
theorem isOpen_around (hr : ∀ j x, (T.curve j).rate τ x = 0) (j : κ) : IsOpen (T.around τ j) :=
  isOpen_ne.inter ((isOpen_near (isMotion_const hr) j).preimage (.prodMk_right 0))

/-- The part near a curve lies in its tube. -/
theorem lt_size_of_mem_around (hx : x ∈ T.around τ j) :
    2 * ‖(T.curve j).zeta τ (T.chart x)‖ ^ 2 < T.size := hx.2.2

/-- The points of a curve are near it. -/
theorem mem_around (hx : ‖x‖ = 1) (h : (T.curve j).zeta τ (T.chart x) = 0) :
    x ∈ T.around τ j := by
  have h1 : 2 * ‖(T.curve j).zeta τ (T.chart x)‖ ^ 2 < T.size := by simpa [h] using T.size_pos
  exact ⟨norm_ne_zero_iff.1 (hx ▸ one_ne_zero), imK_lt_of_zeta_lt (j := j) (σ := τ) hx
    (by simpa [h] using T.size_pos), h1⟩

variable (T τ) in
/-- Smooth functions on space that have the curves as zeros, agree near them with their complex
equations and are constant far from them. -/
structure IsEquation (F : κ → EuclideanSpace ℝ (Fin 3) → ℂ) : Prop where
  contDiff (j : κ) : ContDiff ℝ ∞ (F j)
  far (j : κ) : ∃ e, ∀ p, T.radius ≤ ‖p‖ → F j p = e
  zeta_eq_zero (j : κ) (p : EuclideanSpace ℝ (Fin 3)) : F j p = 0 → (T.curve j).zeta τ p = 0
  eq_zeta (j : κ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖(T.curve j).zeta τ p‖ ^ 2 < T.size → F j p = (T.curve j).zeta τ p

namespace IsEquation

variable {F : κ → EuclideanSpace ℝ (Fin 3) → ℂ} (hF : T.IsEquation τ F)
include hF

/-- The zeros are the points of the curves. -/
theorem eq_zero_iff (j : κ) (p : EuclideanSpace ℝ (Fin 3)) :
    F j p = 0 ↔ (T.curve j).zeta τ p = 0 :=
  ⟨hF.zeta_eq_zero j p, fun h => (hF.eq_zeta j p (by simpa [h] using T.size_pos)).trans h⟩

/-- The functions are smooth on the sphere. -/
theorem smoothOn (j : κ) : SmoothOn (fun x => F j (T.chart x)) (sphere 0 1) := by
  obtain ⟨e, he⟩ := hF.far j
  have h1 := contDiffOn_comp_sphereChart (E := ℝ) (f := fun q => F j q.2)
    ((hF.contDiff j).comp contDiff_snd) T.radius_nonneg (lt_add_one T.radius) fun _ => he
  refine (h1.comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id).contDiffOn
    (s := {x : ℍ[ℝ] | x ≠ 0}) fun x hx => hx).mono fun x hx => ?_
  rintro rfl
  simp at hx

end IsEquation

variable [Fintype κ]

/-- At a point of a curve at rest two of the derivatives of its complex equation along the frame of
the sphere are independent. -/
theorem exists_im_zetaForm_ne_zero (hr : ∀ x, (T.curve j).rate τ x = 0)
    (h : 2 * ‖(T.curve j).zeta τ (T.chart x)‖ ^ 2 ≤ T.size) :
    ∃ a b : Fin 3, (T.zetaForm j τ x (Pi.single a.succ 1) *
      conj (T.zetaForm j τ x (Pi.single b.succ 1))).im ≠ 0 := by
  by_contra! hcon
  have h1 (c : Fin 4 → ℝ) : T.zetaForm j τ x c =
      ∑ a : Fin 3, (c a.succ : ℂ) * T.zetaForm j τ x (Pi.single a.succ 1) := by
    rw [zetaForm_eq_sum, Fin.sum_univ_succ, zetaForm_time hr, smul_zero, zero_add]
    simp only [Complex.real_smul]
  obtain ⟨c, hc⟩ := surjective_zetaForm h 1
  obtain ⟨d, hd⟩ := surjective_zetaForm h Complex.I
  have h2 : ((1 : ℂ) * conj Complex.I).im = 0 := by
    rw [← hc, ← hd, h1 c, h1 d, map_sum, Finset.sum_mul, Complex.im_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
      Complex.im_ofReal_mul, hcon a b, mul_zero]
  simp at h2

/-- Near a curve the metric is the sum of the metric of the frame and a multiple of the cone term of
the complex equation. -/
theorem spaceMetric_eq (hr : ∀ j x, (T.curve j).rate τ x = 0) (hx : ‖x‖ = 1)
    (h : 2 * ‖(T.curve j).zeta τ (T.chart x)‖ ^ 2 < T.size) {ζ : ℍ[ℝ] → ℂ}
    (hζ : ζ =ᶠ[𝓝 x] fun x => (T.curve j).zeta τ (T.chart x)) :
    T.spaceMetric τ x = (T.frame τ x)ᵀ * T.frame τ x +
      T.weight 8 j τ (T.chart x) • (coneMetric ζ x - 1) := by
  have h1 : ‖(T.curve j).zeta τ (T.chart x)‖ ^ 2 < T.size := by linarith [T.size_pos]
  have h2 (a : Fin 3) := (frameDeriv_congr_of_eventuallyEq a hζ).trans
    (frameDeriv_zeta hr hx (imK_lt_of_zeta_lt hx h1) a)
  have h3 : T.metric τ x = productGram ((T.frame τ x)ᵀ * T.frame τ x) +
      T.weight 8 j τ (T.chart x) • T.coneGram j τ x :=
    congrArg _ (sum_weight_smul (by norm_num) (fun k => T.coneGram k τ x) h1)
  ext a b
  rw [spaceMetric, h3, coneMetric, add_sub_cancel_left]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, h2, hζ.self_of_nhds, coneGram,
    submatrix_apply]
  rfl

namespace IsEquation

variable {F : κ → EuclideanSpace ℝ (Fin 3) → ℂ} (hF : T.IsEquation τ F)
include hF

/-- Near a curve the product of the functions of the other curves has no zeros. -/
theorem exists_cofactor (j : κ) : ∃ g : ℍ[ℝ] → ℂ, ContDiffOn ℝ ∞ g (T.around τ j) ∧
    (∀ x ∈ T.around τ j, g x ≠ 0) ∧ ∀ x, ∏ k, F k (T.chart x) = g x * F j (T.chart x) := by
  classical
  refine ⟨fun x => ∏ k ∈ Finset.univ.erase j, F k (T.chart x), contDiffOn_prod fun k _ =>
    (hF.contDiff k).comp_contDiffOn fun x hx => (contDiffAt_sphereChart hx.2.1).contDiffWithinAt,
    fun x hx => Finset.prod_ne_zero_iff.2 fun k hk hk0 => (Finset.mem_erase.1 hk).1 ?_,
    fun x => (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm⟩
  refine T.eq_of_lt τ (T.chart x) k j ?_ (by linarith [T.size_pos, lt_size_of_mem_around hx])
  simpa [(hF.eq_zero_iff k _).1 hk0] using T.size_pos

/-- **The product of the functions is a defining function** of the link of the curves. -/
theorem isDefiningFunction {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hr : ∀ j x, (T.curve j).rate τ x = 0)
    (hΓ : ∀ x : ℍ[ℝ], ‖x‖ = 1 →
      ((∃ i θ, x = toQuaternion (Γ.link i θ)) ↔ ∃ j, (T.curve j).zeta τ (T.chart x) = 0)) :
    IsDefiningFunction Γ fun x => ∏ k, F k (T.chart x) := by
  refine ⟨contDiffOn_prod fun k _ => hF.smoothOn k, fun x hx => ?_, fun i t => ?_⟩
  · rw [hΓ x hx, Finset.prod_eq_zero_iff]
    simp [hF.eq_zero_iff]
  · set x := toQuaternion (Γ.link i t)
    have hx : ‖x‖ = 1 := (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (Γ.link i t).2)
    obtain ⟨j, hj⟩ := (hΓ x hx).1 ⟨i, t, rfl⟩
    have hxU := mem_around hx hj
    have hU := (isOpen_around hr j).mem_nhds hxU
    obtain ⟨g, hg1, hg0, hg⟩ := hF.exists_cofactor j
    obtain ⟨a, b, hab⟩ := exists_im_zetaForm_ne_zero (hr j) (lt_size_of_mem_around hxU).le
    have h1 (a : Fin 3) : frameDeriv a (fun x => ∏ k, F k (T.chart x)) x =
        g x * T.zetaForm j τ x (Pi.single a.succ 1) := by
      simp only [hg]
      rw [frameDeriv_mul_of_smoothOn hx ((hg1.contDiffAt hU).differentiableAt (by simp))
        (hF.smoothOn j), (hF.eq_zero_iff j _).2 hj, zero_mul, add_zero,
        ← frameDeriv_zeta hr hx hxU.2.1]
      congr 1
      exact frameDeriv_congr_of_eventuallyEq a (eventually_of_mem hU fun y hy =>
        hF.eq_zeta j _ (by linarith [T.size_pos, lt_size_of_mem_around hy]))
    refine ⟨a, b, ?_⟩
    rw [h1, h1, map_mul, mul_mul_mul_comm, Complex.mul_conj, Complex.im_ofReal_mul]
    exact mul_ne_zero (Complex.normSq_pos.2 (hg0 x hxU)).ne' hab

end IsEquation

/-- **The metric of curves at rest is an orbifold metric** along the link of the curves. -/
theorem isOrbifoldMetric {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hr : ∀ j x, (T.curve j).rate τ x = 0)
    (hΓ : ∀ x : ℍ[ℝ], ‖x‖ = 1 →
      ((∃ i θ, x = toQuaternion (Γ.link i θ)) ↔ ∃ j, (T.curve j).zeta τ (T.chart x) = 0))
    (hF : ∀ j, ∃ (F : EuclideanSpace ℝ (Fin 3) → ℂ) (e : ℂ), ContDiff ℝ ∞ F ∧
      (∀ p, T.radius ≤ ‖p‖ → F p = e) ∧ (∀ p, F p = 0 → (T.curve j).zeta τ p = 0) ∧
        ∀ p, ‖(T.curve j).zeta τ p‖ ^ 2 < T.size → F p = (T.curve j).zeta τ p) :
    IsOrbifoldMetric Γ (T.spaceMetric τ) := by
  choose F e h1 h2 h3 h4 using hF
  have hF : T.IsEquation τ F := ⟨h1, fun j => ⟨e j, h2 j⟩, h3, h4⟩
  -- the metric of the frame
  have hc : ContDiffOn ℝ ∞ (fun x : ℍ[ℝ] => (τ, x)) {x | x ≠ 0} :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hA (i k : Fin 3) : ContDiffOn ℝ ∞ (fun x : ℍ[ℝ] => T.frame τ (‖x‖⁻¹ • x) i k) {x | x ≠ 0} :=
    ((T.contDiffOn_frame i k).comp hc fun x hx => hx :)
  have hM := contDiffOn_mul_apply (fun i k => hA k i) hA
  have hM0 (x : ℍ[ℝ]) : ((T.frame τ x)ᵀ * T.frame τ x).PosDef := by
    have h := PosDef.conjTranspose_mul_self (T.frame τ x) (mulVec_injective_of_isUnit
      ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_frame_pos τ x).ne')))
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  refine isOrbifoldMetric_of_cone (hF.isDefiningFunction hr hΓ) fun x₀ hx₀ => ?_
  have hx0 : x₀ ≠ 0 := norm_ne_zero_iff.1 (hx₀ ▸ one_ne_zero)
  rcases T.mem_near_or_mem_apart (fun _ => τ) 0 hx₀ with ⟨j, hj⟩ | h
  · obtain ⟨g, hg1, hg0, hg⟩ := hF.exists_cofactor j
    refine ⟨T.around τ j, fun x => (T.frame τ (‖x‖⁻¹ • x))ᵀ * T.frame τ (‖x‖⁻¹ • x),
      fun x => T.weight 8 j τ (T.chart (‖x‖⁻¹ • x)), fun x => (g x)⁻¹, isOpen_around hr j,
      ⟨hx0, hj⟩, fun a b => (hM a b).mono inter_subset_left,
      ((T.contDiffOn_weight (m := 8) (by norm_num) j).comp hc fun x hx => hx :).mono
        inter_subset_left, hg1.inv hg0, fun x hxU hx => ?_⟩
    simp only [hx, inv_one, one_smul]
    refine ⟨inv_ne_zero (hg0 x hxU), hM0 x, Real.smoothTransition.nonneg _, fun hx0 => ?_,
      fun _ => ?_⟩
    · rw [hg, mul_eq_zero, or_iff_right (hg0 x hxU), hF.eq_zero_iff] at hx0
      exact one_pos.trans_eq (weight_of_le (by simpa [hx0] using T.size_pos.le)).symm
    · refine spaceMetric_eq hr hx (lt_size_of_mem_around hxU)
        (eventually_of_mem ((isOpen_around hr j).mem_nhds hxU) fun y hy => ?_)
      simp only [hg]
      rw [inv_mul_cancel_left₀ (hg0 y hy),
        hF.eq_zeta j _ (by linarith [T.size_pos, lt_size_of_mem_around hy])]
  · refine ⟨{x | x ≠ 0} ∩ Prod.mk 0 ⁻¹' T.apart fun _ => τ,
      fun x => (T.frame τ (‖x‖⁻¹ • x))ᵀ * T.frame τ (‖x‖⁻¹ • x), fun _ => 0, fun _ => 1,
      isOpen_ne.inter ((isOpen_apart (isMotion_const hr)).preimage (.prodMk_right 0)), ⟨hx0, h⟩,
      fun a b => (hM a b).mono inter_subset_left, contDiffOn_const, contDiffOn_const,
      fun x hxU hx => ?_⟩
    have h5 (j : κ) : T.weight 4 j τ (T.chart x) < 1 := by
      have h6 : T.weight 4 j τ (T.chart (‖x‖⁻¹ • x)) < 1 := (mem_iInter.1 hxU.2 j).2
      rwa [hx, inv_one, one_smul] at h6
    have h6 (j : κ) : T.weight 8 j τ (T.chart x) = 0 := by
      have h7 := not_le.1 fun h' => (h5 j).ne (weight_of_le h')
      exact weight_of_ge (by linarith)
    simp only [hx, inv_one, one_smul, zero_smul, add_zero]
    refine ⟨one_ne_zero, hM0 x, le_rfl, fun hx0 => ?_, fun _ => ?_⟩
    · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hx0
      exact ((h5 j).ne (weight_of_le (by
        simpa [(hF.eq_zero_iff j _).1 hj] using T.size_pos.le))).elim
    · have h7 : T.metric τ x = productGram ((T.frame τ x)ᵀ * T.frame τ x) := by
        simp [metric, h6]
      rw [spaceMetric, h7]
      rfl

end FurtherProofs.SingularCube.TubeSystem
