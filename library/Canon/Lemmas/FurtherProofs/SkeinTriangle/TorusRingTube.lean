/-
A solid torus round the fourth fibre of the quotient of the three-torus.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.ArcTube
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusRing

/-!
# A solid torus round the fourth fibre

Near the fourth fibre the equation of the fibres is a coordinate of the sphere.  With the coordinate
of the circle it gives a solid torus round this fibre.

## Main result

* `FurtherProofs.SkeinTriangle.exists_ringTube`: a solid torus round the fourth fibre.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Filter Metric

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold
open SingularCube (tonguePoint)

/-- The vector over the point of the last quarter where the equation has the value `w`. -/
private def quarterVector (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(1 + w.re), -√(1 - (w.re ^ 2 + w.im ^ 2)), -w.im]

private theorem re_im_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1) : 0 < 1 + w.re ∧
    0 < 1 - (w.re ^ 2 + w.im ^ 2) := by
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)
  have h2 := (sq_lt_one_iff₀ (norm_nonneg w)).2 hw
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  exact ⟨by linarith, by nlinarith⟩

private theorem quarterVector_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : quarterVector w ≠ 0 := fun h => by
  have h1 : -(1 + w.re) = 0 := congrFun (congrArg WithLp.ofLp h) 0
  linarith [(re_im_of_norm_lt hw).1]

/-- The point of the last quarter where the equation has a given value. -/
private theorem torusEquation_quarterVector {w : ℂ} (hw : ‖w‖ < 1) (a : Circle) :
    torusEquation (a, direction (quarterVector w)) = w := by
  have h1 := Real.sq_sqrt (re_im_of_norm_lt hw).2.le
  have h2 := quarterVector_ne_zero hw
  simp only [torusEquation, coe_direction h2]
  rw [quarterVector] at h2 ⊢
  generalize √(1 - (w.re ^ 2 + w.im ^ 2)) = s at h1 h2 ⊢
  have h3 : ‖!₂[-(1 + w.re), -s, -w.im]‖⁻¹ ^ 2 * (2 * (1 + w.re)) = 1 := by
    have h3 : ‖!₂[-(1 + w.re), -s, -w.im]‖ ^ 2 = 2 * (1 + w.re) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
      linear_combination h1
    rw [← h3, ← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.2 h2), one_pow]
  generalize ‖!₂[-(1 + w.re), -s, -w.im]‖⁻¹ = c at h3
  apply Complex.ext
  · simp [sq]
    linear_combination w.re * h3 - c ^ 2 * h1
  · simp [sq]
    linear_combination w.im * h3

/-- These points are in the last quarter. -/
private theorem quarterVector_mem {w : ℂ} (hw : ‖w‖ < 1) (a : Circle) :
    (Remodel.diffeomorph productChange _).symm (a, direction (quarterVector w)) ∈ lastQuarter := by
  have h1 := re_im_of_norm_lt hw
  have h2 := inv_pos.2 (norm_pos_iff.2 (quarterVector_ne_zero hw))
  have h3 := coe_direction (quarterVector_ne_zero hw)
  constructor
  · show (direction (quarterVector w) : EuclideanSpace ℝ (Fin 3)) 0 < 0
    rw [h3]
    exact mul_neg_of_pos_of_neg h2 (neg_neg_of_pos h1.1)
  · show (direction (quarterVector w) : EuclideanSpace ℝ (Fin 3)) 1 < 0
    rw [h3]
    exact mul_neg_of_pos_of_neg h2 (neg_neg_of_pos (Real.sqrt_pos.2 h1.2))

private theorem contDiffAt_quarterVector {w : ℂ} (hw : ‖w‖ < 1) :
    ContDiffAt ℝ ∞ quarterVector w := by
  have h1 : ContDiffAt ℝ ∞ Complex.re w := Complex.reCLM.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ Complex.im w := Complex.imCLM.contDiff.contDiffAt
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiffAt_const.add h1).neg
  · exact ((contDiffAt_const.sub ((h1.pow 2).add (h2.pow 2))).sqrt (re_im_of_norm_lt hw).2.ne').neg
  · exact h2.neg

/-- A solid torus round the fourth fibre. -/
private def ringTube (ψ : ℂ → ℂ) (x : Circle × ℂ) : CircleSphere :=
  (Remodel.diffeomorph productChange _).symm
    (x.1, direction (quarterVector ((2 : ℝ)⁻¹ • ψ x.2)))

variable {ψ σ : ℂ → ℂ}

private theorem norm_half_lt (h : ∀ w, ‖ψ w‖ < 2) (w : ℂ) : ‖(2 : ℝ)⁻¹ • ψ w‖ < 1 := by
  rw [norm_smul]
  norm_num
  linarith [h w]

private theorem torusEquation_ringTube (h : ∀ w, ‖ψ w‖ < 2) (x : Circle × ℂ) :
    (2 : ℝ) • torusEquation (ringTube ψ x) = ψ x.2 := by
  have h1 : torusEquation (ringTube ψ x) = _ := torusEquation_quarterVector (norm_half_lt h x.2) x.1
  rw [h1, smul_inv_smul₀ two_ne_zero]

private theorem isLocalDiffeomorph_ringTube (hψ : ContDiff ℝ ∞ ψ)
    (hσ : ContDiffOn ℝ ∞ σ (ball 0 2)) (h : ∀ w, ‖ψ w‖ < 2) (hσψ : ∀ w, σ (ψ w) = w) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (ringTube ψ) := by
  have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (ringTube ψ) := by
    refine (Remodel.diffeomorph productChange _).symm.contMDiff.comp
      (contMDiff_fst.prodMk fun x => ?_)
    have h2 := norm_half_lt h x.2
    have h3 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun x : Circle × ℂ => (2 : ℝ)⁻¹ • ψ x.2 :=
      (hψ.const_smul (2 : ℝ)⁻¹).contMDiff.comp contMDiff_snd
    exact (contMDiffAt_direction (quarterVector_ne_zero h2)).comp x
      ((contDiffAt_quarterVector h2).contMDiffAt.comp (g := quarterVector) x (h3 x))
  let g (y : CircleSphere) : Circle × ℂ := (y.1, σ ((2 : ℝ) • torusEquation y))
  have h2 : g ∘ ringTube ψ = id := funext fun x => Prod.ext rfl
    ((congrArg σ (torusEquation_ringTube h x)).trans (hσψ x.2))
  intro x
  have hg : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g (ringTube ψ x) := by
    refine (contMDiff_fst.comp (Remodel.diffeomorph productChange _).contMDiff).contMDiffAt.prodMk
      (ContMDiffAt.comp (ringTube ψ x) (hσ.contDiffAt (isOpen_ball.mem_nhds ?_)).contMDiffAt
        ((contDiff_const_smul (2 : ℝ)).contMDiff.comp contMDiff_torusEquation).contMDiffAt)
    rw [torusEquation_ringTube h, mem_ball_zero_iff]
    exact h x.2
  refine isLocalDiffeomorphAt_of_forall_eq_zero (by simp) h1 fun v hv => ?_
  have h3 := mfderiv_comp x (hg.mdifferentiableAt (by simp)) (h1.mdifferentiable (by simp) x)
  rw [h2, mfderiv_id] at h3
  exact (DFunLike.congr_fun h3 v).trans
    ((congrArg (mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) g _) hv).trans (map_zero _))

/-- **A solid torus round the fourth fibre** in which the equation of the fibres is half the
coordinate of the plane. -/
theorem exists_ringTube : ∃ (τ : Circle × ℂ → CircleSphere) (σ : ℂ →ₐ[ℝ] ℂ),
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ ∧ Injective τ ∧
    ((Orientation.euclidean 3).Preserves torusOrientation fun p => τ (tonguePoint 1 p)) ∧
    (∀ x, τ x ∈ lastQuarter ∧ ((τ x).1 : ℂ) = σ x.1 ∧
      ∃ r : ℝ, 0 < r ∧ torusEquation (τ x) = r • x.2) ∧
    ∀ x : Circle × ℂ, ‖x.2‖ ≤ 3 / 2 → (2 : ℝ) • torusEquation (τ x) = x.2 := by
  obtain ⟨ψ, s, hψ, hs, h, hsψ, -, hψ1, hψr⟩ :=
    exists_radialSqueeze (E := ℂ) (b := 2) (c := 3 / 2) (by norm_num) (by norm_num)
  have hτ := isLocalDiffeomorph_ringTube hψ hs h hsψ
  have hτi : Injective (ringTube ψ) := fun x y hxy => Prod.ext
    (congrArg (fun y : CircleSphere => y.1) hxy) (by
    rw [← hsψ x.2, ← hsψ y.2, ← torusEquation_ringTube h, ← torusEquation_ringTube h, hxy])
  have hτr (x : Circle × ℂ) : ∃ r : ℝ, 0 < r ∧ torusEquation (ringTube ψ x) = r • x.2 := by
    obtain ⟨r, hr, h1⟩ := hψr x.2
    refine ⟨2⁻¹ * r, by positivity, ?_⟩
    rw [mul_smul, ← h1, ← torusEquation_ringTube h, inv_smul_smul₀ two_ne_zero]
  have hτq (x : Circle × ℂ) : ringTube ψ x ∈ lastQuarter :=
    quarterVector_mem (norm_half_lt h x.2) x.1
  have hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun p => ringTube ψ (tonguePoint 1 p) := fun p =>
    IsLocalDiffeomorphAt.comp (𝓡 3) CircleSphere
      (SingularInstanton.ArcLink.isLocalDiffeomorph_tonguePoint p) (hτ _)
  rcases Orientation.forall_preservesAt_or_forall_neg (Orientation.euclidean 3) torusOrientation
    (n := ∞) (by simp) isPreconnected_univ fun p _ => hq p with ho | ho
  · exact ⟨ringTube ψ, .id ℝ ℂ, hτ, hτi, fun p => ho p (mem_univ p), fun x => ⟨hτq x, rfl, hτr x⟩,
      fun x hx => (torusEquation_ringTube h x).trans (hψ1 _ hx)⟩
  let R : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
    { toFun := fun x => (x.1⁻¹, x.2)
      invFun := fun x => (x.1⁻¹, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      contMDiff_toFun := contMDiff_fst.inv.prodMk contMDiff_snd
      contMDiff_invFun := contMDiff_fst.inv.prodMk contMDiff_snd }
  refine ⟨ringTube ψ ∘ R, Complex.conjAe, fun x => IsLocalDiffeomorphAt.comp (𝓡 3) CircleSphere
    (R.isLocalDiffeomorph x) (hτ _), hτi.comp R.injective, fun p => ?_,
    fun x => ⟨hτq (R x), Circle.coe_inv_eq_conj x.1, hτr (R x)⟩,
    fun x hx => (torusEquation_ringTube h (R x)).trans (hψ1 _ hx)⟩
  let S := Manifold3.axisScale (p := -1) (q := 1) (by norm_num) (by norm_num)
  have h1 : (fun p => (ringTube ψ ∘ R) (tonguePoint 1 p)) =
      (fun p => ringTube ψ (tonguePoint 1 p)) ∘ S := funext fun p => congrArg (ringTube ψ) (by
    show ((tonguePoint 1 p).1⁻¹, (tonguePoint 1 p).2) = tonguePoint 1 (S p)
    simp [S, tonguePoint, Manifold3.axisScale_apply, Circle.exp_neg])
  have h2 := Orientation.preservesAt_neg_neg_iff.2 (ho (S p) (mem_univ _))
  rw [Orientation.neg_neg] at h2
  rw [h1]
  exact h2.comp (Manifold3.axisScale_preservesAt_neg (by norm_num) (by norm_num) (by norm_num) p)
    (hq.mdifferentiable (by simp) _) S.differentiableAt.mdifferentiableAt

end FurtherProofs.SkeinTriangle
