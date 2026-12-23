/-
A chart of a surface with a given centre contains the ball in which the surface is bent.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.TubeModel
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ChartAlong
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CurveChart

/-!
# Room for a bend

A surface is bent in a chart which shows it as the surface `Canon.BirthModel.flat = 0`.  The ball in
which it changes is contained in the image of a chart which straightens the surface, and the centre
of this chart may be any point of the same component of the surface off a closed set.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isSurfaceChart_of_flat`: a chart around the ball.
* `FurtherProofs.KuperbergFramed.exists_isSurfaceChart_of_mem_component`: the chart with a given
  centre.
-/

open Set Metric Kuperberg Manifold
open Canon.BirthModel (Space flat flatCoord)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The axes of an ellipsoid in the coordinates in which the function `Canon.BirthModel.flat` is
linear. -/
def bendAxes : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => !₂[140000 * v 2, 90 * v 0, 90 * v 1]
      invFun := fun v => !₂[90⁻¹ * v 1, 90⁻¹ * v 2, 140000⁻¹ * v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }

/-- The equation of the ellipsoid. -/
theorem norm_sq_bendAxes_symm (p : Space) : ‖bendAxes.symm (flatCoord 1 (-1) p)‖ ^ 2 =
    (90⁻¹ * p 1) ^ 2 + (90⁻¹ * p 2) ^ 2 + (140000⁻¹ * flat 1 (-1) p) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

/-- The ellipsoid contains the ball of radius `64`. -/
theorem norm_bendAxes_symm_lt_one {p : Space} (hp : ‖p‖ ≤ 64) :
    ‖bendAxes.symm (flatCoord 1 (-1) p)‖ < 1 := by
  have h1 : ‖p‖ ^ 2 ≤ 64 ^ 2 := pow_le_pow_left₀ (norm_nonneg p) hp 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
  have h2 : |p 0| ≤ 64 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)])
    (by norm_num)
  have h3 : |flat 1 (-1) p| ≤ 91542 := by
    have h4 : |p 0 ^ 3| ≤ 64 ^ 3 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 3
    rw [abs_le] at h2 h4 ⊢
    constructor <;> unfold flat <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  have h4 : flat 1 (-1) p ^ 2 ≤ 91542 ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  rw [norm_sq_bendAxes_symm]
  nlinarith [sq_nonneg (p 0)]

/-- The ellipsoid is contained in the ball of radius `128`. -/
theorem norm_flatCoord_symm_le {p : Space} (hp : ‖p‖ < 1) :
    ‖(flatCoord 1 (-1)).symm (bendAxes p)‖ ≤ 128 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = bendAxes.symm (flatCoord 1 (-1) q) :=
    ⟨(flatCoord 1 (-1)).symm (bendAxes p), by simp⟩
  rw [ContinuousLinearEquiv.apply_symm_apply, Homeomorph.symm_apply_apply]
  have h0 := pow_lt_one₀ (norm_nonneg _) hp two_ne_zero
  rw [norm_sq_bendAxes_symm] at h0
  have h1 : q 1 ^ 2 + q 2 ^ 2 ≤ 8100 := by nlinarith [sq_nonneg (140000⁻¹ * flat 1 (-1) q)]
  have h2 : |flat 1 (-1) q| ≤ 140000 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
  have h3 : |q 0| ≤ 77 := by
    by_contra! h3
    have h4 : (77 : ℝ) ^ 3 < |q 0 ^ 3| := by
      rw [abs_pow]
      exact pow_lt_pow_left₀ h3 (by norm_num) three_ne_zero
    unfold flat at h2
    rw [abs_le] at h2
    rcases le_total 0 (q 0) with h5 | h5
    · rw [abs_of_nonneg h5] at h3
      rw [abs_of_nonneg (pow_nonneg h5 3)] at h4
      nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
    · rw [abs_of_nonpos h5] at h3
      rw [abs_of_nonpos (Odd.pow_nonpos (by decide) h5)] at h4
      nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
  have h4 : q 0 ^ 2 ≤ 77 ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h : M → ℝ} {ψ : OpenPartialHomeomorph M Space}

/-- **A chart of a surface around the ball of a bend.** -/
theorem exists_isSurfaceChart_of_flat (o : Manifold.Orientation (𝓡 3) M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hball : closedBall 0 128 ⊆ ψ.target)
    (hs : ∀ y ∈ closedBall (0 : Space) 128,
      SignType.sign (h (ψ.symm y)) = SignType.sign (flat 1 (-1) y)) :
    ∃ χ, IsSurfaceChart o h χ ∧ χ 0 = ψ.symm 0 ∧ range χ ⊆ ψ.source ∧
      ψ.symm '' closedBall 0 64 ⊆ range χ := by
  let u := OpenPartialHomeomorph.univBall (0 : Space) 1
  have hu : ∀ v, ‖u v‖ < 1 := fun v => by
    have := u.map_source (x := v) (by simp [u])
    rwa [OpenPartialHomeomorph.univBall_target _ one_pos, mem_ball_zero_iff] at this
  let e : Space → Space := fun v => (flatCoord 1 (-1)).symm (bendAxes (u v))
  have he : ∀ v, e v ∈ closedBall (0 : Space) 128 := fun v =>
    mem_closedBall_zero_iff.2 (norm_flatCoord_symm_le (hu v))
  let f : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space := ⟨(flatCoord 1 (-1)).toEquiv,
    (Canon.BirthModel.contDiff_flatCoord 1 (-1)).contMDiff,
    (Canon.BirthModel.contDiff_flatCoord_symm 1 (-1)).contMDiff⟩
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ψ.symm ∘ e) := fun v => by
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ u v :=
      (Manifold.partialDiffeomorphUnivBall 0 one_pos).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (by simp [Manifold.partialDiffeomorphUnivBall])
    exact IsLocalDiffeomorphAt.comp (𝓡 3) M (IsLocalDiffeomorphAt.comp (𝓡 3) _
      (IsLocalDiffeomorphAt.comp (𝓡 3) _ h1 (bendAxes.toDiffeomorph.isLocalDiffeomorph _))
        (f.symm.isLocalDiffeomorph _)) (Manifold.isLocalDiffeomorphAt_chart_symm hψ (hball (he v)))
  have hinj : Function.Injective (ψ.symm ∘ e) := fun v w hvw => by
    have h1 : e v = e w := ψ.symm.injOn (hball (he v)) (hball (he w)) hvw
    exact u.injOn (by simp [u]) (by simp [u])
      (bendAxes.injective ((flatCoord 1 (-1)).symm.injective h1))
  obtain ⟨_, S, -, hS, ho⟩ := exists_reflection_preserves o hloc
  refine ⟨ψ.symm ∘ e ∘ S, ⟨hloc.contMDiff.comp S.toContinuousLinearEquiv.contDiff.contMDiff,
    hinj.comp S.injective, ho, fun v => ?_⟩, ?_, ?_, ?_⟩
  · have h1 : u (S v) 2 = (√(1 + ‖S v‖ ^ 2))⁻¹ * v 2 := by
      rw [← (hS v).2.2]
      simp [u, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall_apply,
        OpenPartialHomeomorph.unitBallBall]
    have h2 : flat 1 (-1) (e (S v)) = 140000 * u (S v) 2 :=
      congrArg (fun q : Space => q 0) ((flatCoord 1 (-1)).apply_symm_apply (bendAxes (u (S v))))
    refine (hs _ (he _)).trans ?_
    rw [h2, h1, sign_mul, sign_mul, sign_pos (by norm_num), sign_pos (by positivity), one_mul,
      one_mul]
  · have h1 : e (S 0) = 0 := by
      simp only [e]
      rw [map_zero, Homeomorph.symm_apply_eq, Canon.BirthModel.flatCoord_zero]
      simp [u]
    exact congrArg ψ.symm h1
  · rintro _ ⟨v, rfl⟩
    exact ψ.map_target (hball (he _))
  · rintro _ ⟨y, hy, rfl⟩
    have h1 : bendAxes.symm (flatCoord 1 (-1) y) ∈ u.target := by
      rw [OpenPartialHomeomorph.univBall_target _ one_pos, mem_ball_zero_iff]
      exact norm_bendAxes_symm_lt_one (mem_closedBall_zero_iff.1 hy)
    refine ⟨S.symm (u.symm (bendAxes.symm (flatCoord 1 (-1) y))), congrArg ψ.symm ?_⟩
    simp only [e, Function.comp_apply]
    rw [S.apply_symm_apply, u.right_inv h1, ContinuousLinearEquiv.apply_symm_apply,
      Homeomorph.symm_apply_apply]

/-- **Room for a bend.** A chart of the surface contains the ball of the bend and has its centre at
any given point of the same component of the surface off a closed set. -/
theorem exists_isSurfaceChart_of_mem_component [T2Space M] (o : Manifold.Orientation (𝓡 3) M)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hball : closedBall 0 128 ⊆ ψ.target)
    (hs : ∀ y ∈ closedBall (0 : Space) 128,
      SignType.sign (h (ψ.symm y)) = SignType.sign (flat 1 (-1) y))
    {K : Set M} (hK : IsClosed K) (hψK : Disjoint ψ.source K) {w : M}
    (hcomp : ψ.symm 0 ∈ connectedComponentIn ({p | h p = 0} \ K) w) :
    ∃ χ, IsSurfaceChart o h χ ∧ χ 0 = w ∧ Disjoint (range χ) K ∧
      ψ.symm '' closedBall 0 64 ⊆ range χ := by
  obtain ⟨χ, hχ, h0, h1, h2⟩ := exists_isSurfaceChart_of_flat o hψ hball hs
  refine exists_isSurfaceChart_of_mem_connectedComponentIn hh hreg hχ ?_ hK h2 (hψK.mono_left h1)
    (h0 ▸ hcomp)
  exact ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono
    ((closedBall_subset_closedBall (by norm_num)).trans hball))).isClosed

end FurtherProofs.KuperbergFramed

end
