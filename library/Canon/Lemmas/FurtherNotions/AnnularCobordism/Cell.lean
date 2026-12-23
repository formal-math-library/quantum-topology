/-
Open embeddings of a vector space into a ball that do not move a smaller ball.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shrinking a vector space to a ball

A Euclidean vector space is embedded smoothly into an open ball by a map that does not move the
points of a given smaller closed ball.

## Main results

* `FurtherNotions.exists_embedding_ball`: the embedding.
-/

open Set Function Metric Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The standard contraction of the space to a ball has at the centre a multiple of the identity as
its differential. -/
theorem hasFDerivAt_univBall_zero (p : E) {R : ℝ} (hR : 0 < R) :
    HasFDerivAt (OpenPartialHomeomorph.univBall p R) (R • ContinuousLinearMap.id ℝ E) (0 : E) := by
  have h1 : HasFDerivAt (fun x : E => (√(1 + ‖x‖ ^ 2))⁻¹)
      (fderiv ℝ (fun x : E => (√(1 + ‖x‖ ^ 2))⁻¹) 0) 0 := by
    refine DifferentiableAt.hasFDerivAt ?_
    have h2 : ContDiff ℝ ∞ fun x : E => 1 + ‖x‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
    refine ((h2.sqrt fun x => by positivity).inv fun x => ?_).differentiable (by simp) 0
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : HasFDerivAt (fun x : E => R • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) + p) _ 0 :=
    ((h1.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : E))).const_smul R).add_const p
  have h3 : ⇑(OpenPartialHomeomorph.univBall p R) =
      fun x : E => R • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) + p := by
    funext x
    rw [OpenPartialHomeomorph.univBall, dif_pos hR]
    rfl
  rw [h3]
  refine h2.congr_fderiv ?_
  ext v
  simp

variable [FiniteDimensional ℝ E]

/-- The standard contraction of the space to a ball is a diffeomorphism. -/
theorem bijective_fderiv_univBall (p : E) {R : ℝ} (hR : 0 < R) :
    (∀ x, Bijective (fderiv ℝ (OpenPartialHomeomorph.univBall p R : E → E) x)) ∧
      ∀ y ∈ ball p R, Bijective (fderiv ℝ (OpenPartialHomeomorph.univBall p R).symm y) := by
  set u : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall p R
  have hu : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univBall
  have hus : ContDiffOn ℝ ∞ u.symm (ball p R) := OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hsrc : ∀ x, x ∈ u.source := fun x => by simp [u]
  have htgt : u.target = ball p R := OpenPartialHomeomorph.univBall_target p hR
  have key : ∀ x, (fderiv ℝ u.symm (u x)).comp (fderiv ℝ u x) = ContinuousLinearMap.id ℝ E :=
    fun x => by
      rw [← fderiv_comp x ((hus.contDiffAt (isOpen_ball.mem_nhds (htgt ▸ u.map_source
        (hsrc x)))).differentiableAt (by simp)) (hu.differentiable (by simp) x),
        show u.symm ∘ u = id from funext fun x => u.left_inv (hsrc x), fderiv_id]
  have h1 : ∀ x, Bijective (fderiv ℝ u x) := fun x => by
    have h2 : Injective (fderiv ℝ u x) :=
      HasLeftInverse.injective ⟨fderiv ℝ u.symm (u x), DFunLike.congr_fun (key x)⟩
    exact ⟨h2, (LinearMap.injective_iff_surjective (f := (fderiv ℝ u x).toLinearMap)).1 h2⟩
  refine ⟨h1, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, u x = y := ⟨u.symm y, u.right_inv (htgt ▸ hy)⟩
  refine (Bijective.of_comp_iff _ (h1 x)).1 ?_
  rw [← ContinuousLinearMap.coe_comp, key]
  exact bijective_id

/-- **Shrinking a vector space to a ball** without moving the points of a smaller ball. -/
theorem exists_embedding_ball (p : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ φ : E → E, ContDiff ℝ ∞ φ ∧ Injective φ ∧ (∀ x, Bijective (fderiv ℝ φ x)) ∧
      range φ ⊆ ball p R ∧ ∀ x ∈ closedBall p r, φ x = x := by
  have hR : 0 < R := hr.trans hrR
  set u : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall p R
  have hu : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univBall
  have hus : ContDiffOn ℝ ∞ u.symm (ball p R) := OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hsrc : ∀ x, x ∈ u.source := fun x => by simp [u]
  have htgt : u.target = ball p R := OpenPartialHomeomorph.univBall_target p hR
  obtain ⟨hud, husd⟩ := bijective_fderiv_univBall p hR
  -- the smaller ball in the coordinates of the space
  let a : E → E := fun x => p + r • x
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_id.const_smul r)
  have had : ∀ x, HasFDerivAt a (r • ContinuousLinearMap.id ℝ E) x := fun x =>
    ((hasFDerivAt_id x).const_smul r).const_add p
  have hrb : Bijective (r • ContinuousLinearMap.id ℝ E) :=
    (Units.mk0 r hr.ne' • LinearEquiv.refl ℝ E : E ≃ₗ[ℝ] E).bijective
  have hpsi : ∀ x, a x ∈ ball p R →
      HasFDerivAt (u.symm ∘ a) ((fderiv ℝ u.symm (a x)).comp (r • ContinuousLinearMap.id ℝ E)) x :=
    fun x hx => ((hus.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.comp x (had x)
  have ha0 : a 0 = p := by simp [a]
  have hab : ∀ x ∈ closedBall (0 : E) 1, a x ∈ ball p R := fun x hx => by
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hx)).trans_lt hrR
  have hinj : InjOn (u.symm ∘ a) (a ⁻¹' ball p R) := fun x hx y hy h =>
    smul_right_injective E hr.ne' (add_left_cancel (u.symm.injOn
      (show a x ∈ u.target from htgt ▸ hx) (show a y ∈ u.target from htgt ▸ hy) h))
  have hbij : ∀ x ∈ a ⁻¹' ball p R, Bijective (fderiv ℝ (u.symm ∘ a) x) := fun x hx => by
    rw [(hpsi x hx).fderiv]
    exact (husd _ hx).comp hrb
  have hdet : 0 < (fderiv ℝ (u.symm ∘ a) 0).det := by
    have h1 : u.symm ∘ u = id := funext fun x => u.left_inv (hsrc x)
    have h0 : u 0 = p := OpenPartialHomeomorph.univBall_apply_zero p R
    have h2 : (fderiv ℝ u.symm p).comp (R • ContinuousLinearMap.id ℝ E) =
        ContinuousLinearMap.id ℝ E := by
      have h3 := ((hus.contDiffAt (x := u 0) (isOpen_ball.mem_nhds
        (by rw [h0]; exact mem_ball_self hR))).differentiableAt
          (by simp)).hasFDerivAt.comp (0 : E) (hasFDerivAt_univBall_zero p hR)
      have h4 := h3.fderiv
      rw [h1, fderiv_id, h0] at h4
      exact h4.symm
    have h4 : (fderiv ℝ u.symm p).comp (r • ContinuousLinearMap.id ℝ E) =
        (r / R) • ContinuousLinearMap.id ℝ E := by
      ext v
      have h3 : fderiv ℝ u.symm p (R • R⁻¹ • r • v) = R⁻¹ • r • v := DFunLike.congr_fun h2 _
      rw [smul_inv_smul₀ hR.ne'] at h3
      rw [div_eq_inv_mul, mul_smul]
      exact h3
    rw [(hpsi 0 (by rw [ha0]; exact mem_ball_self hR)).fderiv, ha0, h4]
    have h5 : ((r / R) • ContinuousLinearMap.id ℝ E).det = (r / R) ^ Module.finrank ℝ E := by
      have := LinearMap.det_smul (r / R) (LinearMap.id (R := ℝ) (M := E))
      rwa [LinearMap.det_id, mul_one] at this
    rw [h5]
    positivity
  obtain ⟨Θ, hΘ, hΘψ⟩ := exists_supportedFamily_eqOn_ball (isOpen_ball.preimage ha.continuous) hab
    (hus.comp ha.contDiffOn fun x hx => hx) hinj hbij hdet
  have hb : ∀ x : E, HasFDerivAt (fun x => r⁻¹ • (x - p)) (r⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    fun x => ((hasFDerivAt_id x).sub_const p).const_smul r⁻¹
  have hb' : ContDiff ℝ ∞ fun x : E => r⁻¹ • (x - p) :=
    (contDiff_id.sub contDiff_const).const_smul _
  refine ⟨fun x => u (Θ 1 (r⁻¹ • (x - p))), hu.comp ((hΘ.contDiff 1).comp hb'), fun x y h => ?_,
    fun x => ?_, ?_, fun x hx => ?_⟩
  · exact sub_left_injective (smul_right_injective E (inv_ne_zero hr.ne')
      ((hΘ.bijective 1).1 (u.injOn (hsrc _) (hsrc _) h)))
  · have h1 : HasFDerivAt (fun x => u (Θ 1 (r⁻¹ • (x - p)))) _ x :=
      (hu.differentiable (by simp) _).hasFDerivAt.comp x
        (((hΘ.contDiff 1).differentiable (by simp) _).hasFDerivAt.comp x (hb x))
    rw [h1.fderiv]
    exact (hud _).comp ((hΘ.bijective_fderiv 1 _).comp
      (Units.mk0 r⁻¹ (inv_ne_zero hr.ne') • LinearEquiv.refl ℝ E : E ≃ₗ[ℝ] E).bijective)
  · rintro _ ⟨x, rfl⟩
    exact htgt ▸ u.map_source (hsrc _)
  · have h1 : r⁻¹ • (x - p) ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_le_one₀ hr]
      exact mem_closedBall_iff_norm.1 hx
    have h2 : a (r⁻¹ • (x - p)) = x := by simp [a, smul_inv_smul₀ hr.ne']
    simp only [hΘψ.self_of_nhdsSet _ h1, comp_apply, h2]
    exact u.right_inv (htgt ▸ closedBall_subset_ball hrR hx)

end FurtherNotions
