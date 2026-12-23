/-
Shrunk 0-handles as balls of a 2-handlebody.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Kirby.Trace
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Shrunk 0-handles

The map of the 0-handle of a 2-handlebody, precomposed with the scaling by a number between `0`
and `1`, is a ball in the interior of the handlebody.

## Main results

* `Lasagna.exists_ball_offcentre`, `Lasagna.exists_ball_smul`: this ball, translated or not.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {o : Manifold.Orientation I W}

/-- A 0-handle shrunk and translated inside itself is a ball. -/
theorem exists_ball_offcentre {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
    (h : IsHandleMaps o T g η) (c : EuclideanSpace ℝ (Fin 4)) {r : ℝ} (hr₀ : 0 < r)
    (hr₁ : ‖c‖ + r < 1) :
    ∃ b : Ball o, ∀ p, b.toFun p = g (c + r • p) := by
  obtain ⟨φ, hg, -, hd, -, hor⟩ := h
  have hnb : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ nhds q := fun q hq =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hq) ball_subset_closedBall
  have hin : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ ⋃ i, Subtype.val '' T.boundaryTorus i := by
    intro q hq
    refine ⟨ball_subset_closedBall hq, fun hU => ?_⟩
    obtain ⟨i, ⟨x, -, hx⟩⟩ := Set.mem_iUnion.1 hU
    have := mem_ball_zero_iff.1 hq
    rw [← hx, norm_eq_of_mem_sphere] at this
    exact lt_irrefl _ this
  have hsm : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1, ContMDiffAt (𝓡 4) I ∞ g q :=
    fun q hq => (hd q (hin q hq)).1.contMDiffAt (hnb q hq)
  have hinj : Set.InjOn g (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun p hp q hq e => by
    have e' := φ.injective ((hg ⟨p, ball_subset_closedBall hp⟩).symm.trans
      (e.trans (hg ⟨q, ball_subset_closedBall hq⟩)))
    exact congrArg Subtype.val (Kirby.Trace.ball_injective (Kirby.attachingMap T) e')
  let shrink : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun p => c + r • p
  let R : ℝ := (1 - ‖c‖) / r
  have hR : 1 < R := (one_lt_div hr₀).2 (by linarith)
  have hmaps : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) R, shrink p ∈ ball 0 1 := fun p hp => by
    rw [mem_ball_zero_iff] at hp ⊢
    have h1 := (lt_div_iff₀ hr₀).1 hp
    have h2 := norm_add_le c (r • p)
    rw [norm_smul, Real.norm_of_nonneg hr₀.le] at h2
    linarith
  have hhd : ∀ p, HasMFDerivAt (𝓡 4) (𝓡 4) shrink p
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) := fun p =>
    (((hasFDerivAt_id (𝕜 := ℝ) p).const_smul r).const_add c).hasMFDerivAt
  refine ⟨
    { toFun := g ∘ shrink
      exists_open' := ?_ }, fun p => rfl⟩
  have hmd : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) R,
      mfderiv (𝓡 4) I (g ∘ shrink) p = (mfderiv (𝓡 4) I g (shrink p)).comp
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) := fun p hp =>
    (((hsm _ (hmaps p hp)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p (hhd p)).mfderiv
  refine ⟨ball 0 R, isOpen_ball, closedBall_subset_ball hR,
    fun p hp => ?_, hinj.comp (fun a _ b _ e => smul_right_injective _ hr₀.ne' (add_left_cancel e)) fun p hp => hmaps p hp,
    fun p hp => ?_, fun p hp => ?_⟩
  · exact ((hsm _ (hmaps p hp)).comp p
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.add (contDiffAt_id.const_smul _)))).contMDiffWithinAt
  · obtain ⟨A, hA, ha⟩ := hor _ (hmaps p hp)
    let S : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      LinearEquiv.smulOfNeZero ℝ _ r hr₀.ne'
    refine ⟨S.trans A, fun v => ?_, ?_⟩
    · rw [hmd p hp]
      exact hA _
    · have key : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
          _root_.Orientation.map _ S x = x := fun x => by
        refine (_root_.Orientation.map_eq_iff_det_pos x _ (Fintype.card_fin _)).2 ?_
        have e : (S : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
            r • LinearMap.id := rfl
        rw [e, LinearMap.det_smul, LinearMap.det_id, mul_one]
        positivity
      refine Eq.trans ?_ ha
      refine congrArg (_root_.Orientation.reindex ℝ _ _) ?_
      refine Eq.trans ?_ (congrArg (_root_.Orientation.map _ A) (key _))
      exact Manifold.Orientation.map_trans_apply S A _
  · obtain ⟨A, hA, -⟩ := hor _ (hmaps p hp)
    refine ((hsm _ (hmaps p hp)).mdifferentiableAt (by simp))
      |>.isInteriorPoint_of_surjective_mfderiv (fun w => ?_)
        BoundarylessManifold.isInteriorPoint
    exact ⟨A.symm w, (hA _).symm.trans (A.apply_symm_apply w)⟩

/-- A 0-handle shrunk by a factor below one is a ball. -/
theorem exists_ball_smul {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
    (h : IsHandleMaps o T g η) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    ∃ b : Ball o, ∀ p, b.toFun p = g (r • p) := by
  obtain ⟨b, hb⟩ := exists_ball_offcentre h 0 hr₀ (by simpa using hr₁)
  exact ⟨b, fun p => by simpa using hb p⟩

end Lasagna

end
