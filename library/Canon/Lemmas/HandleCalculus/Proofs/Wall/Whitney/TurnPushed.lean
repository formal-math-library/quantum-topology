/-
Pushed circles in the manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnFrames
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# Orientations of a model and of the tubes pushed into it

A model on a connected set preserves one of the orientations of the model space.  Seen in the
manifold a pushed tube is a positive circle tube for one of the two ways of laying its last two
coordinates into the second plane.

## Main results

* `HandleCalculus.Wall.IsWhitneyModel.exists_orientation`: the orientation of the model.
* `HandleCalculus.Wall.IsWhitneyModel.exists_isCircleTube_pushed`: the positive tube.
-/

open Set Function Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {M : ClosedFour} {F F' : SphereModel → M.carrier}
  {p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {Θ : ℂ × ℂ → M.carrier}
  {N : Set (ℂ × ℂ)}

/-- A model on a connected set preserves an orientation of the model space. -/
theorem IsWhitneyModel.exists_orientation (h : IsWhitneyModel F F' p q Θ N)
    (hc : IsPreconnected N) :
    ∃ o, ∀ z ∈ N, (planesOrientation o).PreservesAt M.orientation Θ z := by
  let o := (finBasis ℝ (ℂ × ℂ)).orientation
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (planesOrientation o)
    M.orientation (n := ∞) (by simp) hc h.isLocalDiffeomorphAt with h' | h'
  · exact ⟨o, h'⟩
  · refine ⟨-o, fun z hz => ?_⟩
    have := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h' z hz)
    rwa [Manifold.Orientation.neg_neg] at this

/-- The reflection of space reverses it. -/
private theorem reverses_flipOne :
    (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3)
      Manifold.flipOne := by
  refine (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff _).2 ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]

/-- The last two coordinates laid the other way. -/
private theorem pushedTube_comp_flipOne (ρ : Circle → ℝ) (r : ℝ) :
    pushedTube ρ r (LinearIsometryEquiv.refl ℝ ℂ) ∘ Prod.map Manifold.flipOne id =
      pushedTube ρ r (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)) := by
  funext ⟨a, θ⟩
  have hn : ‖Manifold.flipOne a‖ = ‖a‖ := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hs : squash r (Manifold.flipOne a) = Manifold.flipOne (squash r a) := by
    rw [squash, squash, hn, map_smul]
  simp only [pushedTube, comp_apply, Prod.map_apply, id_eq, hs, Manifold.flipOne_apply_zero,
    Manifold.flipOne_apply_one, Manifold.flipOne_apply_two]
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp

/-- **A pushed tube is a positive tube** in the manifold, for one of the two ways of laying it. -/
theorem IsWhitneyModel.exists_isCircleTube_pushed (h : IsWhitneyModel F F' p q Θ N)
    {ρ : Circle → ℝ} {r : ℝ} (hP : ∀ τ, IsPushed ρ r τ N) :
    ∃ τ, IsCircleTube M (Θ ∘ pushedTube ρ r τ) := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hin : ∀ τ x, pushedTube ρ r τ x ∈ N := fun τ x =>
    ((hP τ).range_subset (mem_range_self x)).1
  have hloc : ∀ τ, IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (Θ ∘ pushedTube ρ r τ) :=
    fun τ x => IsLocalDiffeomorphAt.comp _ _ ((hP τ).isLocalDiffeomorph_pushedTube x)
      (h.isLocalDiffeomorphAt _ (hin τ x))
  have hinj : ∀ τ, Injective (Θ ∘ pushedTube ρ r τ) := fun τ x y hxy =>
    (hP τ).injective_pushedTube (h.injOn (hin τ x) (hin τ y) hxy)
  let o := (Manifold.Orientation.euclidean 3).prod Surface.circleOrientation
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg o M.orientation (n := ∞) (by simp)
      (isPreconnected_univ : IsPreconnected (univ : Set CircleModel))
      (fun x _ => hloc (LinearIsometryEquiv.refl ℝ ℂ) x) with h' | h'
  · exact ⟨_, hloc _, hinj _, fun x => h' x (mem_univ x)⟩
  · refine ⟨Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ), hloc _, hinj _, ?_⟩
    rw [← pushedTube_comp_flipOne, ← comp_assoc]
    intro x
    refine Manifold.Orientation.PreservesAt.comp (o' := -o) ?_ ?_
      ((hloc _).contMDiff.mdifferentiable (by simp) _) ?_
    · have := Manifold.Orientation.preservesAt_neg_neg_iff.2
        (h' (Prod.map Manifold.flipOne id x) (mem_univ _))
      rwa [Manifold.Orientation.neg_neg] at this
    · show Manifold.Orientation.PreservesAt _ (-(Manifold.Orientation.prod _ _)) _ _
      rw [← Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.PreservesAt.prodMap (reverses_flipOne x.1)
        (Manifold.Orientation.preservesAt_id _ _)
        Manifold.flipOne.differentiableAt.mdifferentiableAt mdifferentiableAt_id
    · exact (Manifold.flipOne.differentiableAt.mdifferentiableAt).prodMap mdifferentiableAt_id

end HandleCalculus.Wall
