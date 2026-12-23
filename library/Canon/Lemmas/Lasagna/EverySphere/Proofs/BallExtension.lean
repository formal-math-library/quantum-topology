/-
Embeddings of a 4-ball extended to the space of its coordinates.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.DiscTheorem
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Models.LasagnaBall.Inclusion

/-!
# Embeddings of a 4-ball in coordinates

Let `j` identify a manifold with the closed unit ball of `ℝ⁴`.  A positive embedding of the manifold
in `ℝ⁴` is, in this coordinate, the restriction of an embedding of `ℝ⁴`, and a positive
diffeomorphism between two such manifolds is the restriction of a diffeomorphism of `ℝ⁴`.

## Main results

* `Lasagna.IsUnitBall.exists_extension`: embeddings extend.
* `Lasagna.IsUnitBall.exists_diffeomorph_comp_eq`: diffeomorphisms extend.
* `Lasagna.IsUnitBall.exists_ball`: balls in coordinates.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna.IsUnitBall

variable {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {j : W → EuclideanSpace ℝ (Fin 4)}
  [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
  {o' : Manifold.Orientation (𝓡∂ 4) W'} {j' : W' → EuclideanSpace ℝ (Fin 4)}

/-- **Embeddings extend.**  A positive embedding of the unit ball in an open set of `ℝ⁴` is the
restriction of a positive embedding of `ℝ⁴` in the open set. -/
theorem exists_extension (hj : IsUnitBall o j) {ψ : W → EuclideanSpace ℝ (Fin 4)}
    (hψ : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ ψ) (hinj : Injective ψ)
    (ho : o.Preserves (Manifold.Orientation.euclidean 4) ψ) {V : Set (EuclideanSpace ℝ (Fin 4))}
    (hV : IsOpen V) (hψV : ∀ x, ψ x ∈ V) :
    ∃ i : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ i ∧ Injective i ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) i ∧
      (∀ v, i v ∈ V) ∧ ∀ x, i (j x) = ψ x := by
  set B := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 with hB
  have he : ContDiffOn ℝ ∞ (ψ ∘ hj.inv) B :=
    contMDiffOn_iff_contDiffOn.1 (hψ.comp_contMDiffOn hj.contMDiffOn_inv)
  have hψd : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) ψ x) := fun x => by
    obtain ⟨A, hA, -⟩ := ho x
    have h : ⇑(mfderiv (𝓡∂ 4) (𝓡 4) ψ x) = ⇑A := funext fun v => (hA v).symm
    rw [h]
    exact A.bijective
  have hd : ∀ z ∈ B, Bijective (fderivWithin ℝ (ψ ∘ hj.inv) B z) := fun z hz => by
    have h1 : Injective (fderivWithin ℝ (ψ ∘ hj.inv) B z) := by
      rw [← mfderivWithin_eq_fderivWithin, mfderiv_comp_mfderivWithin z
        (hψ.mdifferentiableAt (by simp))
        ((hj.contMDiffOn_inv z hz).mdifferentiableWithinAt (by simp))
        (uniqueMDiffOn_closedBall z hz)]
      exact (hψd _).1.comp (hj.injective_mfderivWithin_inv hz)
    exact ⟨h1, LinearMap.surjective_of_injective
      (f := (fderivWithin ℝ (ψ ∘ hj.inv) B z).toLinearMap) h1⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ interior B := by
    rw [hB, interior_closedBall _ one_ne_zero]
    exact mem_ball_self one_pos
  have hdet : 0 < LinearMap.det (fderivWithin ℝ (ψ ∘ hj.inv) B 0).toLinearMap := by
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h0)]
    refine Manifold.Orientation.det_pos_of_preservesAt_euclidean ?_
    obtain ⟨x, hx⟩ : (0 : EuclideanSpace ℝ (Fin 4)) ∈ range j := hj.range_eq ▸ interior_subset h0
    rw [← hx] at h0 ⊢
    refine Manifold.Orientation.PreservesAt.of_comp_right (hj.2.2.2.2 x) ?_
      ((he.contDiffAt (mem_interior_iff_mem_nhds.1 h0)).contMDiffAt.mdifferentiableAt (by simp))
      (hj.contMDiff.mdifferentiableAt (by simp))
    rw [show (ψ ∘ hj.inv) ∘ j = ψ from funext fun x => congrArg ψ (hj.inv_apply x)]
    exact ho x
  obtain ⟨i, hi, hii, hio, hiV, hie⟩ := FloerLinks.Ball.exists_extension_closedBall hV he
    (fun a ha b hb h => by rw [← hj.apply_inv ha, hinj h, hj.apply_inv hb]) hd hdet fun z _ => hψV _
  exact ⟨i, hi, hii, hio, hiV, fun x => (hie _ (hj.mem_closedBall x)).trans
    (congrArg ψ (hj.inv_apply x))⟩

/-- **Diffeomorphisms extend.**  A positive diffeomorphism between two unit balls is the restriction
of a diffeomorphism of `ℝ⁴`. -/
theorem exists_diffeomorph_comp_eq (hj : IsUnitBall o j) (hj' : IsUnitBall o' j')
    (f : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W') (hf : o.Preserves o' f) :
    ∃ F : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4),
      (∀ x, F (j x) = j' (f x)) ∧ F '' closedBall 0 1 = closedBall 0 1 ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) F := by
  obtain ⟨i, hi, hii, hio, -, hie⟩ := hj.exists_extension (ψ := j' ∘ f)
    (hj'.contMDiff.comp f.contMDiff) (hj'.injective.comp f.injective)
    (fun x => (hj'.2.2.2.2 (f x)).comp (hf x) (hj'.contMDiff.mdifferentiableAt (by simp))
      (f.mdifferentiable (by simp) x)) isOpen_univ fun _ => mem_univ _
  have hd : ∀ x, Bijective (fderiv ℝ i x) := fun x => by
    rw [← mfderiv_eq_fderiv]
    exact ((hi x).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨F, -, -, -, hFi⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball isOpen_univ
    (subset_univ _) hi.contMDiff.contDiff.contDiffOn hii.injOn (fun x _ => hd x)
    (Manifold.Orientation.det_pos_of_preservesAt_euclidean (hio 0))
  have hFj : ∀ x, F (j x) = j' (f x) := fun x => (hFi _ (hj.mem_closedBall x)).trans (hie x)
  refine ⟨F, hFj, ?_, ?_⟩
  · calc F '' closedBall 0 1 = range (F ∘ j) := by rw [range_comp, hj.range_eq]
      _ = range (j' ∘ f) := congrArg range (funext hFj)
      _ = closedBall 0 1 := (f.surjective.range_comp j').trans hj'.range_eq
  · have h0 : fderiv ℝ F 0 = fderiv ℝ i 0 := Filter.EventuallyEq.fderiv_eq <|
      Filter.eventually_of_mem (closedBall_mem_nhds _ one_pos) hFi
    refine fun x => Manifold.Orientation.preservesAt_ofModel_of_det_pos _
      (FloerLinks.Ball.det_fderiv_pos_of_bijective isPreconnected_univ
        (F.contMDiff.contDiff.continuous_fderiv (by simp)).continuousOn (fun y _ => ?_) (mem_univ 0)
        (h0 ▸ Manifold.Orientation.det_pos_of_preservesAt_euclidean (hio 0)) (mem_univ x))
    rw [← mfderiv_eq_fderiv]
    exact (F.mfderivToContinuousLinearEquiv (by simp) y).bijective

/-- **Balls in coordinates.**  A ball in the open unit ball of `ℝ⁴` is the image of a ball in each
manifold that is identified with the closed unit ball. -/
theorem exists_ball (hj : IsUnitBall o j) (φ : Ball (Manifold.Orientation.euclidean 4))
    (hφ : φ.image ⊆ ball 0 1) :
    ∃ b : Ball o, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      j (b.toFun p) = φ.toFun p := by
  obtain ⟨b, hb⟩ := φ.exists_image (o' := o) isOpen_ball hφ
    (hj.contMDiffOn_inv.mono ball_subset_closedBall)
    (fun a ha b hb h => by
      rw [← hj.apply_inv (ball_subset_closedBall ha), h, hj.apply_inv (ball_subset_closedBall hb)])
    (fun z hz _ => by
      obtain ⟨x, rfl⟩ : z ∈ range j := hj.range_eq.symm ▸ ball_subset_closedBall hz
      refine Manifold.Orientation.PreservesAt.of_comp_right (hj.2.2.2.2 x) ?_
        ((hj.contMDiffOn_inv.contMDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hz)
          ball_subset_closedBall)).mdifferentiableAt (by simp))
        (hj.contMDiff.mdifferentiableAt (by simp))
      rw [show hj.inv ∘ j = id from funext hj.inv_apply]
      exact o.preservesAt_id x)
    fun z hz _ => by
      rw [hj.isInteriorPoint_iff, hj.apply_inv (ball_subset_closedBall hz)]
      exact mem_ball_zero_iff.1 hz
  refine ⟨b, fun p hp => ?_⟩
  rw [hb]
  exact hj.apply_inv (ball_subset_closedBall (hφ (mem_image_of_mem _ hp)))

end Lasagna.IsUnitBall

end
