/-
The orientation of the interval over a point.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Canon.Lemmas.Manifold.IntervalOverPoint
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Pullback

/-!
# The orientation of the interval over a point

The proofs orient the product of a point and the unit interval. This orientation is the official one
of the unit interval, pulled back along the projection.

## Main result

* `Published2.Links.ManifoldOrientation.stdOrientation_eq_comap`
-/

open Module Set
open scoped Manifold

noncomputable section

namespace Published2.Links.ManifoldOrientation

/-- The projection to the interval has a bijective differential. -/
theorem bijective_mfderiv_snd_icc (x : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    Function.Bijective (mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) Prod.snd x) := by
  rw [mfderiv_snd]
  have := IntervalOverPoint.subsingleton_euclidean_zero
  exact ⟨fun v w h => Prod.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _) h,
    fun v => ⟨((0 : EuclideanSpace ℝ (Fin 0)), v), rfl⟩⟩

/-- The interval over a point has dimension one. -/
private theorem finrank_model :
    1 = finrank ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) := by
  simp

/-- The second projection of the model space carries the unit vector of increasing parameter, with
its sign in the chart, to the standard orientation of the interval. -/
private theorem congr_frameBasis
    (L : (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
    (hL : ∀ v, L v = v.2) (t : Icc (0 : ℝ) 1) :
    _root_.Orientation.congr L
      ((IntervalOverPoint.frameBasis t).orientation.reindex ℝ _ (finCongr finrank_model)) =
        (_root_.Manifold.Orientation.icc 0 1).toFun t := by
  set u : ℝˣ := Units.mk0 (IntervalOverPoint.chartSign t)
    (IntervalOverPoint.chartSign_ne_zero t) with hu
  set c := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  have hb : (((IntervalOverPoint.frameBasis t).reindex (finCongr finrank_model)).map L).reindex
      (finCongr L.finrank_eq) = (c.unitsSMul fun _ => u).reindex
        (finCongr finrank_euclideanSpace_fin.symm) := by
    refine Basis.eq_of_apply_eq fun i => ?_
    simp only [Basis.reindex_apply, Basis.map_apply, Basis.unitsSMul_apply,
      IntervalOverPoint.frameBasis, hL]
    rw [Subsingleton.elim ((finCongr finrank_model).symm _) (0 : Fin 1),
      Subsingleton.elim ((finCongr _).symm i) (0 : Fin 1), IntervalOverPoint.basis_zero]
    simp [c, Units.smul_def, hu]
  rw [← Basis.orientation_reindex, _root_.Orientation.congr_basis_orientation, hb,
    Basis.orientation_reindex, Basis.orientation_unitsSMul, Finset.univ_unique,
    Finset.prod_singleton]
  show _ = if (t : ℝ) < 1 then _root_.Manifold.Orientation.line
    else -_root_.Manifold.Orientation.line
  split_ifs with ht
  · rw [show u = 1 from Units.ext (if_pos ht), inv_one, one_smul]
    exact (Basis.orientation_reindex _ _).symm
  · rw [show u = -1 from Units.ext (if_neg ht)]
    rw [inv_neg, inv_one, Module.Ray.neg_units_smul, one_smul, _root_.Orientation.reindex_neg]
    exact congrArg Neg.neg (Basis.orientation_reindex _ _).symm

/-- **The interval over a point.** The orientation of the proofs is the pull-back of the standard
orientation of the unit interval. -/
theorem stdOrientation_eq_comap (x : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    (IntervalOverPoint.stdOrientation x).reindex ℝ _ (finCongr (by simp)) =
      ((_root_.Manifold.Orientation.icc 0 1).comap Prod.snd contMDiff_snd
        bijective_mfderiv_snd_icc).toFun x :=
  (Equiv.eq_symm_apply (_root_.Orientation.congr _)).2 (congr_frameBasis _ (fun v => by
    exact DFunLike.congr_fun (mfderiv_snd (I := 𝓡 0) (I' := 𝓡∂ 1)) v) x.2)

end Published2.Links.ManifoldOrientation
