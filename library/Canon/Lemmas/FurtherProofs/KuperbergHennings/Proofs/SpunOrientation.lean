/-
Positive frames and orientation-preserving maps of spun planar domains.
-/
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SpunDomain.Basic

/-!
# The orientation of a spun domain

A frame of the tangent space of a spun domain is positive when the gradient, followed by the
vectors of the frame in `ℝ² × ℝ²`, has positive determinant.

## Main results

* `FurtherProofs.KuperbergHennings.map_euclidean_eq_orientation`: the criterion for frames.
* `FurtherProofs.KuperbergHennings.preservesAt_euclidean`: the criterion for maps of `ℝ³`.
-/

open Module
open scoped Manifold
open Manifold.SpunDomain

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- The determinant of four vectors of `ℝ² × ℝ²` in the product basis. -/
theorem ambientBasis_det (w : Fin 4 → Ambient) (hn : finrank ℝ Space + 1 = 4) :
    IsDefining.ambientBasis.det (fun i => w (finCongr hn i)) =
      Matrix.det !![(w 0).1 0, (w 1).1 0, (w 2).1 0, (w 3).1 0;
        (w 0).1 1, (w 1).1 1, (w 2).1 1, (w 3).1 1;
        (w 0).2 0, (w 1).2 0, (w 2).2 0, (w 3).2 0;
        (w 0).2 1, (w 1).2 1, (w 2).2 1, (w 3).2 1] := by
  rw [Basis.det_apply, ← Matrix.det_reindex_self (finCongr hn)]
  congr 1
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply,
    IsDefining.ambientBasis, Basis.repr_reindex, Finsupp.mapDomain_equiv_apply,
    Equiv.symm_trans_apply]
  fin_cases i <;> fin_cases j <;> simp [finSumFinEquiv, Fin.addCases]

variable {f : Plane → ℝ} (h : IsDefining f)

/-- A frame of the tangent space of a spun domain is positive when the gradient followed by the
vectors of the frame has positive determinant. -/
theorem map_euclidean_eq_orientation (x : h.Carrier) (A : Space ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
    {w : Fin 4 → Ambient} (hw0 : w 0 = h.normal x)
    (hw : ∀ i : Fin 3, w i.succ =
      mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val x (A (EuclideanSpace.single i 1)))
    (hdet : 0 < Matrix.det !![(w 0).1 0, (w 1).1 0, (w 2).1 0, (w 3).1 0;
        (w 0).1 1, (w 1).1 1, (w 2).1 1, (w 3).1 1;
        (w 0).2 0, (w 1).2 0, (w 2).2 0, (w 3).2 0;
        (w 0).2 1, (w 1).2 1, (w 2).2 1, (w 3).2 1]) :
    _root_.Orientation.map (Fin (finrank ℝ Space)) A
      ((Manifold.Orientation.euclidean 3).toFun 0) = h.orientation.toFun x := by
  have hn : finrank ℝ Space + 1 = 4 := by rw [finrank_euclideanSpace_fin]
  change _root_.Orientation.map (Fin (finrank ℝ Space)) A
    (_root_.Orientation.reindex ℝ Space
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) = _
  rw [← Basis.orientation_reindex, ← Basis.orientation_map, IsDefining.orientation,
    Manifold.Orientation.ofTransverse_toFun]
  refine (Basis.orientation_eq_rayOfNeZero_iff _ _ _).2 ?_
  rw [Manifold.transverseForm_apply]
  refine hdet.trans_eq ((ambientBasis_det w hn).symm.trans (congrArg _ (funext fun i => ?_)))
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hw0
  · have h1 : finCongr hn i.succ = (finCongr finrank_euclideanSpace_fin i).succ := rfl
    have h2 : EuclideanSpace.single (finCongr finrank_euclideanSpace_fin i) (1 : ℝ) =
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) i := by
      simp [Basis.reindex_apply]
    exact (congrArg w h1).trans ((hw _).trans
      (congrArg (fun z => (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val x (A z) : Ambient)) h2))

/-- A map of `ℝ³` into a spun domain preserves the orientation at a point where the gradient
followed by its partial derivatives has positive determinant. -/
theorem preservesAt_euclidean {g : Space → h.Carrier} {v : Space}
    (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g v) {w : Fin 4 → Ambient} (hw0 : w 0 = h.normal (g v))
    (hw : ∀ i : Fin 3, w i.succ = fderiv ℝ (fun v => h.val (g v)) v (EuclideanSpace.single i 1))
    (hdet : 0 < Matrix.det !![(w 0).1 0, (w 1).1 0, (w 2).1 0, (w 3).1 0;
        (w 0).1 1, (w 1).1 1, (w 2).1 1, (w 3).1 1;
        (w 0).2 0, (w 1).2 0, (w 2).2 0, (w 3).2 0;
        (w 0).2 1, (w 1).2 1, (w 2).2 1, (w 3).2 1]) :
    (Manifold.Orientation.euclidean 3).PreservesAt h.orientation g v := by
  have hn : finrank ℝ Space + 1 = 4 := by rw [finrank_euclideanSpace_fin]
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, Ambient) (fun v => h.val (g v)) v = _ :=
    mfderiv_comp (f := g) v (h.contMDiff_val.mdifferentiableAt (by simp)) hg
  rw [mfderiv_eq_fderiv] at h1
  have hw' : ∀ i : Fin 3, w i.succ = mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val (g v)
      (mfderiv (𝓡 3) (𝓡 3) g v (EuclideanSpace.single i 1)) := fun i => by
    rw [hw, h1]
    rfl
  have hli : LinearIndependent ℝ w := by
    by_contra hcon
    refine hdet.ne' ((ambientBasis_det w hn).symm.trans
      (AlternatingMap.map_linearDependent _ _ fun hl => hcon ?_))
    exact (linearIndependent_equiv (finCongr hn)).1 hl
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) g v).toLinearMap := by
    refine LinearMap.injective_of_linearIndependent
      (v := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq ?_
    refine LinearIndependent.of_comp (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val (g v)).toLinearMap ?_
    have h2 : (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val (g v)).toLinearMap ∘
        (mfderiv (𝓡 3) (𝓡 3) g v).toLinearMap ∘ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis =
          w ∘ Fin.succ := funext fun i => by
      have e : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i = EuclideanSpace.single i 1 := by
        simp
      exact (congrArg (fun z => (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val (g v)
        (mfderiv (𝓡 3) (𝓡 3) g v z) : Ambient)) e).trans (hw' i).symm
    exact h2 ▸ hli.comp Fin.succ (Fin.succ_injective 3)
  let A₀ : Space ≃ₗ[ℝ] Space :=
    LinearEquiv.ofInjectiveEndo (mfderiv (𝓡 3) (𝓡 3) g v).toLinearMap hinj
  let A : TangentSpace (𝓡 3) v ≃ₗ[ℝ] TangentSpace (𝓡 3) (g v) := A₀
  exact ⟨A, fun _ => rfl, (Manifold.Orientation.reindex_finCongr_self _ _).trans
    (map_euclidean_eq_orientation h (g v) A hw0 hw' hdet)⟩

end FurtherProofs.KuperbergHennings
