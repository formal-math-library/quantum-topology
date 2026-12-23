/-
The orientation of a planar domain: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Induced
import Canon.Other.Proofs.Lemmas.Manifold.Plane.Orientation

/-!
# The orientation of a planar domain

The proofs orient the complex plane by the frame `(1, i)` and a planar domain as a part of the
plane.  Both orientations are official pull-backs `Manifold.Orientation.comap` of the standard
orientation of Euclidean space `ℝ²`: along the coordinates of the plane and along their restriction
to the domain.

## Main results

* `Published2.Links.ManifoldOrientation.otherEquiv_comap_complex`: the orientation of the plane.
* `Published2.Links.ManifoldOrientation.otherEquiv_comap_planarDomain`: the orientation of a planar
  domain.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.ManifoldOrientation

/-- The coordinates of complex numbers carry the orientation by the basis `(1, i)` to the one by the
standard basis of `ℝ²`. -/
theorem map_repr_orientation {m n : ℕ} (hm : 2 = m) (hn : 2 = n) (h : m = n) :
    _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr h)
        (_root_.Orientation.map (Fin m) Complex.orthonormalBasisOneI.repr.toLinearEquiv
          (Complex.basisOneI.reindex (finCongr hm)).orientation) =
      _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr hn)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by
  subst hm hn
  rw [← Basis.orientation_map, ← Basis.orientation_reindex, ← Basis.orientation_reindex]
  congr 1
  refine Basis.eq_of_apply_eq fun i => ?_
  have : Complex.basisOneI i = Complex.orthonormalBasisOneI i := by
    rw [← Complex.toBasis_orthonormalBasisOneI, OrthonormalBasis.coe_toBasis]
  simp [this, -Complex.coe_basisOneI, -Complex.coe_orthonormalBasisOneI]

/-- The coordinates of the complex plane carry the orientation by the frame `(1, i)` to the standard
orientation of `ℝ²`. -/
theorem preserves_repr :
    (Manifold.Orientation.otherEquiv.symm Canon.Manifold.planeOrientation).Preserves
      (Manifold.Orientation.euclidean 2) Complex.orthonormalBasisOneI.repr := fun x =>
  ⟨Complex.orthonormalBasisOneI.repr.toLinearEquiv, fun v => by
    rw [mfderiv_eq_fderiv]
    exact (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
      (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.fderiv (x := x))).symm,
    map_repr_orientation _ _ _⟩

/-- The coordinates of the complex plane are of class `C¹`. -/
theorem contMDiff_repr : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) 1 Complex.orthonormalBasisOneI.repr :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff

/-- The differentials of the coordinates of the complex plane are bijective. -/
theorem bijective_mfderiv_repr (x : ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Complex.orthonormalBasisOneI.repr x) := by
  obtain ⟨A, hA, -⟩ := preserves_repr x
  exact (funext hA : ⇑A = _) ▸ A.bijective

/-- The orientation of the complex plane by the frame `(1, i)` is the official pull-back of the
standard orientation of `ℝ²` along the coordinates. -/
theorem otherEquiv_comap_complex :
    Manifold.Orientation.otherEquiv ((Manifold.Orientation.euclidean 2).comap
        Complex.orthonormalBasisOneI.repr contMDiff_repr bijective_mfderiv_repr) =
      Canon.Manifold.planeOrientation :=
  (Equiv.eq_symm_apply _).1 (Manifold.Orientation.eq_comap_of_preserves _ _ preserves_repr).symm

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) T]
  [IsManifold (𝓡 1) ∞ T] (D : Canon.Manifold.PlanarDomain T)

/-- The orientation of a planar domain in the proofs is the official pull-back of the standard
orientation of `ℝ²` along the coordinates of the points of the domain, for all planar domains. -/
theorem otherEquiv_comap_planarDomain :
    ∃ (h : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) 1 (Complex.orthonormalBasisOneI.repr ∘ D.val))
      (h' : ∀ x, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2)
        (Complex.orthonormalBasisOneI.repr ∘ D.val) x)),
      Manifold.Orientation.otherEquiv ((Manifold.Orientation.euclidean 2).comap
        (Complex.orthonormalBasisOneI.repr ∘ D.val) h h') = D.orientation := by
  have hD : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) 1 D.val :=
    D.contMDiff_val.of_le (WithTop.coe_le_coe.2 le_top)
  have h := contMDiff_repr.comp hD
  have h' : ∀ x, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2)
      (Complex.orthonormalBasisOneI.repr ∘ D.val) x) := fun x => by
    rw [mfderiv_comp x ((contMDiff_repr _).mdifferentiableAt one_ne_zero)
      ((hD x).mdifferentiableAt one_ne_zero)]
    exact (bijective_mfderiv_repr _).comp (D.bijective_differential_val x)
  refine ⟨h, h', ?_⟩
  rw [← Manifold.Orientation.comap_comp _ _ _ contMDiff_repr bijective_mfderiv_repr hD
    D.bijective_differential_val]
  refine (otherEquiv_comap _ D.val hD D.bijective_differential_val).trans ?_
  rw [otherEquiv_comap_complex]
  rfl

end Published2.Links.ManifoldOrientation
