/-
The upper half-space of the proofs and the official upper half-spaces.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Geometry.Hyperbolic.RegularSimplex
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianIsometry

/-!
# The upper half-space: distance and Möbius transformations

The proofs about hyperbolic 3-space use the points `(z, t)`, `z ∈ ℂ`, `0 < t`, of the type
`Canon.UpperHalfSpace3`. The official models are `UpperHalfSpace`, with points `(x, y, t)` of `ℝ³`,
and `Hyperbolic.UpperHalfSpace`, with points `(z, t)` of `ℂ × ℝ`. Under the identity of the
coordinates the distances and the Poincaré extensions of Möbius transformations are the same.

## Main results

* `Published2.Links.HalfSpace.eq_metricSpaceAux_iff`: the metric of the proofs is the one given by
  the official hyperbolic distance of `UpperHalfSpace`.
* `Published2.Links.HalfSpace.eq_metricSpaceAux_iff'`: the same for `Hyperbolic.UpperHalfSpace`.
* `Published2.Links.HalfSpace.toOther_poincareExtension`: the Poincaré extensions agree.
* `Published2.Links.HalfSpace.gaussianIsometry_eq`: the isometries of matrices over `ℤ[i]` are the
  official Möbius transformations of these matrices.
-/

noncomputable section

open Topology
open scoped MatrixGroups

namespace Published2.Links.HalfSpace

open Hyperbolic.UpperHalfSpace (toOther toOtherEquiv)

/-! ### The distance -/

/-- The point `(x, y, t)` of the official model in `ℝ³` as the point `(x + i y, t)` of the model of
the proofs; this is a homeomorphism. -/
def point : UpperHalfSpace ≃ₜ Canon.UpperHalfSpace3 where
  toFun p := ⟨⟨p.1 0, p.1 1⟩, p.1 2, p.height_pos⟩
  invFun q := ⟨q.toEuclidean, q.height_pos⟩
  left_inv p := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    have h : Canon.UpperHalfSpace3.toEuclidean ∘
        (fun p : UpperHalfSpace => ⟨⟨p.1 0, p.1 1⟩, p.1 2, p.height_pos⟩) = UpperHalfSpace.coe := by
      funext p
      ext i
      fin_cases i <;> rfl
    rw [h]
    exact continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_induced_dom

/-- The Euclidean coordinates of a point are the same in the two models. -/
theorem toEuclidean_point (p : UpperHalfSpace) : (point p).toEuclidean = p.1 :=
  congrArg UpperHalfSpace.coe (point.symm_apply_apply p)

/-- The distance of the metric of the proofs is the official hyperbolic distance, for all pairs of
points of the upper half-space in `ℝ³`. -/
theorem dist_metricSpaceAux_point (p q : UpperHalfSpace) :
    Canon.UpperHalfSpace3.metricSpaceAux.dist (point p) (point q) =
      UpperHalfSpace.hyperbolicDist p q := by
  show Canon.UpperHalfSpace3.hyperbolicDist _ _ = _
  rw [Canon.UpperHalfSpace3.hyperbolicDist, toEuclidean_point, toEuclidean_point, dist_eq_norm]
  rfl

/-- **The metric of the proofs is the official one**: `Canon.UpperHalfSpace3.metricSpaceAux` is the
one metric space structure on the upper half-space whose distance is
`UpperHalfSpace.hyperbolicDist`, under the identity of the coordinates. -/
theorem eq_metricSpaceAux_iff (m : MetricSpace Canon.UpperHalfSpace3) :
    m = Canon.UpperHalfSpace3.metricSpaceAux ↔
      ∀ p q, m.dist (point p) (point q) = UpperHalfSpace.hyperbolicDist p q := by
  refine ⟨fun h p q => h ▸ dist_metricSpaceAux_point p q, fun h => MetricSpace.ext ?_⟩
  ext a b
  obtain ⟨p, rfl⟩ := point.surjective a
  obtain ⟨q, rfl⟩ := point.surjective b
  exact (h p q).trans (dist_metricSpaceAux_point p q).symm

/-- The distance of the metric of the proofs is the hyperbolic distance of the official model in
`ℂ × ℝ`, for all pairs of points. -/
theorem dist_metricSpaceAux_toOtherEquiv (p q : Hyperbolic.UpperHalfSpace) :
    Canon.UpperHalfSpace3.metricSpaceAux.dist (toOtherEquiv p) (toOtherEquiv q) =
      Hyperbolic.UpperHalfSpace.hyperbolicDist p q :=
  toOther.dist_eq p q

/-- The metric of the proofs is the one metric space structure whose distance is the hyperbolic
distance of the official model in `ℂ × ℝ`. -/
theorem eq_metricSpaceAux_iff' (m : MetricSpace Canon.UpperHalfSpace3) :
    m = Canon.UpperHalfSpace3.metricSpaceAux ↔
      ∀ p q, m.dist (toOtherEquiv p) (toOtherEquiv q) =
        Hyperbolic.UpperHalfSpace.hyperbolicDist p q := by
  refine ⟨fun h p q => h ▸ dist_metricSpaceAux_toOtherEquiv p q, fun h => MetricSpace.ext ?_⟩
  ext a b
  obtain ⟨p, rfl⟩ := toOtherEquiv.surjective a
  obtain ⟨q, rfl⟩ := toOtherEquiv.surjective b
  exact (h p q).trans (dist_metricSpaceAux_toOtherEquiv p q).symm

/-! ### Möbius transformations -/

/-- **The Poincaré extensions agree**: the Poincaré extension of a matrix of `SL(2, ℂ)` in the model
of the proofs is the official one, at every point. -/
theorem toOther_poincareExtension (g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    toOther (Hyperbolic.poincareExtension g p) = (toOther p).poincareExtension g :=
  Hyperbolic.UpperHalfSpace.toOther_smul g p

/-- **The isometries of Gaussian matrices are official Möbius transformations**: the homomorphism
`Canon.UpperHalfSpace3.Gaussian.gaussianIsometry` is the restriction of `Hyperbolic.moebius` to the
matrices with entries in `ℤ[i]`. -/
theorem gaussianIsometry_eq :
    Canon.UpperHalfSpace3.Gaussian.gaussianIsometry =
      Hyperbolic.isometryGroupEquiv.toMonoidHom.comp
        (Hyperbolic.moebius.comp (Matrix.SpecialLinearGroup.map GaussianInt.toComplex)) :=
  MonoidHom.ext fun _ => (Hyperbolic.isometryGroupEquiv_moebius _).symm

/-- The Möbius transformation of a complex matrix is the isometry of a Gaussian matrix exactly when
the entries of the matrix are Gaussian integers. -/
theorem moebius_mem_range_gaussianIsometry_iff (g : SL(2, ℂ)) :
    Hyperbolic.isometryGroupEquiv (Hyperbolic.moebius g) ∈
        Canon.UpperHalfSpace3.Gaussian.gaussianIsometry.range ↔
      ∀ i j, g i j ∈ GaussianInt.toComplex.range := by
  constructor
  · rintro ⟨k, hk⟩ i j
    rw [gaussianIsometry_eq] at hk
    rcases Hyperbolic.eq_or_eq_neg_of_moebius_eq (Hyperbolic.isometryGroupEquiv.injective hk) with
      h | h
    · exact ⟨k i j, congrArg (fun A : SL(2, ℂ) => A i j) h⟩
    · refine ⟨-k i j, ?_⟩
      have := congrArg (fun A : SL(2, ℂ) => A i j) h
      rw [map_neg]
      exact neg_eq_iff_eq_neg.2 this
  · intro h
    choose a ha using h
    refine ⟨⟨Matrix.of a, GaussianInt.toComplex_injective ?_⟩, ?_⟩
    · rw [map_one, ← g.det_coe, Matrix.det_fin_two, Matrix.det_fin_two]
      simp [ha]
    · rw [gaussianIsometry_eq]
      refine congrArg (fun A => Hyperbolic.isometryGroupEquiv (Hyperbolic.moebius A)) ?_
      exact Matrix.SpecialLinearGroup.ext _ _ ha

end Published2.Links.HalfSpace

end
