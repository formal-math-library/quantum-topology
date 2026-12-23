import Canon.Bridge.Proofs.Surgery.OrientedDehnSurgery
import Canon.DehnSurgery.Knot
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Other.Proofs.Lemmas.Knot.SmoothRationalSurgery
import Canon.Other.Proofs.Lemmas.Knot.Tube.TameUniqueness
import Canon.Other.Proofs.Lemmas.Manifold.FillingTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingUnique
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Rational surgery on a knot of the 3-sphere

`Canon.IsRationalSurgery K r N` is a relation between subsets of the 3-sphere and topological
spaces: the knot is surrounded by some topological tube, and the filling is glued by
homeomorphisms. `DehnSurgery.IsKnotFilling T p q N` is the smooth relation, along a given smooth
tube of a smooth knot. For a smooth knot and a smooth 3-manifold `N` the two say the same.

## Main results

* `Published3.Links.nonempty_homeomorph_of_isRationalSurgery`: the coefficient determines the
  result of a rational surgery up to homeomorphism.
* `Published3.Links.isRationalSurgery_iff_isKnotFilling`,
  `Published3.Links.isRationalSurgery_iff_exists_isKnotFilling`
-/

open Canon Metric
open scoped Manifold ContDiff

namespace Published3.Links

/-- Two results of surgery on one knot with one coefficient are homeomorphic. -/
theorem nonempty_homeomorph_of_isRationalSurgery {K : Set SphereThree} {r : OnePoint ℚ}
    {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N'] (h : IsRationalSurgery K r N)
    (h' : IsRationalSurgery K r N') : Nonempty (N ≃ₜ N') := by
  obtain ⟨τ, ho, hS, rfl, hf, hN⟩ := h
  obtain ⟨σ, ho', hS', hK, hf', hN'⟩ := h'
  obtain ⟨e, ψ, hψ, he⟩ :=
    exists_homeomorph_knotExterior (hf.isTube ()) (hf'.isTube ()) ho ho' hS hS' hK
  exact (hN.transfer e (fun _ => ψ) (fun _ t => (he t).symm)
    fun _ C hC => hψ r C hC).nonempty_homeomorph hN'

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q : ℤ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A manifold diffeomorphic to a Dehn filling of the exterior of a knot is one. -/
theorem isKnotFilling_of_diffeomorph {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (h : DehnSurgery.IsKnotFilling T p q M) (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    DehnSurgery.IsKnotFilling T p q N := by
  obtain ⟨h0, o, ho⟩ := h
  obtain ⟨g, hg⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 ho
  have hφ := o.preserves_comap φ.symm (φ.symm.contMDiff.of_le (by simp))
    fun x => (φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  exact ⟨h0, _, (hg.comp_diffeomorph φ hφ.diffeomorph_symm).isOrientedDehnSurgery⟩

/-- A Dehn filling of the exterior of a smooth knot is a rational surgery on the knot. -/
theorem isRationalSurgery_of_isKnotFilling (h : DehnSurgery.IsKnotFilling T p q N) :
    IsRationalSurgery K.carrier
      (if q = 0 then (OnePoint.infty : OnePoint ℚ) else (((p : ℚ) / q : ℚ) : OnePoint ℚ)) N := by
  obtain ⟨h0, o, ho⟩ := h
  have : T2Space N := ho.1
  have hp : (fun _ : Fin 1 => p) = ![p] := by ext i; fin_cases i; rfl
  have hq : (fun _ : Fin 1 => q) = ![q] := by ext i; fin_cases i; rfl
  rw [hp, hq] at ho
  exact (ho.isSmoothRationalSurgery h0).isRationalSurgery

/-- **Rational surgery.** Let the smooth tube `T` of a smooth knot of the 3-sphere preserve
orientation, its parallel being the preferred longitude. A smooth 3-manifold is the topological
result of surgery on the knot with coefficient `p / q` exactly when it is the smooth Dehn filling
of slope `p / q` of the exterior of the tube. -/
theorem isRationalSurgery_iff_isKnotFilling (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hpq : IsCoprime p q) :
    IsRationalSurgery K.carrier
        (if q = 0 then (OnePoint.infty : OnePoint ℚ) else (((p : ℚ) / q : ℚ) : OnePoint ℚ)) N ↔
      DehnSurgery.IsKnotFilling T p q N := by
  refine ⟨fun h => ?_, isRationalSurgery_of_isKnotFilling⟩
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
  obtain ⟨M, hM⟩ := Manifold3.exists_closed_isOrientedDehnSurgery S T hT (p := fun _ => p)
    (q := fun _ => q) fun _ => hpq
  have hf : DehnSurgery.IsKnotFilling T p q M.carrier := ⟨h0, _, hM⟩
  obtain ⟨e⟩ := nonempty_homeomorph_of_isRationalSurgery (isRationalSurgery_of_isKnotFilling hf) h
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  have := e.symm.secondCountableTopology
  have := e.t2Space
  obtain ⟨φ⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e
  exact isKnotFilling_of_diffeomorph hf φ

/-- A smooth 3-manifold is the topological result of surgery on a smooth knot with coefficient
`p / q` exactly when it is the smooth Dehn filling of slope `p / q` along some tube of the knot. -/
theorem isRationalSurgery_iff_exists_isKnotFilling (hpq : IsCoprime p q) :
    IsRationalSurgery K.carrier
        (if q = 0 then (OnePoint.infty : OnePoint ℚ) else (((p : ℚ) / q : ℚ) : OnePoint ℚ)) N ↔
      ∃ T : Knot.Tube K, DehnSurgery.IsKnotFilling T p q N := by
  refine ⟨fun h => ?_, fun ⟨T, hT⟩ => isRationalSurgery_of_isKnotFilling hT⟩
  obtain ⟨T, h0, hT, -⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  exact ⟨T, (isRationalSurgery_iff_isKnotFilling h0 hT hpq).1 h⟩

end Published3.Links
