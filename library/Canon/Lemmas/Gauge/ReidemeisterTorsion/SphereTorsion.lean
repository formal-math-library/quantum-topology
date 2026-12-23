/-
The torsion of the trivial connection of SU(2) on the sphere of dimension three.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleTorsion
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SphereStars
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SphereThree
import Canon.Lemmas.Gauge.ReidemeisterTorsion.StarHarmonic

/-!
# The torsion of the sphere of dimension three for `SU(2)`

The sphere triangulated by the boundary of the simplex of dimension four has primitives on its
open stars, so the cohomology of the trivial `SU(2)`-connection is that of the cochain complex
of this triangulation: its ranks are `3, 0, 0, 3`.  In the bases given by invertible matrices
`a`, in degree zero, and `b`, the values on the fundamental cycle in degree three, the torsion is
`|det b| / |det a|`, and the triangulation gives one value in every bases, for every system of
frames and harmonic cocycles.

## Main results

* `Gauge.exists_basis_isReidemeisterTorsion_sphere`: the torsion of the sphere.
* `Gauge.eq_sphereBetti_and_exists_isReidemeisterTorsion`: in every bases there is a torsion.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

/-- The trivial `SU(2)`-connection on the sphere of dimension three. -/
noncomputable abbrev suTwoSphereConnection :
    Connection (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.trivial (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- **The torsion of the sphere of dimension three.**  For invertible matrices `a` and `b` there
are bases `h` of the cohomology of the trivial `SU(2)`-connection on the unit sphere of `ℝ⁴`, the
one of degree zero made of the classes of the constant functions `∑ i, a i j • suTwoFrame i` and
the one of degree three made of the classes whose cocycles have the values `b` on the fundamental
cycle, in which `|det b| / |det a|` is a torsion. -/
theorem exists_basis_isReidemeisterTorsion_sphere (hflat : suTwoSphereConnection.IsFlat)
    (a b : Matrix (Fin 3) (Fin 3) ℝ) (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    ∃ h : ∀ q, Module.Basis (Fin (sphereBetti 3 q)) ℝ (suTwoSphereConnection.twistedCohomology q),
      (∀ j : Fin 3, ∃ η : LinearMap.ker (suTwoSphereConnection.covariantExtDerivLinear 0),
        (Submodule.Quotient.mk η : suTwoSphereConnection.twistedCohomology 0) = h 0 j ∧
          ∀ x, η.1.1 x 0 = ∑ i, a i j • suTwoFrame i) ∧
      IsHarmonicBasis suTwoSphereConnection (Manifold.sphereTriangulation 3)
        (fun s j => (openStarB (Manifold.sphereTriangulation 3) s).indicator fun _ => suTwoFrame j)
          (fun _ _ => 1) h
        (sphereCochains (faces (Manifold.sphereTriangulation 3)) a b) ∧
      IsReidemeisterTorsion suTwoSphereConnection (traceForm 2) h (|b.det| / |a.det|) := by
  have hF := faces_sphereTriangulation
  have hdet := det_sphereCochains_ne_zero hF a b ha hb
  obtain ⟨h, hh⟩ := exists_basis_isHarmonicBasis (k := sphereBetti 3)
    (Z := sphereCochains (faces (Manifold.sphereTriangulation 3)) a b)
      isFrameSystem_sphere_specialUnitaryGroup
    (hasStarPrimitives_sphereTriangulation 3 _)
    (fun q p => coboundary_mul_sphereCochains hF a b p q) hdet
  refine ⟨h, fun j => ?_, hh, ?_⟩
  · refine Exists.imp (fun η hc => ⟨hc.1, fun x => ?_⟩) ((hh 0).2 j)
    replace hc := hc.2
    obtain ⟨v, hv⟩ := exists_mem_openStar_singleton (Manifold.sphereTriangulation 3) x
    have hvf : ({v} : Finset (Fin (Manifold.sphereTriangulation 3).numVertices)) ∈ faces
        (Manifold.sphereTriangulation 3) :=
      mem_faces.2 ((Manifold.sphereTriangulation 3).complex.singleton_mem v)
    refine (hc {v} hvf (Finset.card_singleton v) x hv).trans (Finset.sum_congr rfl fun i _ => ?_)
    beta_reduce
    rw [dif_pos ⟨hvf, Finset.card_singleton v⟩, Set.indicator_of_mem hv]
    rfl
  · rw [← value_sphereCochains hF a b ha hb]
    exact isReidemeisterTorsion_value (specialUnitaryGroup_le_unitaryGroup 2)
      (isCompact_specialUnitaryGroup 2)
      (isInvariantInnerProduct_traceForm (specialUnitaryGroup_le_unitaryGroup 2)) hflat
      isFrameSystem_sphere_specialUnitaryGroup hh hdet

/-- **The torsion of the sphere in all bases.**  Bases of the cohomology of the trivial
`SU(2)`-connection on the sphere of dimension three have the lengths `3, 0, 0, 3`, and in each
family of bases the connection has a torsion. -/
theorem eq_sphereBetti_and_exists_isReidemeisterTorsion (hflat : suTwoSphereConnection.IsFlat)
    {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (suTwoSphereConnection.twistedCohomology q)) :
    k = sphereBetti 3 ∧ ∃ t, IsReidemeisterTorsion suTwoSphereConnection (traceForm 2) h t := by
  obtain ⟨h₁, -, -, ht⟩ := exists_basis_isReidemeisterTorsion_sphere hflat 1 1 (by simp) (by simp)
  have hk : k = sphereBetti 3 := funext fun q => by
    simpa using Fintype.card_congr ((h q).indexEquiv (h₁ q))
  subst hk
  exact ⟨rfl, _, ht.basis_change h⟩

/-- **One value on the triangulated sphere.**  In given bases of the cohomology of the trivial
connection on the sphere of dimension three, all systems of frames and harmonic cocycles on the
triangulation by the boundary of a simplex give the same torsion of the cochain complex. -/
theorem value_eq_value_sphereTriangulation {G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)}
    {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)} {k : ℕ → ℕ}
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ ((Connection.trivial (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) G).twistedCohomology q)}
    {r r' : ℕ} {e : Finset (Fin (Manifold.sphereTriangulation 3).numVertices) → Fin r →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Matrix (Fin 2) (Fin 2) ℂ}
    {g : Finset (Fin (Manifold.sphereTriangulation 3).numVertices) → Finset
      (Fin (Manifold.sphereTriangulation 3).numVertices) →
      Matrix (Fin r) (Fin r) ℝ}
    {e' : Finset (Fin (Manifold.sphereTriangulation 3).numVertices) → Fin r' →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Matrix (Fin 2) (Fin 2) ℂ}
    {g' : Finset (Fin (Manifold.sphereTriangulation 3).numVertices) → Finset
      (Fin (Manifold.sphereTriangulation 3).numVertices) →
      Matrix (Fin r') (Fin r') ℝ}
    {Z : ∀ q, Matrix (Face (faces (Manifold.sphereTriangulation 3)) q × Fin r) (Fin (k q)) ℝ}
    {Z' : ∀ q, Matrix (Face (faces (Manifold.sphereTriangulation 3)) q × Fin r') (Fin (k q)) ℝ}
    (hFS : IsFrameSystem (Connection.trivial (𝓡 3) _ G) B (Manifold.sphereTriangulation 3) e g)
    (hFS' : IsFrameSystem (Connection.trivial (𝓡 3) _ G) B (Manifold.sphereTriangulation 3) e' g')
    (hZ : IsHarmonicBasis (Connection.trivial (𝓡 3) _ G) (Manifold.sphereTriangulation 3) e g h Z)
    (hZ' : IsHarmonicBasis (Connection.trivial (𝓡 3) _ G) (Manifold.sphereTriangulation 3) e' g' h
      Z') :
    value (faces (Manifold.sphereTriangulation 3)) g' Z' = value
        (faces (Manifold.sphereTriangulation 3)) g Z := by
  obtain ⟨v, -⟩ := exists_mem_openStar_singleton (Manifold.sphereTriangulation 3)
    ⟨EuclideanSpace.single 0 1, by simp⟩
  exact value_eq_of_hasStarPrimitives hFS hFS' (hasStarPrimitives_sphereTriangulation 3 G) hZ hZ'
    (mem_faces.2 ((Manifold.sphereTriangulation 3).complex.singleton_mem v))

end Gauge
