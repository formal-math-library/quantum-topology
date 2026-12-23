/-
Integral homology 3-spheres up to diffeomorphism and up to homeomorphism.
-/
import Canon.HomologySphere.HomeoClass
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Proofs.Smoothing
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Manifold3.FiniteType
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs.Isotopy

/-!
# Smooth and topological classes of homology spheres

Homeomorphic smooth 3-manifolds are diffeomorphic, by an isotopic map.  So oriented integral
homology spheres have the same classes up to orientation-preserving diffeomorphism as up to
orientation-preserving homeomorphism.

## Main results

* `Manifold3.diffeomorphic_iff_exists_homeomorphPreserves`: the two relations agree for oriented
  smooth 3-manifolds without boundary.
* `Manifold3.HomologySphereClass.exists_equiv_homeoClass`: the classes of integral homology spheres
  are the same.
-/

open scoped Manifold ContDiff unitInterval

namespace Manifold3

universe u v

/-- **Oriented smooth 3-manifolds without boundary are diffeomorphic if they are homeomorphic**, by
maps that preserve the orientation. -/
theorem diffeomorphic_iff_exists_homeomorphPreserves {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {N : Type v} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N} :
    o.Diffeomorphic o' ↔ ∃ f : M ≃ₜ N, o.HomeomorphPreserves o' f := by
  refine ⟨fun ⟨f, hf⟩ => ⟨f.toHomeomorph,
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => f.mdifferentiable (by simp) x) fun x _ => hf x⟩, fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨Φ, ⟨F⟩⟩ := munkresWhitehead_exists_isotopic_diffeomorph_proved f
  let G (t : I) : M ≃ₜ M := (IsHomeomorph.homeomorph _ (F.prop t)).trans f.symm
  have hG : Continuous fun p : I × M => G p.1 p.2 := f.symm.continuous.comp F.continuous
  have hG0 : G 0 = 1 := Homeomorph.ext fun x =>
    (congrArg f.symm (F.apply_zero x)).trans (f.symm_apply_apply x)
  have h1 := Surface.homeomorphPreserves_of_isotopy (o := o) hG hG0
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1
  have h2 := h1.trans_of_isInteriorPoint hf fun _ _ => BoundarylessManifold.isInteriorPoint
  have h3 : (G 1).trans f = Φ.toHomeomorph := Homeomorph.ext fun x =>
    (f.apply_symm_apply _).trans (F.apply_one x)
  exact ⟨Φ, Manifold.Orientation.preserves_of_homeomorphPreserves (h3 ▸ h2)⟩

/-- **Integral homology spheres up to diffeomorphism and up to homeomorphism are the same**, with
their orientations. -/
theorem HomologySphereClass.exists_equiv_homeoClass :
    ∃ e : HomologySphereClass ≃ HomologySphere.HomeoClass,
      ∀ M h, e (HomologySphereClass.mk M h) = HomologySphere.HomeoClass.mk M h := by
  refine ⟨Quot.congrRight fun ⟨M, _⟩ ⟨N, _⟩ => ?_, fun _ _ => rfl⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
  exact diffeomorphic_iff_exists_homeomorphPreserves

end Manifold3
