/-
Irreducible manifolds bounded by a surface with a sphere among its components.
-/
import Canon.Bridge.Proofs.Waldhausen.SphereComponents
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Proofs.Irreducible
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.SmoothRel
import Canon.Lemmas.Topology.SphereCone
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# Spheres in the boundary

If the union of two manifolds along an incompressible surface is simply connected, then the surface
consists of spheres.  A connected irreducible manifold with a sphere in its boundary is a ball, so
two such manifolds bounded by the same surface are equivalent.

## Main results

* `UniversalPairing.nonempty_homeomorph_sphere_of_isUnionAlong`
* `UniversalPairing.equiv_of_sphere`
-/

open scoped Manifold ContDiff
open Set Function Topology Metric BordismB Manifold FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S} {X : ClosedOrientedManifold 3}
variable {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {i : A.carrier → X.carrier}
  {j : B.carrier → X.carrier}

/-- The components of the surface are those of the wall in a union. -/
theorem nonempty_homeomorph_component_zeros (h : A.IsUnionAlong B a b X i j) {g : X.carrier → ℝ}
    (hg : ∀ x, g x = 0 ↔ ∃ p, i (A.boundaryMap p) = x) (p : S.carrier) :
    Nonempty (connectedComponent p ≃ₜ
      connectedComponentIn {x | g x = 0} (i (A.boundaryMap p))) := by
  have he : IsEmbedding (i ∘ A.boundaryMap) :=
    (h.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.1).isEmbedding.comp
      A.isBoundary_boundaryMap.2.1
  have h1 := he.image_connectedComponentIn_eq univ p
  rw [connectedComponentIn_univ, image_univ,
    show range (i ∘ A.boundaryMap) = {x | g x = 0} from ext fun x => (hg x).symm] at h1
  exact ⟨(he.homeomorphImage _).trans (Homeomorph.setCongr h1)⟩

/-- **A simply connected union along an incompressible surface**: the surface consists of
spheres. -/
theorem nonempty_homeomorph_sphere_of_isUnionAlong (h : A.IsUnionAlong B a b X i j)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p))
    [SimplyConnectedSpace X.carrier] (p : S.carrier) :
    Nonempty (connectedComponent p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨g, hg, hreg, h0, -, h2, -, h4⟩ := exists_wallFunction h
  obtain ⟨h5, h6⟩ := injectsIn_range_union h hSA hSB h0
  have hinj : WaldhausenSphere.InjectsIn g univ :=
    WaldhausenSphere.injectsIn_of_halves hg hreg (fun x _ => by simp)
      (by rw [univ_inter, ← h4]; exact h6) (by rw [univ_inter, ← h2]; exact h5)
  have hnull : ∀ γ : C(Circle, {x // g x = 0}), γ.Nullhomotopic := fun γ => by
    obtain ⟨F, hF, -, hFγ⟩ := (WaldhausenSphere.nullhomotopic_iff_exists_disc (Z := univ) _).1
      ((Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace
        ⟨fun u => (γ u : X.carrier), by fun_prop⟩).comp_right
          ⟨fun x => ⟨x, mem_univ x⟩, continuous_id.subtype_mk _⟩)
    exact hinj F γ hF (mapsTo_univ _ _) fun u => (hFγ u).symm
  obtain ⟨e⟩ := nonempty_homeomorph_component_zeros h h0 p
  obtain ⟨e'⟩ := WaldhausenSphere.nonempty_homeomorph_component_sphere hg hreg hnull
    ((h0 _).2 ⟨p, rfl⟩)
  exact ⟨e.trans e'⟩

/-- **A connected irreducible manifold with a sphere in its boundary is a ball.** -/
theorem nonempty_homeomorph_closedBall [ConnectedSpace A.carrier]
    (hA : Manifold3.IsIrreducible A.carrier) {p : S.carrier}
    (hp : Nonempty (connectedComponent p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Nonempty (A.carrier ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨a, ha⟩ := A.exists_isCollar
  obtain ⟨X, i, j, h⟩ := SigmaManifold.exists_isUnionAlong ha ha
  obtain ⟨g, hg, hreg, h0, h1, h2, -⟩ := exists_wallFunction h
  have hi := (h.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.1).isEmbedding
  obtain ⟨e⟩ := nonempty_homeomorph_component_zeros h h0 p
  obtain ⟨e'⟩ := hp
  obtain ⟨f⟩ := Canon.Chartwise.IsCompactSide.nonempty_homeomorph_closedBall (h := g)
    ⟨hg, hreg, (isClosed_le continuous_const hg.continuous).isCompact⟩
    (h1 ▸ spheresBoundBalls_image_compl_range hi
      (h1 ▸ isOpen_lt continuous_const hg.continuous) hA) ((h0 _).2 ⟨p, rfl⟩) ⟨e.symm.trans e'⟩
  have h3 := hi.image_connectedComponentIn_eq univ (A.boundaryMap p)
  rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ, image_univ, h2] at h3
  exact ⟨(hi.toHomeomorph.trans (Homeomorph.setCongr (h2.trans h3))).trans f⟩

/-- The surface is the boundary sphere if the manifold is a ball. -/
theorem exists_homeomorph_sphere (f : A.carrier ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ e : S.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ p, (f (A.boundaryMap p) : EuclideanSpace ℝ (Fin 3)) = e p := by
  have hb : ∀ x, x ∈ range A.boundaryMap ↔ ‖(f x : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun x => by
    rw [A.isBoundary_boundaryMap.2.2.1, ← TopManifold.boundary_eq_modelBoundary,
      ← TopManifold.preimage_boundary f, TopManifold.boundary_closedBall]
    rfl
  let u : S.carrier → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun p =>
    ⟨f (A.boundaryMap p), mem_sphere_zero_iff_norm.2 ((hb _).1 ⟨p, rfl⟩)⟩
  have hu : Continuous u := (continuous_subtype_val.comp
    (f.continuous.comp A.isBoundary_boundaryMap.2.1.continuous)).subtype_mk _
  have hub : Bijective u := by
    refine ⟨fun p q h => ?_, fun v => ?_⟩
    · exact A.isBoundary_boundaryMap.2.1.injective
        (f.injective (Subtype.ext (Subtype.mk_eq_mk.1 h)))
    · obtain ⟨p, hp⟩ := (hb (f.symm ⟨v, sphere_subset_closedBall v.2⟩)).2 (by simp)
      exact ⟨p, Subtype.ext (by simp [u, hp])⟩
  exact ⟨hu.homeoOfEquivCompactToT2 (f := Equiv.ofBijective u hub), fun p => rfl⟩

/-- **Irreducible manifolds with a sphere in the boundary**: two of them which are connected and
bounded by the same surface are equivalent. -/
theorem equiv_of_sphere [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    (hA : Manifold3.IsIrreducible A.carrier) (hB : Manifold3.IsIrreducible B.carrier)
    {p : S.carrier}
    (hp : Nonempty (connectedComponent p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    A.Equiv B := by
  obtain ⟨f⟩ := nonempty_homeomorph_closedBall hA hp
  obtain ⟨f'⟩ := nonempty_homeomorph_closedBall hB hp
  obtain ⟨e, he⟩ := exists_homeomorph_sphere f
  obtain ⟨e', he'⟩ := exists_homeomorph_sphere f'
  refine equiv_of_homeomorph (fun x => ⟨p, by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _⟩)
    (f.trans ((Homeomorph.SphereCone.coneHomeomorph (e.symm.trans e')).trans f'.symm)) fun q => ?_
  refine f'.injective (Subtype.ext ?_)
  rw [he', Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
    Homeomorph.SphereCone.coneHomeomorph_apply, he,
    Homeomorph.SphereCone.cone_of_norm_eq_one _ (mem_sphere_zero_iff_norm.1 (e q).2)]
  simp

end UniversalPairing
