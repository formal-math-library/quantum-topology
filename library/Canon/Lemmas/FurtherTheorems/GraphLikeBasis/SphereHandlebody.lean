/-
Planar handlebodies round banded graphs without ends.
-/
import Canon.Lemmas.Manifold3.HandlebodyInteriorConnected
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.SphereProduct
import Canon.FurtherTheorems.GraphLikeBasis

/-!
# The handlebody round a graph without ends

Let a banded graph lie in an open disc with holes, and let the function `ρ` on this disc be positive
on the graph and show the surface `ρ ≥ 0` as a compact surface with an open collar.  When the graph
has no univalent vertices, the product of this surface and an interval is a handlebody with the
graph at level zero and without points on its boundary, and it lies in the three-sphere.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_isPlanarHandlebody`: this handlebody.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- **The handlebody round a banded graph without ends.**  It is the product of the surface `ρ ≥ 0`
and an interval, with its edges rounded, and lies in the three-sphere. -/
theorem exists_isPlanarHandlebody {R : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    [Nonempty R] {nV nE g : ℕ} (G : Skein.StripGraph R nV nE) (hG : G.pointEnds = ∅)
    (hR : Nonempty (R ≃ₜ interior (Manifold3.discWithHoles g)))
    (hr : Topology.IsDeformationRetract G.support) {ρ : R → ℝ}
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hc : ∀ c, IsCompact {x | c ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) (hpos : ∀ x ∈ G.support, 0 < ρ x) :
    ∃ (o : Manifold.Orientation (𝓡 2) R) (S : ExtendedSurface)
      (H : ExtendedBordismB ExtendedSurface.empty S) (N : ExtendedBordismB S ExtendedSurface.empty)
      (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (κ : H.toBordismB.carrier → R × ℝ),
      H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂ ∧ ∀ point,
        IsPlanarHandlebody G o point (BandedPoints.empty S) H κ := by
  have : ConnectedSpace R := by
    obtain ⟨e⟩ := hR
    have hd : IsConnected (interior (Manifold3.discWithHoles g)) :=
      ⟨⟨_, (e (Classical.arbitrary R)).2⟩, Manifold3.isPreconnected_interior_discWithHoles g⟩
    have := isConnected_iff_connectedSpace.1 hd
    exact e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨o, S, H, N, j₁, j₂, κ, hj, hκ, hi, ho, hrange⟩ := exists_sphereProduct R hρ hc h0
  refine ⟨o, S, H, N, j₁, j₂, κ, hj, fun point =>
    { contMDiff := hκ
      injective := hi
      preserves := ho
      range_eq := ⟨ρ, hρ, hrange, hc, h0⟩
      inside := fun x hx => ?_
      ends := fun i => i.elim0
      points := fun h hh => absurd hh (by simp [hG])
      level := ⟨1, one_pos, fun i => i.elim0⟩
      directed := fun i => i.elim0
      isEmpty := inferInstance
      holes := ⟨g, hR⟩
      retract := hr }⟩
  have hsub : G.pointSurface ⊆ G.support :=
    union_subset_union_left _ (iUnion_mono fun v => iUnion_subset fun _ => Subset.rfl)
  have hx : 0 < ρ x := hpos x (hsub hx)
  obtain ⟨y, hy⟩ := hrange.superset (show ((x, 0) : R × ℝ).2 ^ 2 ≤ ρ x by simpa using hx.le)
  have hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y) := fun y => by
    obtain ⟨A, hA, -⟩ := ho y
    rw [show ⇑(mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y) = A from funext fun v => (hA v).symm]
    exact A.bijective
  refine ⟨y, hy, fun hb => absurd hb (((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
    ((isInteriorPoint_iff_sq_lt hκ hi hbij hρ hrange h0 y).2 ?_))⟩
  rw [hy]
  simpa using hx

end FurtherTheorems.GraphLikeBasis
