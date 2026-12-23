/-
Links in thickened surfaces carried to another surface, and the cuts of glued surfaces.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Virtual.StableEquivalence

/-!
# Carrying a link in a thickened surface to another surface

Let `Q` be a link in a thickened surface and `f` a map of its surface to a closed oriented surface
`W` that is injective on the projection of the link and a local diffeomorphism at its points.  The
link with the same heights over the image of the projection is a link in the thickened surface
over `W`, provided that every component of `W` meets this image.

## Main definitions

* `lift`: the link carried to `W`.

## Main results

* `exists_proj_mem`: every nonempty open and closed part of the surface meets the projection.
* `exists_partialDiffeomorph_opens`: an embedding of an open part as a partial diffeomorphism.
* `isCutAlong_symm`: the map from the complement of two discs onto that of a circle gives a cut.
-/

open Set Function Topology Module
open scoped Manifold ContDiff
open Virtual

noncomputable section

namespace FurtherNotions.StableSurfaceLink

section Manifold

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]

/-- The image of a link under a map that is injective on it and a local diffeomorphism at its
points. -/
def linkImage {n : ℕ} [IsManifold J ∞ N] [T2Space N] (L : Knot.Link I M n) (f : M → N)
    (hf : ∀ i t, IsLocalDiffeomorphAt I J ∞ f (L i t)) (hinj : InjOn f L.carrier) :
    Knot.Link J N n where
  toFun i t := f (L i t)
  contMDiff' i t := (hf i t).contMDiffAt.comp t (L.contMDiff i t)
  periodic' i t := congrArg f (L.periodic i t)
  mfderiv_ne_zero' i t h := by
    have h₁ := mfderiv_comp t ((hf i t).mdifferentiableAt (by simp))
      ((L.contMDiff i).mdifferentiable (by simp) t)
    refine L.mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v => ?_)
    refine ((hf i t).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    rw [zero_apply, map_zero]
    exact congrArg (fun A => A v) (h₁.symm.trans h)
  injective' i j s t h := L.injective (hinj (mem_iUnion_of_mem i (mem_range_self s))
    (mem_iUnion_of_mem j (mem_range_self t)) h)

/-- An embedding of an open part of a manifold as a partial diffeomorphism. -/
theorem exists_partialDiffeomorph_opens (U : TopologicalSpace.Opens M) [hU : Nonempty U] {j : U → N}
    (hj : IsLocalDiffeomorph I J ∞ j) (hinj : Injective j) :
    ∃ Φ : PartialDiffeomorph I J M N ∞,
      Φ.source = U ∧ Φ.target = range j ∧ ∀ x : U, Φ x = j x := by
  classical
  have : Nonempty M := hU.map Subtype.val
  let f : M → N := fun x => if h : x ∈ U then j ⟨x, h⟩ else j hU.some
  have hf : ∀ x : U, f x = j x := fun x => dif_pos x.2
  obtain ⟨Φ, h₁, h₂, h₃⟩ := Manifold.exists_partialDiffeomorph_of_injOn (f := f) (U := U)
    (fun x hx => Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val U ⟨x, hx⟩) (hj ⟨x, hx⟩) (.of_forall hf))
    (fun x hx y hy h => congrArg Subtype.val
      (hinj ((hf ⟨x, hx⟩).symm.trans (h.trans (hf ⟨y, hy⟩))))) U.isOpen
  refine ⟨Φ, h₁, h₂.trans ?_, fun x => (congrFun h₃ x).trans (hf x)⟩
  rw [image_eq_range]
  exact congrArg range (funext hf)

end Manifold

/-- Every nonempty open and closed part of the surface meets the projection of the link. -/
theorem exists_proj_mem (P : SurfaceLink) {C : Set P.S} (hC : IsClopen C) (hne : C.Nonempty) :
    ∃ i t, P.proj i t ∈ C := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, t, h⟩ := P.meets (x, 0)
  exact ⟨i, t, (hC.preimage continuous_fst).connectedComponent_subset hx h⟩

section Lift

variable (Q : SurfaceLink) {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) W] [IsManifold (𝓡 2) ∞ W] [T2Space W] [CompactSpace W]
  (o : Manifold.Orientation (𝓡 2) W) (f : PartialDiffeomorph Q.model (𝓡 2) Q.S W ∞)
  (hf : ∀ i t, Q.proj i t ∈ f.source)
  (hW : ∀ C : Set W, IsClopen C → C.Nonempty → ∃ i t, f (Q.proj i t) ∈ C)

/-- The link in a thickened surface carried to another surface by a diffeomorphism of open parts of
the surfaces, with the same heights. -/
def lift : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := W
  orientation := o
  n := Q.n
  link := linkImage Q.link (Prod.map f id)
    (fun i t => .prodMap (f.isLocalDiffeomorphAt _ _ _ (hf i t))
      ((Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph _))
    fun x hx y hy h => by
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hy
      exact Prod.ext (f.injOn (hf i s) (hf k t) (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  mem_interior := Q.mem_interior
  meets x := by
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) W
    obtain ⟨i, t, h⟩ := hW (connectedComponent x.1) isClopen_connectedComponent
      ⟨x.1, mem_connectedComponent⟩
    exact ⟨i, t, (isPreconnected_connectedComponent.prod isPreconnected_univ
      |>.subset_connectedComponent ⟨mem_connectedComponent, trivial⟩) ⟨h, trivial⟩⟩

end Lift

/-- A cut given by the map from the new surface to the old one: the inverse of an orientation
preserving diffeomorphism of the complement of two discs onto the complement of a circle. -/
theorem isCutAlong_symm {P Q : SurfaceLink} (f : PartialDiffeomorph Q.model P.model Q.S P.S ∞)
    (c : Knot.Link P.model P.S 1) (hc : f.target = c.carrierᶜ) {D₁ D₂ : Set Q.S}
    (h₁ : IsSmoothDisc Q.model D₁) (h₂ : IsSmoothDisc Q.model D₂) (hd : Disjoint D₁ D₂)
    (hs : f.source = (D₁ ∪ D₂)ᶜ)
    (ho : ∀ x ∈ f.source, Q.orientation.PreservesAt P.orientation f x) :
    SurfaceLink.IsCutAlong P Q c f.symm := by
  refine ⟨hc, ⟨D₁, D₂, h₁, h₂, hd, hs⟩, fun y hy => ?_⟩
  have hy' : y ∈ f.target := hy
  have hx : f.symm y ∈ f.source := f.map_target hy'
  have hxy : f (f.symm y) = y := f.right_inv hy'
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := f) (ho _ hx) ?_
    (f.mdifferentiableAt (by simp) hx) (f.symm.mdifferentiableAt (by simp) hy)
  refine (Manifold.Orientation.preservesAt_id P.orientation y).congr_of_eventuallyEq ?_
  filter_upwards [f.open_target.mem_nhds hy'] with z hz
  exact (f.right_inv hz).symm

end FurtherNotions.StableSurfaceLink
