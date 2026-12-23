/-
Open subsets of a surface that are finite disjoint unions of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ContractiblePlane
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.DiscFinality
import Canon.Published2.DiskOpens

/-!
# Disjoint unions of discs in a surface

In the proofs an open subset of a framed or oriented surface with corners is a disc open if it is
the image of an embedding of a finite disjoint union of planes, where the embedding respects the
framings up to homotopy, or the orientations.  These are the open subsets that are diffeomorphic to
a finite disjoint union of planes.

## Main result

* `Published2.Links.DiscOpens.isDiscOpen_iff`
-/

universe u

noncomputable section

open CategoryTheory FactorizationHomology TopologicalSpace Set
open scoped Manifold ContDiff

namespace Published2.Links.DiscOpens

variable {s : Bool}

/-- The plane among the surfaces is diffeomorphic to the plane. -/
def planeDiffeomorph (s : Bool) :
    Surface.plane.{u} s ≃ₘ⟮(Surface.plane.{u} s).corners, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) where
  toFun := ModelDisk.toPlane
  invFun := ModelDisk.ofPlane
  left_inv := ModelDisk.ofPlane_toPlane
  right_inv := ModelDisk.toPlane_ofPlane
  contMDiff_toFun := ModelDisk.contMDiff_toPlane ∞
  contMDiff_invFun := ModelDisk.contMDiff_ofPlane ∞

/-- The image of an embedding of the plane is diffeomorphic to the plane. -/
theorem nonempty_diffeomorph_of_range_eq {M : Surface.{u} s} {V : Opens M}
    (f : Surface.plane.{u} s ⟶ M) (hf : range (Surface.Hom.toContinuousMap f) = V) :
    Nonempty (V ≃ₘ⟮M.corners, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨g, rfl⟩ := Surface.exists_comp_eq_of_range_subset (M.ofRestrict V) f
    (by rw [Surface.range_ofRestrict, hf])
  have hg := Surface.Hom.isEmbedding g
  have hsurj : Function.Surjective (Surface.Hom.toContinuousMap g) := fun v => by
    obtain ⟨p, hp⟩ : v.1 ∈ range (Surface.Hom.toContinuousMap (g ≫ M.ofRestrict V)) := hf ▸ v.2
    rw [Surface.Hom.toContinuousMap_comp, ContinuousMap.comp_apply] at hp
    exact ⟨p, Subtype.ext ((Surface.toContinuousMap_ofRestrict M V _).symm.trans hp)⟩
  exact ⟨(hg.2.diffeomorphOfBijective ⟨hg.1, hsurj⟩).symm.trans (planeDiffeomorph s)⟩

/-- An open subset diffeomorphic to the plane is the image of an embedding of the plane. -/
theorem exists_range_eq_of_diffeomorph {M : Surface.{u} s} {V : Opens M}
    (e : V ≃ₘ⟮M.corners, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)) :
    ∃ f : Surface.plane.{u} s ⟶ M, range (Surface.Hom.toContinuousMap f) = V := by
  have : ContractibleSpace (M.restrict V) := e.toHomeomorph.contractibleSpace
  obtain ⟨f, hf⟩ := Surface.exists_hom_plane_range_eq_interior (M.restrict V)
  refine ⟨f ≫ M.ofRestrict V, ?_⟩
  have hint : M.corners.interior V = univ := eq_univ_of_forall fun x =>
    ((e.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint
  rw [Surface.Hom.toContinuousMap_comp, ContinuousMap.coe_comp, range_comp, hf]
  exact (congrArg _ hint).trans (image_univ.trans (Surface.range_ofRestrict M V))

/-- **Disc opens.**  An open subset of a framed or oriented surface with corners is the image of an
embedding of a finite disjoint union of planes exactly when it is diffeomorphic to a finite disjoint
union of planes. -/
theorem isDiscOpen_iff {M : Surface.{u} s} {V : Opens M} :
    M.IsDiscOpen V ↔ V ∈ DiskOpens.smoothDiskUnions M.corners 2 M := by
  constructor
  · rintro ⟨D, g, hD, hg⟩
    obtain ⟨k, φ, -, hd, hc, -⟩ := hD.exists_isDisjointUnion
    have hr (i : Fin k) : range (Surface.Hom.toContinuousMap (φ i ≫ g)) =
        Surface.Hom.toContinuousMap g '' range (Surface.Hom.toContinuousMap (φ i)) := by
      rw [Surface.Hom.toContinuousMap_comp, ContinuousMap.coe_comp, range_comp]
    let W (i : Fin k) : Opens M := ⟨range (Surface.Hom.toContinuousMap (φ i ≫ g)),
      (Surface.Hom.isEmbedding (φ i ≫ g)).2.isOpen_range⟩
    refine ⟨k, W, fun i j hij => Opens.coe_disjoint.1 ?_, ?_, fun i =>
      nonempty_diffeomorph_of_range_eq _ rfl⟩
    · change Disjoint (range _) (range _)
      rw [hr, hr]
      exact disjoint_image_of_injective (Surface.Hom.isEmbedding g).1 (hd hij)
    · refine Opens.ext ?_
      rw [Opens.coe_iSup, ← hg]
      change ⋃ i, range (Surface.Hom.toContinuousMap (φ i ≫ g)) = _
      simp_rw [hr]
      rw [← image_iUnion]
      exact (congrArg _ hc).trans image_univ
  · rintro ⟨k, W, hW, rfl, hd⟩
    choose f hf using fun i => exists_range_eq_of_diffeomorph (hd i).some
    obtain ⟨D, g, hD, hg⟩ := Surface.exists_isDiskUnion_range_eq false f fun i j hij => by
      simpa only [hf] using Opens.coe_disjoint.2 (hW hij)
    refine ⟨D, g, hD, ?_⟩
    simp [hg, hf]

end Published2.Links.DiscOpens
