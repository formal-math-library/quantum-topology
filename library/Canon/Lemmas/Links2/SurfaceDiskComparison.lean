/-
The disjoint unions of disks in an oriented surface as surfaces over it.
-/
import Canon.FactorizationHomology.SurfaceHomology
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.FactorizationHomology.BoundarylessPlanes
import Canon.Lemmas.InfinityCat.OperadicNerveSingle
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Published2.DiskOpens
import Canon.Published2.InfinityCat.FullSlice
import Canon.Published2.SurfaceFamily

/-!
# Disjoint unions of disks as surfaces over a surface

The open subsets of an oriented surface `M` that are diffeomorphic to a finite disjoint union of
planes are, with the orientation of `M`, objects of the ∞-category of disks, and their inclusions in
`M` are a cocone.

## Main definitions

* `Published2.SurfaceDiskComparison.disks M`: the functor that sends such an open subset to itself,
  as a surface.
* `Published2.SurfaceDiskComparison.inclusions M`: the cocone of the inclusions of these surfaces in
  `M`.
* `Published2.SurfaceDiskComparison.toSlice M`: the map that it gives from the nerve of the
  partially ordered set of these open subsets to the slice over `M` of the ∞-category of surfaces.
-/

universe u

noncomputable section

namespace Published2

section

open CategoryTheory FactorizationHomology Set TopologicalSpace
open scoped Manifold ContDiff

/-- A map of the plane to an oriented surface `M` that is an embedding of manifolds has the same
image as a morphism of oriented surfaces: the map itself or its composite with a reflection. -/
theorem exists_hom_range_eq {M : Surface.{u} false} {h : C(Surface.plane.{u} false, M)}
    (he : Surface.IsEmbedding (Surface.plane.{u} false) M h) :
    ∃ f : Surface.plane.{u} false ⟶ M, range (Surface.Hom.toContinuousMap f) = range h := by
  have := Surface.preconnectedSpace_plane.{u} false
  let o := (Surface.plane.{u} false).orientation
  let S := {p : Surface.plane.{u} false | o.PreservesAt M.orientation h p}
  have hsm (p) : ContMDiffAt (Surface.plane.{u} false).corners M.corners 1 h p :=
    (he.2 p).contMDiffAt.of_le (by simp)
  have hcompl : Sᶜ = {p | o.PreservesAt (-M.orientation) h p} := Set.ext fun p =>
    ⟨fun hp => (Manifold.Orientation.preservesAt_or_neg o M.orientation
        ((he.2 p).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_left hp,
      fun hp hp' => hp'.not_neg hp⟩
  have hopen : IsOpen S := isOpen_iff_eventually.2 fun p hp => hp.eventually (hsm p)
  have hopen' : IsOpen Sᶜ := by
    rw [hcompl]
    exact isOpen_iff_eventually.2 fun p hp => hp.eventually (hsm p)
  rcases isClopen_iff.1 ⟨isOpen_compl_iff.1 hopen', hopen⟩ with hS | hS
  · have hneg (p) : o.PreservesAt (-M.orientation) h p := by
      have hp : p ∈ Sᶜ := by rw [hS]; exact notMem_empty p
      rwa [hcompl] at hp
    let R : Surface.plane.{u} false → Surface.plane.{u} false :=
      ModelDisk.planeMap.{u} (PlaneMap.prod id Neg.neg)
    have hR : IsLocalDiffeomorph (Surface.plane.{u} false).corners
        (Surface.plane.{u} false).corners ∞ R :=
      ModelDisk.isLocalDiffeomorph_planeMap PlaneMap.contDiff_reflection fun p => by
        rw [PlaneMap.det_fderiv_reflection]; norm_num
    have hRR (p) : R (R p) = p := by
      refine (congrArg ModelDisk.ofPlane (PiLp.ext fun i => ?_)).trans (ModelDisk.ofPlane_toPlane p)
      change PlaneMap.prod id Neg.neg (PlaneMap.prod id Neg.neg (ModelDisk.toPlane p)) i = _
      fin_cases i <;> simp
    let h' : C(Surface.plane.{u} false, M) :=
      h.comp ⟨R, ModelDisk.continuous_planeMap
        (PlaneMap.contDiff_reflection (n := ∞)).continuous⟩
    have he' : Surface.IsEmbedding (Surface.plane.{u} false) M h' :=
      ⟨he.1.comp (ModelDisk.planeMap_injective PlaneMap.injective_reflection),
        fun p => (hR p).comp M.corners M (he.2 (R p))⟩
    have hpres : o.Preserves M.orientation h' := fun p => by
      refine Manifold.Orientation.PreservesAt.comp (o' := -o) (f := R) (g := h) ?_
        (Surface.preservesAt_neg_reflection p)
        (he.mdifferentiableAt _) ((hR p).mdifferentiableAt (by simp))
      have := Manifold.Orientation.preservesAt_neg_neg_iff.2 (hneg (R p))
      rwa [Manifold.Orientation.neg_neg] at this
    refine ⟨(⟨h', he', hpres⟩ : Surface.OrientedEmbedding _ M), ?_⟩
    exact (Function.Involutive.surjective hRR).range_comp h
  · exact ⟨(⟨h, he, fun p => (hS ▸ mem_univ p : p ∈ S)⟩ : Surface.OrientedEmbedding _ M), rfl⟩

/-- The plane among the oriented surfaces is diffeomorphic to the plane. -/
def planeDiffeomorph :
    Surface.plane.{u} false ≃ₘ⟮(Surface.plane.{u} false).corners, 𝓡 2⟯
      EuclideanSpace ℝ (Fin 2) where
  toFun := ModelDisk.toPlane
  invFun := ModelDisk.ofPlane
  left_inv := ModelDisk.ofPlane_toPlane
  right_inv := ModelDisk.toPlane_ofPlane
  contMDiff_toFun := ModelDisk.contMDiff_toPlane ∞
  contMDiff_invFun := ModelDisk.contMDiff_ofPlane ∞

/-- A finite disjoint union of disks in an oriented surface `M` is, with the orientation of `M`, a
finite disjoint union of planes. -/
theorem DiskOpens.isDiskUnion_restrict {M : Surface.{u} false} {U : Opens M}
    (hU : U ∈ smoothDiskUnions M.corners 2 M) : (M.restrict U).IsDiskUnion false := by
  obtain ⟨k, V, hV, rfl, e⟩ := hU
  have key (i : Fin k) : ∃ f : Surface.plane.{u} false ⟶ M.restrict (⨆ i, V i),
      range (Surface.Hom.toContinuousMap f) = range (Opens.inclusion (le_iSup V i)) := by
    let g := planeDiffeomorph.{u}.trans (e i).some.symm
    have hh : IsLocalDiffeomorph (Surface.plane.{u} false).corners M.corners ∞
        (Opens.inclusion (le_iSup V i) ∘ g) := fun p =>
      (g.isLocalDiffeomorph p).comp M.corners (⨆ i, V i : Opens M)
        (isLocalDiffeomorph_opens_inclusion (I := M.corners) (le_iSup V i) (g p))
    obtain ⟨f, hf⟩ := exists_hom_range_eq (M := M.restrict (⨆ i, V i))
      (h := ⟨Opens.inclusion (le_iSup V i) ∘ g, hh.contMDiff.continuous⟩)
      ⟨(Set.inclusion_injective (le_iSup V i)).comp g.injective, hh⟩
    exact ⟨f, hf.trans (g.surjective.range_comp (Opens.inclusion (le_iSup V i)))⟩
  choose f hf using key
  refine ⟨k, fun _ => ∅, f, fun _ => Finset.mem_singleton_self _, fun _ => trivial,
    fun i j hij => ?_, eq_univ_of_forall fun x => ?_⟩
  · have h (i) (x) (hx : x ∈ range (Surface.Hom.toContinuousMap (f i))) : x.1 ∈ V i := by
      rw [hf] at hx
      obtain ⟨y, rfl⟩ := hx
      exact y.2
    exact Set.disjoint_left.2 fun x hx hx' =>
      Set.disjoint_left.1 (Opens.coe_disjoint.2 (hV hij)) (h i x hx) (h j x hx')
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
    exact mem_iUnion.2 ⟨i, hf i ▸ ⟨⟨x.1, hi⟩, rfl⟩⟩

end

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open FactorizationHomology InfinityCat

namespace SurfaceDiskComparison

attribute [local instance] uliftCategory

variable (M : Surface.{u} false)

/-- The disjoint unions of disks in `M` as surfaces, with their inclusions in each other. -/
def disks : ULift.{u + 1} (DiskOpens.smoothDiskUnions M.corners 2 M) ⥤ Surface.{u} false where
  obj U := M.restrict U.down.1
  map {U V} f := M.homOfLE (show U.down.1 ≤ V.down.1 from f.down.down)
  map_id U := M.homOfLE_refl U.down.1
  map_comp _ _ := (M.homOfLE_comp _ _).symm

/-- The cocone with the vertex `M` of the inclusions of the disjoint unions of disks in `M`. -/
def inclusions : Limits.Cocone (disks M) where
  pt := M
  ι :=
    { app := fun U => M.ofRestrict U.down.1
      naturality := fun _ _ _ => (M.homOfLE_ofRestrict _).trans (Category.comp_id _).symm }

/-- Every morphism of surfaces has an injective underlying map. -/
theorem injective_forget_map ⦃X Y : Surface.{u} false⦄ (f : X ⟶ Y) :
    Function.Injective ((Surface.forget false).map f) :=
  (Surface.Hom.isEmbedding f).1

/-- A morphism of surfaces is a morphism of families with one member. -/
theorem isHom_single {X Y : Surface.{u} false} (f : X ⟶ Y) :
    OperadicNerve.Fam.IsHom (U := Surface.forget false) (hC := Surface.continuous_comp false)
      (X := ⟨1, fun _ => X⟩) (Y := ⟨1, fun _ => Y⟩) fun i => Sum.inr ⟨i, f⟩ := by
  refine ⟨fun i j g h => ?_, fun i i' _ _ _ h => absurd (Subsingleton.elim i i') h⟩
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (Sum.inr.inj h)
  exact eq_of_heq h ▸ injective_forget_map f

/-- The functor that sends a surface to the family with this one member. -/
def single : Surface.{u} false ⥤ SurfaceFamily.{u} false where
  obj M := ⟨1, fun _ => M⟩
  map f := ⟨fun i => Sum.inr ⟨i, f⟩, isHom_single f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The chains of embeddings of surfaces lie over the pointed set `⟨1⟩`. -/
theorem nerveMap_single_ofNerve_proj :
    (nerveMap single.{u} ≫ Mfld2Op.ofNerve false) ≫ (Mfld2Op.{u} false).2 =
      SSet.const (NFin.pt 1) := by
  ext d x
  refine (Mfld2Op.proj_ofNerve false d _).trans ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

/-- The map from the nerve of the category of oriented surfaces to the ∞-category of oriented
surfaces. -/
def ofNerve : nerve (Surface.{u} false) ⟶ (underlying (Mfld2Op.{u} false).2 : SSet.{u + 1}) :=
  Subcomplex.lift (nerveMap single ≫ Mfld2Op.ofNerve false)
    (range_le_fibre _ _ _ nerveMap_single_ofNerve_proj)

/-- The cocone of the inclusions in the ∞-category of oriented surfaces. -/
def cylinder : nerve (ULift.{u + 1} (DiskOpens.smoothDiskUnions M.corners 2 M)) ⊗ Δ[1] ⟶
    (underlying (Mfld2Op.{u} false).2 : SSet.{u + 1}) :=
  nerveCocone (inclusions M) ≫ ofNerve

/-- It starts at the disjoint unions of disks in `M`. -/
theorem ι₀_cylinder : ι₀ ≫ cylinder M = nerveMap (disks M) ≫ ofNerve := by
  rw [cylinder, ι₀_nerveCocone_assoc]

/-- It ends at `M`. -/
theorem ι₁_cylinder : ι₁ ≫ cylinder M = SSet.const (Mfld2Op.vertex M) := by
  rw [cylinder, ι₁_nerveCocone_assoc]
  exact const_comp _ _

/-- The map from the nerve of the partially ordered set of the disjoint unions of disks in `M` to
the slice over `M` that sends such a union to its inclusion in `M`. -/
def toSlice : nerve (ULift.{u + 1} (DiskOpens.smoothDiskUnions M.corners 2 M)) ⟶
    altSliceOver (yonedaEquiv.symm (Mfld2Op.vertex M)) :=
  altSliceOver.lift ((fst _ Δ[0] ▷ Δ[1]) ≫ cylinder M) (ι₀ ≫ cylinder M) (ι₀_comp_assoc _ _) (by
    rw [ι₁_comp_assoc, ι₁_cylinder, comp_const, yonedaEquiv_symm_zero, comp_const])

/-- Without the inclusions in `M`, a chain of disjoint unions of disks in `M` goes to itself. -/
theorem toSlice_forget : toSlice M ≫ altSliceOver.forget _ = nerveMap (disks M) ≫ ofNerve := by
  rw [toSlice, altSliceOver.lift_forget, ι₀_cylinder]

end SurfaceDiskComparison

end Published2
