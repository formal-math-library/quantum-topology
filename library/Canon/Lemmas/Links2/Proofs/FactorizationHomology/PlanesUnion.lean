import Canon.Bridge.Proofs.FactorizationHomology.Pattern.PlanesUnion
import Canon.Published2.DiskSurface.Planes

/-!
# Unions of planes

The proofs on factorization homology choose, for every number `n`, a surface covered by `n` disjoint
planes, and use the embeddings between these surfaces that are given by configurations of round
discs.  These surfaces are the official disjoint unions of planes; with all embeddings between them
they are equivalent to the official category of disjoint unions of disks, and the configurations act
there as they do on discs.
-/

universe u

open CategoryTheory FactorizationHomology FactorizationHomology.Bridge

noncomputable section

namespace Published2.Links.PlanesUnion

/-- Two surfaces with disjoint covers by the same surfaces are isomorphic in exactly one way. -/
theorem existsUnique_iso_of_isCover {ι : Type*} {D : ι → Surface.{u} false}
    {K L : Surface.{u} false} {a : ∀ i, D i ⟶ K} {b : ∀ i, D i ⟶ L} (ha : Bridge.IsCover a)
    (hb : Bridge.IsCover b) : ∃! e : K ≅ L, ∀ i, a i ≫ e.hom = b i := by
  obtain ⟨f, hf⟩ := ha.exists_glue _ hb.disjoint
  obtain ⟨g, hg⟩ := hb.exists_glue _ ha.disjoint
  exact ⟨⟨f, g, ha.hom_ext fun i => by rw [← Category.assoc, hf, hg, Category.comp_id],
    hb.hom_ext fun i => by rw [← Category.assoc, hg, hf, Category.comp_id]⟩, hf,
    fun e he => Iso.ext (ha.hom_ext fun i => (he i).trans (hf i).symm)⟩

/-- The copies of the plane cover the official disjoint union of planes. -/
theorem isCover_inclusion (n : ℕ) : Bridge.IsCover (K := (DiskSurface.planes.{u} false n).toSurface)
    fun i : Fin n => DiskSurface.inclusion i (Surface.plane.{u} false) :=
  ⟨DiskSurface.disjoint_inclusion _, fun p =>
    ⟨p.1, (DiskSurface.range_inclusion p.1 (Surface.plane.{u} false)).ge rfl⟩⟩

/-- For every number `n` there is exactly one isomorphism between the surface `planesUnion n` of the
proofs and the official disjoint union of `n` planes that takes the planes which cover the first to
the copies of the plane in the second. -/
theorem existsUnique_iso (n : ℕ) :
    ∃! e : planesUnion.{u} n ≅ (DiskSurface.planes false n).toSurface,
      ∀ i, unionIncl n i ≫ e.hom = DiskSurface.inclusion i (Surface.plane false) :=
  existsUnique_iso_of_isCover (isCover_unionIncl n) (isCover_inclusion n)

/-- The isomorphism from the surface `planesUnion n` to the official disjoint union of planes. -/
def iso (n : ℕ) : planesUnion.{u} n ≅ (DiskSurface.planes false n).toSurface :=
  (existsUnique_iso n).choose

/-- The surface of `n` planes of `unionModel` as an object of the official category of disjoint
unions of disks. -/
def modelDisk (n : ℕ) : DiskSurface.{u} false false :=
  ⟨(unionModel.obj n).1, (unionModel.obj n).2⟩

/-- The surfaces of `unionModel`, with all embeddings between them, are equivalent to the official
category of disjoint unions of disks. -/
theorem isEquivalence_modelDisk : (inducedFunctor modelDisk.{u}).IsEquivalence where
  essSurj := ⟨fun D => by
    obtain ⟨n, ⟨e⟩⟩ := unionModel_covers ⟨D.toSurface, D.property⟩
    exact ⟨n, ⟨(ObjectProperty.fullyFaithfulι _).preimageIso e⟩⟩⟩

/-- The isomorphism keeps the points of the planes. -/
theorem iso_hom_unionIncl {n : ℕ} (i : Fin n) (x : Surface.plane.{u} false) :
    Surface.Hom.toContinuousMap (iso n).hom (Surface.Hom.toContinuousMap (unionIncl n i) x) =
      ⟨i, x⟩ := by
  have e := congrArg (fun f => Surface.Hom.toContinuousMap f x)
    ((existsUnique_iso n).choose_spec.1 i)
  rwa [Surface.Hom.toContinuousMap_comp] at e

/-- The point of the plane which corresponds to a point of the open unit disc. -/
def discPoint (z : Canon.PlaneDisc) : Surface.plane.{u} false :=
  ModelDisk.ofPlane (planePoint (spreadDisc z))

/-- Through the isomorphisms an embedding has the same values at the points of the planes. -/
theorem iso_conj_apply {s r : ℕ} (g : planesUnion.{u} s ⟶ planesUnion r) {i : Fin s} {j : Fin r}
    {x y : Surface.plane.{u} false} (h : Surface.Hom.toContinuousMap (unionIncl s i ≫ g) x =
      Surface.Hom.toContinuousMap (unionIncl r j) y) :
    Surface.Hom.toContinuousMap ((iso s).inv ≫ g ≫ (iso r).hom) ⟨i, x⟩ = ⟨j, y⟩ := by
  rw [← iso_hom_unionIncl i x, ← iso_hom_unionIncl j y, ← h, ← ContinuousMap.comp_apply,
    ← ContinuousMap.comp_apply, ← ContinuousMap.comp_apply]
  simp only [← Surface.Hom.toContinuousMap_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- For every configuration `c` of round discs the morphism of `unionModel` is the embedding of
official disjoint unions of planes which sends the points of the discs as `c` does. -/
theorem unionModel_hom_apply {s r : ℕ} (c : Canon.DiscConfiguration s r) (i : Fin s)
    (z : Canon.PlaneDisc) :
    Surface.Hom.toContinuousMap ((iso.{u} s).inv ≫ unionModel.hom c ≫ (iso r).hom)
        ⟨i, discPoint z⟩ = ⟨(c.toFun (i, z)).1, discPoint (c.toFun (i, z)).2⟩ := by
  refine iso_conj_apply _ ?_
  have e : unionIncl.{u} s i ≫ unionModel.hom c = ((unionSelf r).precomp (spreadConfig c)).1 i :=
    unionIncl_comp_unionGlue _ i
  refine (congrArg (fun f => Surface.Hom.toContinuousMap f (discPoint z)) e).trans
    ((PlanesInto.precomp_apply _ _ _ _).trans ?_)
  rw [spreadConfig_map, spreadMap_spreadDisc]
  rfl

end Published2.Links.PlanesUnion
