import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.Links2.Proofs.DiskComparison.Comparison
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DisksOver
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.SurfaceDiscOpens
import Canon.Published2.SurfaceDiskComparison

/-!
# From the disks in an oriented surface to the disks over it

The official comparison functor sends the open subsets of an oriented surface `M` that are disjoint
unions of disks to their inclusions in `M`.  The proofs choose a parametrisation of each such open
subset, an embedding of a disjoint union of planes in `M`, and use these embeddings, also for framed
surfaces, with the slice in place of the fat slice.  For oriented surfaces the embeddings are
isomorphic to the inclusions over `M`, so that the two functors are equivalent.

## Main results

* `Published2.Links.DiskComparison.exists_iso_disks`: the diagrams of surfaces.
* `Published2.Links.DiskComparison.exists_isEquivalence_discsMap`: the functors to the ∞-category of
  disks over `M`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits FactorizationHomology
open InfinityCat
open Published2.SurfaceDiskComparison (disks inclusions comparison cylinder ofNerve)

noncomputable section

namespace Published2.Links.DiskComparison

section TopChains

variable {T C J : Type (u + 1)} [Preorder T] [Category.{u} C] [Category.{u} J] (f : J ⥤ T)
  (G : WithTop T ⥤ C)

/-- A diagram on a partially ordered set with a greatest element added is a cocone, here on the
objects of `J` through `f`. -/
def topCocone : Cocone (f ⋙ (WithTop.coe_mono (α := T)).functor ⋙ G) where
  pt := G.obj ⊤
  ι :=
    { app _ := G.map (homOfLE le_top)
      naturality _ _ g := (G.map_comp ((WithTop.coe_mono (α := T)).functor.map (f.map g))
        (homOfLE le_top)).symm.trans (Category.comp_id (G.map _)).symm }

/-- The functor that is `f` at `0` and constant with the greatest element as value at `1`. -/
def topCone : Fin 2 × J ⥤ WithTop T where
  obj
    | (0, j) => (f.obj j : WithTop T)
    | (1, _) => ⊤
  map {p q} g := homOfLE <| match p, q, g with
    | (0, _), (0, _), g => WithTop.coe_le_coe.2 (leOfHom (f.map g.2))
    | (0, _), (1, _), _ => le_top
    | (1, _), (0, _), g => absurd (leOfHom g.1) (by decide : ¬(1 : Fin 2) ≤ 0)
    | (1, _), (1, _), _ => le_top

theorem topCone_comp : topCone f ⋙ G = transformationFunctor (topCocone f G).ι := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, U⟩
    fin_cases i <;> rfl
  · rintro ⟨i, U⟩ ⟨j, V⟩ g
    fin_cases i <;> fin_cases j
    · exact heq_of_eq (Category.id_comp (G.map _)).symm
    · exact heq_of_eq (Category.comp_id (G.map _)).symm
    · exact absurd (leOfHom g.1) (by decide : ¬(1 : Fin 2) ≤ 0)
    · exact heq_of_eq ((G.map_id ⊤).trans (Category.id_comp (𝟙 (G.obj ⊤))).symm)

/-- The chains continued by the greatest element are a map to the slice over its image, with the
cocone above. -/
theorem whiskerRight_slimCocone_of_topChain {X : SSet.{u + 1}} (N : nerve C ⟶ X) {x : X _⦋0⦌}
    {k : nerve J ⟶ overVertex x} (hk : ∀ m (c : (nerve J).obj m), (k.app m c).1 =
      N.app (op ⦋m.unop.len + 1⦌) (topChain (c ⋙ f) ⋙ G)) :
    k ▷ Δ[1] ≫ altSliceOver.slimCocone x = nerveCocone (topCocone f G) ≫ N := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨c, t⟩ => ?_
  refine (altSliceOver.slimCocone_app _ (k.app m c) t).trans ?_
  refine (congrArg (X.map _) (hk m c)).trans ?_
  refine (NatTrans.naturality_apply N _ _).symm.trans ?_
  refine congrArg (N.app m) ?_
  change _ = (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' c ⋙
    transformationFunctor _
  rw [← topCone_comp]
  have key : ComposableArrows.whiskerLeft (topChain (c ⋙ f))
      (SimplexCategory.toCat.map
        (overVertex.collapseMap m.unop (stdSimplex.objEquiv t))).toFunctor =
      (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' c ⋙ topCone f := by
    refine preorderChain_ext fun i => ?_
    change (topChain _).obj (if (stdSimplex.objEquiv t).toOrderHom i = 0 then i.castSucc else
      Fin.last _) = (topCone f).obj ((stdSimplex.objEquiv t).toOrderHom i, c.obj i)
    generalize (stdSimplex.objEquiv t).toOrderHom i = j
    fin_cases j
    · exact topChain_obj_castSucc _ i
    · exact topChain_obj_last _
  exact congrArg (fun P : ComposableArrows (WithTop T) m.unop.len => P ⋙ G) key

end TopChains

attribute [local instance] uliftCategory

/-- Surfaces with the same image in a surface are isomorphic over it. -/
theorem exists_iso_of_range_eq {s : Bool} {A B M : Surface.{u} s} (f : A ⟶ M) (g : B ⟶ M)
    (h : Set.range (Surface.Hom.toContinuousMap f) = Set.range (Surface.Hom.toContinuousMap g)) :
    ∃ e : A ≅ B, e.hom ≫ g = f := by
  have := Surface.mono_of_hom f
  have := Surface.mono_of_hom g
  obtain ⟨j, hj⟩ := Surface.exists_comp_eq_of_range_subset g f h.subset
  obtain ⟨k, hk⟩ := Surface.exists_comp_eq_of_range_subset f g h.superset
  exact ⟨⟨j, k, (cancel_mono f).1 (by simp [hj, hk]), (cancel_mono g).1 (by simp [hj, hk])⟩, hj⟩

variable (M : Surface.{u} false)

/-- The members of `Disj(M)` as the open disks of the proofs. -/
def openDisksFunctor : CategoryTheory.Functor.{u, u + 1}
    (ULift.{u + 1} (DiskOpens.smoothDiskUnions M.corners 2 M)) (Mfld2Op.DiscOpens M) where
  obj U := (DiscOpens.discOpensEquiv M).symm U.down
  map f := homOfLE ((DiscOpens.discOpensEquiv M).symm.monotone f.down.down)

/-- The diagram `discsFunctor M` of the proofs as a cocone with vertex `M` on `Disj(M)`. -/
abbrev discsCocone :=
  topCocone (openDisksFunctor M) (Mfld2Op.discsFunctor M)

/-- **The diagram of the disks in an oriented surface.**  For every oriented surface `M`, the
diagram `discsFunctor M` of the proofs has at the members of `Disj(M)` surfaces that are naturally
isomorphic to these open subsets, and its maps from them to its last surface `M` are the
inclusions. -/
theorem exists_iso_disks :
    ∃ e : openDisksFunctor M ⋙ (WithTop.coe_mono (α := Mfld2Op.DiscOpens M)).functor ⋙
        Mfld2Op.discsFunctor M ≅ disks M,
      ∀ U, e.hom.app U ≫ (inclusions M).ι.app U = (discsCocone M).ι.app U := by
  have h (U : ULift.{u + 1} (DiskOpens.smoothDiskUnions M.corners 2 M)) :
      ∃ e : (openDisksFunctor M ⋙ (WithTop.coe_mono (α := Mfld2Op.DiscOpens M)).functor ⋙
          Mfld2Op.discsFunctor M).obj U ≅ (disks M).obj U,
        e.hom ≫ (inclusions M).ι.app U = (discsCocone M).ι.app U := by
    refine exists_iso_of_range_eq _ _ ?_
    refine (congrArg (fun f => Set.range (Surface.Hom.toContinuousMap f))
      (Mfld2Op.discsFunctor_map_top M _)).trans ?_
    exact (Mfld2Op.range_discHom ((DiscOpens.discOpensEquiv M).symm U.down)).trans
      (Subtype.range_coe (s := (U.down.1 : Set M))).symm
  choose e he using h
  refine ⟨NatIso.ofComponents e fun {U V} f => ?_, he⟩
  have := Surface.mono_of_hom ((inclusions M).ι.app V)
  rw [← cancel_mono ((inclusions M).ι.app V), Category.assoc, he, Category.assoc,
    (inclusions M).w, he]
  exact (discsCocone M).w f

/-- The morphisms to `M` from disjoint unions of disks. -/
abbrev DisksOver : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : Over M => X.left.IsDiskUnion false

/-- These morphisms are a cocone with vertex `M`. -/
def overCocone :
    Cocone (ObjectProperty.ι (fun X : Over M => X.left.IsDiskUnion false) ⋙ Over.forget M) :=
  (Over.forgetCocone M).whisker (ObjectProperty.ι _)

/-- The morphisms to `M` from disjoint unions of disks as surfaces over `M`. -/
def overToSlice : nerve (DisksOver M) ⟶ altSliceOver (yonedaEquiv.symm (Mfld2Op.vertex M)) :=
  altSliceOver.liftCocone (nerveCocone (overCocone M) ≫ ofNerve) (by
    rw [ι₁_nerveCocone_assoc]
    exact const_comp _ _)

/-- The morphisms to `M` from disjoint unions of disks as objects of the official ∞-category of
disks over `M`. -/
def ofDisksOver : nerve (DisksOver M) ⟶
    (fullSlice (Mfld2Op.disksPart false) (yonedaEquiv.symm (Mfld2Op.vertex M)) : SSet.{u + 1}) :=
  Subcomplex.lift (overToSlice M) (by
    rintro m _ ⟨σ, rfl⟩
    change (overToSlice M ≫ altSliceOver.forget _ ≫ Subcomplex.ι _).app m σ ∈
      (Disk2Op false false).obj m
    rw [← Category.assoc, overToSlice, altSliceOver.liftCocone_forget, ι₀_nerveCocone_assoc]
    exact fun v i => (σ.obj (v.toOrderHom 0)).property)

theorem ofDisksOver_ι : ofDisksOver M ≫ Subcomplex.ι _ = overToSlice M :=
  Subcomplex.lift_ι _ _

section

variable {J : Type (u + 1)} [Category.{u} J] {F : J ⥤ Surface.{u} false}
  (ι : F ⟶ (Functor.const J).obj M) (hF : ∀ j, (F.obj j).IsDiskUnion false)

/-- A cocone with vertex `M` on disjoint unions of disks as a diagram of morphisms to `M`. -/
def liftOver : J ⥤ DisksOver M :=
  ObjectProperty.lift _ (Over.lift F ι) hF

/-- In the official ∞-category of disks over `M` such a diagram is the map with this cocone. -/
theorem nerveMap_liftOver {k : nerve J ⟶ (fullSlice (Mfld2Op.disksPart false)
      (yonedaEquiv.symm (Mfld2Op.vertex M)) : SSet.{u + 1})}
    (hk : (k ≫ Subcomplex.ι _) ▷ Δ[1] ≫ altSliceOver.cocone (Mfld2Op.vertex M) =
      nerveCocone ⟨M, ι⟩ ≫ ofNerve) :
    nerveMap (liftOver M ι hF) ≫ ofDisksOver M = k := by
  refine (cancel_mono (Subcomplex.ι _)).1 (altSliceOver.hom_ext_cocone (Eq.trans ?_ hk.symm))
  rw [Category.assoc, ofDisksOver_ι, comp_whiskerRight_assoc, overToSlice,
    altSliceOver.liftCocone_cocone]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ofNerve) (nerveMap_whiskerRight_nerveHomotopy (liftOver M ι hF) _))

end

/-- The official comparison functor is the diagram of the inclusions. -/
theorem nerveMap_inclusions : nerveMap (liftOver M (inclusions M).ι fun U =>
    DiskOpens.isDiskUnion_restrict U.down.2) ≫ ofDisksOver M = comparison M :=
  nerveMap_liftOver M _ _ ((congrArg (fun f => f ▷ Δ[1] ≫ _) (Subcomplex.lift_ι _ _)).trans
    (altSliceOver.liftCocone_cocone (cylinder M) (SurfaceDiskComparison.ι₁_cylinder M)))

/-- The chains of members of `Disj(M)` as chains of the open disks of the proofs. -/
def openDisksMap : nerve (ULift.{u + 1} (DiskOpens.smoothDiskUnions M.corners 2 M)) ⟶
    nerve.{u + 1} (Mfld2Op.DiscOpens M) where
  app _ := ↾fun c => c ⋙ openDisksFunctor M
  naturality _ _ _ := rfl

/-- The functor of the proofs is the diagram of the parametrisations. -/
theorem nerveMap_discsCocone : nerveMap (liftOver M (discsCocone M).ι fun U =>
      Mfld2Op.isDiskUnion_discSurface ((openDisksFunctor M).obj U)) ≫ ofDisksOver M =
    openDisksMap M ≫ Mfld2Op.discsMap M ≫
      altSliceOver.ofSlimOn (Mfld2Op.vertex M) (Mfld2Op.disksPart false) := by
  refine nerveMap_liftOver M _ _ ?_
  have h := whiskerRight_slimCocone_of_topChain (openDisksFunctor M) (Mfld2Op.discsFunctor M)
    ofNerve (k := openDisksMap M ≫ Mfld2Op.discsMap M ≫ Subcomplex.ι _) fun _ _ => rfl
  rw [← altSliceOver.ofSlim_cocone, ← comp_whiskerRight_assoc] at h
  exact h

/-- **The disks in an oriented surface.**  For every oriented surface `M`, an equivalence of the
∞-category of disks over `M` of the proofs with the official one carries the map `discsMap M` of the
proofs to a functor that is naturally equivalent to the official comparison functor. -/
theorem exists_isEquivalence_discsMap : ∃ e : (Mfld2Op.memberSlice M : SSet.{u + 1}) ⟶
      (fullSlice (Mfld2Op.disksPart false) (yonedaEquiv.symm (Mfld2Op.vertex M)) : SSet.{u + 1}),
    IsEquivalence e ∧
      AreNaturallyEquivalent (openDisksMap M ≫ Mfld2Op.discsMap M ≫ e) (comparison M) := by
  have : Quasicategory (underlying (Mfld2Op.{u} false).2 : SSet.{u + 1}) :=
    DisksOver.quasicategory_underlying
  have : Quasicategory (Mfld2Op.disksPart.{u} false : SSet.{u + 1}) :=
    DisksOver.quasicategory_preimage_memberSubcomplex (Surface.IsDiskUnion false)
  obtain ⟨e, he⟩ := exists_iso_disks M
  refine ⟨_, isEquivalence_ofSlimOn (Mfld2Op.disksPart false) (Mfld2Op.vertex M),
    (congrArg₂ AreNaturallyEquivalent (nerveMap_discsCocone M) (nerveMap_inclusions M)).mp ?_⟩
  refine (CoherentNerve.areNaturallyEquivalent_nerveMap (NatIso.ofComponents (fun U =>
    ObjectProperty.isoMk _ (Over.isoMk (e.app U) (he U))) fun f => ?_)).comp_right _
  ext
  exact e.hom.naturality f

end Published2.Links.DiskComparison
