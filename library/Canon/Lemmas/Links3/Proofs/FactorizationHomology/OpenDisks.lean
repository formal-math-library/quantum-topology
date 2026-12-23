import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Monoidal.DiscsCofinal
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Published3.FactorizationHomology.OpenDisks

/-!
# The open disks of a manifold as disks over it

The open disks of a manifold `M` and their inclusions form a diagram of disks over `M`.  For the
manifolds of an arbitrary class, `FurtherTheory.GluedHomology.discsChainsMap` is this diagram in the
slice over `M`, whose simplices are the simplices that end at `M`: it continues a chain of open
disks by `M`.  For the manifolds with a finite good cover, `Published3.openDisks.toDiskUnionsOver`
is this diagram in the fat slice, where it is given by the cocone of the inclusions in `M`.

## Main result

* `Published3.Links.OpenDisks.cocone_toDiskUnionsOver_eq`: for a manifold of the class with a finite
  good cover both diagrams have the same cocone, in the ∞-category of all topological manifolds.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SSet
open FurtherTheory.GluedHomology InfinityCat

namespace Published3.Links.OpenDisks

section Order

variable {T : Type u} [Preorder T]

/-- The cocone on the elements of an ordered set whose point is an element added above them. -/
def topCocone (T : Type u) [Preorder T] : Cocone (WithTop.coe_mono (α := T)).functor where
  pt := ⊤
  ι := { app _ := homOfLE le_top }

/-- The chains of an ordered set, continued by an element added above it, have the cocone of the
comparisons with this element. -/
theorem ofTopChains_slimCocone {X : SSet.{u}} (N : nerve (WithTop T) ⟶ X) {x : X _⦋0⦌}
    (hx : N.app (op ⦋0⦌) (ComposableArrows.mk₀ ⊤) = x) :
    overVertex.ofTopChains N hx ▷ Δ[1] ≫ altSliceOver.slimCocone x =
      nerveCocone (topCocone T) ≫ N := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨t, e⟩ => ?_
  refine (X.map_comp_apply _ _ _).symm.trans ((NatTrans.naturality_apply N _ _).symm.trans ?_)
  refine congrArg (N.app m) (preorderChain_ext fun i => ?_)
  change (topChain t).obj ((overVertex.collapseExtend (stdSimplex.objEquiv e)).toOrderHom
    i.castSucc) = (transformationFunctor (topCocone T).ι).obj
      ((stdSimplex.objEquiv e).toOrderHom i, t.obj i)
  rw [overVertex.collapseExtend_castSucc]
  generalize (stdSimplex.objEquiv e).toOrderHom i = a
  fin_cases a
  exacts [topChain_obj_castSucc t i, topChain_obj_last t]

end Order

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- The nerve of the manifolds of a class in the ∞-category of all manifolds. -/
theorem ofNerve_comp_incl : MfldOp.ofNerve P ≫ MfldOp.incl allManifolds_of_mem =
    nerveMap (Mfld.incl allManifolds_of_mem) ≫ MfldOp.ofNerve (allManifolds n) := by
  refine (Category.assoc _ _ _).trans ((congrArg (nerveMap _ ≫ ·)
    (CoherentNerve.ofNerve_comp_mapOfEnriched (MfldOp.Fam.inclEnriched _))).trans ?_)
  rw [MfldOp.Fam.underlying_inclEnriched]
  rfl

variable (M : Mfld P) (hM : FactorizationHomology.IsFinitaryManifold n M)

/-- A manifold of a class that has a finite good cover, among the manifolds with this property. -/
abbrev toFinitary : FactorizationHomology.Mfld.{u} n :=
  ⟨M.1, hM⟩

/-- The partially ordered set of the open disks of a manifold is the same on both sides. -/
def indexEquivalence : openDisks.Index (toFinitary M hM) ≌ DiscOpens M where
  functor := { obj U := ⟨U.down⟩, map f := homOfLE f.down.down }
  inverse := { obj V := ⟨V.down⟩, map {V W} f := ⟨⟨(leOfHom f : V ≤ W)⟩⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The chains of open disks of a manifold are the same on both sides. -/
def chainsIso : nerve (openDisks.Index (toFinitary M hM)) ≅ nerve (DiscOpens M) where
  hom := { app _ := ↾fun c => c ⋙ (indexEquivalence M hM).functor, naturality _ _ _ := rfl }
  inv := { app _ := ↾fun c => c ⋙ (indexEquivalence M hM).inverse, naturality _ _ _ := rfl }

/-- The open disks of a manifold and their inclusions in it are the same on both sides. -/
theorem transformationFunctor_cocone :
    transformationFunctor (openDisks.cocone (toFinitary M hM)).ι ⋙
        ofGoodCover allManifolds_of_isFinitaryManifold =
      Functor.prod (𝟭 (Fin 2)) (indexEquivalence M hM).functor ⋙
        transformationFunctor (topCocone (DiscOpens M)).ι ⋙ discsFunctor M ⋙
          Mfld.incl allManifolds_of_mem := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases i'
    · exact heq_of_eq (Mfld.Hom.ext fun x => rfl)
    · exact heq_of_eq (Mfld.Hom.ext fun x => rfl)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq (Mfld.Hom.ext fun x => rfl)

/-- **The open disks of a manifold as disks over it.**  Let `M` be a manifold of a class that has a
finite good cover.  The functor from the open disks of `M` to the fat slice over `M` and the one to
the slice over `M` have the same cocone in the ∞-category of all topological manifolds, and so they
are the same diagram of disks over `M`. -/
theorem cocone_toDiskUnionsOver_eq :
    (openDisks.toDiskUnionsOver (toFinitary M hM) ≫
          (diskUnionsOver n (toFinitary M hM)).ι) ▷ Δ[1] ≫
        altSliceOver.cocone _ ≫ (underlying (FactorizationHomology.MfldOp.proj n)).ι ≫
          goodCoverIncl allManifolds_of_isFinitaryManifold =
      ((chainsIso M hM).hom ≫ discsChainsMap M ≫ Subcomplex.ι _) ▷ Δ[1] ≫
        altSliceOver.slimCocone _ ≫ (underlying (MfldOp.proj P)).ι ≫
          MfldOp.incl allManifolds_of_mem := by
  have h₁ : (openDisks.toDiskUnionsOver (toFinitary M hM) ≫
      (diskUnionsOver n (toFinitary M hM)).ι) ▷ Δ[1] ≫ altSliceOver.cocone _ =
        openDisks.nerveCocone (toFinitary M hM) := by
    rw [openDisks.toDiskUnionsOver, Subcomplex.lift_ι]
    exact altSliceOver.liftCocone_cocone _ _
  have h₂ : (discsChainsMap M ≫ Subcomplex.ι _) ▷ Δ[1] ≫ altSliceOver.slimCocone _ =
      nerveCocone (topCocone (DiscOpens M)) ≫
        HomologyTheories.OperadPart.chainsNerve (fun _ _ f => Mfld.injective_forget_map f)
          (discsFunctor M) :=
    ofTopChains_slimCocone _ (HomologyTheories.OperadPart.chainsNerve_app_mk₀ _ _ ⊤)
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨c, e⟩ => ?_
  rw [reassoc_of% h₁, comp_whiskerRight, Category.assoc, reassoc_of% h₂]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_goodCoverIncl
    (P := allManifolds n) allManifolds_of_isFinitaryManifold) m) _).trans (Eq.trans ?_
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_incl (P := P)) m) _).symm)
  exact congrArg (fun F => (MfldOp.ofNerve (allManifolds n)).app m
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv e)).toFunctor.prod' c ⋙ F))
      (transformationFunctor_cocone M hM)

end Published3.Links.OpenDisks
