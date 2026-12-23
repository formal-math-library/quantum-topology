import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.FoldHomotopy
import Canon.HomologyTheories.Proofs.Descent.UnderlyingNerve
import Canon.HomologyTheories.Proofs.Monoidal.DiscChains
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.Links2.Proofs.Quasicategory.FullSlice
import Canon.Published3.FactorizationHomology.OpenDisks

/-!
# From the disks in a manifold to the disks over it

The official comparison functor sends the open subsets of a manifold `M` that are disjoint unions of
disks to their inclusions in `M`. The proofs use the same functor, for another construction of the
∞-category of disks over `M`: they take manifolds in the operadic nerve of a topological category,
and the slice in place of the fat slice. An equivalence of the two ∞-categories carries one functor
to the other.

## Main result

* `Published2.Links.DiskComparison.exists_isEquivalence_discsChainsMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite FactorizationHomology InfinityCat
open HomologyTheories
open FactorizationHomology.IsFactorizationHomology (mfldVertex)
open Published3 (diskUnionsOver)
open Published3.openDisks (Index cocone nerveCocone ι₁_nerveCocone toDiskUnionsOver)

noncomputable section

namespace Published2.Links.DiskComparison

section Slices

variable {X Y : SSet.{u}}

/-- An isomorphism of simplicial sets that takes the vertex `x` to `y` and identifies `A` with `B`
gives an isomorphism of the parts over `A` and `B` of the slices over `x` and `y`. -/
theorem exists_iso_preimage (φ : X ≅ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (h : φ.hom.app _ x = y)
    {A : X.Subcomplex} {B : Y.Subcomplex} (hAB : B.preimage φ.hom = A) :
    ∃ e : (A.preimage (overVertex.forget x) : SSet.{u}) ≅
        (B.preimage (overVertex.forget y) : SSet.{u}),
      ∀ m σ, (e.hom.app m σ).1.1 = φ.hom.app _ σ.1.1 := by
  subst h
  have hT : (B.preimage (overVertex.forget _)).preimage (overVertex.sliceMap φ.hom x) =
      A.preimage (overVertex.forget x) := by
    subst hAB
    exact congrArg B.preimage (overVertex.mapTo_forget φ.hom x)
  generalize A.preimage (overVertex.forget x) = S at hT ⊢
  subst hT
  exact ⟨preimageSubcomplexIso (asIso (overVertex.sliceMap φ.hom x)) _, fun _ _ => rfl⟩

/-- The parts of the slice and of the fat slice over a simplicial subset that is an ∞-category are
equivalent. -/
theorem isEquivalence_ofSlimOn [Quasicategory X] (A : X.Subcomplex) [Quasicategory (A : SSet.{u})]
    (x : X _⦋0⦌) : IsEquivalence (altSliceOver.ofSlimOn x A) := by
  have := ((isRightFibration_overVertex_forget x).fromPreimage A).innerFibration
  have := ((isRightFibration_altSliceOver_forget x).fromPreimage A).innerFibration
  have : Quasicategory (A.preimage (overVertex.forget x) : SSet.{u}) :=
    quasicategory_of_innerFibration (A.fromPreimage _)
  have : Quasicategory (A.preimage (altSliceOver.forget (yonedaEquiv.symm x)) : SSet.{u}) :=
    quasicategory_of_innerFibration (A.fromPreimage _)
  exact (Quasicategory.isEquivalenceOver_ofSlimOn A x).isEquivalence

end Slices

section Models

variable {n : ℕ}

/-- The two constructions of the ∞-category of manifolds have the same chains of embeddings. -/
theorem underlyingIso_inv_ofNerve {m : SimplexCategoryᵒᵖ} (c : (nerve (Mfld.{u} n)).obj m) :
    ((underlyingIso n).inv.app m ((OperadicNerve.ofNerveUnderlying (hC := MfldCat.continuous_comp)
      (fun _ _ f => MfldCat.injective_forget_map f)).app m (c ⋙ MfldCat.ofMfld n))).1 =
        (MfldOp.ofNerve n).app m c :=
  (congrArg (fun x => ((underlyingIso n).inv.app m x).1) (OperadPart.toUnderlying_app_ofNerve
    (fun _ _ f => MfldCat.injective_forget_map f) (c ⋙ MfldCat.ofMfld n)).symm).trans
      (simpToUnderlying_ofNerve c)

/-- The two constructions of the ∞-category of manifolds have the same objects. -/
theorem underlyingIso_inv_memberVertex (M : Mfld.{u} n) :
    (underlyingIso n).inv.app _ (OperadPart.memberVertex (M : MfldCat n)) = mfldVertex n M :=
  (congrArg ((underlyingIso n).inv.app _) (OperadPart.toUnderlying_app_objectVertex
    (fun _ _ f => MfldCat.injective_forget_map f) M).symm).trans (simpToUnderlying_vertex M)

/-- The two constructions of the ∞-category of manifolds have the same disks. -/
theorem preimage_disksPart : (disksPart n).preimage (underlyingIso.{u} n).inv =
    OperadPart.underlyingPart MfldCat.IsDiskUnion := by
  refine Subfunctor.ext (funext fun m => Set.ext fun σ => forall_congr' fun v => ?_)
  change (∀ i, MfldCat.IsDiskUnion ((MfldOp.family
    ((MfldOp.{u} n).map v.op ((underlyingIso n).inv.app m σ).1)).2 i)) ↔
      ∀ i, MfldCat.IsDiskUnion ((OperadicNerve.family
        ((OperadicNerve (MfldCat.forget.{u} n) MfldCat.continuous_comp).map v.op σ.1)).2 i)
  rw [← family_operadicIso_inv_app, NatTrans.naturality_apply]
  rfl

end Models

variable {n : ℕ} (M : Mfld.{u} n)

/-- The chains of members of `Disj(M)` as chains of open disks. -/
def diskChains : nerve (Index M) ⟶
    @nerve (DiscOpens M) (Preorder.smallCategory _) where
  app _ := ↾fun c => Monotone.functor (f := fun i => ⟨⟨(c.obj i).down.1, (c.obj i).down.2⟩⟩)
    fun _ _ h => (c.map (homOfLE h)).down.down
  naturality _ _ _ := rfl

/-- The functor that is the inclusion of the open disks at `0` and constant with value `M` at
`1`. -/
def diskCone : Fin 2 × Index M ⥤ WithTop (DiscOpens M) where
  obj
    | (0, U) => ((⟨⟨U.down.1, U.down.2⟩⟩ : DiscOpens M) : WithTop (DiscOpens M))
    | (1, _) => ⊤
  map {p q} f := homOfLE <| match p, q, f with
    | (0, _), (0, _), f => WithTop.coe_le_coe.2 f.2.down.down
    | (0, _), (1, _), _ => le_top
    | (1, _), (0, _), f => absurd (leOfHom f.1) (by decide : ¬(1 : Fin 2) ≤ 0)
    | (1, _), (1, _), _ => le_top

/-- In manifolds this functor is the cocone of the inclusions of the disks in `M`. -/
theorem diskCone_comp : diskCone M ⋙ discsFunctor M =
    transformationFunctor (cocone M).ι := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, U⟩
    fin_cases i <;> rfl
  · rintro ⟨i, U⟩ ⟨j, V⟩ f
    fin_cases i <;> fin_cases j
    · exact heq_of_eq rfl
    · exact heq_of_eq rfl
    · exact absurd (leOfHom f.1) (by decide : ¬(1 : Fin 2) ≤ 0)
    · exact heq_of_eq rfl

/-- The chains of open disks, continued by `M`, are a map to the slice over `M` with the same
cylinder as the official map. -/
theorem whiskerRight_slimCocone
    {k : nerve (Index M) ⟶ overVertex (mfldVertex n M)}
    (hk : ∀ m c, (k.app m c).1.1 = (MfldOp.ofNerve n).app (op ⦋m.unop.len + 1⦌)
      (topChain ((diskChains M).app m c) ⋙ discsFunctor M)) :
    k ▷ Δ[1] ≫ altSliceOver.slimCocone _ = nerveCocone M := by
  rw [← cancel_mono (underlying (MfldOp.proj.{u} n)).ι, Published3.openDisks.nerveCocone,
    Category.assoc (InfinityCat.nerveCocone _), Subcomplex.lift_ι]
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨c, t⟩ => ?_
  refine (congrArg Subtype.val (altSliceOver.slimCocone_app _ (k.app m c) t)).trans ?_
  refine (congrArg ((MfldOp.{u} n).map _) (hk m c)).trans ?_
  refine (NatTrans.naturality_apply (MfldOp.ofNerve n) _ _).symm.trans ?_
  refine congrArg ((MfldOp.ofNerve n).app m) ?_
  change _ = (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' c ⋙
    transformationFunctor _
  rw [← diskCone_comp]
  have key : ComposableArrows.whiskerLeft (topChain ((diskChains M).app m c))
      (SimplexCategory.toCat.map
        (overVertex.collapseMap m.unop (stdSimplex.objEquiv t))).toFunctor =
      (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' c ⋙ diskCone M := by
    refine preorderChain_ext fun i => ?_
    change (topChain _).obj (if (stdSimplex.objEquiv t).toOrderHom i = 0 then i.castSucc else
      Fin.last _) = (diskCone M).obj ((stdSimplex.objEquiv t).toOrderHom i, c.obj i)
    generalize (stdSimplex.objEquiv t).toOrderHom i = j
    fin_cases j
    · exact topChain_obj_castSucc _ i
    · exact topChain_obj_last _
  exact congrArg (fun P : ComposableArrows (WithTop (DiscOpens M)) m.unop.len =>
    P ⋙ discsFunctor M) key

/-- The map of the proofs sends a chain of open disks to this chain continued by `M`. -/
theorem underlyingIso_inv_discsChainsMap {m : SimplexCategoryᵒᵖ}
    (c : (@nerve (DiscOpens M) (Preorder.smallCategory _)).obj m) :
    ((underlyingIso n).inv.app (op ⦋m.unop.len + 1⦌) ((discsChainsMap M).app m c).1.1).1 =
      (MfldOp.ofNerve n).app (op ⦋m.unop.len + 1⦌) (topChain c ⋙ discsFunctor M) :=
  underlyingIso_inv_ofNerve (m := op ⦋m.unop.len + 1⦌) (topChain c ⋙ discsFunctor M)

/-- **The disks in a manifold.**  For every finitary manifold `M`, an equivalence of the ∞-category
of disks over `M` of the proofs with the official one carries the map `discsChainsMap M` of the
proofs to the official comparison functor. -/
theorem exists_isEquivalence_discsChainsMap : ∃ e : (OperadPart.memberSlice
      (U := MfldCat.forget.{u} n) (hC := MfldCat.continuous_comp) MfldCat.IsDiskUnion M :
        SSet.{u + 1}) ⟶ (diskUnionsOver n M : SSet.{u + 1}),
    IsEquivalence e ∧
      diskChains M ≫ discsChainsMap M ≫ e = toDiskUnionsOver M := by
  obtain ⟨e, he⟩ := exists_iso_preimage (underlyingIso n).symm (underlyingIso_inv_memberVertex M)
    preimage_disksPart
  have := quasicategory_underlying_proj.{u} n
  have := HomologyTheories.quasicategory_disksPart.{u} n
  have h := isEquivalence_ofSlimOn (disksPart n) (mfldVertex n M)
  obtain ⟨hq, -⟩ := id h
  have := quasicategory_of_iso e.symm
  refine ⟨_, (isEquivalence_of_isIso e.hom).comp h, (cancel_mono (diskUnionsOver n M).ι).1 ?_⟩
  have hk := whiskerRight_slimCocone M
    (k := diskChains M ≫ discsChainsMap M ≫ e.hom ≫ (HomologyTheories.memberSlice M).ι) fun m c =>
      (congrArg Subtype.val (he m _)).trans
        (underlyingIso_inv_discsChainsMap M ((diskChains M).app m c))
  rw [← altSliceOver.ofSlim_cocone, ← comp_whiskerRight_assoc] at hk
  exact altSliceOver.hom_ext_cocone (hk.trans
    (altSliceOver.liftCocone_cocone _ (ι₁_nerveCocone M)).symm)

end Published2.Links.DiskComparison

end
