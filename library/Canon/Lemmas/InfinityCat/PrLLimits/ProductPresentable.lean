import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.PrLLimits.InitialOver
import Canon.Lemmas.InfinityCat.PrLLimits.ProductColimit
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Lemmas.InfinityCat.PrRLimits.RightMapPullback
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance

/-!
# Products of presentable infinity-categories

A small product of presentable infinity-categories is presentable: the tuples with one coordinate
given and initial objects as the others generate it.  Its projections preserve small limits and
colimits, and a map into it is a morphism of `PrL`, or of `PrR`, exactly when all its components
are (Lurie, *Higher topos theory*, Propositions 5.5.3.5 and 5.5.3.6 and Theorem 5.5.3.18).

## Main results

* `InfinityCat.IsInvertibleEdge.of_isLimit_fan`
* `InfinityCat.isPresentable_of_isLimit_fan`
* `InfinityCat.preservesSmallColimits_iff_of_isLimit_fan`
* `InfinityCat.isRightMap_iff_of_isLimit_fan`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

attribute [local instance] SSet.opFunctor_isEquivalence

namespace InfinityCat

section Invertible

variable {ι : Type*} {Z : ι → SSet.{u}} {c : Fan Z}

/-- An edge of a product whose components are invertible is invertible. -/
theorem IsInvertibleEdge.of_isLimit_fan (hc : IsLimit c) {x y : c.pt _⦋0⦌} {e : Edge x y}
    (h : ∀ i, IsInvertibleEdge (e.map (c.proj i))) : IsInvertibleEdge e := by
  choose g l a b using h
  let mk : ∀ {n : ℕ}, (∀ i, (Z i) _⦋n⦌) → c.pt _⦋n⦌ := fun s =>
    SSet.yonedaEquiv (Fan.IsLimit.lift hc fun i => SSet.yonedaEquiv.symm (s i))
  have hmk : ∀ {n : ℕ} (s : ∀ i, (Z i) _⦋n⦌) (i : ι), (c.proj i).app _ (mk s) = s i :=
    fun s i => by rw [← SSet.yonedaEquiv_comp, Fan.IsLimit.fac, Equiv.apply_symm_apply]
  have ext' : ∀ {n : ℕ} {s t : c.pt _⦋n⦌},
      (∀ i, (c.proj i).app _ s = (c.proj i).app _ t) → s = t := fun h =>
    SSet.yonedaEquiv.symm.injective (Fan.IsLimit.hom_ext hc _ _ fun i => by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h i])
  refine ⟨Edge.mk (mk fun i => (g i).edge)
      (ext' fun i => by rw [δ_naturality_apply, hmk]; exact (g i).src_eq)
      (ext' fun i => by rw [δ_naturality_apply, hmk]; exact (g i).tgt_eq),
    Edge.mk (mk fun i => (l i).edge)
      (ext' fun i => by rw [δ_naturality_apply, hmk]; exact (l i).src_eq)
      (ext' fun i => by rw [δ_naturality_apply, hmk]; exact (l i).tgt_eq),
    ⟨Edge.CompStruct.mk (mk fun i => (a i).some.simplex) (ext' fun i => ?_) (ext' fun i => ?_)
      (ext' fun i => ?_)⟩,
    ⟨Edge.CompStruct.mk (mk fun i => (b i).some.simplex) (ext' fun i => ?_) (ext' fun i => ?_)
      (ext' fun i => ?_)⟩⟩ <;> rw [δ_naturality_apply, hmk]
  · exact (a i).some.d₂
  · exact (a i).some.d₀.trans (hmk (fun i => (g i).edge) i).symm
  · exact (a i).some.d₁.trans (σ_naturality_apply (c.proj i) 0 x).symm
  · exact (b i).some.d₂.trans (hmk (fun i => (l i).edge) i).symm
  · exact (b i).some.d₀
  · exact (b i).some.d₁.trans (σ_naturality_apply (c.proj i) 0 y).symm

end Invertible

variable {ι : Type*} [Small.{w} ι] {Z : ι → SSet.{u}} [∀ i, Quasicategory (Z i)] {c : Fan Z}
  [Quasicategory c.pt]

omit [Quasicategory c.pt] in
/-- The opposite of a product is the product of the opposites. -/
noncomputable def isLimitOpFan (hc : IsLimit c) :
    IsLimit (Fan.mk c.pt.op fun i => opFunctor.map (c.proj i) : Fan fun i => (Z i).op) :=
  isLimitFanMkObjOfIsLimit opFunctor Z c.proj (hc.ofIsoLimit (Cone.ext (Iso.refl _) fun ⟨_⟩ => (Category.id_comp _).symm))

omit [Small.{w} ι] in
/-- The projections of a product of presentable infinity-categories preserve small colimits and
the product has them. -/
theorem cocontinuous_of_isLimit_fan (hc : IsLimit c) (hZ : ∀ i, IsPresentable.{w} (Z i)) :
    SSet.IsCocomplete.{w} c.pt ∧ ∀ i, SSet.PreservesSmallColimits.{w} (c.proj i) :=
  ⟨isCocomplete_of_hasColimitsOfShape fun _ hK p =>
      let ⟨h, x, hp, hh, _⟩ := exists_isColimitCocone_fan hc (fun i => (hZ i).hasColimitsOfShape hK) p
      ⟨h, x, hp, hh⟩,
    fun i => (preservesSmallColimits_iff _).2 fun _ hK =>
      preservesColimitsOfShape_fan_proj hc (fun i => (hZ i).hasColimitsOfShape hK) i⟩

/-- **A small product of presentable infinity-categories is presentable.** -/
theorem isPresentable_of_isLimit_fan (hc : IsLimit c) (hZ : ∀ i, IsPresentable.{w} (Z i)) :
    IsPresentable.{w} c.pt := by
  classical
  obtain ⟨hP, hπ⟩ := cocontinuous_of_isLimit_fan hc hZ
  have : HasProduct Z := ⟨⟨⟨c, hc⟩⟩⟩
  have hfill : HasSmallFillers.{w} c.pt := HasSmallFillers.of_iso
    (hc.conePointUniqueUpToIso (productIsProduct Z))
    (HasSmallFillers.pi fun i => hasSmallFillers_of_locallySmall (hZ i).2.1)
  have hbot : ∀ n, Small.{w} (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := fun n =>
    have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := ⟨fun z => z.2.elim⟩
    inferInstance
  choose o ho _ using fun i => exists_isStronglyInitial_map (F := 𝟙 (Z i))
    ((hZ i).hasColimitsOfShape hbot) fun h x hh => by rwa [Category.comp_id]
  refine isPresentable_of_isInitialOver (ι := Shrink.{w} ι) hP hfill
    (fun s => hZ ((equivShrink ι).symm s)) (fun s => c.proj ((equivShrink ι).symm s))
    (fun s => hπ _) (fun s x => ?_) fun _ _ e he => IsInvertibleEdge.of_isLimit_fan hc fun i => by
      obtain ⟨s, rfl⟩ := (equivShrink ι).symm.surjective i
      exact he s
  generalize (equivShrink ι).symm s = i at x ⊢
  let v : c.pt _⦋0⦌ := SSet.yonedaEquiv (Fan.IsLimit.lift hc fun j =>
    SSet.yonedaEquiv.symm (Function.update o i x j))
  have hv : ∀ j, (c.proj j).app _ v = Function.update o i x j := fun j => by
    rw [← SSet.yonedaEquiv_comp, Fan.IsLimit.fac, Equiv.apply_symm_apply]
  refine ⟨v, by rw [hv, Function.update_self],
    IsInitialOver.of_isLimit_fan c hc i fun j hj => ?_⟩
  rw [hv, Function.update_of_ne hj]
  exact ho j

omit [Small.{w} ι] in
/-- **A map into a product preserves small colimits exactly when its components do.** -/
theorem preservesSmallColimits_iff_of_isLimit_fan (hc : IsLimit c)
    (hZ : ∀ i, IsPresentable.{w} (Z i)) {A : SSet.{u}} [Quasicategory A] {G : A ⟶ c.pt} :
    SSet.PreservesSmallColimits.{w} G ↔
      ∀ i, SSet.PreservesSmallColimits.{w} (G ≫ c.proj i) := by
  refine ⟨fun h i => PresentableObj.preservesSmallColimits_comp h
      ((cocontinuous_of_isLimit_fan hc hZ).2 i),
    fun h => (preservesSmallColimits_iff G).2 fun K hK e x hh => ?_⟩
  exact IsColimitCocone.of_isLimit_fan hc (ι₁_comp_comp_eq_const G hh.choose) fun i => by
    rw [Category.assoc]
    exact (preservesSmallColimits_iff _).1 (h i) K hK e x hh

omit [Small.{w} ι] in
/-- The projections of a product of presentable infinity-categories are accessible and preserve
small limits. -/
theorem isRightMap_proj_of_isLimit_fan (hc : IsLimit c) (hZ : ∀ i, IsPresentable.{w} (Z i))
    (i : ι) : IsRightMap.{w} (c.proj i) := by
  have : ∀ i, Quasicategory (Z i).op := fun i => SSet.JoyalHorn.quasicategory_op
  exact ⟨isAccessibleFunctor_iff.2 ⟨_, Cardinal.isRegular_aleph0, fun _ hK _ =>
      preservesColimitsOfShape_fan_proj hc (fun i => (hZ i).hasColimitsOfShape hK) i⟩,
    preservesSmallLimits_iff_op.2 fun _ hK => preservesColimitsOfShape_fan_proj (isLimitOpFan hc)
      (fun i => (IsPresentable.hasSmallLimits (hZ i)).hasColimitsOfShape_op hK) i⟩

/-- **A map into a product is accessible and preserves small limits exactly when its components
are.** -/
theorem isRightMap_iff_of_isLimit_fan (hc : IsLimit c) (hZ : ∀ i, IsPresentable.{w} (Z i))
    {A : SSet.{u}} [Quasicategory A] {G : A ⟶ c.pt} :
    IsRightMap.{w} G ↔ ∀ i, IsRightMap.{w} (G ≫ c.proj i) := by
  refine ⟨fun h i => isRightMap_comp h (isRightMap_proj_of_isLimit_fan hc hZ i), fun h => ?_⟩
  choose κ hκ hK using fun i => isAccessibleFunctor_iff.1 (h i).1
  let b := max Cardinal.aleph0 (⨆ i, κ i)
  have hb : ∀ i, κ i ≤ Order.succ b := fun i =>
    (le_ciSup Cardinal.bddAbove_of_small i).trans ((le_max_right _ _).trans (Order.le_succ b))
  have : ∀ i, Quasicategory (Z i).op := fun i => SSet.JoyalHorn.quasicategory_op
  refine ⟨isAccessibleFunctor_iff.2 ⟨Order.succ b, Cardinal.isRegular_succ (le_max_left _ _),
    fun K hKs hF e x hh => IsColimitCocone.of_isLimit_fan hc
      (ι₁_comp_comp_eq_const G hh.choose) fun i => ?_⟩,
    preservesSmallLimits_iff_op.2 fun K hKs e x hh => IsColimitCocone.of_isLimit_fan
      (isLimitOpFan hc) (ι₁_comp_comp_eq_const _ hh.choose) fun i => ?_⟩
  · rw [Category.assoc]
    exact hK i K hKs (isCardinalFiltered_of_le (hb i) hF) e x hh
  · have hi := preservesSmallLimits_iff_op.1 (h i).2 K hKs e x hh
    rw [Functor.map_comp, ← Category.assoc] at hi
    exact hi

end InfinityCat
