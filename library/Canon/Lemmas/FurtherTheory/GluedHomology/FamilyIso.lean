/-
Morphisms of families of manifolds with a finite good cover and their members.
-/
import Canon.Lemmas.FactorizationHomology.Invariant
import Canon.Lemmas.FurtherTheory.GluedHomology.Inclusion

/-!
# Families of manifolds with a finite good cover

A morphism of finite families of manifolds with a finite good cover is a pointed map of disjoint
unions.  The same manifolds are members of every class `P` that contains them, and a morphism of
families of members of `P` consists of embeddings of members with disjoint images.  The spaces of
morphisms of both kinds are homeomorphic.

## Main definitions

* `FurtherTheory.GluedHomology.MfldOp.Fam.glue`: the pointed map given by embeddings of members.
* `FurtherTheory.GluedHomology.MfldOp.Fam.homHomeomorph h X Y`: the homeomorphism from the space of
  pointed maps to that of their members.
* `FurtherTheory.GluedHomology.MfldOp.Fam.ofGoodCoverEnriched h`: the simplicial functor that sends
  a morphism to its members.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Topology InfinityCat FactorizationHomology
open FactorizationHomology.MfldOp.Fam (memberMap)

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n}
  (h : ∀ (M : Type u) [TopologicalSpace M], IsFinitaryManifold n M → P.Mem M)

/-- The manifolds with a finite good cover, as members of a class that contains them. -/
def ofGoodCover : FactorizationHomology.Mfld.{u} n ⥤ Mfld P where
  obj M := ⟨M.1, h M.1 M.2⟩
  map f := ⟨f.1, f.2⟩

namespace MfldOp.Fam

/-- A family of manifolds with a finite good cover, as a family of members of a class that contains
them. -/
abbrev ofGoodCoverObj (X : FactorizationHomology.MfldOp.Fam.{u} n) : Fam P :=
  ⟨X.1, fun i => (ofGoodCover h).obj (X.2 i)⟩

variable (X Y : FactorizationHomology.MfldOp.Fam.{u} n) {Z : FactorizationHomology.MfldOp.Fam.{u} n}

/-- The inclusion of a member in the pointed union of a family is an open embedding. -/
theorem isOpenEmbedding_memberMap (i : Fin X.1) : IsOpenEmbedding (memberMap X i) :=
  IsOpenEmbedding.inl.comp IsOpenEmbedding.sigmaMk

/-- What a morphism of families does with a member: it discards the member or embeds it in one of
the other family. -/
abbrev Component (i : Fin X.1) : Type u :=
  OperadicNerve.Fam.Component (ofGoodCoverObj h X) (ofGoodCoverObj h Y) i

variable {h X Y} {i : Fin X.1}

/-- The index of the member in which a member is embedded, if it is not discarded. -/
def Component.index (c : Component h X Y i) : Option (Fin Y.1) :=
  Sum.elim (fun _ => none) (fun p => some p.1) c

/-- A component without an index discards the member. -/
theorem Component.eq_inl {c : Component h X Y i} (hc : c.index = none) :
    c = Sum.inl PUnit.unit := by
  rcases c with c | p
  exacts [rfl, absurd hc nofun]

/-- A component with an index embeds the member. -/
theorem Component.exists_eq_inr {c : Component h X Y i} {j : Fin Y.1} (hc : c.index = some j) :
    ∃ g, c = Sum.inr ⟨j, g⟩ := by
  rcases c with c | ⟨j', g⟩
  · exact absurd hc nofun
  · obtain rfl : j' = j := Option.some_injective _ hc
    exact ⟨g, rfl⟩

/-- Where a component sends the points of the member, in the pointed union. -/
def Component.map (c : Component h X Y i) (x : X.2 i) : Y.pointed :=
  Sum.elim (fun _ => Sum.inr PUnit.unit) (fun q => memberMap Y q.1 (q.2.1 x)) c

/-- A component sends the points of the member to the member with its index. -/
theorem Component.indexPt_map (c : Component h X Y i) (x : X.2 i) :
    Y.indexPt (c.map x) = c.index := by
  rcases c with c | ⟨j, g⟩ <;> rfl

/-- A component is determined by its index and by where it sends the points of the member. -/
theorem Component.ext {c c' : Component h X Y i} (h₁ : c.index = c'.index)
    (h₂ : ∀ x, c.map x = c'.map x) : c = c' := by
  cases hc : c.index with
  | none => rw [eq_inl hc, eq_inl (h₁.symm.trans hc)]
  | some j =>
    obtain ⟨g, rfl⟩ := exists_eq_inr hc
    obtain ⟨g', rfl⟩ := exists_eq_inr (h₁.symm.trans hc)
    obtain rfl : g = g' := Mfld.Hom.ext fun x => (isOpenEmbedding_memberMap Y j).injective (h₂ x)
    rfl

/-- The image of a point depends continuously on the component and the point. -/
theorem Component.continuous_map (i : Fin X.1) :
    Continuous fun p : Component h X Y i × X.2 i => p.1.map p.2 := by
  have : LocallyCompactSpace (X.2 i) := (X.2 i).2.locallyCompactSpace
  refine Continuous.comp (g := fun p : X.2 i × Component h X Y i => p.2.map p.1) ?_ continuous_swap
  exact ProdSumDom.continuous_prod_sum continuous_const (ProdSumDom.continuous_prod_sigma fun j =>
    (isOpenEmbedding_memberMap Y j).continuous.comp (continuous_eval.comp
      (((Mfld.continuous_val _ _).comp continuous_snd).prodMk continuous_fst)))

/-! ### The pointed map given by embeddings of members -/

/-- The map of pointed unions given by the components of a morphism. -/
def unionMap (F : ofGoodCoverObj h X ⟶ ofGoodCoverObj h Y) : X.pointed → Y.pointed :=
  Sum.elim (fun p => Component.map (F.1 p.1) p.2) fun _ => Sum.inr PUnit.unit

/-- The image of a point of the pointed union depends continuously on the morphism and the point. -/
theorem continuous_unionMap :
    Continuous fun p : (ofGoodCoverObj h X ⟶ ofGoodCoverObj h Y) × X.pointed => unionMap p.1 p.2 :=
  ProdSumDom.continuous_prod_sum (ProdSumDom.continuous_prod_sigma fun i =>
    (Component.continuous_map i).comp (((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)) continuous_const

/-- The map of pointed unions is open. -/
theorem isOpenMap_unionMap (F : ofGoodCoverObj h X ⟶ ofGoodCoverObj h Y) :
    IsOpenMap (unionMap F) := by
  have hb : ∀ {A : Type u} [TopologicalSpace A],
      IsOpenMap fun _ : A => (Sum.inr PUnit.unit : Y.pointed) :=
    isOpenMap_inr.comp fun _ _ => isOpen_discrete _
  refine isOpenMap_sum.2 ⟨isOpenMap_sigma.2 fun i => ?_, hb⟩
  change IsOpenMap (Component.map (F.1 i))
  rcases F.1 i with c | ⟨j, g⟩
  · exact hb
  · exact (isOpenEmbedding_memberMap Y j).isOpenMap.comp g.isOpenEmbedding.isOpenMap

/-- The map of pointed unions is injective on the points that it does not send to the base point. -/
theorem injOn_unionMap (F : ofGoodCoverObj h X ⟶ ofGoodCoverObj h Y) :
    Set.InjOn (unionMap F) (unionMap F ⁻¹' Set.range Sum.inl) := by
  have key : ∀ p, unionMap F p ∈ Set.range (Sum.inl : Y.total → Y.pointed) →
      ∃ i j g x, F.1 i = Sum.inr ⟨j, g⟩ ∧ p = memberMap X i x ∧
        unionMap F p = memberMap Y j (g.1 x) := by
    rintro (⟨i, x⟩ | _) ⟨y, hy⟩
    · change Sum.inl y = Component.map (F.1 i) x at hy
      change ∃ i' j g x', _ ∧ _ ∧ Component.map (F.1 i) x = _
      rcases hF : F.1 i with c | ⟨j, g⟩
      · rw [hF] at hy
        exact absurd hy Sum.inl_ne_inr
      · exact ⟨i, j, g, x, hF, rfl, rfl⟩
    · exact absurd hy Sum.inl_ne_inr
  intro p hp p' hp' hpp
  obtain ⟨i, j, g, x, hi, rfl, hx⟩ := key p hp
  obtain ⟨i', j', g', x', hi', rfl, hx'⟩ := key p' hp'
  obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inl_injective (hx.symm.trans (hpp.trans hx')))
  by_cases hii : i = i'
  · subst hii
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr_injective (hi.symm.trans hi'))).2
    exact congrArg _ (g.2.injective (eq_of_heq hg))
  · exact absurd ⟨x', (eq_of_heq hg).symm⟩
      (Set.disjoint_left.1 (F.2.2 i i' j g g' hii hi hi') ⟨x, rfl⟩)

/-- The morphism of families of manifolds with a finite good cover given by embeddings of members
with disjoint images. -/
def glue (F : ofGoodCoverObj h X ⟶ ofGoodCoverObj h Y) : X ⟶ Y :=
  have hF : Continuous (unionMap F) :=
    continuous_unionMap.comp (continuous_const.prodMk continuous_id)
  ⟨(fun i => Component.index (F.1 i), ⟨unionMap F, hF⟩), by
    rintro (⟨i, x⟩ | _)
    exacts [Component.indexPt_map (F.1 i) x, rfl],
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hF.restrictPreimage
      (fun p q e => Subtype.ext (injOn_unionMap F p.2 q.2 (congrArg Subtype.val e)))
      ((isOpenMap_unionMap F).restrictPreimage _)).isEmbedding⟩

/-- The embeddings of members are determined by the pointed map. -/
theorem glue_injective :
    Function.Injective (glue : (ofGoodCoverObj h X ⟶ ofGoodCoverObj h Y) → (X ⟶ Y)) :=
  fun _ _ e => Subtype.ext <| funext fun i =>
    Component.ext (congrFun (congrArg (fun f : X ⟶ Y => f.1.1) e) i)
      fun x => congrArg (fun f : X ⟶ Y => f.1.2 (memberMap X i x)) e

/-- A point of a pointed union without an index is the base point. -/
theorem eq_inr_of_indexPt {y : Y.pointed} (hy : Y.indexPt y = none) : y = Sum.inr PUnit.unit := by
  rcases y with y | y
  exacts [absurd hy nofun, rfl]

/-- A morphism of families is injective on the points that it does not send to the base point. -/
theorem eq_of_apply_eq (f : X ⟶ Y) {p p' : X.pointed} {y : Y.total} (hp : f.1.2 p = Sum.inl y)
    (hp' : f.1.2 p' = Sum.inl y) : p = p' :=
  congrArg Subtype.val (f.2.2.injective (a₁ := ⟨p, y, hp.symm⟩) (a₂ := ⟨p', y, hp'.symm⟩)
    (Subtype.ext (hp.trans hp'.symm)))

/-- A morphism of families has a component at every member. -/
theorem exists_component (f : X ⟶ Y) (i : Fin X.1) :
    ∃ c : Component h X Y i, c.index = f.1.1 i ∧ ∀ x, c.map x = f.1.2 (memberMap X i x) := by
  have hf : ∀ x, Y.indexPt (f.1.2 (memberMap X i x)) = f.1.1 i := fun x => f.2.1 _
  cases hi : f.1.1 i with
  | none => exact ⟨Sum.inl PUnit.unit, rfl, fun x => (eq_inr_of_indexPt ((hf x).trans hi)).symm⟩
  | some j =>
    choose ψ hψ using fun x =>
      FactorizationHomology.MfldOp.Fam.exists_memberMap_eq ((hf x).trans hi)
    have hc : Continuous ψ := (isOpenEmbedding_memberMap Y j).isInducing.continuous_iff.2
      ((f.1.2.continuous.comp (isOpenEmbedding_memberMap X i).continuous).congr fun x =>
        (hψ x).symm)
    exact ⟨Sum.inr ⟨j, Mfld.homOfInjective ⟨ψ, hc⟩ fun x x' e =>
      (isOpenEmbedding_memberMap X i).injective (eq_of_apply_eq f (hψ x).symm
        ((hψ x').symm.trans (congrArg (memberMap Y j) e.symm)))⟩, rfl, hψ⟩

/-- Every morphism of families is given by embeddings of members. -/
theorem glue_surjective :
    Function.Surjective (glue : (ofGoodCoverObj h X ⟶ ofGoodCoverObj h Y) → (X ⟶ Y)) := by
  intro f
  choose c hc₁ hc₂ using exists_component (h := h) f
  refine ⟨⟨c, fun i j g _ => Mfld.injective_forget_map g, fun i i' j g g' hii hg hg' =>
    Set.disjoint_left.2 ?_⟩, Subtype.ext (Prod.ext (funext hc₁) (ContinuousMap.ext ?_))⟩
  · rintro _ ⟨x, rfl⟩ ⟨x', hx⟩
    have e := hc₂ i x
    have e' := hc₂ i' x'
    rw [hg] at e
    rw [hg'] at e'
    exact hii (Sigma.mk.inj (Sum.inl_injective (eq_of_apply_eq f e.symm
      (e'.symm.trans (congrArg (memberMap Y j) hx))))).1
  · rintro (⟨i, x⟩ | u)
    exacts [hc₂ i x, (eq_inr_of_indexPt (f.2.1 (Sum.inr u))).symm]

/-! ### The members of a morphism -/

variable (h X Y) in
/-- The bijection from the morphisms of two families to their members. -/
def membersEquiv : (X ⟶ Y) ≃ (ofGoodCoverObj h X ⟶ ofGoodCoverObj h Y) :=
  (Equiv.ofBijective glue ⟨glue_injective, glue_surjective⟩).symm

@[simp]
theorem glue_membersEquiv (f : X ⟶ Y) : glue (membersEquiv h X Y f) = f :=
  (Equiv.ofBijective glue _).apply_symm_apply f

/-- The members of a morphism of families depend continuously on it. -/
theorem continuous_membersEquiv : Continuous (membersEquiv h X Y) := by
  have hX := FactorizationHomology.MfldOp.Fam.locallyCompactSpace_pointed X
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_iff_continuousAt.2 fun f₀ => ?_) _
  let c : (X ⟶ Y) → Component h X Y i := fun f => (membersEquiv h X Y f).1 i
  have h₁ : ∀ f, (c f).index = f.1.1 i := fun f =>
    congrArg (fun k : X ⟶ Y => k.1.1 i) (glue_membersEquiv f)
  have h₂ : ∀ f x, (c f).map x = f.1.2 (memberMap X i x) := fun f x =>
    congrArg (fun k : X ⟶ Y => k.1.2 (memberMap X i x)) (glue_membersEquiv f)
  -- near a morphism the index of the component is constant
  let U : Set (X ⟶ Y) := {f | f.1.1 i = f₀.1.1 i}
  have hU : IsOpen U := ((FactorizationHomology.MfldOp.Fam.isLocallyConstant_hom_index X Y).comp
    fun α => α i).isOpen_fiber _
  refine ContinuousOn.continuousAt (f := c) ?_ (hU.mem_nhds (show f₀ ∈ U from rfl))
  rw [continuousOn_iff_continuous_domRestrict]
  cases h₀ : f₀.1.1 i with
  | none =>
    exact continuous_const.congr fun f => (Component.eq_inl ((h₁ f).trans (f.2.trans h₀))).symm
  | some j =>
    choose g hg using fun f : U => Component.exists_eq_inr ((h₁ f).trans (f.2.trans h₀))
    have hgc : Continuous g := Mfld.continuous_iff.2 <|
      ContinuousMap.continuous_of_continuous_uncurry _ <|
        (isOpenEmbedding_memberMap Y j).isInducing.continuous_iff.2 <|
          (continuous_eval.comp ((((FactorizationHomology.MfldOp.Fam.continuous_hom_map X Y).comp
            continuous_subtype_val).comp continuous_fst).prodMk
              ((isOpenEmbedding_memberMap X i).continuous.comp continuous_snd))).congr fun p =>
                (h₂ p.1 p.2).symm.trans (congrArg (Component.map · p.2) (hg p.1))
    have hc : Continuous fun f : U => (Sum.inr ⟨j, g f⟩ : Component h X Y i) :=
      continuous_inr.comp (continuous_sigmaMk.comp hgc)
    exact hc.congr fun f => (hg f).symm

variable (h X Y) in
/-- The space of morphisms of two families is that of their members. -/
def homHomeomorph : (X ⟶ Y) ≃ₜ (ofGoodCoverObj h X ⟶ ofGoodCoverObj h Y) where
  toEquiv := membersEquiv h X Y
  continuous_toFun := continuous_membersEquiv
  continuous_invFun := FactorizationHomology.MfldOp.Fam.continuous_hom_of_uncurry
    continuous_unionMap (OperadicNerve.Fam.isLocallyConstant_hom_index _ _)

/-- Embeddings of members are composed as pointed maps. -/
theorem glue_comp (F : ofGoodCoverObj h X ⟶ ofGoodCoverObj h Y)
    (G : ofGoodCoverObj h Y ⟶ ofGoodCoverObj h Z) : glue (F ≫ G) = glue F ≫ glue G := by
  refine Subtype.ext (Prod.ext (funext fun i => OperadicNerve.Fam.Hom.index_comp F G i)
    (ContinuousMap.ext ?_))
  rintro (⟨i, x⟩ | _)
  · change Component.map (OperadicNerve.Fam.compComponent (F.1 i) G.1) x =
      unionMap G (Component.map (F.1 i) x)
    rcases F.1 i with c | ⟨j, f⟩
    · rfl
    · change _ = Component.map (G.1 j) (f.1 x)
      simp only [OperadicNerve.Fam.compComponent, Sum.elim_inr]
      rcases G.1 j with c | ⟨m, g⟩ <;> rfl
  · rfl

variable (h) in
/-- The functor from families of manifolds with a finite good cover to families of members of a
class that contains them, which sends a morphism to its members. -/
def ofGoodCover : FactorizationHomology.MfldOp.Fam.{u} n ⥤ Fam P where
  obj := ofGoodCoverObj h
  map := membersEquiv h _ _
  map_id X := glue_injective ((glue_membersEquiv _).trans (Subtype.ext (Prod.ext rfl
    (ContinuousMap.ext (by rintro (⟨i, x⟩ | _) <;> rfl)))))
  map_comp f g := glue_injective (by simp only [glue_comp, glue_membersEquiv])

variable (h) in
/-- The simplicial functor that sends a morphism of families to its members. -/
def ofGoodCoverEnriched :
    EnrichedFunctor SSet.{u} (FactorizationHomology.MfldOp.Fam.{u} n) (Fam P) where
  obj := ofGoodCoverObj h
  map X Y := TopCat.toSSet.map (TopCat.ofHom ⟨_, (homHomeomorph h X Y).continuous⟩)
  map_id X := by
    change (Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat X)) ≫
      TopCat.toSSet.map (TopCat.ofHom ⟨_, (homHomeomorph h X X).continuous⟩) =
        Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat (ofGoodCoverObj h X))
    rw [Category.assoc, ← Functor.map_comp]
    congr 2
    ext
    exact (ofGoodCover h).map_id X
  map_comp X Y Z := by
    change (Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map (eComp TopCat X Y Z)) ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨_, (homHomeomorph h X Z).continuous⟩) =
      (TopCat.toSSet.map (TopCat.ofHom ⟨_, (homHomeomorph h X Y).continuous⟩) ⊗ₘ
          TopCat.toSSet.map (TopCat.ofHom ⟨_, (homHomeomorph h Y Z).continuous⟩)) ≫
        Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map
          (eComp TopCat (ofGoodCoverObj h X) (ofGoodCoverObj h Y) (ofGoodCoverObj h Z))
    rw [Category.assoc, ← Functor.map_comp, Functor.LaxMonoidal.μ_natural_assoc,
      ← Functor.map_comp]
    congr 2
    ext p
    exact (ofGoodCover h).map_comp p.1 p.2

/-- The simplicial functor of members is bijective on the simplices of mapping objects. -/
theorem bijective_ofGoodCoverEnriched_map (L : SimplexCategoryᵒᵖ) :
    Function.Bijective (((ofGoodCoverEnriched h).map X Y).app L) := by
  have : IsIso (TopCat.ofHom ⟨_, (homHomeomorph h X Y).continuous⟩) :=
    (TopCat.isoOfHomeo (X := TopCat.of (X ⟶ Y))
      (Y := TopCat.of (ofGoodCoverObj h X ⟶ ofGoodCoverObj h Y)) (homHomeomorph h X Y)).isIso_hom
  have : IsIso ((ofGoodCoverEnriched h).map X Y) := inferInstanceAs (IsIso (TopCat.toSSet.map _))
  exact (isIso_iff_bijective _).1 inferInstance

/-- The functor underlying the simplicial functor of members is that of members. -/
theorem underlying_ofGoodCoverEnriched :
    CoherentNerve.underlying (ofGoodCoverEnriched h) = ofGoodCover h := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  rw [CoherentNerve.underlying_map, FactorizationHomology.MfldOp.Fam.homEquiv'_eq]
  exact OperadicNerve.Fam.homEquiv'_symm_eq _

end MfldOp.Fam

end FurtherTheory.GluedHomology

end
