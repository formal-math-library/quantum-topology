import Canon.Lemmas.CobordismProgram.LoopHomotopy
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherCat.SimplexPairs
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Simplicial sets that contract to a point

Parts of nerves and singular simplicial sets that contract to a point: the part of the nerve of a
category on a class of objects with an initial one, a part of the nerve of a linear order that
stays inside itself when a fixed vertex is added to a simplex, and the singular simplices of a
space whose identity is homotopic to a map through a point.

## Main results

* `HigherCat.contractsToPoint_nervePart`, `HigherCat.contractsToPoint_of_addVertex`.
* `HigherCat.contractsToPoint_toSSet`, `HigherCat.contractsToPoint_toSSet_toTop`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace HigherCat

section Nerve

variable {C : Type u} [SmallCategory C]

/-- The point of a nerve at an object. -/
def nervePointAt (z : C) : 𝟙_ SSet.{u} ⟶ nerve C where
  app k := ↾fun _ => (Functor.const _).obj z
  naturality k k' θ := by
    ext x
    rfl

/-- The nerve of a category with an initial object contracts to a point. -/
theorem contractsToPoint_nerve_of_isInitial {z : C} (hz : IsInitial z) :
    ContractsToPoint (nerve C) := by
  refine ⟨nervePointAt z, ?_⟩
  have e : toUnit (nerve C) ≫ nervePointAt z = nerveMap ((Functor.const C).obj z) := by
    ext k c
    rfl
  rw [e, ← nerveMap_id]
  exact homotopyClass_nerveMap_eq
    ({ app := fun c => hz.to c, naturality := fun _ _ _ => hz.hom_ext _ _ } :
      (Functor.const C).obj z ⟶ 𝟭 C)

/-- The chains of a category whose objects all satisfy `P`. -/
def nervePart (P : ObjectProperty C) : (nerve C).Subcomplex where
  obj k := {c | ∀ j, P ((c : ComposableArrows C k.unop.len).obj j)}
  map θ _ hc j := hc (θ.unop.toOrderHom j)

/-- The chains on a class of objects with an initial one contract to a point. -/
theorem contractsToPoint_nervePart (P : ObjectProperty C) {z : C} (hz : P z)
    (h : ∀ c, P c → ∃ f : z ⟶ c, ∀ g : z ⟶ c, g = f) :
    ContractsToPoint (nervePart P : SSet.{u}) := by
  have hI : IsInitial (⟨z, hz⟩ : P.FullSubcategory) :=
    IsInitial.ofUniqueHom (fun c => ObjectProperty.homMk (h c.obj c.property).choose)
      fun c m => ObjectProperty.hom_ext _ ((h c.obj c.property).choose_spec m.hom)
  refine (contractsToPoint_nerve_of_isInitial hI).of_retract
    { app := fun k => ↾fun c => P.lift (c.1 : ComposableArrows C k.unop.len) c.2
      naturality := fun k k' θ => by
        ext c
        rfl }
    (Subfunctor.lift (nerveMap P.ι) (by
      rintro k _ ⟨c, rfl⟩
      exact fun j => ((c : ComposableArrows _ _).obj j).property)) ?_
  ext k c
  rfl

end Nerve

section Linear

variable {I : Type u} [LinearOrder I]

/-- The functor that takes the maximum with `v`. -/
def maxFunctor (v : I) : I ⥤ I :=
  Monotone.functor (f := fun i => max i v) fun _ _ h => max_le_max h le_rfl

/-- From an element to its maximum with `v`. -/
def toMax (v : I) : 𝟭 I ⟶ maxFunctor v where
  app i := homOfLE (le_max_left i v)
  naturality _ _ _ := Subsingleton.elim _ _

/-- From `v` to the maximum of an element with `v`. -/
def constToMax (v : I) : (Functor.const I).obj v ⟶ maxFunctor v where
  app i := homOfLE (le_max_right i v)
  naturality _ _ _ := Subsingleton.elim _ _

/-- A part of the nerve of a linear order contracts to a point when it contains a vertex `v`
and, with each simplex, every simplex on the vertices of this one and `v`. -/
theorem contractsToPoint_of_addVertex (L : (nerve I).Subcomplex) (v : I)
    (hv : ∀ k : SimplexCategoryᵒᵖ,
      ((Functor.const _).obj v : ComposableArrows I k.unop.len) ∈ L.obj k)
    (h : ∀ (k k' : SimplexCategoryᵒᵖ) (t : (nerve I).obj k) (t' : (nerve I).obj k'),
      t ∈ L.obj k →
      (∀ j, (t' : ComposableArrows I k'.unop.len).obj j = v ∨
        ∃ i, (t' : ComposableArrows I k'.unop.len).obj j =
          (t : ComposableArrows I k.unop.len).obj i) →
      t' ∈ L.obj k') :
    ContractsToPoint (L : SSet.{u}) := by
  have vertex : ∀ {F G : I ⥤ I} (α : F ⟶ G), (∀ i, F.obj i = i ∨ F.obj i = v) →
      (∀ i, G.obj i = i ∨ G.obj i = v) → ∀ (k : SimplexCategoryᵒᵖ)
      (p : ((L : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj k),
      nerveHomotopyApp α k (p.1.1, p.2) ∈ L.obj k := by
    intro F G α hF hG k p
    refine h k k p.1.1 _ p.1.2 fun j => ?_
    let s : Fin 2 := (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.2)).toFunctor.obj j
    let x : I := (p.1.1 : ComposableArrows I k.unop.len).obj j
    have key : ∀ s : Fin 2, (natTransCylinder α).obj (s, x) = v ∨
        (natTransCylinder α).obj (s, x) = x := by
      intro s
      fin_cases s
      · exact (hF x).symm
      · exact (hG x).symm
    exact (key s).imp_right fun e => ⟨j, e⟩
  have hmax : ∀ i : I, (maxFunctor v).obj i = i ∨ (maxFunctor v).obj i = v := fun i =>
    max_choice i v
  let pt : 𝟙_ SSet.{u} ⟶ (L : SSet.{u}) :=
    { app := fun k => ↾fun _ => ⟨(Functor.const _).obj v, hv k⟩
      naturality := fun k k' θ => by
        ext x
        rfl }
  let restrict : ∀ {F G : I ⥤ I} (α : F ⟶ G), (∀ i, F.obj i = i ∨ F.obj i = v) →
      (∀ i, G.obj i = i ∨ G.obj i = v) → ((L : SSet.{u}) ⊗ Δ[1] ⟶ (L : SSet.{u})) :=
    fun α hF hG => Subfunctor.lift (L.ι ▷ Δ[1] ≫ nerveHomotopyMap α) (by
      rintro k _ ⟨p, rfl⟩
      exact vertex α hF hG k p)
  have hι : ∀ {F G : I ⥤ I} (α : F ⟶ G) (hF : ∀ i, F.obj i = i ∨ F.obj i = v)
      (hG : ∀ i, G.obj i = i ∨ G.obj i = v),
      SSet.ι₀ ≫ restrict α hF hG ≫ L.ι = L.ι ≫ nerveMap F ∧
        SSet.ι₁ ≫ restrict α hF hG ≫ L.ι = L.ι ≫ nerveMap G := by
    intro F G α hF hG
    have e : restrict α hF hG ≫ L.ι = L.ι ▷ Δ[1] ≫ nerveHomotopyMap α := rfl
    rw [e, SSet.ι₀_comp_assoc, SSet.ι₁_comp_assoc, nerveHomotopyMap_ι₀, nerveHomotopyMap_ι₁]
    exact ⟨rfl, rfl⟩
  obtain ⟨a₀, a₁⟩ := hι (toMax v) (fun i => Or.inl rfl) hmax
  obtain ⟨b₀, b₁⟩ := hι (constToMax v) (fun i => Or.inr rfl) hmax
  let m : (L : SSet.{u}) ⟶ (L : SSet.{u}) :=
    SSet.ι₁ ≫ restrict (toMax v) (fun i => Or.inl rfl) hmax
  have hA : HomotopyClass.mk (𝟙 (L : SSet.{u})) = HomotopyClass.mk m :=
    HomotopyClass.mk_eq_of_homotopy
      { h := restrict (toMax v) (fun i => Or.inl rfl) hmax
        h₀ := by
          rw [← cancel_mono L.ι, Category.assoc, a₀]
          rfl
        h₁ := rfl
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  have hB : HomotopyClass.mk (toUnit (L : SSet.{u}) ≫ pt) = HomotopyClass.mk m :=
    HomotopyClass.mk_eq_of_homotopy
      { h := restrict (constToMax v) (fun i => Or.inr rfl) hmax
        h₀ := by
          rw [← cancel_mono L.ι, Category.assoc, b₀]
          rfl
        h₁ := by
          rw [← cancel_mono L.ι, Category.assoc, b₁]
          exact a₁.symm.trans (Category.assoc _ _ _).symm
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  exact ⟨pt, hB.trans hA.symm⟩

end Linear

section Singular

/-- The singular simplicial set of a space whose identity is homotopic to a map through a space
with one point contracts to a point. -/
theorem contractsToPoint_toSSet {X P : TopCat.{u}} [Subsingleton P] (p : P) (f : C(X, P))
    (g : C(P, X)) (h : (g.comp f).Homotopic (ContinuousMap.id X)) :
    ContractsToPoint (TopCat.toSSet.obj X) := by
  let w : 𝟙_ SSet.{u} ⟶ TopCat.toSSet.obj P :=
    { app := fun k => ↾fun _ => (TopCat.toSSetObjEquiv P k).symm (ContinuousMap.const _ p)
      naturality := fun k k' θ => by
        ext x
        refine (TopCat.toSSetObjEquiv P k').injective (ContinuousMap.ext fun t => ?_)
        exact Subsingleton.elim (α := P) _ _ }
  refine ⟨w ≫ TopCat.toSSet.map (TopCat.ofHom g), ?_⟩
  have e : toUnit (TopCat.toSSet.obj X) ≫ w ≫ TopCat.toSSet.map (TopCat.ofHom g) =
      TopCat.toSSet.map (TopCat.ofHom f) ≫ TopCat.toSSet.map (TopCat.ofHom g) := by
    rw [← Category.assoc]
    congr 1
    ext k x
    refine (TopCat.toSSetObjEquiv P k).injective (ContinuousMap.ext fun t => ?_)
    exact Subsingleton.elim (α := P) _ _
  rw [e, ← TopCat.toSSet.map_comp]
  exact (CobordismProgram.mk_toSSet_eq_of_homotopic h).trans
    (congrArg HomotopyClass.mk (TopCat.toSSet.map_id X))

/-- The realisation of the point has one point. -/
theorem subsingleton_toTop_unit : Subsingleton (SSet.toTop.obj (𝟙_ SSet.{u})) := by
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ x : SSet.toTop.obj (𝟙_ SSet.{u}),
      x = SSet.simplexMap (n := 0) (X := 𝟙_ SSet.{u}) PUnit.unit (_root_.stdSimplex.vertex 0) from
    (h x).trans (h y).symm
  intro x
  obtain ⟨n, σ, t, rfl⟩ := SSet.exists_simplexMap_eq x
  have hσ : σ = (𝟙_ SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op PUnit.unit :=
    Subsingleton.elim (α := PUnit) _ _
  rw [hσ, SSet.simplexMap_map]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The singular simplicial set of the realisation of a simplicial set that contracts to a point
contracts to a point. -/
theorem contractsToPoint_toSSet_toTop {L : SSet.{u}} (hL : ContractsToPoint L) :
    ContractsToPoint (TopCat.toSSet.obj (SSet.toTop.obj L)) := by
  obtain ⟨v, hv⟩ := hL
  have := subsingleton_toTop_unit.{u}
  refine contractsToPoint_toSSet (P := SSet.toTop.obj (𝟙_ SSet.{u}))
    (SSet.simplexMap (n := 0) (X := 𝟙_ SSet.{u}) PUnit.unit (_root_.stdSimplex.vertex 0))
    (SSet.toTop.map (toUnit L)).hom (SSet.toTop.map v).hom ?_
  have key : ∀ {a b : L ⟶ L}, Relation.EqvGen (fun a b => Nonempty (SSet.Homotopy a b)) a b →
      (SSet.toTop.map a).hom.Homotopic (SSet.toTop.map b).hom := by
    intro a b hab
    induction hab with
    | rel _ _ h => exact CobordismProgram.Realization.homotopic_toTop_map h.some
    | refl _ => exact ContinuousMap.Homotopic.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h := key (HomotopyClass.mk_eq_mk_iff.1 hv)
  rw [Functor.map_comp, SSet.toTop.map_id] at h
  exact h

end Singular

end HigherCat
