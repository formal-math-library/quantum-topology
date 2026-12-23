import Canon.Lemmas.HigherCat.IsoNerve
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Identity arrows and isomorphisms in the classification diagram of a category

The level `1` of the classification diagram `N(C, Iso C)` of a category `C` is the nerve of the
groupoid of the arrows of `C`, the chains of one arrow, and their isomorphisms. The arrows of
`C` that are isomorphisms span a full subgroupoid, whose nerve is the simplicial subset of the
simplices all of whose vertices are isomorphisms of `C`.

The degeneracy of the classification diagram comes from the functor sending an object of `C` to
its identity arrow. This functor is an equivalence from the groupoid of objects of `C` onto the
groupoid of the isomorphisms of `C`: it is fully faithful because an isomorphism between two
identity arrows is given by one isomorphism between the objects, and every isomorphism of `C`
is isomorphic, as an arrow, to the identity of its source. So it induces a weak homotopy
equivalence between nerves.

## Main definitions

* `HigherCat.isoChain C`: the chains of one arrow of `C` whose arrow is an isomorphism.
* `HigherCat.degenerateChain C`: the functor sending an object to its identity arrow.

## Main results

* `HigherCat.exists_isIso_lift_nerveMap_ι`: the nerve of a full subcategory, as a simplicial
  subset of the nerve.
* `HigherCat.isWeakEquivalence_nerveMap_lift_degenerateChain`: the weak homotopy equivalence
  from the nerve of the groupoid of objects to the nerve of the groupoid of isomorphisms.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-! ### Full subcategories and nerves -/

section FullSubcategory

/-- A functor into a full subcategory is determined by its composite with the inclusion of the
full subcategory. -/
theorem comp_ι_injective {J : Type*} [Category J] {D : Type*} [Category D]
    (Q : ObjectProperty D) {A A' : J ⥤ Q.FullSubcategory} (h : A ⋙ Q.ι = A' ⋙ Q.ι) : A = A' := by
  refine CategoryTheory.Functor.ext
    (fun i => ObjectProperty.FullSubcategory.ext (Functor.congr_obj h i))
    (fun i i' f => Q.ι.map_injective ?_)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

/-- The nerve of a full subcategory of a category `D` is the simplicial subset of the nerve of
`D` of the chains of arrows all of whose objects lie in the subcategory: the map of nerves
induced by the inclusion is an isomorphism onto that simplicial subset. -/
theorem exists_isIso_lift_nerveMap_ι {D : Type u} [Category.{v} D] (Q : ObjectProperty D)
    (B : (nerve D).Subcomplex)
    (hB : ∀ (n : SimplexCategoryᵒᵖ) (t : (nerve D).obj n), t ∈ B.obj n ↔ ∀ i, Q (t.obj i)) :
    ∃ τ : nerve Q.FullSubcategory ⟶ (B : SSet), IsIso τ ∧ τ ≫ B.ι = nerveMap Q.ι := by
  have hle : SSet.Subcomplex.range (nerveMap Q.ι) ≤ B := by
    rintro n _ ⟨t, rfl⟩
    exact (hB n _).2 fun i => (t.obj i).property
  have hmono : Mono (nerveMap Q.ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro t t' h
    exact comp_ι_injective Q h
  let τ := SSet.Subcomplex.lift (nerveMap Q.ι) hle
  have : Mono τ := mono_of_mono_fac (SSet.Subcomplex.lift_ι _ hle)
  have : Epi τ := by
    rw [NatTrans.epi_iff_epi_app]
    intro n
    rw [epi_iff_surjective]
    rintro ⟨t, ht⟩
    exact ⟨Q.lift t ((hB n t).1 ht), Subtype.ext rfl⟩
  exact ⟨τ, isIso_of_mono_of_epi τ, rfl⟩

end FullSubcategory

/-! ### Identity arrows -/

section Degenerate

variable (C : Type u) [Category.{v} C]

/-- The chains of one arrow of `C` whose arrow is an isomorphism, as a property of the objects
of the groupoid of the chains of one arrow. -/
def isoChain : ObjectProperty (Core (Fin 2 ⥤ C)) :=
  fun e => IsIso (ComposableArrows.hom e.of)

/-- The functor from the groupoid of objects of `C` to the groupoid of the chains of one arrow
that sends an object to its identity arrow: restriction of chains along the map `[1] → [0]`. -/
abbrev degenerateChain : Core (Fin 1 ⥤ C) ⥤ Core (Fin 2 ⥤ C) :=
  (restrictChain C (SimplexCategory.σ (0 : Fin 1))).core

/-- Every arrow of the ordered set `[0]` is an isomorphism. -/
theorem isIso_of_fin_one {a b : Fin 1} (g : a ⟶ b) : IsIso g :=
  ⟨⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The identity arrow of an object is an isomorphism. -/
theorem isoChain_degenerateChain_obj (x : Core (Fin 1 ⥤ C)) :
    isoChain C ((degenerateChain C).obj x) := by
  have := isIso_of_fin_one ((SimplexCategory.σ (0 : Fin 1)).toOrderHom.monotone.functor.map
    (homOfLE (Fin.zero_le (1 : Fin 2))))
  change IsIso (x.of.map _)
  infer_instance

/-- Two isomorphisms of objects that induce the same isomorphism of identity arrows are
equal. -/
instance : (degenerateChain C).Faithful where
  map_injective {x y} α β h := by
    refine Core.hom_ext (NatTrans.ext (funext fun j => ?_))
    have h0 := congrArg (fun γ => γ.iso.hom.app (0 : Fin 2)) h
    obtain rfl : j = (SimplexCategory.σ (0 : Fin 1)).toOrderHom 0 := Subsingleton.elim _ _
    exact h0

/-- Every isomorphism between the identity arrows of two objects is induced by an isomorphism
between the objects: its components at the source and at the target agree. -/
instance : (degenerateChain C).Full where
  map_surjective {x y} γ := by
    let θ := (SimplexCategory.σ (0 : Fin 1)).toOrderHom
    have hj : ∀ j : Fin 1, j = θ 0 := fun j => Subsingleton.elim _ _
    let α : x.of ≅ y.of := NatIso.ofComponents
      (fun j => eqToIso (congrArg x.of.obj (hj j)) ≪≫ γ.iso.app 0 ≪≫
        eqToIso (congrArg y.of.obj (hj j)).symm) (by
      intro j j' f
      obtain rfl : j = θ 0 := hj j
      obtain rfl : j' = θ 0 := hj j'
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp)
    refine ⟨⟨α⟩, Core.hom_ext (NatTrans.ext (funext fun j => ?_))⟩
    have nat : x.of.map (θ.monotone.functor.map (homOfLE (Fin.zero_le j))) ≫ γ.iso.hom.app j =
        γ.iso.hom.app 0 ≫ y.of.map (θ.monotone.functor.map (homOfLE (Fin.zero_le j))) :=
      γ.iso.hom.naturality (homOfLE (Fin.zero_le j))
    have e1 : ∀ {a b : Fin 1} (g : a ⟶ b), g = eqToHom (Subsingleton.elim a b) :=
      fun g => Subsingleton.elim _ _
    rw [e1 (θ.monotone.functor.map (homOfLE (Fin.zero_le j))), eqToHom_map, eqToHom_map] at nat
    change eqToHom (congrArg x.of.obj (hj (θ j))) ≫
      (γ.iso.hom.app 0 ≫ eqToHom (congrArg y.of.obj (hj (θ j))).symm) = γ.iso.hom.app j
    refine (congrArg (_ ≫ ·) nat.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) (eqToHom_trans _ _)).trans (Category.id_comp _)

/-- Every isomorphism of `C` is isomorphic, as an arrow, to the identity arrow of its
source. -/
instance : ((isoChain C).lift (degenerateChain C) (isoChain_degenerateChain_obj C)).EssSurj where
  mem_essImage G := by
    let x : Core (Fin 1 ⥤ C) := Core.mk (ComposableArrows.mk₀ (G.obj.of.obj 0))
    have hG : IsIso (ComposableArrows.hom G.obj.of) := G.property
    let ε : ((degenerateChain C).obj x).of ≅ G.obj.of :=
      ComposableArrows.isoMk₁ (Iso.refl _) (@asIso _ _ _ _ _ hG) rfl
    exact ⟨x, ⟨(isoChain C).fullyFaithfulι.preimageIso
      ((Groupoid.isoEquivHom _ _).symm ⟨ε⟩)⟩⟩

/-- The functor sending an object of `C` to its identity arrow induces a weak homotopy
equivalence from the nerve of the groupoid of objects of `C` to the nerve of the groupoid of
the isomorphisms of `C`. -/
theorem isWeakEquivalence_nerveMap_lift_degenerateChain :
    IsWeakEquivalence
      (nerveMap ((isoChain C).lift (degenerateChain C) (isoChain_degenerateChain_obj C))) := by
  have : ((isoChain C).lift (degenerateChain C)
      (isoChain_degenerateChain_obj C)).IsEquivalence := {}
  exact isWeakEquivalence_nerveMap_of_isEquivalence _

end Degenerate

end HigherCat
