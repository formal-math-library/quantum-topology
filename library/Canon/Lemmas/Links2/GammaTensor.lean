import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ComponentFunctor

/-!
# Categories of 1-morphisms between isomorphic objects

An equivalence from a category to the families of objects of two categories is one to the pairs. In
a bicategory the 1-morphisms between two objects are equivalent to those between equivalent objects.
In a complete n-fold Segal space, `n ≥ 2`, the isomorphisms of the homotopy category come from the
equivalences of the homotopy 2-category.

## Main results

* `Published2.GammaTensor.isEquivalence_prod'`: the equivalence with the pairs.
* `Published2.GammaTensor.exists_equivalence_hom_eq`: the equivalence of the homotopy 2-category.
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie StatementNotions FieldTheoryResults

namespace Published2.GammaTensor

section Pairs

variable {C : Type*} [Category C]

/-- An equivalence to the families of objects over two indices is an equivalence to the pairs. -/
theorem isEquivalence_prod' {D : Fin 2 → Type*} [∀ i, Category (D i)] (F : ∀ i, C ⥤ D i)
    (h : (Functor.pi' F).IsEquivalence) : ((F 0).prod' (F 1)).IsEquivalence where
  faithful := ⟨fun h => (Functor.pi' F).map_injective
    (funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩))⟩
  full := ⟨fun {x y} φ => by
    obtain ⟨ψ, h⟩ := (Functor.pi' F).map_surjective
      (show (Functor.pi' F).obj x ⟶ (Functor.pi' F).obj y from
        Fin.cons φ.1 (Fin.cons φ.2 finZeroElim))
    exact ⟨ψ, Prod.ext (congrFun h 0) (congrFun h 1)⟩⟩
  essSurj := ⟨fun y => by
    let e := (Functor.pi' F).objObjPreimageIso (Fin.cons y.1 (Fin.cons y.2 finZeroElim))
    exact ⟨_, ⟨Iso.prod (Pi.isoApp e 0) (Pi.isoApp e 1)⟩⟩⟩

/-- It remains one when the two functors are followed by equivalences. -/
theorem isEquivalence_prod'_comp {D D' E E' : Type*} [Category D] [Category D'] [Category E]
    [Category E'] {F : C ⥤ D} {F' : C ⥤ D'} (h : (F.prod' F').IsEquivalence) {G : D ⥤ E}
    {G' : D' ⥤ E'} (hG : G.IsEquivalence) (hG' : G'.IsEquivalence) :
    ((F ⋙ G).prod' (F' ⋙ G')).IsEquivalence :=
  Functor.isEquivalence_trans (F.prod' F') (G.asEquivalence.prod G'.asEquivalence).functor

end Pairs

/-- The 1-morphisms between two objects of a bicategory are equivalent to those between equivalent
objects. -/
theorem isEquivalence_precomp_comp_postcomp {B : Type*} [Bicategory B] {x x' y y' : B}
    (e : Bicategory.Equivalence x y) (e' : Bicategory.Equivalence x' y') :
    (Bicategory.precomp x' e.inv ⋙ Bicategory.postcomp y e'.hom).IsEquivalence :=
  ((e.precompEquivalence x').symm.trans (e'.postcompEquivalence y)).isEquivalence_functor

/-- The image of an object under a composite of morphisms of `Γ`. -/
theorem objMap_map_comp {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {l m m' : SegalGamma}
    {f : l ⟶ m} {g : m ⟶ m'} {h : l ⟶ m'} (e : f ≫ g = h) (x : (A.obj l).Obj) :
    objMap (A.map h) x = objMap (A.map g) (objMap (A.map f) x) := by
  subst e
  rw [A.map_comp]
  rfl

/-- In an n-fold Segal space, `n ≥ 2`, the isomorphisms of the homotopy category are classes of
equivalences of the homotopy 2-category. -/
theorem exists_equivalence_hom_eq {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsNFoldSegal X) {x y : FirstHoCat X (isSegalSpace_zeroSlice hX)} (i : x ≅ y) :
    ∃ e : Bicategory.Equivalence (⟨x.obj⟩ : HomotopyBicategory X hX) ⟨y.obj⟩,
      SSet.π₀.mk (HomotopyBicategory.Hom.arrow e.hom) = i.hom := by
  obtain ⟨f, hf⟩ := exists_component_arrow_eq (hW := hX) i.hom
  let T := componentFunctor hX (isSegalSpace_zeroSlice hX)
  have h : HomotopyOneCategory.homMk f = (T.mapIso i).hom := congrArg T.map hf
  have : IsIso (HomotopyOneCategory.homMk f) := h ▸ Iso.isIso_hom _
  obtain ⟨g, h, h'⟩ := this
  obtain ⟨g, rfl⟩ := Quotient.exists_rep g
  obtain ⟨η⟩ := HomotopyOneCategory.homMk_eq_iff.1 h
  obtain ⟨ε⟩ := HomotopyOneCategory.homMk_eq_iff.1 h'
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε, hf⟩

end Published2.GammaTensor
