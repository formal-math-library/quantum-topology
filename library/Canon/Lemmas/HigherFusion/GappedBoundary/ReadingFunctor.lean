/-
The universal property of the monoidal category of endomorphisms of an object of a fold space.
-/
import Canon.HigherFusion.GappedBoundary.LoopCategory
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Whiskering

/-!
# The universal property of endomorphism comparisons

A reading of the endomorphisms of an object `y` in a monoidal category `B'` has the data and laws
of `HigherFusion.EndComparisons`, the comparison functor not being assumed an equivalence. If
`E` exhibits `B` as the category of endomorphisms and the chains satisfy the Segal condition, a
reading is `E` followed by a monoidal functor `B ⥤ B'`, unique up to a unique monoidal
isomorphism. So maps of fold spaces induce monoidal functors between their categories of
endomorphisms, with all coherence inherited from the spaces.

* `HigherFusion.IsSegalChains`: the Segal conditions on the chains.
* `HigherFusion.EndReading`: readings.
* `HigherFusion.EndReading.functor`, `functorMonoidal`, `functorIso`: the factorisation.
* `HigherFusion.IsReadingMap`: the compatibility of a functor with two readings.
* `HigherFusion.isMonoidal_of_isReadingMap`: uniqueness of the factorisation.
-/

universe u v w v' w'

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace HigherFusion

variable {n : ℕ} (Y : NUpleSimplicialSpace.{u} (n + 2)) (y : Y.Obj)

/-- The arrow at an edge, on homotopy categories. -/
abbrev edgeArrow {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    hoCat (endChainSpace Y y a) ⥤ hoCat (Y.homSpace y y) :=
  hoCat.map (chainEdge y f)

/-- The pair of the arrows of a chain of two, the later one first. -/
abbrev edgePair : hoCat (endChainSpace Y y ⦋2⦌) ⥤
    hoCat (Y.homSpace y y) × hoCat (Y.homSpace y y) :=
  (edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).prod'
    (edgeArrow Y y (SimplexCategory.δ (2 : Fin 3)))

/-- The Segal conditions on the chains of endomorphisms of `y`: chains of two are pairs, every
triple is that of a chain of three, every arrow is a chain of one, and chains of length zero form
a connected category. -/
structure IsSegalChains : Prop where
  /-- Chains of two are pairs. -/
  pair : (edgePair Y y).IsEquivalence
  /-- Triples come from chains of three. -/
  triple : ∀ p q r : hoCat (Y.homSpace y y), ∃ T : hoCat (endChainSpace Y y ⦋3⦌),
    Nonempty ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3) ≫
      SimplexCategory.δ (0 : Fin 4))).obj T ≅ p) ∧
    Nonempty ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3) ≫
      SimplexCategory.δ (0 : Fin 4))).obj T ≅ q) ∧
    Nonempty ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3) ≫
      SimplexCategory.δ (3 : Fin 4))).obj T ≅ r)
  /-- Arrows are chains of one. -/
  single : (edgeArrow Y y (𝟙 ⦋1⦌)).EssSurj
  /-- Chains of length zero are connected. -/
  zero : ∀ s t : hoCat (endChainSpace Y y ⦋0⦌), Nonempty (s ⟶ t)

/-- A reading of the endomorphisms of `y` in the monoidal category `B'`: the data and laws of
`EndComparisons`, the comparison functor not being assumed an equivalence. -/
structure EndReading (B' : Type w') [Category.{v'} B'] [MonoidalCategory B'] where
  /-- The functor on arrows. -/
  realize : hoCat (Y.homSpace y y) ⥤ B'
  /-- Composition is the tensor product. -/
  tensorIso : (edgeFunctor Y y realize (SimplexCategory.δ (0 : Fin 3))).prod'
      (edgeFunctor Y y realize (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B' ≅
    edgeFunctor Y y realize (SimplexCategory.δ (1 : Fin 3))
  /-- The identity is the unit. -/
  unitIso : (Functor.const (hoCat (endChainSpace Y y ⦋0⦌))).obj (𝟙_ B') ≅
    edgeFunctor Y y realize (SimplexCategory.σ (0 : Fin 1))
  /-- The associator. -/
  associator_eq : ∀ T : hoCat (endChainSpace Y y ⦋3⦌),
    (α_ ((edgeFunctor Y y realize
          (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).obj T)
        ((edgeFunctor Y y realize
          (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).obj T)
        ((edgeFunctor Y y realize
          (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).obj T)).hom ≫
      ((edgeFunctor Y y realize
          (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).obj T ◁
        (compositeIsoAt Y y realize tensorIso (SimplexCategory.δ (3 : Fin 4))
          (p := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
          (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
          (by ext i; fin_cases i <;> rfl) rfl rfl T).hom) ≫
        (compositeIsoAt Y y realize tensorIso (SimplexCategory.δ (1 : Fin 4))
          (p := SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
          (q := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
          (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom =
    ((compositeIsoAt Y y realize tensorIso (SimplexCategory.δ (0 : Fin 4))
          (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
          rfl rfl rfl T).hom ▷
        (edgeFunctor Y y realize
          (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).obj T) ≫
      (compositeIsoAt Y y realize tensorIso (SimplexCategory.δ (2 : Fin 4))
          (p := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
          (q := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
          (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl T).hom
  /-- The left unitor. -/
  leftUnitor_eq : ∀ T : hoCat (endChainSpace Y y ⦋1⦌),
    (λ_ ((edgeFunctor Y y realize (𝟙 ⦋1⦌)).obj T)).hom =
      ((unitIso.hom.app ((hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 2)))).obj T) ≫
          (edgeCompIso Y y realize (SimplexCategory.δ (0 : Fin 2)) rfl T).inv) ▷
            (edgeFunctor Y y realize (𝟙 ⦋1⦌)).obj T) ≫
        (compositeIsoAt Y y realize tensorIso (SimplexCategory.σ (1 : Fin 2))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom
  /-- The right unitor. -/
  rightUnitor_eq : ∀ T : hoCat (endChainSpace Y y ⦋1⦌),
    (ρ_ ((edgeFunctor Y y realize (𝟙 ⦋1⦌)).obj T)).hom =
      ((edgeFunctor Y y realize (𝟙 ⦋1⦌)).obj T ◁
          (unitIso.hom.app ((hoCat.map (endChainsMap y (SimplexCategory.δ (1 : Fin 2)))).obj T) ≫
            (edgeCompIso Y y realize (SimplexCategory.δ (1 : Fin 2)) rfl T).inv)) ≫
        (compositeIsoAt Y y realize tensorIso (SimplexCategory.σ (0 : Fin 2))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom

variable {Y y} {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B']

/-- Comparisons are readings. -/
def EndComparisons.toReading (E : EndComparisons Y y B) : EndReading Y y B :=
  { E with }

/-- The comparison at a chain of two, typed at the arrows. -/
def EndReading.tensorCell (R : EndReading Y y B') (T : hoCat (endChainSpace Y y ⦋2⦌)) :
    R.realize.obj ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).obj T) ⊗
        R.realize.obj ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3))).obj T) ≅
      R.realize.obj ((edgeArrow Y y (SimplexCategory.δ (1 : Fin 3))).obj T) :=
  R.tensorIso.app T

/-- The comparison at a chain of length zero, typed at the arrows. -/
def EndReading.unitCell (R : EndReading Y y B') (T : hoCat (endChainSpace Y y ⦋0⦌)) :
    𝟙_ B' ≅ R.realize.obj ((edgeArrow Y y (SimplexCategory.σ (0 : Fin 1))).obj T) :=
  R.unitIso.app T

variable (R₀ : EndReading Y y B) (R : EndReading Y y B')

/-- A component of a comparison of readings, typed at the arrows. -/
def readingApp {H : B ⥤ B'} (α : R₀.realize ⋙ H ≅ R.realize) (p : hoCat (Y.homSpace y y)) :
    H.obj (R₀.realize.obj p) ≅ R.realize.obj p :=
  α.app p

/-- A functor between the targets of two readings that carries the first to the second: the
structure morphisms of the functor match the comparisons. -/
structure IsReadingMap (H : B ⥤ B') [H.LaxMonoidal] (α : R₀.realize ⋙ H ≅ R.realize) : Prop where
  /-- The comparisons of composites match. -/
  tensor : ∀ T : hoCat (endChainSpace Y y ⦋2⦌),
    μ H _ _ ≫ H.map (R₀.tensorCell T).hom ≫ (readingApp R₀ R α _).hom =
      ((readingApp R₀ R α _).hom ⊗ₘ (readingApp R₀ R α _).hom) ≫ (R.tensorCell T).hom
  /-- The comparisons of units match. -/
  unit : ∀ T : hoCat (endChainSpace Y y ⦋0⦌),
    ε H ≫ H.map (R₀.unitCell T).hom ≫ (readingApp R₀ R α _).hom = (R.unitCell T).hom

variable {R₀ R}

/-- An edge of the image of a chain is an edge of the chain. -/
theorem edgeArrow_obj_map {a b : SimplexCategory} (φ : b ⟶ a) {f : ⦋1⦌ ⟶ b} {c : ⦋1⦌ ⟶ a}
    (h : f ≫ φ = c) (T : hoCat (endChainSpace Y y a)) :
    (edgeArrow Y y c).obj T = (edgeArrow Y y f).obj ((hoCat.map (endChainsMap y φ)).obj T) := by
  subst h
  rw [edgeArrow, ← endChainsMap_comp_chainEdge, hoCat.map_comp]
  rfl

/-- The comparison at a triangle of a chain, typed at the arrows. -/
def EndReading.cellAt (R : EndReading Y y B') {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a)
    {p q r : ⦋1⦌ ⟶ a} (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (T : hoCat (endChainSpace Y y a)) :
    R.realize.obj ((edgeArrow Y y p).obj T) ⊗ R.realize.obj ((edgeArrow Y y q).obj T) ≅
      R.realize.obj ((edgeArrow Y y r).obj T) :=
  compositeIsoAt Y y R.realize R.tensorIso φ hp hq hr T

/-- The comparison at a triangle, from that at its image. -/
theorem EndReading.cellAt_hom (R : EndReading Y y B') {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a)
    {p q r : ⦋1⦌ ⟶ a} (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (T : hoCat (endChainSpace Y y a)) :
    (R.cellAt φ hp hq hr T).hom =
      (R.realize.map (eqToHom (edgeArrow_obj_map φ hp T)) ⊗ₘ
          R.realize.map (eqToHom (edgeArrow_obj_map φ hq T))) ≫
        (R.tensorCell ((hoCat.map (endChainsMap y φ)).obj T)).hom ≫
          R.realize.map (eqToHom (edgeArrow_obj_map φ hr T).symm) := by
  rw [eqToHom_map, eqToHom_map, eqToHom_map]
  simp only [EndReading.cellAt, compositeIsoAt, edgeCompIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.inv]
  rfl

/-- Comparisons of readings are natural. -/
@[reassoc]
theorem readingApp_naturality {H : B ⥤ B'} (α : R₀.realize ⋙ H ≅ R.realize)
    {p q : hoCat (Y.homSpace y y)} (f : p ⟶ q) :
    H.map (R₀.realize.map f) ≫ (readingApp R₀ R α q).hom =
      (readingApp R₀ R α p).hom ≫ R.realize.map f :=
  α.hom.naturality f

/-- A map of readings matches the comparisons at every triangle of a chain. -/
theorem IsReadingMap.cellAt {H : B ⥤ B'} [H.LaxMonoidal] {α : R₀.realize ⋙ H ≅ R.realize}
    (hH : ∀ T : hoCat (endChainSpace Y y ⦋2⦌),
      μ H _ _ ≫ H.map (R₀.tensorCell T).hom ≫ (readingApp R₀ R α _).hom =
        ((readingApp R₀ R α _).hom ⊗ₘ (readingApp R₀ R α _).hom) ≫ (R.tensorCell T).hom)
    {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (endChainSpace Y y a)) :
    μ H _ _ ≫ H.map (R₀.cellAt φ hp hq hr T).hom ≫ (readingApp R₀ R α _).hom =
      ((readingApp R₀ R α _).hom ⊗ₘ (readingApp R₀ R α _).hom) ≫ (R.cellAt φ hp hq hr T).hom := by
  rw [EndReading.cellAt_hom, EndReading.cellAt_hom, H.map_comp, H.map_comp, Category.assoc,
    Category.assoc, readingApp_naturality, ← μ_natural_assoc, reassoc_of% hH,
    tensorHom_comp_tensorHom_assoc, readingApp_naturality, readingApp_naturality,
    tensorHom_comp_tensorHom_assoc]

section Uniqueness

variable {H H' : B ⥤ B'} [H.LaxMonoidal] [H'.LaxMonoidal]
  {α : R₀.realize ⋙ H ≅ R.realize} {α' : R₀.realize ⋙ H' ≅ R.realize}

/-- A transformation between two maps of readings that matches their comparisons is monoidal. -/
theorem isMonoidal_of_isReadingMap (hS : IsSegalChains Y y) [R₀.realize.EssSurj]
    (hH : IsReadingMap R₀ R H α)
    (hH' : IsReadingMap R₀ R H' α') (θ : H ⟶ H')
    (hθ : ∀ p, θ.app (R₀.realize.obj p) ≫ (readingApp R₀ R α' p).hom = (readingApp R₀ R α p).hom) :
    NatTrans.IsMonoidal θ where
  unit := by
    let T := hoCat.mk (idChain Y y ⦋0⦌)
    rw [← cancel_mono (H'.map (R₀.unitCell T).hom ≫ (readingApp R₀ R α' _).hom), hH'.unit T,
      Category.assoc, ← θ.naturality_assoc, hθ, hH.unit T]
  tensor b c := by
    have := hS.pair
    suffices h : ∀ T : hoCat (endChainSpace Y y ⦋2⦌),
        μ H (R₀.realize.obj ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).obj T))
          (R₀.realize.obj ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3))).obj T)) ≫
            θ.app (R₀.realize.obj ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).obj T) ⊗
              R₀.realize.obj ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3))).obj T)) =
          (θ.app _ ⊗ₘ θ.app _) ≫ μ H' _ _ by
      let T := (edgePair Y y).objPreimage (R₀.realize.objPreimage b, R₀.realize.objPreimage c)
      let e := (edgePair Y y).objObjPreimageIso
        (R₀.realize.objPreimage b, R₀.realize.objPreimage c)
      let u : R₀.realize.obj ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).obj T) ≅ b :=
        R₀.realize.mapIso ((CategoryTheory.Prod.fst _ _).mapIso e) ≪≫
          R₀.realize.objObjPreimageIso b
      let v : R₀.realize.obj ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3))).obj T) ≅ c :=
        R₀.realize.mapIso ((CategoryTheory.Prod.snd _ _).mapIso e) ≪≫
          R₀.realize.objObjPreimageIso c
      rw [← cancel_epi (H.map u.hom ⊗ₘ H.map v.hom)]
      rw [μ_natural_assoc, θ.naturality, reassoc_of% (h T), ← μ_natural,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, θ.naturality,
        θ.naturality]
    intro T
    rw [← cancel_mono (H'.map (R₀.tensorCell T).hom ≫ (readingApp R₀ R α' _).hom), Category.assoc,
      Category.assoc, hH'.tensor T, ← θ.naturality_assoc, tensorHom_comp_tensorHom_assoc, hθ, hθ,
      hθ, hH.tensor T]

end Uniqueness

section Existence

variable (R₀ R) [R₀.realize.IsEquivalence]

/-- The factorisation of a reading through the comparisons. -/
def EndReading.functor : B ⥤ B' :=
  R₀.realize.inv ⋙ R.realize

/-- The factorisation gives back the reading. -/
def EndReading.functorIso : R₀.realize ⋙ EndReading.functor R₀ R ≅ R.realize :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight R₀.realize.asEquivalence.unitIso.symm R.realize ≪≫ Functor.leftUnitor _

/-- The comparisons of composites are natural in the chain. -/
@[reassoc]
theorem EndReading.tensorCell_naturality (R : EndReading Y y B')
    {T T' : hoCat (endChainSpace Y y ⦋2⦌)} (f : T ⟶ T') :
    (R.realize.map ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).map f) ⊗ₘ
        R.realize.map ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3))).map f)) ≫
      (R.tensorCell T').hom =
    (R.tensorCell T).hom ≫
      R.realize.map ((edgeArrow Y y (SimplexCategory.δ (1 : Fin 3))).map f) :=
  R.tensorIso.hom.naturality f

/-- The pairs of values of the chains of two. -/
abbrev valuePair : hoCat (endChainSpace Y y ⦋2⦌) ⥤ B × B :=
  edgePair Y y ⋙ R₀.realize.prod R₀.realize

/-- The structure morphism at the values of a chain of two. -/
def EndReading.tensorPre (T : hoCat (endChainSpace Y y ⦋2⦌)) :
    (EndReading.functor R₀ R).obj
          (R₀.realize.obj ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).obj T)) ⊗
        (EndReading.functor R₀ R).obj
          (R₀.realize.obj ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3))).obj T)) ≅
      (EndReading.functor R₀ R).obj
        (R₀.realize.obj ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).obj T) ⊗
          R₀.realize.obj ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3))).obj T)) :=
  (readingApp R₀ R (EndReading.functorIso R₀ R) _ ⊗ᵢ
      readingApp R₀ R (EndReading.functorIso R₀ R) _) ≪≫ R.tensorCell T ≪≫
    (readingApp R₀ R (EndReading.functorIso R₀ R) _).symm ≪≫
      (EndReading.functor R₀ R).mapIso (R₀.tensorCell T).symm

/-- The structure morphisms at the values of chains of two are natural. -/
theorem EndReading.tensorPre_naturality {T T' : hoCat (endChainSpace Y y ⦋2⦌)} (f : T ⟶ T') :
    ((EndReading.functor R₀ R).map
          (R₀.realize.map ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).map f)) ⊗ₘ
        (EndReading.functor R₀ R).map
          (R₀.realize.map ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3))).map f))) ≫
      (EndReading.tensorPre R₀ R T').hom =
    (EndReading.tensorPre R₀ R T).hom ≫ (EndReading.functor R₀ R).map
      (R₀.realize.map ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).map f) ⊗ₘ
        R₀.realize.map ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3))).map f)) := by
  rw [← cancel_mono ((EndReading.functor R₀ R).map (R₀.tensorCell T').hom ≫
    (readingApp R₀ R (EndReading.functorIso R₀ R) _).hom)]
  simp only [EndReading.tensorPre, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    MonoidalCategory.tensorIso_hom, Category.assoc, ← Functor.map_comp_assoc]
  rw [EndReading.tensorCell_naturality, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id,
    readingApp_naturality, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom_assoc, readingApp_naturality, readingApp_naturality,
    ← tensorHom_comp_tensorHom_assoc, EndReading.tensorCell_naturality]

variable (hS : IsSegalChains Y y)

include hS in
theorem isEquivalence_valuePair : (valuePair R₀).IsEquivalence := by
  have := hS.pair
  have : (R₀.realize.prod R₀.realize).IsEquivalence :=
    (R₀.realize.asEquivalence.prod R₀.realize.asEquivalence).isEquivalence_functor
  infer_instance

/-- The tensor structure of the factorisation. -/
def EndReading.tensorStructure :
    (EndReading.functor R₀ R).prod (EndReading.functor R₀ R) ⋙ tensor B' ≅
      tensor B ⋙ EndReading.functor R₀ R :=
  haveI := isEquivalence_valuePair R₀ hS
  ((Functor.whiskeringLeft _ _ B').obj (valuePair R₀)).preimageIso
    (NatIso.ofComponents (EndReading.tensorPre R₀ R)
      fun f => EndReading.tensorPre_naturality R₀ R f)

/-- The tensor structure at a pair of objects. -/
def EndReading.muIso (b c : B) : (EndReading.functor R₀ R).obj b ⊗
    (EndReading.functor R₀ R).obj c ≅ (EndReading.functor R₀ R).obj (b ⊗ c) :=
  (EndReading.tensorStructure R₀ R hS).app (b, c)

/-- The tensor structure is natural. -/
@[reassoc]
theorem EndReading.muIso_naturality {b b' c c' : B} (f : b ⟶ b') (g : c ⟶ c') :
    ((EndReading.functor R₀ R).map f ⊗ₘ (EndReading.functor R₀ R).map g) ≫
        (EndReading.muIso R₀ R hS b' c').hom =
      (EndReading.muIso R₀ R hS b c).hom ≫ (EndReading.functor R₀ R).map (f ⊗ₘ g) :=
  (EndReading.tensorStructure R₀ R hS).hom.naturality (Prod.mkHom f g)

/-- The tensor structure matches the comparisons. -/
theorem EndReading.muIso_spec (T : hoCat (endChainSpace Y y ⦋2⦌)) :
    (EndReading.muIso R₀ R hS _ _).hom ≫
        (EndReading.functor R₀ R).map (R₀.tensorCell T).hom ≫
          (readingApp R₀ R (EndReading.functorIso R₀ R) _).hom =
      ((readingApp R₀ R (EndReading.functorIso R₀ R) _).hom ⊗ₘ
        (readingApp R₀ R (EndReading.functorIso R₀ R) _).hom) ≫ (R.tensorCell T).hom := by
  have := isEquivalence_valuePair R₀ hS
  let Φ : valuePair R₀ ⋙ ((EndReading.functor R₀ R).prod (EndReading.functor R₀ R) ⋙ tensor B') ≅
      valuePair R₀ ⋙ (tensor B ⋙ EndReading.functor R₀ R) :=
    NatIso.ofComponents (EndReading.tensorPre R₀ R)
      fun f => EndReading.tensorPre_naturality R₀ R f
  have h : (EndReading.muIso R₀ R hS
      (R₀.realize.obj ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).obj T))
      (R₀.realize.obj ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3))).obj T))).hom =
      (EndReading.tensorPre R₀ R T).hom :=
    congrArg (fun t : valuePair R₀ ⋙
        ((EndReading.functor R₀ R).prod (EndReading.functor R₀ R) ⋙ tensor B') ⟶
          valuePair R₀ ⋙ (tensor B ⋙ EndReading.functor R₀ R) => t.app T)
      (((Functor.whiskeringLeft _ _ B').obj (valuePair R₀)).map_preimage Φ.hom)
  rw [h]
  simp only [EndReading.tensorPre, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    MonoidalCategory.tensorIso_hom, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- The unit structure of the factorisation. -/
def EndReading.epsIso : 𝟙_ B' ≅ (EndReading.functor R₀ R).obj (𝟙_ B) :=
  R.unitCell (hoCat.mk (idChain Y y ⦋0⦌)) ≪≫
    (readingApp R₀ R (EndReading.functorIso R₀ R) _).symm ≪≫
      (EndReading.functor R₀ R).mapIso (R₀.unitCell (hoCat.mk (idChain Y y ⦋0⦌))).symm

include hS in
/-- The unit structure matches the comparisons. -/
theorem EndReading.epsIso_spec (T : hoCat (endChainSpace Y y ⦋0⦌)) :
    (EndReading.epsIso R₀ R).hom ≫ (EndReading.functor R₀ R).map (R₀.unitCell T).hom ≫
      (readingApp R₀ R (EndReading.functorIso R₀ R) _).hom = (R.unitCell T).hom := by
  obtain ⟨f⟩ := hS.zero (hoCat.mk (idChain Y y ⦋0⦌)) T
  have h₀ : (R₀.unitCell (hoCat.mk (idChain Y y ⦋0⦌))).hom ≫
      R₀.realize.map ((edgeArrow Y y (SimplexCategory.σ (0 : Fin 1))).map f) =
        (R₀.unitCell T).hom :=
    (R₀.unitIso.hom.naturality f).symm.trans (Category.id_comp _)
  have h : (R.unitCell (hoCat.mk (idChain Y y ⦋0⦌))).hom ≫
      R.realize.map ((edgeArrow Y y (SimplexCategory.σ (0 : Fin 1))).map f) =
        (R.unitCell T).hom :=
    (R.unitIso.hom.naturality f).symm.trans (Category.id_comp _)
  rw [← h₀, ← h, Functor.map_comp, Category.assoc, readingApp_naturality]
  simp [EndReading.epsIso, ← Functor.map_comp_assoc]

/-- The tensor structure matches the comparisons at every triangle. -/
theorem muCellAt {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (endChainSpace Y y a)) :
    (EndReading.muIso R₀ R hS _ _).hom ≫
        (EndReading.functor R₀ R).map (R₀.cellAt φ hp hq hr T).hom ≫
          (readingApp R₀ R (EndReading.functorIso R₀ R) _).hom =
      ((readingApp R₀ R (EndReading.functorIso R₀ R) _).hom ⊗ₘ
        (readingApp R₀ R (EndReading.functorIso R₀ R) _).hom) ≫
          (R.cellAt φ hp hq hr T).hom := by
  rw [EndReading.cellAt_hom, EndReading.cellAt_hom, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, readingApp_naturality, ← EndReading.muIso_naturality_assoc,
    reassoc_of% (EndReading.muIso_spec R₀ R hS), tensorHom_comp_tensorHom_assoc,
    readingApp_naturality, readingApp_naturality, tensorHom_comp_tensorHom_assoc]

/-- The tensor structure is natural in the first factor. -/
@[reassoc]
theorem EndReading.muIso_naturality_left {b b' : B} (f : b ⟶ b') (c : B) :
    (EndReading.functor R₀ R).map f ▷ _ ≫ (EndReading.muIso R₀ R hS b' c).hom =
      (EndReading.muIso R₀ R hS b c).hom ≫ (EndReading.functor R₀ R).map (f ▷ c) := by
  have h := EndReading.muIso_naturality R₀ R hS f (𝟙 c)
  rwa [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h

/-- The tensor structure is natural in the second factor. -/
@[reassoc]
theorem EndReading.muIso_naturality_right (b : B) {c c' : B} (g : c ⟶ c') :
    (EndReading.functor R₀ R).obj b ◁ (EndReading.functor R₀ R).map g ≫
        (EndReading.muIso R₀ R hS b c').hom =
      (EndReading.muIso R₀ R hS b c).hom ≫ (EndReading.functor R₀ R).map (b ◁ g) := by
  have h := EndReading.muIso_naturality R₀ R hS (𝟙 b) g
  rwa [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h

include hS in
/-- The associativity of the tensor structure. -/
theorem EndReading.muIso_assoc (b c d : B) :
    (EndReading.muIso R₀ R hS b c).hom ▷ (EndReading.functor R₀ R).obj d ≫
        (EndReading.muIso R₀ R hS (b ⊗ c) d).hom ≫
          (EndReading.functor R₀ R).map (α_ b c d).hom =
      (α_ _ _ _).hom ≫ (EndReading.functor R₀ R).obj b ◁ (EndReading.muIso R₀ R hS c d).hom ≫
        (EndReading.muIso R₀ R hS b (c ⊗ d)).hom := by
  obtain ⟨T, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := hS.triple (R₀.realize.objPreimage b)
    (R₀.realize.objPreimage c) (R₀.realize.objPreimage d)
  let u := R₀.realize.mapIso e₁ ≪≫ R₀.realize.objObjPreimageIso b
  let v := R₀.realize.mapIso e₂ ≪≫ R₀.realize.objObjPreimageIso c
  let w := R₀.realize.mapIso e₃ ≪≫ R₀.realize.objObjPreimageIso d
  rw [← cancel_epi (((EndReading.functor R₀ R).map u.hom ⊗ₘ (EndReading.functor R₀ R).map v.hom)
    ⊗ₘ (EndReading.functor R₀ R).map w.hom)]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, EndReading.muIso_naturality,
    Category.comp_id,
    ← Category.id_comp ((EndReading.functor R₀ R).map w.hom), ← tensorHom_comp_tensorHom_assoc,
    EndReading.muIso_naturality_assoc, ← Functor.map_comp, associator_naturality,
    Functor.map_comp]
  rw [Category.id_comp, associator_naturality_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, EndReading.muIso_naturality, Category.comp_id,
    ← Category.id_comp ((EndReading.functor R₀ R).map u.hom), ← tensorHom_comp_tensorHom_assoc,
    EndReading.muIso_naturality]
  simp only [← Category.assoc]
  congr 1
  simp only [tensorHom_id, id_tensorHom, Category.assoc]
  -- at the values of a chain of three both sides are read off the comparisons
  let p₁ := R₀.cellAt (SimplexCategory.δ (3 : Fin 4))
    (p := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
    (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
    (by ext i; fin_cases i <;> rfl) rfl rfl T
  let p₂ := R₀.cellAt (SimplexCategory.δ (1 : Fin 4))
    (p := SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
    (q := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
    (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) T
  let p₀ := R₀.cellAt (SimplexCategory.δ (0 : Fin 4))
    (p := SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
    (q := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
    (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) rfl rfl rfl T
  let p₃ := R₀.cellAt (SimplexCategory.δ (2 : Fin 4))
    (p := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
    (q := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
    (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl T
  have hc := fun {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {i j l : ⦋1⦌ ⟶ a} hi hj hl T =>
    muCellAt R₀ R hS φ (p := i) (q := j) (r := l) hi hj hl T
  rw [← cancel_mono ((EndReading.functor R₀ R).map (_ ◁ p₁.hom ≫ p₂.hom) ≫
    (readingApp R₀ R (EndReading.functorIso R₀ R) _).hom)]
  have hL : (EndReading.functor R₀ R).map (α_ _ _ _).hom ≫
        (EndReading.functor R₀ R).map (_ ◁ p₁.hom ≫ p₂.hom) =
      (EndReading.functor R₀ R).map (p₀.hom ▷ _) ≫ (EndReading.functor R₀ R).map p₃.hom := by
    rw [← (EndReading.functor R₀ R).map_comp, ← (EndReading.functor R₀ R).map_comp]
    exact congrArg _ (R₀.associator_eq T)
  simp only [Category.assoc, reassoc_of% hL]
  rw [(EndReading.functor R₀ R).map_comp, Category.assoc, ← EndReading.muIso_naturality_right_assoc,
    ← EndReading.muIso_naturality_left_assoc, ← comp_whiskerRight_assoc]
  rw [hc, hc, tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, Category.assoc, hc,
    comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc, ← tensorHom_def_assoc]
  conv_rhs => rw [tensorHom_def', Category.assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, Category.assoc, hc, whiskerLeft_comp,
    Category.assoc, whisker_exchange_assoc, ← tensorHom_def'_assoc,
    ← associator_naturality_assoc]
  exact congrArg (((_ ⊗ₘ _) ⊗ₘ _) ≫ ·) (R.associator_eq T).symm

/-- The left unitor, typed at the arrows. -/
theorem EndReading.leftUnitor_cell (R : EndReading Y y B') (T : hoCat (endChainSpace Y y ⦋1⦌)) :
    (λ_ (R.realize.obj ((edgeArrow Y y (𝟙 ⦋1⦌)).obj T))).hom =
      ((R.unitCell ((hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 2)))).obj T)).hom ≫
          R.realize.map (eqToHom
            (edgeArrow_obj_map (SimplexCategory.δ (0 : Fin 2)) rfl T).symm)) ▷ _ ≫
        (R.cellAt (SimplexCategory.σ (1 : Fin 2))
          (p := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2))
          (q := 𝟙 ⦋1⦌) (r := 𝟙 ⦋1⦌)
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom := by
  rw [eqToHom_map]
  exact R.leftUnitor_eq T

/-- The right unitor, typed at the arrows. -/
theorem EndReading.rightUnitor_cell (R : EndReading Y y B') (T : hoCat (endChainSpace Y y ⦋1⦌)) :
    (ρ_ (R.realize.obj ((edgeArrow Y y (𝟙 ⦋1⦌)).obj T))).hom =
      _ ◁ ((R.unitCell ((hoCat.map (endChainsMap y (SimplexCategory.δ (1 : Fin 2)))).obj T)).hom ≫
          R.realize.map (eqToHom
            (edgeArrow_obj_map (SimplexCategory.δ (1 : Fin 2)) rfl T).symm)) ≫
        (R.cellAt (SimplexCategory.σ (0 : Fin 2))
          (p := 𝟙 ⦋1⦌) (q := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2))
          (r := 𝟙 ⦋1⦌)
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom := by
  rw [eqToHom_map]
  exact R.rightUnitor_eq T

include hS in
/-- The unit structure is a left unit. -/
theorem EndReading.muIso_leftUnitor (b : B) :
    (λ_ ((EndReading.functor R₀ R).obj b)).hom =
      (EndReading.epsIso R₀ R).hom ▷ _ ≫ (EndReading.muIso R₀ R hS (𝟙_ B) b).hom ≫
        (EndReading.functor R₀ R).map (λ_ b).hom := by
  have := hS.single
  let T := (edgeArrow Y y (𝟙 ⦋1⦌)).objPreimage (R₀.realize.objPreimage b)
  let e := R₀.realize.mapIso ((edgeArrow Y y (𝟙 ⦋1⦌)).objObjPreimageIso
    (R₀.realize.objPreimage b)) ≪≫ R₀.realize.objObjPreimageIso b
  rw [← cancel_epi (_ ◁ (EndReading.functor R₀ R).map e.hom), leftUnitor_naturality,
    whisker_exchange_assoc, EndReading.muIso_naturality_right_assoc,
    ← Functor.map_comp, leftUnitor_naturality, Functor.map_comp]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  rw [← cancel_mono (readingApp R₀ R (EndReading.functorIso R₀ R) _).hom]
  conv_rhs => rw [R₀.leftUnitor_cell]
  simp only [Functor.map_comp, comp_whiskerRight, Category.assoc]
  rw [← EndReading.muIso_naturality_left_assoc, ← EndReading.muIso_naturality_left_assoc,
    muCellAt, tensorHom_def, Category.assoc]
  simp only [← comp_whiskerRight_assoc]
  rw [readingApp_naturality, reassoc_of% (EndReading.epsIso_spec R₀ R hS),
    ← whisker_exchange_assoc, ← leftUnitor_naturality, R.leftUnitor_cell]

include hS in
/-- The unit structure is a right unit. -/
theorem EndReading.muIso_rightUnitor (b : B) :
    (ρ_ ((EndReading.functor R₀ R).obj b)).hom =
      _ ◁ (EndReading.epsIso R₀ R).hom ≫ (EndReading.muIso R₀ R hS b (𝟙_ B)).hom ≫
        (EndReading.functor R₀ R).map (ρ_ b).hom := by
  have := hS.single
  let T := (edgeArrow Y y (𝟙 ⦋1⦌)).objPreimage (R₀.realize.objPreimage b)
  let e := R₀.realize.mapIso ((edgeArrow Y y (𝟙 ⦋1⦌)).objObjPreimageIso
    (R₀.realize.objPreimage b)) ≪≫ R₀.realize.objObjPreimageIso b
  rw [← cancel_epi ((EndReading.functor R₀ R).map e.hom ▷ _), rightUnitor_naturality,
    ← whisker_exchange_assoc, EndReading.muIso_naturality_left_assoc,
    ← Functor.map_comp, rightUnitor_naturality, Functor.map_comp]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  rw [← cancel_mono (readingApp R₀ R (EndReading.functorIso R₀ R) _).hom]
  conv_rhs => rw [R₀.rightUnitor_cell]
  simp only [Functor.map_comp, whiskerLeft_comp, Category.assoc]
  rw [← EndReading.muIso_naturality_right_assoc, ← EndReading.muIso_naturality_right_assoc,
    muCellAt, tensorHom_def', Category.assoc]
  simp only [← whiskerLeft_comp_assoc]
  rw [readingApp_naturality, reassoc_of% (EndReading.epsIso_spec R₀ R hS),
    whisker_exchange_assoc, ← rightUnitor_naturality, R.rightUnitor_cell]

/-- The factorisation of a reading is monoidal. -/
@[implicit_reducible]
def EndReading.functorMonoidal : (EndReading.functor R₀ R).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := EndReading.epsIso R₀ R
      μIso := EndReading.muIso R₀ R hS
      μIso_hom_natural_left := EndReading.muIso_naturality_left R₀ R hS
      μIso_hom_natural_right := fun b g => EndReading.muIso_naturality_right R₀ R hS b g
      associativity := EndReading.muIso_assoc R₀ R hS
      left_unitality := EndReading.muIso_leftUnitor R₀ R hS
      right_unitality := EndReading.muIso_rightUnitor R₀ R hS }

/-- The factorisation carries the comparisons to the reading. -/
theorem EndReading.isReadingMap_functor :
    letI := EndReading.functorMonoidal R₀ R hS
    IsReadingMap R₀ R (EndReading.functor R₀ R) (EndReading.functorIso R₀ R) :=
  letI := EndReading.functorMonoidal R₀ R hS
  { tensor := EndReading.muIso_spec R₀ R hS
    unit := EndReading.epsIso_spec R₀ R hS }

end Existence

end HigherFusion
