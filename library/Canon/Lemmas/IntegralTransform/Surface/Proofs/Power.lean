import Canon.InfinityCat.FibrewisePower.Maps
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison

/-!
# Fibres of fibrewise powers

The fibre at a vertex of the fibrewise power by a simplicial set `K` is the simplicial set of maps
from `K` into the fibre, naturally in `K` and in the object.  So a weak homotopy equivalence of
simplicial sets gives a weak homotopy equivalence of every fibre with Kan values.  Applied to the
pieces of a cut bordism, this is how gluing becomes a fibre product of mapping stacks.

## Main definitions

* `IntegralTransform.Surface.fibrePower K X s`: the fibre of the power, an isomorphism.

## Main results

* `IntegralTransform.Surface.fibrePower_precomp`, `IntegralTransform.Surface.fibrePower_map`,
  `IntegralTransform.Surface.fibrePower_const`: naturality.
* `IntegralTransform.Surface.isWeakEquivalence_precomp_fibre`: invariance.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonoidalClosed Simplicial
open InfinityCat

noncomputable section

namespace InfinityCat.fibrewisePower

variable {B : SSet.{u}}

/-- A map classified by a family is given by the family. -/
theorem lift_maps {K : SSet.{u}} {X T : Over B} (Φ : K ⊗ T.left ⟶ X.left)
    (h : Φ ≫ X.hom = snd _ _ ≫ T.hom) : (lift Φ h).left ≫ maps K X = MonoidalClosed.curry Φ :=
  (isPullback K X).lift_fst _ _ _

/-- Precomposition is precomposition of families. -/
@[reassoc]
theorem precomp_maps {K K' : SSet.{u}} (g : K ⟶ K') (X : Over B) :
    (precomp g X).left ≫ maps K X = maps K' X ≫ (MonoidalClosed.pre g).app X.left := by
  rw [precomp, lift_maps]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_pre, ev, uncurry_eq, whisker_exchange_assoc]

/-- The map of powers is composition of families. -/
@[reassoc]
theorem map_maps (K : SSet.{u}) {X Y : Over B} (f : X ⟶ Y) :
    (map K f).left ≫ maps K Y = maps K X ≫ (ihom K).map f.left := by
  rw [map, lift_maps, ev]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_right]

/-- The constant family at a point. -/
@[reassoc]
theorem const_maps (K : SSet.{u}) (X : Over B) :
    (const K X).left ≫ maps K X = MonoidalClosed.curry (snd K X.left) :=
  lift_maps _ _

/-- Maps into a power are determined by their families and their base. -/
theorem left_hom_ext {K T : SSet.{u}} {X : Over B} {a b : T ⟶ (fibrewisePower K X).left}
    (h₁ : a ≫ maps K X = b ≫ maps K X)
    (h₂ : a ≫ (fibrewisePower K X).hom = b ≫ (fibrewisePower K X).hom) : a = b :=
  (isPullback K X).hom_ext h₁ h₂

/-- Precomposition is natural in the object. -/
theorem map_precomp {K K' : SSet.{u}} (g : K ⟶ K') {X Y : Over B} (f : X ⟶ Y) :
    map K' f ≫ precomp g Y = precomp g X ≫ map K f := by
  ext1
  refine left_hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
  simp only [Over.comp_left, Category.assoc, precomp_maps, map_maps, map_maps_assoc,
    precomp_maps_assoc]
  exact congrArg (maps K' X ≫ ·) ((MonoidalClosed.pre g).naturality f.left)

/-- Constant families restrict to constant families. -/
theorem const_precomp {K K' : SSet.{u}} (g : K ⟶ K') (X : Over B) :
    const K' X ≫ precomp g X = const K X := by
  ext1
  refine left_hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
  simp only [Over.comp_left, Category.assoc, precomp_maps, const_maps, const_maps_assoc]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre, uncurry_curry, whisker_exchange_assoc, ← uncurry_eq,
    uncurry_curry, whiskerRight_snd]

/-- Precomposition with the identity is the identity. -/
theorem precomp_id (K : SSet.{u}) (X : Over B) : precomp (𝟙 K) X = 𝟙 _ := by
  ext1
  refine left_hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
  simp only [precomp_maps, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Over.id_left,
    Category.id_comp]

/-- Precomposition is functorial. -/
theorem precomp_comp {K K' K'' : SSet.{u}} (g : K ⟶ K') (g' : K' ⟶ K'') (X : Over B) :
    precomp (g ≫ g') X = precomp g' X ≫ precomp g X := by
  ext1
  refine left_hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
  simp only [Over.comp_left, Category.assoc, precomp_maps, precomp_maps_assoc,
    MonoidalClosed.pre_map, NatTrans.comp_app]

end InfinityCat.fibrewisePower

namespace IntegralTransform.Surface

variable {B : SSet.{u}}

/-- The fibre of `X` over a vertex. -/
abbrev fibreOver (X : Over B) (s : B _⦋0⦌) : SSet.{u} :=
  pullback X.hom (SSet.const (X := Δ[0]) s)

/-- The map of fibres at a vertex. -/
abbrev fibreOverMap {X Y : Over B} (f : X ⟶ Y) (s : B _⦋0⦌) : fibreOver X s ⟶ fibreOver Y s :=
  SSet.pullbackFibreMap f.left (Over.w f) _

/-- The maps from `K` into a point form a point. -/
theorem hom_ext_ihom_point {K T : SSet.{u}} (a b : T ⟶ (ihom K).obj (Δ[0] : SSet.{u})) : a = b :=
  uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A family of maps from `K` into one fibre is a point of the fibre of the power. -/
def fibrePower (K : SSet.{u}) (X : Over B) (s : B _⦋0⦌) :
    (ihom K).obj (fibreOver X s) ⟶ fibreOver (fibrewisePower K X) s :=
  pullback.lift
    ((fibrewisePower.isPullback K X).lift ((ihom K).map (pullback.fst _ _))
      (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const s) (by
        apply uncurry_injective
        rw [← Functor.map_comp, pullback.condition, uncurry_natural_left, uncurry_curry,
          whiskerLeft_snd, SSet.comp_const, SSet.comp_const, SSet.comp_const, uncurry_eq]
        exact (ihom.ev_naturality K _).trans (SSet.comp_const _ _)))
    (SSet.stdSimplex.isTerminalObj₀.from _) ((fibrewisePower.isPullback K X).lift_snd _ _ _)

/-- The family underlying a point of the fibre of a power. -/
@[reassoc]
theorem fibrePower_fst_maps (K : SSet.{u}) (X : Over B) (s : B _⦋0⦌) :
    fibrePower K X s ≫ pullback.fst _ _ ≫ fibrewisePower.maps K X =
      (ihom K).map (pullback.fst _ _) := by
  rw [fibrePower, pullback.lift_fst_assoc]
  exact (fibrewisePower.isPullback K X).lift_fst _ _ _

/-- Points of a fibre of a power are determined by their families. -/
theorem fibre_hom_ext {K T : SSet.{u}} {X : Over B} {s : B _⦋0⦌}
    {a b : T ⟶ fibreOver (fibrewisePower K X) s}
    (h : a ≫ pullback.fst _ _ ≫ fibrewisePower.maps K X =
      b ≫ pullback.fst _ _ ≫ fibrewisePower.maps K X) : a = b :=
  pullback.hom_ext (fibrewisePower.left_hom_ext ((Category.assoc _ _ _).trans
      (h.trans (Category.assoc _ _ _).symm))
    (by rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
      SSet.comp_const])) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- **The fibres of a power** are the simplicial sets of maps into the fibres. -/
instance isIso_fibrePower (K : SSet.{u}) (X : Over B) (s : B _⦋0⦌) :
    IsIso (fibrePower K X s) := by
  have hp : IsPullback ((ihom K).map (pullback.fst X.hom (SSet.const (X := Δ[0]) s)))
      ((ihom K).map (pullback.snd _ _)) ((ihom K).map X.hom)
      ((ihom K).map (SSet.const (X := Δ[0]) s)) :=
    (IsPullback.of_hasPullback _ _).map (ihom K)
  let v : fibreOver (fibrewisePower K X) s ⟶ (ihom K).obj (Δ[0] : SSet.{u}) :=
    curry (SSet.stdSimplex.isTerminalObj₀.from _)
  have w : (pullback.fst _ _ ≫ fibrewisePower.maps K X) ≫ (ihom K).map X.hom =
      v ≫ (ihom K).map (SSet.const s) := by
    rw [Category.assoc, (fibrewisePower.isPullback K X).w, pullback.condition_assoc]
    apply uncurry_injective
    simp only [v, uncurry_natural_left, uncurry_curry, whiskerLeft_snd, SSet.comp_const]
    exact (congrArg (_ ≫ ·) ((uncurry_eq _).trans (ihom.ev_naturality K _))).trans
      (by rw [SSet.comp_const, SSet.comp_const]) |>.symm
  refine ⟨hp.lift _ _ w, hp.hom_ext ?_ (hom_ext_ihom_point _ _), fibre_hom_ext ?_⟩
  · rw [Category.assoc, hp.lift_fst, fibrePower_fst_maps, Category.id_comp]
  · rw [Category.assoc, fibrePower_fst_maps, hp.lift_fst, Category.id_comp]

/-- The fibres of precomposition are precomposition. -/
theorem fibrePower_precomp {K K' : SSet.{u}} (g : K ⟶ K') (X : Over B) (s : B _⦋0⦌) :
    fibrePower K' X s ≫ fibreOverMap (fibrewisePower.precomp g X) s =
      (MonoidalClosed.pre g).app (fibreOver X s) ≫ fibrePower K X s := by
  refine fibre_hom_ext ?_
  simp only [Category.assoc, SSet.pullbackFibreMap_fst_assoc, fibrewisePower.precomp_maps,
    fibrePower_fst_maps, fibrePower_fst_maps_assoc]
  exact (MonoidalClosed.pre g).naturality _

/-- The fibres of the map of powers are composition. -/
theorem fibrePower_map (K : SSet.{u}) {X Y : Over B} (f : X ⟶ Y) (s : B _⦋0⦌) :
    fibrePower K X s ≫ fibreOverMap (fibrewisePower.map K f) s =
      (ihom K).map (fibreOverMap f s) ≫ fibrePower K Y s := by
  refine fibre_hom_ext ?_
  simp only [Category.assoc, SSet.pullbackFibreMap_fst_assoc, fibrewisePower.map_maps,
    fibrePower_fst_maps, fibrePower_fst_maps_assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, SSet.pullbackFibreMap_fst]

/-- The fibres of the constant families are the constant families. -/
theorem fibrePower_const (K : SSet.{u}) (X : Over B) (s : B _⦋0⦌) :
    fibreOverMap (fibrewisePower.const K X) s = curry (snd K (fibreOver X s)) ≫ fibrePower K X s := by
  refine fibre_hom_ext ?_
  simp only [Category.assoc, SSet.pullbackFibreMap_fst_assoc, fibrewisePower.const_maps,
    fibrePower_fst_maps]
  rw [← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]

/-- **Invariance.** Over a vertex with a Kan fibre, precomposition with a weak homotopy
equivalence is a weak homotopy equivalence of the fibres of powers. -/
theorem isWeakEquivalence_precomp_fibre {K K' : SSet.{u}} {g : K ⟶ K'}
    (hg : HigherCat.IsWeakEquivalence g) (X : Over B) (s : B _⦋0⦌)
    [SSet.KanComplex (fibreOver X s)] :
    HigherCat.IsWeakEquivalence (fibreOverMap (fibrewisePower.precomp g X) s) := by
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (fibrePower K' X s)) ?_
  rw [fibrePower_precomp]
  exact (hg.pre_app _).comp (HigherCat.isWeakEquivalence_of_isIso _)

end IntegralTransform.Surface
