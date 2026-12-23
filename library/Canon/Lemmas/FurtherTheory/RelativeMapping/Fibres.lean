import Canon.InfinityCat.FibrewisePower.Maps
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms

/-!
# Fibres of relative families and relative loops

For a map `f : X ⟶ S` over `B` the families over `S` parametrised by a simplicial set `K` form the
fibre product by paths of the composition with `f` and the constant families, and the loops over
`S` that of the diagonal with itself. Over a vertex their fibres are the same constructions on the
fibres: the maps out of `K` with a path from the composite to a constant map, and the pairs of
points with a path in the fibre product.

## Main results

* `FurtherTheory.RelativeMapping.fibrePowerIso`: the fibre of a power is the maps into the fibre.
* `FurtherTheory.RelativeMapping.nonempty_iso_familiesFibre`: families over `S` on fibres.
* `FurtherTheory.RelativeMapping.nonempty_iso_loopsFibre`: loops over `S` on fibres.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open SSet HigherCat InfinityCat

noncomputable section

namespace FurtherTheory.RelativeMapping

variable {B : SSet.{u}}

/-- The fibre over a vertex. -/
abbrev fibreAt (X : Over B) (s : B _⦋0⦌) : SSet.{u} :=
  pullback X.hom (SSet.const (X := Δ[0]) s)

/-- The map of fibres over a vertex. -/
abbrev fibreMapAt {X Y : Over B} (f : X ⟶ Y) (s : B _⦋0⦌) : fibreAt X s ⟶ fibreAt Y s :=
  pullbackFibreMap f.left (Over.w f) (SSet.const (X := Δ[0]) s)

/-- The maps from a simplicial set into a point form a point. -/
def ihomPoint (K : SSet.{u}) : (ihom K).obj (Δ[0] : SSet.{u}) ≅ Δ[0] :=
  (IsTerminal.isTerminalObj (ihom K) _ stdSimplex.isTerminalObj₀).uniqueUpToIso
    stdSimplex.isTerminalObj₀

/-- A constant family at a point is the family of constant maps. -/
theorem ihomPoint_const (K : SSet.{u}) (s : B _⦋0⦌) :
    (ihom K).map (SSet.const (X := Δ[0]) s) =
      (ihomPoint K).hom ≫ SSet.const s ≫ curry (CartesianMonoidalCategory.snd K B) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_eq,
    ihom.ev_naturality, SSet.comp_const]
  simp [SSet.comp_const]

/-- The pullback square of maps into a fibre. -/
theorem isPullback_ihom_fibre (K : SSet.{u}) (X : Over B) (s : B _⦋0⦌) :
    IsPullback ((ihom K).map (pullback.fst X.hom (SSet.const (X := Δ[0]) s)))
      ((ihom K).map (pullback.snd _ _) ≫ (ihomPoint K).hom) ((ihom K).map X.hom)
      (SSet.const s ≫ curry (CartesianMonoidalCategory.snd K B)) :=
  ((IsPullback.of_hasPullback X.hom (SSet.const (X := Δ[0]) s)).map (ihom K)).of_iso
    (Iso.refl _) (Iso.refl _) (ihomPoint K) (Iso.refl _) (by simp) (by simp) (by simp)
    (by simp [ihomPoint_const])

/-- The fibre of a power is the simplicial set of maps into the fibre. -/
def fibrePowerIso (K : SSet.{u}) (X : Over B) (s : B _⦋0⦌) :
    fibreAt (fibrewisePower K X) s ≅ (ihom K).obj (fibreAt X s) :=
  ((IsPullback.of_hasPullback _ _).paste_horiz (fibrewisePower.isPullback K X)).isoIsPullback
    _ _ (isPullback_ihom_fibre K X s)

/-- The family underlying a point of the fibre of a power. -/
theorem fibrePowerIso_fst (K : SSet.{u}) (X : Over B) (s : B _⦋0⦌) :
    (fibrePowerIso K X s).hom ≫ (ihom K).map (pullback.fst _ _) =
      pullback.fst _ _ ≫ fibrewisePower.maps K X :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The description of the fibres of powers is natural. -/
theorem fibrePowerIso_map (K : SSet.{u}) {X Y : Over B} (f : X ⟶ Y) (s : B _⦋0⦌) :
    fibreMapAt (fibrewisePower.map K f) s ≫ (fibrePowerIso K Y s).hom =
      (fibrePowerIso K X s).hom ≫ (ihom K).map (fibreMapAt f s) := by
  refine (isPullback_ihom_fibre K Y s).hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, fibrePowerIso_fst, Category.assoc, ← Functor.map_comp,
    pullbackFibreMap_fst, pullbackFibreMap_fst_assoc, Functor.map_comp,
    reassoc_of% (fibrePowerIso_fst K X s), fibrewisePower.map, fibrewisePower.lift]
  congr 1
  refine ((fibrewisePower.isPullback K Y).lift_fst _ _ _).trans ?_
  rw [fibrewisePower.ev, curry_natural_right, curry_uncurry]

/-- The constant families on fibres. -/
theorem fibrePowerIso_const (K : SSet.{u}) (X : Over B) (s : B _⦋0⦌) :
    fibreMapAt (fibrewisePower.const K X) s ≫ (fibrePowerIso K X s).hom =
      curry (CartesianMonoidalCategory.snd K (fibreAt X s)) := by
  refine (isPullback_ihom_fibre K X s).hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, fibrePowerIso_fst, pullbackFibreMap_fst_assoc, fibrewisePower.const,
    fibrewisePower.lift]
  refine (congrArg (pullback.fst _ _ ≫ ·)
    ((fibrewisePower.isPullback K X).lift_fst _ _ _)).trans ?_
  rw [← curry_natural_left, ← curry_natural_right, whiskerLeft_snd]

/-- **Families over the target on fibres.** Over a vertex the fibre product by paths of the
composition with `f` and the constant families consists of a map from `K` into the fibre of `X`,
a point of the fibre of `S`, and a path from the composite to the constant map. -/
theorem nonempty_iso_familiesFibre (K : SSet.{u}) {X S : Over B} (f : X ⟶ S) (s : B _⦋0⦌) :
    ∃ e : fibreAt (pathFibreProduct (fibrewisePower.map K f) (fibrewisePower.const K S)) s ≅
        hoPullback ((ihom K).map (fibreMapAt f s))
          (curry (CartesianMonoidalCategory.snd K (fibreAt S s))),
      e.hom ≫ hoPullback.snd _ _ =
        fibreMapAt (pathFibreProduct.snd (fibrewisePower.map K f) (fibrewisePower.const K S))
          s := by
  let m := hoPullback.map (fibrePowerIso K X s).hom (𝟙 _) (fibrePowerIso K S s).hom
    (fibrePowerIso_map K f s) ((fibrePowerIso_const K S s).trans (Category.id_comp _).symm)
  have : IsIso m := hoPullback.isIso_map _ _ _ _ _
  refine ⟨asIso (pathFibreProduct.toFibreHoPullback _ _ s ≫ m), ?_⟩
  simp only [asIso_hom, Category.assoc, m, hoPullback.map_snd, Category.comp_id,
    pathFibreProduct.toFibreHoPullback, hoPullback.mk_snd]

/-- The diagonal into the fibre product by paths with itself. -/
abbrev selfDiagonalMap {X S : Over B} (f : X ⟶ S) : X ⟶ pathFibreProduct f f :=
  pathFibreProduct.lift (𝟙 X) (𝟙 X) rfl

/-- The diagonal on fibres is the comparison by constant paths. -/
theorem selfDiagonalMap_fibre {X S : Over B} (f : X ⟶ S) (s : B _⦋0⦌) :
    fibreMapAt (selfDiagonalMap f) s ≫ pathFibreProduct.toFibreHoPullback f f s =
      hoPullback.lift (a := 𝟙 (fibreAt X s)) (b := 𝟙 _) (f := fibreMapAt f s)
        (g := fibreMapAt f s) rfl := by
  have e : fibreMapAt (𝟙 X) s = 𝟙 (fibreAt X s) :=
    pullback.hom_ext (by simp [pullbackFibreMap_fst]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (pathFibreProduct.toFibreHoPullback_lift (𝟙 X) (𝟙 X) rfl s).trans ?_
  exact hoPullback.lift_congr _ e e

/-- **Loops over the target on fibres.** Over a vertex the fibre product by paths of the diagonal
with itself consists of two points of the fibre of `X` with a path between their diagonals. -/
theorem nonempty_iso_loopsFibre {X S : Over B} (f : X ⟶ S) (s : B _⦋0⦌) :
    ∃ e : fibreAt (pathFibreProduct (selfDiagonalMap f) (selfDiagonalMap f)) s ≅
        hoPullback
          (hoPullback.lift (a := 𝟙 (fibreAt X s)) (b := 𝟙 _) (f := fibreMapAt f s)
            (g := fibreMapAt f s) rfl)
          (hoPullback.lift (a := 𝟙 (fibreAt X s)) (b := 𝟙 _) (f := fibreMapAt f s)
            (g := fibreMapAt f s) rfl),
      e.hom ≫ hoPullback.fst _ _ =
        fibreMapAt (pathFibreProduct.fst (selfDiagonalMap f) (selfDiagonalMap f)) s := by
  let m := hoPullback.map (𝟙 (fibreAt X s)) (𝟙 (fibreAt X s))
    (pathFibreProduct.toFibreHoPullback f f s)
    ((selfDiagonalMap_fibre f s).trans (Category.id_comp _).symm)
    ((selfDiagonalMap_fibre f s).trans (Category.id_comp _).symm)
  have : IsIso m := hoPullback.isIso_map _ _ _ _ _
  refine ⟨asIso (pathFibreProduct.toFibreHoPullback _ _ s ≫ m), ?_⟩
  simp only [asIso_hom, Category.assoc, m, hoPullback.map_fst, Category.comp_id,
    pathFibreProduct.toFibreHoPullback, hoPullback.mk_fst]

end FurtherTheory.RelativeMapping

end
