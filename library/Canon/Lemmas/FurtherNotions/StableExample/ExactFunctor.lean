import Canon.InfinityCat.DerivedCategory
import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Functoriality
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The functor of derived infinity-categories of an exact functor

A functor of abelian categories with an exact left adjoint carries fibrant complexes to fibrant
complexes, so it applies to the derived infinity-categories.  If it is exact too, it commutes with
homology and the functor of derived infinity-categories is t-exact.

See more: Lurie, *Higher algebra*, Section 1.3.5.

## Main definitions and results

* `FurtherNotions.StableExample.isFibrantComplex_mapHomologicalComplex`
* `FurtherNotions.StableExample.derivedFunctor`: the functor of derived infinity-categories.
* `FurtherNotions.StableExample.isTExact_derivedFunctor`: it is t-exact.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace FurtherNotions.StableExample

open EnrichedDGCategory CochainComplex.HomComplex

/-- An additive functor, on complexes, as a differential graded functor. -/
def complexFunctor {A B : Type u} [Category.{v} A] [Preadditive A] [Category.{v} B] [Preadditive B]
    (Φ : A ⥤ B) [Φ.Additive] : EnrichedDGFunctor ℤ (ChainComplex A ℤ) (ChainComplex B ℤ) where
  obj M := (Φ.mapHomologicalComplex _).obj M
  map M N :=
    { f := fun p => ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
        { toFun := fun z : Cochain (reindexUp A M) (reindexUp A N) (-p) => z.map Φ
          map_zero' := Cochain.map_zero _ _ _ _
          map_add' := fun z z' => Cochain.map_add z z' Φ })
      comm' := fun p q _ => ModuleCat.hom_ext (LinearMap.ext fun z => δ_map (-p) (-q) z Φ) }
  map_id M := (Cochain.map_ofHom _ _ (𝟙 (reindexUp A M)) Φ).trans
    (congrArg Cochain.ofHom (CategoryTheory.Functor.map_id _ _))
  map_comp {L M N} p q n h g f := Cochain.map_comp _
    (show Cochain (reindexUp A L) (reindexUp A M) (-q) from f)
    (show Cochain (reindexUp A M) (reindexUp A N) (-p) from g) (by omega) Φ

variable {A B : Type u} [Category.{v} A] [Abelian A] [Category.{v} B] [Abelian B] {L : B ⥤ A}
  {Φ : A ⥤ B} [L.Additive] [Φ.Additive] [L.PreservesHomology] [L.PreservesMonomorphisms]

/-- A right adjoint of an exact functor carries fibrant complexes to fibrant complexes. -/
theorem isFibrantComplex_mapHomologicalComplex (adj : L ⊣ Φ) {M : ChainComplex A ℤ}
    (hM : IsFibrantComplex A M) : IsFibrantComplex B ((Φ.mapHomologicalComplex _).obj M) := by
  intro X Y i _ _ a
  have : Mono ((L.mapHomologicalComplex (ComplexShape.down ℤ)).map i) :=
    HomologicalComplex.mono_of_mono_f _ fun n => inferInstanceAs (Mono (L.map (i.f n)))
  obtain ⟨b, hb⟩ := hM ((L.mapHomologicalComplex _).map i) this inferInstance
    { f := fun n => (adj.homEquiv (X.X n) (M.X n)).symm (a.f n)
      comm' := fun m n _ => (adj.homEquiv_naturality_right_symm (a.f m) (M.d m n)).symm.trans
        ((congrArg (adj.homEquiv (X.X m) (M.X n)).symm (a.comm m n)).trans
          (adj.homEquiv_naturality_left_symm (X.d m n) (a.f n))) }
  refine ⟨{ f := fun n => adj.homEquiv (Y.X n) (M.X n) (b.f n)
            comm' := fun m n _ => (adj.homEquiv_naturality_right (b.f m) (M.d m n)).symm.trans
              ((congrArg (adj.homEquiv (Y.X m) (M.X n)) (b.comm m n)).trans
                (adj.homEquiv_naturality_left (Y.d m n) (b.f n))) }, ?_⟩
  ext n
  refine (adj.homEquiv_naturality_left (i.f n) (b.f n)).symm.trans ?_
  exact (Equiv.eq_symm_apply _).1 (congrArg (fun φ => φ.f n) hb)

/-- A functor with an exact left adjoint, applied to fibrant complexes: a functor of derived
infinity-categories. -/
def derivedFunctor (adj : L ⊣ Φ) : derivedInfinityCategory A ⟶ derivedInfinityCategory B :=
  Subcomplex.lift (Subcomplex.ι _ ≫ dgNerveMap (complexFunctor Φ)) (by
    rintro n _ ⟨x, rfl⟩ w
    exact isFibrantComplex_mapHomologicalComplex adj (x.2 w))

/-- **The functor of derived infinity-categories of an exact functor is t-exact.** -/
theorem isTExact_derivedFunctor [Φ.PreservesHomology] (adj : L ⊣ Φ) (m n : ℤ) :
    IsTExact (derivedFunctor adj) (derivedGE A m) (derivedLE A n) (derivedGE B m)
      (derivedLE B n) :=
  have key (M : ChainComplex A ℤ) (i : ℤ) (h : IsZero (M.homology i)) :
      IsZero (((Φ.mapHomologicalComplex _).obj M).homology i) :=
    (Φ.map_isZero h).of_iso ((M.sc i).mapHomologyIso Φ)
  ⟨fun _ hx i hi => key _ i (hx i hi), fun _ hx i hi => key _ i (hx i hi)⟩

end FurtherNotions.StableExample
