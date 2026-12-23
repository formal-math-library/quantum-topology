import Canon.Lemmas.MicrolocalSheaf.Derived.Plus
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ShiftedExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.FreeMaps

/-!
# Sections of higher direct images

Let `U` be an exact functor from the sheaves on the charts of a quotient stack, and let `G` be its
right adjoint. The extensions of the inverse image of the free sheaf of a chart by an object are
sections of its higher direct image. Near each point every section is of this form, and the section
vanishes near a point if and only if the extension does.

## Main definitions

* `FurtherNotions.WebsterWilliamson.directMap`: the map to the direct image that an extension gives.
* `FurtherNotions.WebsterWilliamson.directClass`: the map to the higher direct image.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_directClass_eq`
* `FurtherNotions.WebsterWilliamson.vanishesAt_directClass_iff`
-/

open CategoryTheory Limits Abelian DerivedCategory Opposite WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section General

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasExt.{w} B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives B] {U : A ⥤ B} [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] {G : B ⥤ A} [G.Additive] (adj : U ⊣ G)
  {X X' : A} {L L' : B} {d : ℕ} {s s' n : ℤ} (hn : s + n = 0) (h : s + d = s')

/-- The map to the direct image that an extension of the inverse image gives. -/
def directMap (x : Ext (U.obj X) L d) : (Plus.singleFunctor A n).obj X ⟶
    G.rightDerivedFunctorPlus.obj (((Plus.singleFunctor B 0).obj L)⟦s'⟧) :=
  ((Plus.singleFunctors A).shiftIso s n 0 hn).inv.app X ≫
    adj.derivedPlus.homEquiv _ _ ((shiftSingleIso U s X).hom ≫ extShift x h)

theorem bijective_directMap :
    Function.Bijective fun x : Ext (U.obj X) L d ↦ directMap adj hn h x :=
  ((((Plus.singleFunctors A).shiftIso s n 0 hn).app X).homFromEquiv.bijective.comp
    (adj.derivedPlus.homEquiv _ _).bijective).comp
      ((shiftSingleIso U s X).symm.homFromEquiv.bijective.comp (bijective_extShift h))

theorem directMap_add (x y : Ext (U.obj X) L d) :
    directMap adj hn h (x + y) = directMap adj hn h x + directMap adj hn h y := by
  rw [directMap, extShift_add, Preadditive.comp_add]
  exact (congrArg (_ ≫ ·) (map_add (adj.derivedPlus.homAddEquiv _ _) _ _)).trans
    (Preadditive.comp_add ..)

theorem directMap_eq_zero_iff {x : Ext (U.obj X) L d} : directMap adj hn h x = 0 ↔ x = 0 :=
  map_eq_zero_iff (AddMonoidHom.mk' (fun x : Ext (U.obj X) L d ↦ directMap adj hn h x)
    (directMap_add adj hn h)) (bijective_directMap adj hn h).1

theorem map_comp_directMap (e : X' ⟶ X) (x : Ext (U.obj X) L d) :
    (Plus.singleFunctor A n).map e ≫ directMap adj hn h x =
      directMap adj hn h ((Ext.mk₀ (U.map e)).comp x (zero_add d)) := by
  have h₁ := extShift_comp (Ext.mk₀ (U.map e)) x (zero_add d) (add_zero s) h
  rw [extShift_mk₀] at h₁
  refine (((Plus.singleFunctors A).shiftIso s n 0 hn).inv.naturality_assoc e _).trans ?_
  rw [directMap, ← h₁, ← reassoc_of% map_comp_shiftSingleIso, Adjunction.homEquiv_naturality_left]
  rfl

/-- The map to the higher direct image that an extension of the inverse image gives. -/
def directClass (x : Ext (U.obj X) L d) : X ⟶ (Plus.homologyFunctor A n).obj
    (G.rightDerivedFunctorPlus.obj (((Plus.singleFunctor B 0).obj L)⟦s'⟧)) :=
  toHomology (directMap adj hn h x)

theorem directClass_eq (x : Ext (U.obj X) L d) :
    directClass adj hn h x = toHomology (directMap adj hn h x) := rfl

theorem directClass_add (x y : Ext (U.obj X) L d) :
    directClass adj hn h (x + y) = directClass adj hn h x + directClass adj hn h y := by
  rw [directClass, directMap_add, toHomology_add, directClass, directClass]

theorem comp_directClass (e : X' ⟶ X) (x : Ext (U.obj X) L d) : e ≫ directClass adj hn h x =
    directClass adj hn h ((Ext.mk₀ (U.map e)).comp x (zero_add d)) := by
  rw [directClass, directClass, ← toHomology_singleFunctor_map_comp, map_comp_directMap]

end General

section Sheaves

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {B : Type*} [Category* B] [Abelian B]
  [HasExt.{w} B] [HasDerivedCategory B] [EnoughInjectives B]
  {U : Sheaf (etaleTopology S F) (ModuleCat.{0} R) ⥤ B} [U.Additive] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] {G : B ⥤ Sheaf (etaleTopology S F) (ModuleCat.{0} R)} [G.Additive]
  (adj : U ⊣ G) {L : B} {d : ℕ} {s s' n : ℤ} (hn : s + n = 0) (h : s + d = s') {p : Chart S F}

/-- Near every point, a section of a higher direct image comes from an extension. -/
theorem exists_directClass_eq (t : ((Plus.homologyFunctor _ n).obj (G.rightDerivedFunctorPlus.obj
    (((Plus.singleFunctor B 0).obj L)⟦s'⟧))).obj.obj (op p)) (T : PrimeSpectrum p.ring) :
    ∃ (q : Chart S F) (g : q ⟶ p), Chart.IsEtale g ∧
      T ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
        ∃ x : Ext (U.obj (Sheaf.freeYoneda (etaleTopology S F) q (ModuleCat.of R R))) L d,
          sectionEquiv (directClass adj hn h x) = ((Plus.homologyFunctor _ n).obj
            (G.rightDerivedFunctorPlus.obj (((Plus.singleFunctor B 0).obj L)⟦s'⟧))).obj.map
              g.op t := by
  obtain ⟨q, g, hg, hT, f, hf⟩ := exists_toHomology_eq t T
  obtain ⟨x, rfl⟩ := (bijective_directMap adj hn h).2 f
  exact ⟨q, g, hg, hT, x, by rw [directClass_eq, hf]⟩

/-- The section that an extension gives vanishes near a point if and only if the extension does. -/
theorem vanishesAt_directClass_iff
    (x : Ext (U.obj (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of R R))) L d)
    (T : PrimeSpectrum p.ring) :
    VanishesAt _ (sectionEquiv (directClass adj hn h x)) T ↔
      ∃ (q : Chart S F) (g : q ⟶ p), Chart.IsEtale g ∧
        T ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
          (Ext.mk₀ (U.map (freeYonedaMap g))).comp x (zero_add d) = 0 := by
  rw [directClass_eq]
  refine (vanishesAt_toHomology_iff _ T).trans (exists_congr fun q ↦ exists_congr fun g ↦
    and_congr_right' (and_congr_right' ?_))
  rw [map_comp_directMap, directMap_eq_zero_iff]

end Sheaves

end FurtherNotions.WebsterWilliamson
