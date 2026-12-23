import Canon.Lemmas.FoundationalLemmas.Straightening.SuspensionSphere
import Canon.Lemmas.StableHomotopy.LoopSuspensionEquivalence

/-!
# Maps out of the suspension spectrum of a space

A map `Σ^∞₊ X → Y` of spectra is a map from `X` to the level zero of `Y`, and a map `ΣΣ^∞₊ X → Y` is
a family of loops in the level zero of `Y`. Homotopic data give equal maps in the homotopy category.
-/

universe u

open CategoryTheory SequentialSpectrum FoundationalLemmas FoundationalLemmas.Straightening
open scoped unitInterval

noncomputable section

namespace FurtherTheory

/-- The suspension spectrum `Σ^∞₊ X` of a space with a disjoint base point. -/
abbrev plusSpectrum (X : Type u) [TopologicalSpace X] : SequentialSpectrum.{u} :=
  suspensionSpectrum (X ⊕ PUnit.{u + 1}) (.inr .unit)

namespace PlusSpectrum

variable {X : Type u} [TopologicalSpace X] {Y Y' : SequentialSpectrum.{u}}

variable (X) in
/-- The points of `X` in the level zero of `Σ^∞₊ X`. -/
def incl : C(X, (plusSpectrum X).space 0) where
  toFun x := (SmashSphere.mk 0 (.inl x) : SmashSphere 0 (X ⊕ PUnit.{u + 1}) (.inr .unit))
  continuous_toFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_inl)

/-- The map `Σ^∞₊ X → Y` that extends a map from `X` to the level zero of `Y`. -/
def desc (g : C(X, Y.space 0)) : plusSpectrum X ⟶ Y :=
  (suspensionSpectrumIso X).inv ≫
    toSequentialSpectrum.map (transposeHom (E := ofSequentialSpectrum.obj Y) g)

/-- A map out of `Σ^∞₊ X` is determined by its values on `X`. -/
theorem hom_ext {f g : plusSpectrum X ⟶ Y}
    (h : ∀ x, Hom.app f 0 (incl X x) = Hom.app g 0 (incl X x)) : f = g := by
  refine (cancel_epi (suspensionSpectrumIso X).hom).1 ?_
  exact congrArg toSequentialSpectrum.map (hom_suspensionSpectrum_ext
    (g := ofSequentialSpectrum.map ((suspensionSpectrumIso X).hom ≫ f))
    (h := ofSequentialSpectrum.map ((suspensionSpectrumIso X).hom ≫ g))
    (ContinuousMap.ext fun x => h x))

/-- Homotopic maps from `X` extend to maps that agree in the homotopy category. -/
theorem map_desc_eq {g h : C(X, Y.space 0)} (H : g.Homotopic h) :
    toHomotopyCategory.map (desc g) = toHomotopyCategory.map (desc h) := by
  obtain ⟨H⟩ := H
  exact Homotopy.eq_in_ho
    { hom := desc (Y := Y.pathSpectrum) (H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry
      eval_zero := hom_ext fun x => H.apply_zero x
      eval_one := hom_ext fun x => H.apply_one x }

/-- The map `ΣΣ^∞₊ X → Y` given by a family of loops in the level zero of `Y`. -/
def suspensionDesc (w : C(X, Y.loop.space 0)) : (plusSpectrum X).suspension ⟶ Y :=
  suspensionMap (desc w) ≫ Y.loopCounit

/-- Composition with a map of spectra applies it to the loops. -/
theorem suspensionDesc_comp (w : C(X, Y.loop.space 0)) (f : Y ⟶ Y') :
    suspensionDesc w ≫ f = suspensionDesc ((Hom.app (loopMap f) 0).comp w) := by
  rw [suspensionDesc, Category.assoc, ← loopCounit_naturality, ← Category.assoc]
  refine congrArg (· ≫ Y'.loopCounit) ?_
  refine (suspensionFunctor.map_comp _ _).symm.trans (congrArg suspensionMap ?_)
  exact hom_ext fun _ => rfl

/-- Homotopic families of loops give maps that agree in the homotopy category. -/
theorem map_suspensionDesc_eq {w w' : C(X, Y.loop.space 0)} (H : w.Homotopic w') :
    toHomotopyCategory.map (suspensionDesc w) = toHomotopyCategory.map (suspensionDesc w') := by
  rw [suspensionDesc, suspensionDesc, Functor.map_comp, Functor.map_comp, ← hoSuspension_map,
    map_desc_eq H, hoSuspension_map]

end PlusSpectrum

end FurtherTheory
