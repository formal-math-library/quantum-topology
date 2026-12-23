import Canon.AlgebraicTopology.Quasicategory.Straightening
import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The universal property of the suspension spectrum

`Prespectrum.suspensionSpectrumFunctor` is left adjoint to the functor that sends a prespectrum
to its space at level `0`. Hence it preserves colimits.  The category of prespectra is also
identified with the category of sequential spectra.

## Main results

* `FoundationalLemmas.suspensionAdjunction`: `Σ^∞ ⊣ (E ↦ E₀)`.
* `FoundationalLemmas.prespectrumEquivSequentialSpectrum`: the two categories of point-set
  spectra are equivalent.
-/

universe u

open CategoryTheory unitInterval Topology

noncomputable section

namespace FoundationalLemmas

open Prespectrum

/-- The functor sending a prespectrum to its space at level `0`. -/
def evalZero : Prespectrum.{u} ⥤ TopCat.{u} where
  obj E := TopCat.of (E.space 0)
  map f := TopCat.ofHom (f.app 0)

/-- The extension of a map `X → E₀` to `I^n × X₊ → Eₙ` by the iterated structure maps. -/
def transpose {X : Type u} [TopologicalSpace X] {E : Prespectrum.{u}} (f : C(X, E.space 0)) :
    ∀ n, C((Fin n → I) × (X ⊕ PUnit.{u + 1}), E.space n)
  | 0 => ⟨fun p => Sum.elim f (fun _ => E.base 0) p.2,
      (f.continuous.sumElim continuous_const).comp continuous_snd⟩
  | n + 1 => ⟨fun p => E.structMap n (p.1 0, transpose f n (Fin.tail p.1, p.2)),
      (E.structMap n).continuous.comp (((continuous_apply 0).comp continuous_fst).prodMk
        ((transpose f n).continuous.comp
          ((continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk
            continuous_snd)))⟩

/-- The transpose of a map sends collapsed points to the base point. -/
theorem transpose_of_isCollapsed {X : Type u} [TopologicalSpace X] {E : Prespectrum.{u}}
    (f : C(X, E.space 0)) : ∀ (n : ℕ) {p : (Fin n → I) × (X ⊕ PUnit.{u + 1})},
      IsCollapsed X p → transpose f n p = E.base n := by
  intro n
  induction n with
  | zero =>
    rintro ⟨s, x | x⟩ (⟨i, -⟩ | h)
    · exact i.elim0
    · simp at h
    · exact i.elim0
    · rfl
  | succ n ih =>
    rintro ⟨s, x⟩ h
    show E.structMap n (s 0, transpose f n (Fin.tail s, x)) = _
    rcases h with ⟨i, hi⟩ | h
    · induction i using Fin.cases with
      | zero =>
        rcases hi with (h : s 0 = 0) | (h : s 0 = 1)
        · rw [h, E.structMap_zero]
        · rw [h, E.structMap_one]
      | succ j => rw [ih (p := (Fin.tail s, x)) (Or.inl ⟨j, hi⟩), E.structMap_base]
    · rw [ih (p := (Fin.tail s, x)) (Or.inr h), E.structMap_base]

/-- The map of prespectra `Σ^∞ X → E` that is adjoint to `f : X → E₀`. -/
def transposeHom {X : Type u} [TopologicalSpace X] {E : Prespectrum.{u}} (f : C(X, E.space 0)) :
    suspensionSpectrum X ⟶ E where
  app n := ⟨Quot.lift (transpose f n) fun p q h =>
      (transpose_of_isCollapsed f n h.1).trans (transpose_of_isCollapsed f n h.2).symm,
    isQuotientMap_quot_mk.continuous_iff.2 (transpose f n).continuous⟩
  app_base n := transpose_of_isCollapsed f n (Or.inr rfl)
  app_structMap n s := Quot.ind fun q => by
    show E.structMap n ((Fin.cons s q.1 : Fin (n + 1) → I) 0,
      transpose f n (Fin.tail (Fin.cons s q.1 : Fin (n + 1) → I), q.2)) = _
    rw [Fin.cons_zero, Fin.tail_cons]
    rfl

/-- The unit `X → (Σ^∞ X)₀ = X₊`. -/
def toLevelZero (X : Type u) [TopologicalSpace X] :
    C(X, (suspensionSpectrum X).space 0) :=
  ⟨fun x => Quot.mk _ (0, .inl x), continuous_quot_mk.comp
    (continuous_const.prodMk continuous_inl)⟩

/-- A map out of `Σ^∞ X` is determined by its restriction to `X ⊆ X₊` at level `0`. -/
theorem hom_suspensionSpectrum_ext {X : Type u} [TopologicalSpace X] {E : Prespectrum.{u}}
    {g h : suspensionSpectrum X ⟶ E}
    (w : (g.app 0).comp (toLevelZero X) = (h.app 0).comp (toLevelZero X)) : g = h := by
  refine Prespectrum.Hom.ext (funext fun n => ContinuousMap.ext ?_)
  induction n with
  | zero =>
    refine Quot.ind ?_
    rintro ⟨s, x | x⟩
    · rw [Subsingleton.elim s 0]
      exact DFunLike.congr_fun w x
    · rw [Subsingleton.elim s 0, show x = PUnit.unit from rfl]
      exact (g.app_base 0).trans (h.app_base 0).symm
  | succ n ih =>
    refine Quot.ind ?_
    rintro ⟨s, x⟩
    rw [← Fin.cons_self_tail s]
    exact ((g.app_structMap n (s 0) (Quot.mk _ (Fin.tail s, x))).trans
      (by rw [ih (Quot.mk _ (Fin.tail s, x))])).trans
        (h.app_structMap n (s 0) (Quot.mk _ (Fin.tail s, x))).symm

/-- Maps `Σ^∞ X → E` of prespectra correspond to continuous maps `X → E₀`. -/
def suspensionHomEquiv (X : TopCat.{u}) (E : Prespectrum.{u}) :
    (suspensionSpectrumFunctor.obj X ⟶ E) ≃ (X ⟶ evalZero.obj E) where
  toFun g := TopCat.ofHom ((g.app 0).comp (toLevelZero X))
  invFun f := transposeHom f.hom
  left_inv _ := hom_suspensionSpectrum_ext rfl
  right_inv _ := rfl

/-- `Σ^∞` is left adjoint to the evaluation at level `0`. -/
def suspensionAdjunction : suspensionSpectrumFunctor.{u} ⊣ evalZero.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := suspensionHomEquiv
      homEquiv_naturality_left_symm := fun _ _ => hom_suspensionSpectrum_ext rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- `Σ^∞` preserves all small colimits. -/
theorem suspensionSpectrumFunctor_preservesColimits :
    Limits.PreservesColimitsOfSize.{u, u} suspensionSpectrumFunctor.{u} :=
  suspensionAdjunction.leftAdjoint_preservesColimits

/-- A prespectrum as a sequential spectrum: the same spaces and structure maps. -/
def toSequentialSpectrum : Prespectrum.{u} ⥤ SequentialSpectrum.{u} where
  obj E :=
    { space := E.space
      top := E.top
      base := E.base
      structMap := E.structMap
      structMap_zero := E.structMap_zero
      structMap_one := E.structMap_one
      structMap_base := E.structMap_base }
  map f := ⟨f.app, f.app_base, f.app_structMap⟩

/-- A sequential spectrum as a prespectrum: the same spaces and structure maps. -/
def ofSequentialSpectrum : SequentialSpectrum.{u} ⥤ Prespectrum.{u} where
  obj E :=
    { space := E.space
      top := E.top
      base := E.base
      structMap := E.structMap
      structMap_zero := E.structMap_zero
      structMap_one := E.structMap_one
      structMap_base := E.structMap_base }
  map f := ⟨f.app, f.app_base, f.app_structMap⟩

/-- The two categories of point-set spectra are equivalent, by the identity on the data. -/
def prespectrumEquivSequentialSpectrum : Prespectrum.{u} ≌ SequentialSpectrum.{u} where
  functor := toSequentialSpectrum
  inverse := ofSequentialSpectrum
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end FoundationalLemmas
