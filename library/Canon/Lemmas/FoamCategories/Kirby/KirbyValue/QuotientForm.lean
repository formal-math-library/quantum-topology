/-
The value at halves of the Kirby colour as a quotient of the sum over all cables.
-/
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.GeneratorCocones
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Halves of the Kirby colour as quotients

In a bidegree the value at a tuple of halves of the Kirby colour is the direct sum of the values
at all cables modulo the images of undotted cups and the differences by dotted ones, the form in
which cabled homology is given.

## Main definitions

* `FoamCat.KirbyColour.cableRelators`: the two kinds of relators.

## Main results

* `FoamCat.KirbyColour.nonempty_partsValue_iso_quotient`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

attribute [local instance] FoamCat.Indization.preadditive PrTensorLemmas.gradedObjectPreadditive

namespace FoamCat.KirbyColour

variable {n : ℕ} {k : Type} [Field k] [CharZero k] (Φ : MultilinearFunctor k n) (p : ℤ × ℤ)
  (m : Fin n → ℕ)

/-- The value at one cable. -/
abbrev cableValue (r : Fin n → ℕ) : ModuleCat.{0} k := Φ.toFunctor.obj (cablePowers k m r) p

/-- The sum of the values at all cables of the winding numbers `m`. -/
abbrev CableValueSum : Type := DirectSum (Fin n → ℕ) fun r => ↥(cableValue Φ p m r)

/-- The class of a value at one cable. -/
def cableClass (r : Fin n → ℕ) : ↥(cableValue Φ p m r) →ₗ[k] CableValueSum Φ p m :=
  DirectSum.lof k (Fin n → ℕ) (fun r => ↥(cableValue Φ p m r)) r

/-- The images of undotted cups and the differences by dotted cups. -/
def cableRelators : Set (CableValueSum Φ p m) :=
  {x | ∃ r m₀ l j hj h y,
    x = cableClass Φ p m r ((Φ.toFunctor.map (cupInto k m r m₀ l j hj h) p).hom y)} ∪
  {x | ∃ r r' l h y, x = cableClass Φ p m r' ((Φ.toFunctor.map (raiseAt m r r' l h) p).hom y) -
    cableClass Φ p m r y}

/-- The classes in the quotient form a cocone. -/
theorem isCableCocone_quotient :
    IsCableCocone Φ p m fun r => ModuleCat.ofHom (Y := CableValueSum Φ p m ⧸
      Submodule.span k (cableRelators Φ p m))
        ((Submodule.span k (cableRelators Φ p m)).mkQ.comp (cableClass Φ p m r)) := by
  let q := (Submodule.span k (cableRelators Φ p m)).mkQ
  have hq : ∀ x ∈ cableRelators Φ p m, q x = 0 := fun x hx =>
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)
  refine isCableCocone_of_cupAt_comp (fun r m₀ l j hj h => ?_) fun r r' l h => ?_
  · ext y
    exact hq _ (Or.inl ⟨r, m₀, l, j, hj, h, y, rfl⟩)
  · ext y
    exact sub_eq_zero.1 ((map_sub q _ _).symm.trans (hq _ (Or.inr ⟨r, r', l, h, y, rfl⟩)))

/-- A map that restricts to a cocone kills the relators. -/
theorem cableRelators_le_ker {Z : ModuleCat.{0} k}
    {g : ∀ r : Fin n → ℕ, Φ.toFunctor.obj (cablePowers k m r) p ⟶ Z}
    (hg : IsCableCocone Φ p m g) (d : CableValueSum Φ p m →ₗ[k] Z)
    (hd : ∀ r y, d (cableClass Φ p m r y) = (g r).hom y) :
    Submodule.span k (cableRelators Φ p m) ≤ LinearMap.ker d :=
  Submodule.span_le.2 fun x hx => LinearMap.mem_ker.2 <| by
    simp only [cableRelators, Set.mem_union, Set.mem_ofPred_eq] at hx
    rcases hx with ⟨r, m₀, l, j, hj, h, y, hy⟩ | ⟨r, r', l, h, y, hy⟩
    · rw [hy, hd]
      exact ConcreteCategory.congr_hom (hg.cupAt_comp r m₀ l j hj h) y
    · rw [hy, map_sub, hd, hd]
      exact sub_eq_zero.2 (ConcreteCategory.congr_hom (hg.raise r r' l h) y)

/-- **The value at halves is the quotient by these relators.** -/
theorem nonempty_partsValue_iso_quotient
    {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension Φ.toFunctor Ψ) :
    Nonempty ((Ψ ⋙ GradedObject.eval p).obj (fun l => kirbyColourPart k (m l)) ≅
      ModuleCat.of k (CableValueSum Φ p m ⧸ Submodule.span k (cableRelators Φ p m))) := by
  classical
  let q := (Submodule.span k (cableRelators Φ p m)).mkQ
  let c : ∀ r, Φ.toFunctor.obj (cablePowers k m r) p ⟶
      ModuleCat.of k (CableValueSum Φ p m ⧸ Submodule.span k (cableRelators Φ p m)) :=
    fun r => ModuleCat.ofHom (q.comp (cableClass Φ p m r))
  have hc : IsCableCocone Φ p m c := isCableCocone_quotient Φ p m
  refine nonempty_iso_of_universal (fun _ g => IsCableCocone Φ p m g) (cableStage hΨ p m) c
    (isCableCocone_cableStage hΨ p m) hc (fun Z g hg => existsUnique_cableStage_desc hΨ p m hg)
    fun Z g hg => ?_
  let d : CableValueSum Φ p m →ₗ[k] Z :=
    DirectSum.toModule k (Fin n → ℕ) Z fun r => (g r).hom
  have hd : ∀ (r : Fin n → ℕ) (y : ↥(cableValue Φ p m r)),
      d (cableClass Φ p m r y) = (g r).hom y := by
    intro r y
    simp only [d, cableClass]
    exact DirectSum.toModule_lof k (ι := Fin n → ℕ) (M := fun r => ↥(cableValue Φ p m r))
      (φ := fun r => (g r).hom) r y
  have hker := cableRelators_le_ker Φ p m hg d hd
  refine ⟨ModuleCat.ofHom (Submodule.liftQ _ d hker), fun r => ?_, fun f hf => ?_⟩
  · ext y
    exact hd r y
  · refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun r => ?_))
    refine LinearMap.ext fun y => ?_
    exact (ConcreteCategory.congr_hom (hf r) y).trans (hd r y).symm

end FoamCat.KirbyColour

end
