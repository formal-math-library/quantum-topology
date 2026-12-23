/-
A homogeneous piece of a quotient of a direct sum by homogeneous relators.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.DFinsupp.Module
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Pieces of quotients of direct sums

Let `σ` pick some of the summands of `⨁ i, V i`, with isomorphisms `e r : W r ≃ V (σ r)`. If
every relator is carried by the retraction to those summands into the relators on `⨁ r, W r`, and
those are carried back into the span of the relators, then the part of the quotient spanned by the
picked summands is the quotient of `⨁ r, W r`.

## Main definitions

* `DirectSum.pickedIncl`, `DirectSum.pickedProj`: the inclusion and the retraction.

## Main results

* `DirectSum.nonempty_quotient_equiv_pickedPiece`.
-/

noncomputable section

open scoped DirectSum

namespace DirectSum

variable {k : Type*} [Ring k] {ι κ : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)] {W : κ → Type*} [∀ r, AddCommGroup (W r)] [∀ r, Module k (W r)]
  {σ : κ → ι} (hσ : Function.Injective σ) (e : ∀ r, W r ≃ₗ[k] V (σ r))

/-- The inclusion of the picked summands. -/
def pickedIncl [DecidableEq ι] [DecidableEq κ] : (⨁ r, W r) →ₗ[k] ⨁ i, V i :=
  DirectSum.toModule k κ _ fun r => (lof k ι V (σ r)).comp (e r).toLinearMap

/-- The picked entries. -/
def pickedEntries : (⨁ i, V i) →ₗ[k] ⨁ r, V (σ r) where
  toFun := DFinsupp.comapDomain σ hσ
  map_add' := DFinsupp.comapDomain_add σ hσ
  map_smul' _ _ := DFinsupp.ext fun _ => rfl

/-- The retraction to the picked summands. -/
def pickedProj : (⨁ i, V i) →ₗ[k] ⨁ r, W r :=
  (DFinsupp.mapRange.linearMap fun r => ((e r).symm : V (σ r) →ₗ[k] W r)).comp (pickedEntries hσ)

/-- The retraction reads off the summands. -/
theorem pickedProj_apply (x : ⨁ i, V i) (r : κ) :
    pickedProj hσ e x r = (e r).symm (x (σ r)) :=
  rfl

variable [DecidableEq ι] [DecidableEq κ]

/-- The inclusion on one summand. -/
theorem pickedIncl_lof (r : κ) (w : W r) :
    pickedIncl e (lof k κ W r w) = lof k ι V (σ r) (e r w) :=
  toModule_lof k r w

/-- The retraction at a picked summand. -/
theorem pickedProj_lof (r : κ) (v : V (σ r)) :
    pickedProj hσ e (lof k ι V (σ r) v) = lof k κ W r ((e r).symm v) := by
  refine DFinsupp.ext fun r' => ?_
  rw [pickedProj_apply]
  rcases eq_or_ne r' r with rfl | h
  · rw [lof_apply, lof_apply]
  · rw [lof_eq_of, lof_eq_of, of_eq_of_ne _ _ _ (hσ.ne h), of_eq_of_ne _ _ _ h, map_zero]

omit [DecidableEq κ] in
/-- The retraction kills the other summands. -/
theorem pickedProj_lof_of_ne {i : ι} (h : ∀ r, σ r ≠ i) (v : V i) :
    pickedProj hσ e (lof k ι V i v) = 0 := by
  refine DFinsupp.ext fun r => ?_
  rw [pickedProj_apply, lof_eq_of, of_eq_of_ne _ _ _ (h r), map_zero]
  rfl

/-- The retraction is left inverse to the inclusion. -/
theorem pickedProj_pickedIncl (x : ⨁ r, W r) : pickedProj hσ e (pickedIncl e x) = x := by
  refine LinearMap.congr_fun (f := (pickedProj hσ e).comp (pickedIncl e)) (g := LinearMap.id)
    (linearMap_ext k fun r => LinearMap.ext fun w => ?_) x
  simp [pickedIncl_lof, pickedProj_lof]

/-- **The picked piece of a quotient is the quotient of the picked summands**: relators retract
into the relators on the picked summands, and those include into the span of the relators. -/
theorem nonempty_quotient_equiv_pickedPiece {S : Set (⨁ i, V i)} {S' : Set (⨁ r, W r)}
    (hS : ∀ x ∈ S, pickedProj hσ e x ∈ Submodule.span k S')
    (hS' : ∀ y ∈ S', pickedIncl e y ∈ Submodule.span k S) :
    Nonempty (((⨁ r, W r) ⧸ Submodule.span k S') ≃ₗ[k]
      ↥(Submodule.span k {z : (⨁ i, V i) ⧸ Submodule.span k S |
        ∃ r v, z = Submodule.Quotient.mk (lof k ι V (σ r) v)})) := by
  have h₁ : Submodule.span k S' ≤ (Submodule.span k S).comap (pickedIncl e) :=
    Submodule.span_le.2 hS'
  have h₂ : Submodule.span k S ≤ (Submodule.span k S').comap (pickedProj hσ e) :=
    Submodule.span_le.2 hS
  let f := Submodule.mapQ _ _ (pickedIncl e) h₁
  let g := Submodule.mapQ _ _ (pickedProj hσ e) h₂
  have hgf : Function.LeftInverse g f := fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H x => simp [f, g, pickedProj_pickedIncl]
  have hrange : LinearMap.range f = Submodule.span k {z : (⨁ i, V i) ⧸ Submodule.span k S |
      ∃ r v, z = Submodule.Quotient.mk (lof k ι V (σ r) v)} := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨x, rfl⟩
      induction x using Submodule.Quotient.induction_on with
      | H x =>
        induction x using DirectSum.induction_on with
        | zero => exact (map_zero f).symm ▸ zero_mem _
        | of r w =>
          refine Submodule.subset_span ⟨r, e r w, ?_⟩
          simp [f, ← lof_eq_of k, pickedIncl_lof]
        | add x y hx hy =>
          rw [Submodule.Quotient.mk_add, map_add]
          exact add_mem hx hy
    · rintro _ ⟨r, v, rfl⟩
      exact ⟨Submodule.Quotient.mk (lof k κ W r ((e r).symm v)), by simp [f, pickedIncl_lof]⟩
  exact ⟨(LinearEquiv.ofInjective f hgf.injective).trans (LinearEquiv.ofEq _ _ hrange)⟩

end DirectSum

end
