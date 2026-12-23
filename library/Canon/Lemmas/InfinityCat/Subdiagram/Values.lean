import Mathlib.Data.Set.Basic

/-!
# Values of terms for partial operations

The values of the terms in given seeds and partial operations form a set closed under the
operations that contains the seeds.  It is the image of a type that depends only on the seeds and
the arities, which bounds its size whatever the type of the values.

## Main definitions and results

* `CoherentNerve.Subdiagram.values`, with `CoherentNerve.Subdiagram.mem_values`.
-/

universe u

noncomputable section

namespace CoherentNerve.Subdiagram

/-- Expressions in seeds of type `I` and operations of type `Ω` with the arities `ar`. -/
inductive SeedExpr (I Ω : Type u) (ar : Ω → Type u) : Type u where
  | seed (i : I)
  | step (r : Ω) (args : ar r → SeedExpr I Ω ar)

open Classical in
/-- The value of a term, if every step is defined. -/
def SeedExpr.eval {I Ω : Type u} {ar : Ω → Type u} {E : Type (u + 1)} (s : I → E)
    (op : ∀ o, (ar o → E) → Option E) : SeedExpr I Ω ar → Option E
  | .seed i => some (s i)
  | .step o x =>
    if h : ∀ r, ∃ y, (x r).eval s op = some y then op o fun r => (h r).choose else none

/-- The values of the terms. -/
def values {I Ω : Type u} (ar : Ω → Type u) {E : Type (u + 1)} (s : I → E)
    (op : ∀ o, (ar o → E) → Option E) : Set E :=
  {y | ∃ t : SeedExpr I Ω ar, t.eval s op = some y}

/-- The values are closed under the operations. -/
theorem mem_values {I Ω : Type u} {ar : Ω → Type u} {E : Type (u + 1)} {s : I → E}
    {op : ∀ o, (ar o → E) → Option E} {o : Ω} {x : ar o → E}
    (hx : ∀ r, x r ∈ values ar s op) {y : E} (hy : op o x = some y) : y ∈ values ar s op := by
  choose t ht using hx
  have h : ∀ r, ∃ y, (t r).eval s op = some y := fun r => ⟨x r, ht r⟩
  refine ⟨.step o t, ?_⟩
  rw [SeedExpr.eval, dif_pos h, show (fun r => (h r).choose) = x from funext fun r =>
    Option.some.inj ((h r).choose_spec.symm.trans (ht r))]
  exact hy

end CoherentNerve.Subdiagram

end
