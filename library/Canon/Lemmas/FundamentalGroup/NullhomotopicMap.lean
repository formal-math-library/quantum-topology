/-
Null-homotopic maps on fundamental groups.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Null-homotopic maps on fundamental groups

A null-homotopic map carries every loop to a null-homotopic one, so it induces the trivial
homomorphism of fundamental groups.

## Main results

* `FundamentalGroup.map_eq_one_of_nullhomotopic`
-/

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A null-homotopic map induces the trivial homomorphism of fundamental groups. -/
theorem map_eq_one_of_nullhomotopic (f : C(X, Y)) (hf : f.Nullhomotopic) (x : X)
    (g : FundamentalGroup X x) : map f x g = 1 := by
  induction g using Quotient.inductionOn with
  | h p =>
    obtain ⟨ℓ, hℓ⟩ := exists_circleMap p
    exact ((representsLoop_fromPath p ℓ hℓ).map f).eq_one_iff_nullhomotopic.2 (hf.comp_left ℓ)

end FundamentalGroup
