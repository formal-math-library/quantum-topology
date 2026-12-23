/-
The differential of morphisms of type DA bimodules on few inputs.
-/
import Canon.FurtherTheory.BimoduleHomotopy
import Mathlib.Algebra.BigOperators.Fin

/-!
# The differential of morphisms with at most two inputs

The differential of a morphism of type DA bimodules written out for zero, one and two inputs, and
its vanishing on long lists when the maps have bounded length.

## Main results

* `FurtherTheory.DAMaps.differential_nil`, `FurtherTheory.DAMaps.differential_single`,
  `FurtherTheory.DAMaps.differential_pair`: the short cases.
* `FurtherTheory.DAMaps.differential_eq_zero_of_long`: the long cases.
-/

namespace FurtherTheory.DAMaps

open BorderedKnot SliceAlgebra DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {X Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The differential of a morphism without input. -/
theorem differential_nil (f : DAMaps X Y) (x : X.Gen) (y : Y.Gen) :
    f.differential x [] y = SliceAlgebra.differential (f x [] y) +
      (∑ z, X.op x [] z * f z [] y + ∑ z, f x [] z * Y.op z [] y) := by
  simp [differential, comp]

/-- The differential of a morphism on one input. -/
theorem differential_single (f : DAMaps X Y) (x : X.Gen) (a : PureElement m₁ k₁ S₁) (y : Y.Gen) :
    f.differential x [a] y = SliceAlgebra.differential (f x [a] y) +
      extend (fun b => f x [b] y) (SliceAlgebra.differential (basisElem a)) +
      ((∑ z, X.op x [] z * f z [a] y + ∑ z, X.op x [a] z * f z [] y) +
        (∑ z, f x [] z * Y.op z [a] y + ∑ z, f x [a] z * Y.op z [] y)) := by
  simp [differential, comp, Finset.sum_range_succ]

/-- The differential of a morphism on two inputs. -/
theorem differential_pair (f : DAMaps X Y) (x : X.Gen) (a b : PureElement m₁ k₁ S₁) (y : Y.Gen) :
    f.differential x [a, b] y = SliceAlgebra.differential (f x [a, b] y) +
      (extend (fun u => f x [u, b] y) (SliceAlgebra.differential (basisElem a)) +
        extend (fun u => f x [a, u] y) (SliceAlgebra.differential (basisElem b))) +
      extend (fun u => f x [u] y) (basisElem a * basisElem b) +
      ((∑ z, X.op x [] z * f z [a, b] y + ∑ z, X.op x [a] z * f z [b] y +
        ∑ z, X.op x [a, b] z * f z [] y) +
      (∑ z, f x [] z * Y.op z [a, b] y + ∑ z, f x [a] z * Y.op z [b] y +
        ∑ z, f x [a, b] z * Y.op z [] y)) := by
  simp [differential, comp, Fin.sum_univ_two, Finset.sum_range_succ]

/-- A composite of maps with few inputs vanishes on many inputs. -/
theorem comp_eq_zero_of_long {Z : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {f : DAMaps X Y} {g : DAMaps Y Z}
    {L : ℕ} (hf : ∀ x as y, L ≤ as.length → f x as y = 0)
    (hg : ∀ x as y, L ≤ as.length → g x as y = 0) (x : X.Gen) (as : List (PureElement m₁ k₁ S₁))
    (z : Z.Gen) (h : 2 * L ≤ as.length + 1) : f.comp g x as z = 0 :=
  Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun y _ => by
    by_cases hj : L ≤ j
    · rw [hf x _ y (by rw [List.length_take]; omega), zero_mul]
    · rw [hg y _ z (by rw [List.length_drop]; omega), mul_zero]

/-- The differential of a morphism with few inputs between bimodules with few inputs vanishes on
many inputs. -/
theorem differential_eq_zero_of_long {f : DAMaps X Y} {L : ℕ}
    (hX : ∀ x as y, L ≤ as.length → X.op x as y = 0)
    (hY : ∀ x as y, L ≤ as.length → Y.op x as y = 0)
    (hf : ∀ x as y, L ≤ as.length → f x as y = 0) (x : X.Gen)
    (as : List (PureElement m₁ k₁ S₁)) (y : Y.Gen) (h : 2 * L ≤ as.length + 1)
    (h' : L + 1 ≤ as.length) : f.differential x as y = 0 := by
  have h0 : ∀ g : PureElement m₁ k₁ S₁ → SliceAlgebra m₂ k₂ S₂, (∀ p, g p = 0) →
      ∀ v, extend g v = 0 := fun g hg v => by
    induction v using SliceAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single p r => simp [hg]
  unfold differential
  rw [hf x as y (by omega), map_zero, zero_add,
    Finset.sum_eq_zero fun j _ => h0 _ (fun p => hf x _ y (by rw [List.length_set]; omega)) _,
    zero_add, Finset.sum_eq_zero fun j _ => h0 _ (fun p => hf x _ y (by
      have := j.isLt
      simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
      omega)) _, zero_add, comp_eq_zero_of_long hX hf x as y h, comp_eq_zero_of_long hf hY x as y h,
    add_zero]

end FurtherTheory.DAMaps
