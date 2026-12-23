import Canon.Lemmas.BorderedKnot.Invariance.CloseUp

/-!
# The closed up complex over `F[U, V] / (U V)`

`BorderedKnot.closeUpUV X` is the official closed up complex `BorderedKnot.closeUp`, a complex over
`F[v]`, read over `F[U, V] / (U V)` with `V = v ^ 2`, after the basis elements over the outer
interval have been multiplied by `v`. If there are none of them, it is the complex obtained from
the official one by restriction to `F[v ^ 2]` and extension of scalars.

## Main results

* `Published2.Links.BorderedKnot.exists_uvAct_eq`
* `Published2.Links.BorderedKnot.exists_differential_closeUpUV`
* `Published2.Links.BorderedKnot.alexander_closeUpUV`
* `Published2.Links.BorderedKnot.closeUpUV_eq_extendScalars`
-/

open Polynomial

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot _root_.BorderedKnot.SliceAlgebra

variable {S : Finset ℕ}

/-- The power of `v` by which a generator over the interval `x` is multiplied: zero over the middle
interval and one over the outer one. -/
def outerExp (x : IdemState 2 1) : ℕ := if x.1 = {1} then 0 else 1

/-- The coefficients of the action over `F[U, V] / (U V)` are those of the terminal module, for the
generators multiplied by the powers `outerExp` of `v`, with `V` in place of `v ^ 2`. -/
theorem exists_uvActOn_eq (hS : S = {1} ∨ S = {2})
    (x y : {x : IdemState 2 1 // IsTerminalState S x}) (u : SliceAlgebra 2 1 S) :
    ∃ c : (ZMod 2)[X], uvActOn S x u y = UVRing.ofV c ∧
      X ^ outerExp y.1 * expand (ZMod 2) 2 c =
        X ^ outerExp x.1 * (terminalModule S hS).actOn x u y := by
  induction u using induction_linear with
  | zero => exact ⟨0, by simp [uvActOn], by simp⟩
  | add u u' hu hu' =>
    obtain ⟨c, h₁, h₂⟩ := hu
    obtain ⟨c', h₁', h₂'⟩ := hu'
    refine ⟨c + c', ?_, ?_⟩
    · rw [uvActOn, map_add, map_add, ← h₁, ← h₁']
      rfl
    · rw [map_add, mul_add, h₂, h₂', map_add, Finsupp.add_apply, mul_add]
  | single p r =>
    rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) r with rfl | rfl
    · exact ⟨0, by simp [uvActOn], by simp⟩
    rw [one_smul, uvActOn, DifferentialModule.actOn_basisElem, extend_basisElem]
    change ∃ c : (ZMod 2)[X], uvAct S x p y = UVRing.ofV c ∧
      X ^ outerExp y.1 * expand (ZMod 2) 2 c = X ^ outerExp x.1 * terminalAct S x p y
    by_cases hc : p.left = x.1 ∧ p.right = y.1 ∧ p.gens = ∅ ∧ p.weight (terminalUp S) = 0
    · obtain ⟨h1, h2, h3, h4⟩ := hc
      have hpar := weight_down_mod_two hS p (h1 ▸ x.2) (h2 ▸ y.2)
      rw [h1, h2] at hpar
      have he : outerExp y.1 + 2 * uvExp x.1.1 y.1.1 (p.weight (terminalDown S)) =
          outerExp x.1 + p.weight (terminalDown S) := by
        have hxy : x.1.1 ≠ {1} → y.1.1 ≠ {1} → x.1.1 = y.1.1 := fun hx hy =>
          (x.2.resolve_left hx).trans (y.2.resolve_left hy).symm
        rw [outerExp, outerExp, uvExp]
        split_ifs at hpar ⊢ <;> first | omega | simp_all
      refine ⟨X ^ uvExp x.1.1 y.1.1 (p.weight (terminalDown S)), ?_, ?_⟩
      · rw [uvAct, if_pos ⟨h1, h2, h3, h4⟩, map_pow]
        simp [UVRing.ofV]
      · rw [terminalAct, dif_pos ⟨h1, h2 ▸ y.2, h3, h4⟩,
          show (⟨p.right, h2 ▸ y.2⟩ : {x : IdemState 2 1 // IsTerminalState S x}) = y from
            Subtype.ext h2, Finsupp.single_eq_same, map_pow, expand_X, ← pow_mul, ← pow_add, he,
          pow_add]
    · refine ⟨0, by rw [uvAct, if_neg hc, map_zero], ?_⟩
      have h0 : terminalAct S x p y = 0 := by
        unfold terminalAct
        split
        · rename_i hc'
          exact Finsupp.single_eq_of_ne fun e =>
            hc ⟨hc'.1, (congrArg Subtype.val e).symm, hc'.2.2⟩
        · rfl
      rw [h0, map_zero, mul_zero, mul_zero]

/-- The action of a pure element over `F[U, V] / (U V)` is that of the official terminal module, for
the generators multiplied by the powers `outerExp` of `v`, with `V` in place of `v ^ 2`. -/
theorem exists_uvAct_eq (hS : S = {1} ∨ S = {2})
    (x y : {x : IdemState 2 1 // IsTerminalState S x}) (p : PureElement 2 1 S) :
    ∃ c : (ZMod 2)[X], uvAct S x p y = UVRing.ofV c ∧
      X ^ outerExp y.1 * expand (ZMod 2) 2 c =
        X ^ outerExp x.1 * (terminalModule S hS).act x p y := by
  have h := exists_uvActOn_eq hS x y (basisElem p)
  rwa [uvActOn, DifferentialModule.actOn_basisElem, extend_basisElem] at h

variable (hS : S = {1} ∨ S = {2}) (Y : DAOperations 2 1 S 0 0 ∅)

/-- The two closed up complexes have the same basis: the pairs of a generator of the terminal module
and one of the type D structure over the same interval. -/
def genEquiv : (closeUp hS Y).Gen ≃ (closeUpUV Y).Gen := Equiv.refl _

/-- The Maslov gradings of the basis elements agree. -/
theorem maslov_closeUpUV (p : (closeUp hS Y).Gen) :
    (closeUpUV Y).maslov (genEquiv hS Y p) = (closeUp hS Y).maslov p :=
  rfl

/-- The Alexander grading of a basis element over the outer interval is larger by one half, the
degree of `v`, and those of the others agree. -/
theorem alexander_closeUpUV (p : (closeUp hS Y).Gen) :
    (closeUpUV Y).alexander (genEquiv hS Y p) =
      (closeUp hS Y).alexander p + outerExp p.1.1.1 / 2 := by
  change uvAlexander S p.1.1 + Y.alexander p.1.2 = 0 + Y.alexander p.1.2 + outerExp p.1.1.1 / 2
  rw [uvAlexander, outerExp]
  split_ifs <;> simp [add_comm]

/-- Every coefficient of the differential of `closeUpUV` is a polynomial `c` in `V`. With `v ^ 2` in
place of `V` it is the coefficient of the differential of `closeUp` for the basis in which the
elements over the outer interval are multiplied by `v`. -/
theorem exists_differential_closeUpUV (p q : (closeUp hS Y).Gen) :
    ∃ c : (ZMod 2)[X], (closeUpUV Y).differential (Finsupp.single (genEquiv hS Y p) 1)
        (genEquiv hS Y q) = UVRing.ofV c ∧
      X ^ outerExp q.1.1.1 * expand (ZMod 2) 2 c =
        X ^ outerExp p.1.1.1 * (closeUp hS Y).coefficient p q := by
  obtain ⟨c, h₁, h₂⟩ := exists_uvActOn_eq hS p.1.1 q.1.1 (Y.op p.1.2 [] q.1.2)
  refine ⟨c, ?_, h₂⟩
  rw [← h₁, closeUpUV_differential, closeMap_single, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (genEquiv hS Y q) (fun r _ hr => Finsupp.single_eq_of_ne hr.symm)
      fun h => absurd (Finset.mem_univ _) h, Finsupp.single_eq_same, one_mul]
  rfl

/-- If all generators of the type D structure lie over the middle interval, `closeUpUV` is the
extension of scalars of the official closed up complex, restricted to `F[v ^ 2]`. -/
theorem closeUpUV_eq_extendScalars (hY : ∀ g, (Y.left g).1 = {1}) :
    closeUpUV Y = (closeUp hS Y).restrictToSquare.extendScalars :=
  (closeUpUV_eq hS Y hY).symm

end Published2.Links.BorderedKnot
