import Canon.Lemmas.Complexity.PolyTime.Finite
import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.Complexity.PolyTime.ListSize
import Canon.Lemmas.JonesCounting.GaussFour

/-!
# The Gauss sum of a quadratic form modulo four in polynomial time

The elimination `JonesCounting.gaussFour`, which finds the Gauss sum of a symmetric table of
residues modulo `4` as zero or a product `i ^ u * (1 + i) ^ e`, is a function computed in
polynomial time in the typed layer (`Complexity.PolyTime`): a step is made of the first member
and the rest of a list, images of lists, pairings and selections, with functions of finitely
many residues at the entries; the table never grows, and each round adds at most two units to
the exponent.

* `JonesCounting.polyTime_gaussFourStep`: one step of the elimination.
* `JonesCounting.polyTime_gaussFour`: the elimination.
-/

namespace JonesCounting

open Complexity PCode

variable {γ : Type} [PCode γ]

/-- The test whether a residue modulo `4` is odd is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_oddFour {f : γ → Fin 4} (hf : PolyTime f) : PolyTime fun c => oddFour (f c) :=
  (PolyTime.of_finite oddFour).comp hf

/-- The member of a list at the place of the first odd member of a list of residues is
computed in polynomial time. -/
@[fun_prop]
theorem polyTime_pickOdd {α : Type} [PCode α] {r : γ → List (Fin 4)} {l : γ → List α}
    {d : γ → α} (hr : PolyTime r) (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun c => pickOdd (r c) (l c) (d c) := by
  unfold pickOdd
  fun_prop

/-- The new entry of a table after one step of the elimination is computed in polynomial
time. -/
@[fun_prop]
theorem polyTime_stepEntry {f : γ → Fin 4 × Fin 4 × Fin 4} {g : γ → Fin 4 × Fin 4}
    {h : γ → Fin 4 × Fin 4 × Fin 4} (hf : PolyTime f) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime fun c => stepEntry (f c) (g c) (h c) :=
  (PolyTime.of_finite
    fun t : (Fin 4 × Fin 4 × Fin 4) × (Fin 4 × Fin 4) × Fin 4 × Fin 4 × Fin 4 =>
      stepEntry t.1 t.2.1 t.2.2).comp (hf.prodMk (hg.prodMk hh))

/-- The factor that one step of the elimination takes out is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_stepFactor {f : γ → Fin 4 × Fin 4 × Fin 4} (hf : PolyTime f) :
    PolyTime fun c => stepFactor (f c) :=
  (PolyTime.of_finite stepFactor).comp hf

/-- The product of two codes of Gaussian integers is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_codeMul {f g : γ → Bool × Fin 4 × List Unit} (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun c => codeMul (f c) (g c) := by
  unfold codeMul
  have h : PolyTime fun c => (f c).2.1 + (g c).2.1 :=
    (PolyTime.of_finite fun t : Fin 4 × Fin 4 => t.1 + t.2).comp
      (g := fun c => ((f c).2.1, (g c).2.1)) (by fun_prop)
  fun_prop

/-- One step of the elimination is computed in polynomial time. -/
theorem polyTime_gaussFourStep : PolyTime gaussFourStep := by
  unfold gaussFourStep
  dsimp only
  fun_prop

/-- One round of the elimination is computed in polynomial time. -/
theorem polyTime_gaussFourRound : PolyTime gaussFourRound := by
  unfold gaussFourRound
  have h : PolyTime fun s : List (List (Fin 4)) × Bool × Fin 4 × List Unit =>
      gaussFourStep s.1 := polyTime_gaussFourStep.comp PolyTime.fst'
  fun_prop

/-- A step of the elimination does not make the table larger. -/
theorem size_gaussFourStep_fst (T : List (List (Fin 4))) : size (gaussFourStep T).1 ≤ size T := by
  unfold gaussFourStep
  refine (size_map_le _ _ fun row _ => ?_).trans (size_tail_le T)
  rw [size_list_fin, size_list_fin, List.length_zipWith, List.length_tail]
  omega

/-- The factor that a step of the elimination takes out has size at most `4`. -/
theorem size_stepFactor : ∀ abd : Fin 4 × Fin 4 × Fin 4, size (stepFactor abd) ≤ 4 := by
  decide

/-- The product of two codes is at most as large as the two codes together. -/
theorem size_codeMul (c c' : Bool × Fin 4 × List Unit) :
    size (codeMul c c') ≤ size c + size c' := by
  unfold codeMul
  rw [size_prod, size_prod, size_prod, size_prod, size_prod, size_prod, size_append]
  change 1 + (1 + (size c.2.2 + size c'.2.2)) ≤ 1 + (1 + size c.2.2) + (1 + (1 + size c'.2.2))
  omega

/-- Each round of the elimination adds at most `4` to the size of the table and the code. -/
theorem size_iterate_gaussFourRound (s : List (List (Fin 4)) × Bool × Fin 4 × List Unit)
    (i : ℕ) : size (gaussFourRound^[i] s) ≤ size s + 4 * i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize gaussFourRound^[i] s = t at ih
    have h₁ := size_gaussFourStep_fst t.1
    have h₂ := size_codeMul t.2 (gaussFourStep t.1).2
    have h₃ : size (gaussFourStep t.1).2 ≤ 4 := size_stepFactor _
    have h₄ : size (gaussFourRound t) =
        size (gaussFourStep t.1).1 + size (codeMul t.2 (gaussFourStep t.1).2) := size_prod _
    have h₅ := size_prod t
    omega

/-- **The Gauss sum of a quadratic form with values in the integers modulo four is computed in
polynomial time**: the elimination `JonesCounting.gaussFour`, on the list of the rows of a table
of numbers below `4`, which gives the sum as zero or `i ^ u * (1 + i) ^ e` with the exponent `e`
in unary (`JonesCounting.sum_pow_eq_gaussFour`). -/
theorem polyTime_gaussFour : PolyTime gaussFour := by
  have hf : PolyTime fun p : List (List (Fin 4)) × List (List (Fin 4)) × Bool × Fin 4 × List Unit =>
      gaussFourRound p.2 := polyTime_gaussFourRound.comp PolyTime.snd'
  have hinit : PolyTime fun T : List (List (Fin 4)) =>
      (T, true, (0 : Fin 4), ([] : List Unit)) := by
    fun_prop
  have h := PolyTime.iterate (f := fun _ => gaussFourRound)
    (init := fun T : List (List (Fin 4)) => (T, true, (0 : Fin 4), ([] : List Unit)))
    (n := fun T => T.length) hf hinit polyTime_length
    (Polynomial.X + Polynomial.C 2 + Polynomial.C 4 * Polynomial.X) fun T i hi => by
      have h₁ := size_iterate_gaussFourRound (T, true, (0 : Fin 4), ([] : List Unit)) i
      have h₂ : size (T, true, (0 : Fin 4), ([] : List Unit)) = size T + 2 := size_prod _
      have h₃ := length_le_size T
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      omega
  exact h.snd

end JonesCounting
