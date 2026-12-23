/-
The translated chambers of U(N) as sets of residues.
-/
import Canon.ChernSimons.UnitaryPlumbing
import Mathlib.Tactic

/-!
# The chamber by residues

A weight of the chamber translated by `e / 2` is an increasing tuple of residues mod `l` plus the
half of the parity of `N - 1 + e`, so the surgery formula is a sum over such tuples.

## Main definitions

* `ChernSimons.unitaryChamber`: the fundamental chamber, translated by `e / 2`.
* `FurtherTheory.UnitaryPlumbing.chamberKirbySum`: a plumbing link summed over the chambers.

## Main results

* `FurtherTheory.UnitaryPlumbing.unitaryChamber_eq_image`: the chamber by residues.
* `FurtherTheory.UnitaryPlumbing.pi_unitaryChamber_eq_image`: the colourings of a graph by
  residues.
-/

noncomputable section

open Finset
open scoped Real

/-- The fundamental chamber of `U(N)` at `l = k + N`, translated by `e / 2`: the strictly
increasing tuples in `[0, l)` that differ from `ρ + e / 2 (1, …, 1)` by integers.  At `e = 0` they
are the weights `ρ + Λ` of the chamber, one for each regular orbit of the Weyl group on
`(ρ + ℤ^N) / l ℤ^N`. -/
def ChernSimons.unitaryChamber (N k : ℕ) (e : ℤ) : Set (Fin N → ℝ) :=
  {a | StrictMono a ∧ ∀ i, 0 ≤ a i ∧ a i < ((k + N : ℕ) : ℝ) ∧
    ∃ n : ℤ, a i = weylVector N i + (e : ℝ) / 2 + n}

open ChernSimons

namespace FurtherTheory.UnitaryPlumbing

variable {N k : ℕ}

/-- The value of the plumbing link with the weights of the chamber translated by `(k + 1) c v / 2`
on the vertex `v`. -/
def chamberKirbySum (N k : ℕ) {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ) : ℂ :=
  unitaryKirbySum N k Γ fun v => unitaryChamber N k (((k : ℤ) + 1) * c v)

/-- Twice the fractional part of the weights of the chamber translated by `e / 2`. -/
def chamberParity (N : ℕ) (e : ℤ) : ℤ := ((N : ℤ) - 1 + e) % 2

/-- The weight of a tuple of residues mod `l` at the parity `d`. -/
def residueColour (d : ℤ) (m : Fin N → Fin (k + N)) (i : Fin N) : ℝ :=
  ((m i : ℕ) : ℝ) + (d : ℝ) / 2

/-- Different residues give different weights. -/
theorem residueColour_injective (d : ℤ) :
    Function.Injective (residueColour (N := N) (k := k) d) := by
  intro m m' h
  funext i
  have := congrFun h i
  simp only [residueColour, add_left_inj, Nat.cast_inj] at this
  exact Fin.ext this

/-- The chamber consists of the increasing tuples of residues at its parity. -/
theorem unitaryChamber_eq_image (N k : ℕ) (e : ℤ) :
    unitaryChamber N k e =
      residueColour (chamberParity N e) '' {m : Fin N → Fin (k + N) | StrictMono m} := by
  have hd : chamberParity N e = 0 ∨ chamberParity N e = 1 := Int.emod_two_eq _
  have hpar : ∀ i : Fin N, ∃ r : ℤ,
      weylVector N i + (e : ℝ) / 2 = (chamberParity N e : ℝ) / 2 + r := fun i => by
    obtain ⟨t, ht⟩ : ∃ t, (N : ℤ) - 1 + e = chamberParity N e + 2 * t :=
      ⟨((N : ℤ) - 1 + e) / 2, by rw [chamberParity]; omega⟩
    refine ⟨(i : ℤ) - ((N : ℤ) - 1) + t, ?_⟩
    have ht' := congrArg (fun x : ℤ => (x : ℝ)) ht
    push_cast at ht'
    simp only [weylVector]
    push_cast
    linarith
  ext a
  constructor
  · rintro ⟨hmono, ha⟩
    have hex : ∀ i, ∃ m : Fin (k + N), a i = (m : ℕ) + (chamberParity N e : ℝ) / 2 := fun i => by
      obtain ⟨h0, h1, n, hn⟩ := ha i
      obtain ⟨r, hr⟩ := hpar i
      have hm : a i = ((r + n : ℤ) : ℝ) + (chamberParity N e : ℝ) / 2 := by
        rw [hn, hr]; push_cast; ring
      have hlo : (0 : ℤ) ≤ r + n := by
        by_contra hneg
        have : ((r + n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show r + n ≤ -1 by omega)
        rcases hd with h | h <;> rw [h] at hm <;> push_cast at hm this <;> linarith
      have hhi : r + n < ((k + N : ℕ) : ℤ) := by
        by_contra hge
        have : ((k + N : ℕ) : ℝ) ≤ ((r + n : ℤ) : ℝ) := by
          exact_mod_cast (show ((k + N : ℕ) : ℤ) ≤ r + n by omega)
        rcases hd with h | h <;> rw [h] at hm <;> push_cast at hm this h1 <;> linarith
      refine ⟨⟨(r + n).toNat, by omega⟩, ?_⟩
      rw [hm]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg hlo).symm
    choose m hm using hex
    refine ⟨m, fun i j hij => ?_, funext fun i => (hm i).symm⟩
    have := hmono hij
    rw [hm i, hm j, add_lt_add_iff_right, Nat.cast_lt] at this
    exact this
  · rintro ⟨m, hm, rfl⟩
    refine ⟨fun i j hij => ?_, fun i => ⟨?_, ?_, ?_⟩⟩
    · simpa [residueColour] using hm hij
    · rcases hd with h | h <;> simp only [residueColour, h] <;> positivity
    · have : ((m i : ℕ) : ℝ) + 1 ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (m i).isLt
      rcases hd with h | h <;> simp only [residueColour, h] <;> push_cast at this ⊢ <;> linarith
    · obtain ⟨r, hr⟩ := hpar i
      refine ⟨(m i : ℤ) - r, ?_⟩
      rw [residueColour, hr]
      push_cast
      ring

open Classical in
/-- The colourings of a graph are the assignments of increasing tuples of residues. -/
theorem pi_unitaryChamber_eq_image (N k : ℕ) {s : ℕ} (e : Fin s → ℤ) :
    (Set.univ.pi fun v => unitaryChamber N k (e v)) =
      (fun (m : Fin s → Fin N → Fin (k + N)) v => residueColour (chamberParity N (e v)) (m v)) ''
        ↑(Fintype.piFinset fun _ : Fin s =>
          univ.filter fun m : Fin N → Fin (k + N) => ∀ i j, i < j → m i < m j) := by
  ext α
  simp only [Set.mem_univ_pi, unitaryChamber_eq_image, Set.mem_image, Set.mem_ofPred_eq,
    Finset.mem_coe, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    choose m hm using h
    exact ⟨m, fun v => (hm v).1, funext fun v => (hm v).2⟩
  · rintro ⟨m, hm, rfl⟩ v
    exact ⟨m v, hm v, rfl⟩

/-- Different residues give different colourings. -/
theorem residueColour_pi_injective {s : ℕ} (d : Fin s → ℤ) : Function.Injective
    fun (m : Fin s → Fin N → Fin (k + N)) v => residueColour (d v) (m v) := fun _ _ h =>
  funext fun v => residueColour_injective _ (congrFun h v)

/-- There are finitely many colourings. -/
theorem finite_pi_unitaryChamber (N k : ℕ) {s : ℕ} (e : Fin s → ℤ) :
    (Set.univ.pi fun v => unitaryChamber N k (e v)).Finite := by
  rw [pi_unitaryChamber_eq_image]
  exact (Finset.finite_toSet _).image _

end FurtherTheory.UnitaryPlumbing

end
