/-
Matrices of maps between tensor products of chains, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice

/-!
# Numbers of bordisms over orbifolds

The numbers of solutions on a bordism are the matrix of a map between the tensor products of the
chains at its ends.  The signs depend on the order of the ends: a map of odd degree which acts on
one factor changes its sign with the degrees of the later factors.

## Main definitions

* `FurtherProofs.Orbifold.signedSum r d T f`: the sum of maps of odd degree which act on one
  factor each.
* `FurtherProofs.Orbifold.Entries N N'`: the matrices.
* `FurtherProofs.Orbifold.Entries.boundary r r'`: the matrix `d h + h d` of a map `h`.
* `FurtherProofs.Orbifold.Entries.IsHomotopic r r' c c'`: the matrix `c'` is homotopic to `c`
  or to `-c`.
-/

open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

section Sums

variable {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, Fintype (S i)]

/-- The number `(-1) ^ p`. -/
def degreeSign (p : ZMod 2) : ℤ := if p = 0 then 1 else -1

/-- The sum of the maps `T i` of odd degree, which act on one factor each.  The degrees are `d`, and
`r` is the order of the factors. -/
def signedSum [DecidableEq ι] (T : ∀ i, Matrix (S i) (S i) ℤ) (f : (∀ i, S i) → ℤ) (x : ∀ i, S i)
    (r : ι → ℕ) (d : ∀ i, S i → ZMod 2) : ℤ :=
  ∑ i, degreeSign (∑ j with r i < r j, d j (x j)) * ∑ s, T i (x i) s * f (update x i s)

end Sums

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The degrees of the generators. -/
def degrees (x : ∀ i, (N i).Generator) (i : ι) : ZMod 2 := (N i).degree (x i)

/-- The matrices of the maps from the tensor product of the chains of `N` to that of `N'`. -/
abbrev Entries (N : ι → FloerSlice) (N' : κ → FloerSlice) : Type :=
  (∀ i, (N i).Generator) → (∀ k, (N' k).Generator) → ℤ

namespace Entries

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (r : ι → ℕ) (r' : κ → ℕ)

/-- The map after the differential. -/
def differentialRight (c : Entries N N') : Entries N N' := fun x y =>
  signedSum (fun i => (N i).differential) (fun x => c x y) x r fun i => (N i).degree

/-- The differential after the map. -/
def differentialLeft (c : Entries N N') : Entries N N' := fun x y =>
  signedSum (fun k => (N' k).differential.transpose) (c x) y r' fun k => (N' k).degree

/-- The matrix `d h + h d` of a map `h`. -/
def boundary : Entries N N' →+ Entries N N' where
  toFun h := h.differentialRight r + h.differentialLeft r'
  map_zero' := by
    funext x y
    simp [differentialRight, differentialLeft, signedSum]
  map_add' h h' := by
    funext x y
    simp only [differentialRight, differentialLeft, signedSum, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring

/-- The matrix `c'` is homotopic to `c` or to `-c`. -/
def IsHomotopic (c c' : Entries N N') : Prop := ∃ e : ℤˣ, c' - e • c ∈ (boundary r r').range

variable {r r'} {c c' c'' : Entries N N'}

theorem IsHomotopic.trans (h : IsHomotopic r r' c c') (h' : IsHomotopic r r' c' c'') :
    IsHomotopic r r' c c'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e' * e, ?_⟩
  have h1 := add_mem he' (zsmul_mem he e')
  rwa [← Units.smul_def, smul_sub, smul_smul, sub_add_sub_cancel] at h1

end Entries

end FurtherProofs.Orbifold
