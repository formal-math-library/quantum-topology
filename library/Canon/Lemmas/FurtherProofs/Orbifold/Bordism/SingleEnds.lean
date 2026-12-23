/-
Matrices of maps between the chains of two closed three-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Numbers

/-!
# Bordisms with one end on each side

The numbers of solutions on a bordism with one incoming and one outgoing end are a matrix.  The
differentials of the chains at the ends are the products with their matrices.

## Main definition

* `FurtherProofs.Orbifold.Entries.toMatrix`: the matrix.

## Main results

* `FurtherProofs.Orbifold.Entries.toMatrix_differentialRight`,
  `FurtherProofs.Orbifold.Entries.toMatrix_differentialLeft`: the differentials.
* `FurtherProofs.Orbifold.Entries.IsHomotopic.exists_toMatrix_eq`: homotopic maps.
-/

open Function

noncomputable section

namespace FurtherProofs.Orbifold.Entries

variable {ι κ : Type} [Unique ι] [Unique κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The matrix of a map between the chains at single ends. -/
def toMatrix (c : Entries N N') : Matrix (N default).Generator (N' default).Generator ℤ :=
  .of fun s t => c (uniqueElim s) (uniqueElim t)

/-- Maps which act on the one factor there is have no signs. -/
private theorem signedSum_uniqueElim [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (T : ∀ i, Matrix (S i) (S i) ℤ) (f : (∀ i, S i) → ℤ) (s : S default)
    (r : ι → ℕ) (d : ∀ i, S i → ZMod 2) :
    signedSum T f (uniqueElim s) r d = ∑ t, T default s t * f (uniqueElim t) := by
  have h1 (t : S default) : update (uniqueElim s) default t = uniqueElim t := funext fun i => by
    obtain rfl := Unique.eq_default i
    rw [update_self, uniqueElim_default]
  have h2 : ∑ j with r default < r j, d j (uniqueElim s j) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      obtain rfl := Unique.eq_default j
      exact absurd (Finset.mem_filter.1 hj).2 (lt_irrefl _)
  rw [signedSum, Fintype.sum_unique, h2, degreeSign, if_pos rfl, one_mul]
  simp only [h1, uniqueElim_default]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {r : ι → ℕ} {r' : κ → ℕ}

omit [Fintype κ] [DecidableEq κ] in
theorem toMatrix_differentialRight (c : Entries N N') :
    (c.differentialRight r).toMatrix = (N default).differential * c.toMatrix :=
  Matrix.ext fun s t => signedSum_uniqueElim (fun i => (N i).differential)
    (fun x => c x (uniqueElim t)) s r _

omit [Fintype ι] [DecidableEq ι] in
theorem toMatrix_differentialLeft (c : Entries N N') :
    (c.differentialLeft r').toMatrix = c.toMatrix * (N' default).differential :=
  Matrix.ext fun s t => (signedSum_uniqueElim (fun k => (N' k).differential.transpose)
    (c (uniqueElim s)) t r' _).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- **Homotopic maps** between the chains at single ends. -/
theorem IsHomotopic.exists_toMatrix_eq {c c' : Entries N N'} (h : IsHomotopic r r' c c') :
    ∃ (e : ℤˣ) (H : Matrix (N default).Generator (N' default).Generator ℤ), c'.toMatrix =
      (e : ℤ) • c.toMatrix + ((N default).differential * H + H * (N' default).differential) := by
  obtain ⟨e, H, hH⟩ := h
  refine ⟨e, H.toMatrix, ?_⟩
  rw [← toMatrix_differentialRight (r := r), ← toMatrix_differentialLeft (r' := r')]
  exact Matrix.ext fun s t => eq_add_of_sub_eq' (congrFun₂ hH _ _).symm

end FurtherProofs.Orbifold.Entries
