/-
Numbers of solutions on bordisms all whose ends but two have generators of even degree.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ChainMap
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OneNeck

/-!
# Ends of even degree

If all ends of a bordism but one on each side have generators of even degree, then each choice of
generators at these ends gives a chain map between the other two ends.

## Main definition

* `FurtherProofs.Orbifold.Entries.frozen`: the matrix for a choice of generators.

## Main results

* `FurtherProofs.Orbifold.Entries.IsHomotopic.exists_frozen`: homotopic numbers.
* `FurtherProofs.Orbifold.Bordism.IsCount.differential_mul_frozen`: chain maps.
-/

open Function Finset

noncomputable section

namespace FurtherProofs.Orbifold

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {N : ι → FloerSlice} {N' : κ → FloerSlice} {i : ι} {k : κ} {r : ι → ℕ} {r' : κ → ℕ}

/-- A slice whose generators have even degree has no differential. -/
theorem FloerSlice.IsEven.differential_eq_zero {J : FloerSlice} (hJ : J.IsEven) :
    J.differential = 0 := by
  ext s t
  by_contra h
  have h1 := FloerSlice.degree_of_differential_ne_zero h
  rw [hJ, hJ] at h1
  exact absurd h1 (by decide)

private theorem signedSum_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {i : ι} {T : ∀ i, Matrix (S i) (S i) ℤ} {d : ∀ i, S i → ZMod 2}
    (h : ∀ j ≠ i, ∀ s, d j s = 0) (hT : ∀ j ≠ i, T j = 0) (r : ι → ℕ) (f : (∀ i, S i) → ℤ)
    (x : ∀ i, S i) : signedSum T f x r d = ∑ s, T i (x i) s * f (update x i s) := by
  rw [signedSum, sum_eq_single i (fun j _ hj => by simp [hT j hj]) (by simp)]
  have h1 : ∑ j with r i < r j, d j (x j) = 0 :=
    sum_eq_zero fun j hj => h j (fun hji => by simp [hji] at hj) _
  rw [h1, degreeSign, if_pos rfl, one_mul]

namespace Entries

/-- The matrix of the numbers with fixed generators at all ends but one on each side. -/
def frozen (c : Entries N N') (f : (N i).Generator → ∀ j, (N j).Generator)
    (g : (N' k).Generator → ∀ j, (N' j).Generator) :
    Matrix (N i).Generator (N' k).Generator ℤ := .of fun x y => c (f x) (g y)

variable {f : (N i).Generator → ∀ j, (N j).Generator}
  {g : (N' k).Generator → ∀ j, (N' j).Generator}

omit [Fintype κ] [DecidableEq κ] in
theorem frozen_differentialRight (h : ∀ j ≠ i, (N j).IsEven) (hf : ∀ x s, update (f x) i s = f s)
    (c : Entries N N') :
    (c.differentialRight r).frozen f g = (N i).differential * c.frozen f g := by
  ext x y
  have h1 : f x i = x := by
    rw [← hf x x, update_self]
  refine (signedSum_eq h (fun j hj => (h j hj).differential_eq_zero) r (fun x => c x (g y))
    (f x)).trans ?_
  simp only [h1, hf]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem frozen_differentialLeft (h : ∀ j ≠ k, (N' j).IsEven) (hg : ∀ x s, update (g x) k s = g s)
    (c : Entries N N') :
    (c.differentialLeft r').frozen f g = c.frozen f g * (N' k).differential := by
  ext x y
  have h1 : g y k = y := by
    rw [← hg y y, update_self]
  refine (signedSum_eq h (fun j hj => ?_) r' (c (f x)) (g y)).trans ?_
  · rw [(h j hj).differential_eq_zero, Matrix.transpose_zero]
  · simp only [h1, hg]
    exact sum_congr rfl fun s _ => mul_comm _ _

/-- **Homotopic numbers**, if all ends but one on each side have generators of even degree. -/
theorem IsHomotopic.exists_frozen {c c' : Entries N N'} (hc : IsHomotopic r r' c c')
    (h : ∀ j ≠ i, (N j).IsEven) (h' : ∀ j ≠ k, (N' j).IsEven) :
    ∃ e : ℤˣ, ∀ (f : (N i).Generator → ∀ j, (N j).Generator)
      (g : (N' k).Generator → ∀ j, (N' j).Generator), (∀ x s, update (f x) i s = f s) →
        (∀ x s, update (g x) k s = g s) → ∃ b : Matrix (N i).Generator (N' k).Generator ℤ,
          c'.frozen f g - e • c.frozen f g =
            (N i).differential * b + b * (N' k).differential := by
  obtain ⟨e, b, hb⟩ := hc
  refine ⟨e, fun f g hf hg => ⟨b.frozen f g, ?_⟩⟩
  rw [← frozen_differentialRight h hf (r := r), ← frozen_differentialLeft h' hg (r' := r')]
  ext x y
  exact (congrFun₂ hb (f x) (g y)).symm

/-- Homotopic numbers are the same up to sign, if all ends have generators of even degree. -/
theorem IsHomotopic.exists_eq_smul {c c' : Entries N N'} (h : IsHomotopic r r' c c')
    (hN : ∀ i, (N i).IsEven) (hN' : ∀ k, (N' k).IsEven) : ∃ e : ℤˣ, c' = e • c := by
  obtain ⟨e, b, hb⟩ := h
  refine ⟨e, sub_eq_zero.1 (hb.symm.trans ?_)⟩
  funext x y
  show signedSum _ _ _ _ _ + signedSum _ _ _ _ _ = 0
  simp [signedSum, (hN _).differential_eq_zero, (hN' _).differential_eq_zero]

end Entries

/-- The numbers with fixed generators at the ends of even degree commute with the differentials. -/
theorem Bordism.IsCount.differential_mul_frozen {X : Bordism N N'} {c : Entries N N'}
    (hc : IsCount X r r' c) (h : ∀ j ≠ i, (N j).IsEven) (h' : ∀ j ≠ k, (N' j).IsEven)
    {f : (N i).Generator → ∀ j, (N j).Generator} {g : (N' k).Generator → ∀ j, (N' j).Generator}
    (hf : ∀ x s, update (f x) i s = f s) (hg : ∀ x s, update (g x) k s = g s) :
    (N i).differential * c.frozen f g = c.frozen f g * (N' k).differential := by
  rw [← Entries.frozen_differentialRight h hf (r := r), hc.differentialRight_eq,
    Entries.frozen_differentialLeft h' hg]

end FurtherProofs.Orbifold
