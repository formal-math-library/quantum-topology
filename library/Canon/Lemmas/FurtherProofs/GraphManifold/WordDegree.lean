/-
The curves of a type D structure with a degree.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.WordMultiplicity

/-!
# Classes of words

Let a type D structure have a degree that the structure matrix keeps and that changes by constants
from a side to the opposite one.  Along a word of a homotopy equivalent structure the parts of one
degree are conjugate to those of the degrees shifted by these constants, and only finitely many
degrees occur.  So the shifts along a word add up to zero, which is a linear equation for its
numbers of letters, the same for all words.

## Main results

* `FurtherProofs.GraphManifold.letterSum_eq_zero`: the equation.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

open BorderedFloer BorderedFloer.CurveUniqueness BorderedFloer.CurveClassification
  BorderedFloer.TorusAlgebra

variable {G G' : Type*} [Fintype G] [Fintype G'] [DecidableEq G] [DecidableEq G'] {N : TypeD G}
  {W : TypeD G'} {Γ : Type*} [DecidableEq Γ]

omit [Fintype G'] [DecidableEq G] [DecidableEq G'] in
/-- The parts of all degrees add up to the whole. -/
theorem sum_lead_level (f : Matrix G G' torusSubalgebra) (σ : Fin 4 → G → Γ) (s : Fin 4)
    (v : G → ZMod 2) :
    ∑ γ ∈ Finset.univ.image (σ s), lead f s (level σ γ s v) = lead f s v := by
  funext z
  simp only [Finset.sum_apply, lead, level]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ a))]

omit [DecidableEq G] in
/-- Some degree occurs at an end. -/
theorem exists_endMatrix_ne_zero (B : Bands W) (σ : Fin 4 → G → Γ)
    {f : Matrix G G' torusSubalgebra} {g : Matrix G' G torusSubalgebra}
    {b : Matrix G' G' torusSubalgebra} (hgf : g * f = W.idMatrix + W.δ * b + b * W.δ) {e : B.End}
    (he : 0 < B.dim e.1) :
    ∃ γ, endMatrix B f g σ γ e ≠ 0 := by
  by_contra hall
  push Not at hall
  let i : Fin (B.dim e.1) := ⟨0, he⟩
  have hx := lead_eq_self_of_homotopic B.isStrictlyUpper b hgf (B.isOnSide_single e (Pi.single i 1))
  rw [lead_mul, ← sum_lead_level f σ] at hx
  have hp := congrFun (congrArg (fun v => B.part v e.1) hx) i
  beta_reduce at hp
  rw [B.part_single_self, Pi.single_eq_same, Bands.part, Finset.sum_apply] at hp
  refine one_ne_zero (α := ZMod 2) (hp.symm.trans (Finset.sum_eq_zero fun γ _ => ?_))
  have h := congrFun (part_mulVec_single (carriedMatrix f g σ γ (B.side e)) e (Pi.single i 1) e.1) i
  rw [carriedMatrix_mulVec] at h
  refine h.trans ?_
  have h0 := hall γ
  rw [endMatrix] at h0
  rw [h0, Matrix.zero_mulVec, Pi.zero_apply]

omit [DecidableEq G] in
/-- A degree that occurs at an end is one of a generator. -/
theorem mem_range_of_endMatrix_ne_zero (B : Bands W) {σ : Fin 4 → G → Γ}
    {f : Matrix G G' torusSubalgebra} {g : Matrix G' G torusSubalgebra} {e : B.End} {γ : Γ}
    (h : endMatrix B f g σ γ e ≠ 0) : γ ∈ Set.range (σ (B.side e)) := by
  by_contra hγ
  refine h (Matrix.ext fun i j => Finset.sum_eq_zero fun a _ => if_neg fun ha => hγ ⟨a, ha⟩)

/-- **The classes of the words.**  A degree that changes by `η` between opposite sides gives a
linear equation for the numbers of letters of each word. -/
theorem letterSum_eq_zero {σ : Fin 4 → G → ℚ} {η : Fin 4 → ℚ} (hσ : IsGraded N σ 0 η)
    (hη : ∀ k, η (k + 2) = -η k) {r : ℕ} {k rk : Fin r → ℕ} {w : ∀ c, Fin (k c + 1) → ZMod 4}
    (hw : ∀ c, IsReducedWord (w c)) (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2))
    (h : N.IsHomotopyEquivalent (wordTypeD w hw Φ)) {c : Fin r} (hc : 0 < rk c) :
    η 0 * letterSum (w c) 1 + η 1 * letterSum (w c) 2 = 0 := by
  let B := wordBands w hw Φ (wordTypeD w hw Φ) (fun _ => rfl) rfl
  obtain ⟨f, g, a, b, hf, hg, ha, hb, hdf, hdg, hfg, hgf⟩ := h
  let e : Fin (k c + 1) → B.End := fun i => (⟨c, i⟩, true)
  have hstep : ∀ i γ, endMatrix B f g σ γ (e i) ≠ 0 →
      endMatrix B f g σ (γ + η (outSide (w c (i + 1)))) (e (i + 1)) ≠ 0 := fun i γ hne h0 => by
    obtain ⟨T, hT⟩ := exists_endMatrix_link hσ hf hg hdf hdg (e i)
    have hlink : B.link (e i) = (⟨c, i + 1⟩, false) := rfl
    have hflip := endMatrix_flip hσ hg (f := f) (B.link (e i)) γ
    refine hne (Matrix.ext_of_mulVec_single fun j => T.injective ?_)
    rw [hT, add_zero, ← hflip, Matrix.zero_mulVec, map_zero]
    exact (congrArg (fun M => M.mulVec (T (Pi.single j 1))) h0).trans (Matrix.zero_mulVec _)
  -- the shift along the whole word
  set S := ∑ i, η (outSide (w c i)) with hSdef
  have hround : ∀ γ, endMatrix B f g σ γ (e 0) ≠ 0 → endMatrix B f g σ (γ + S) (e 0) ≠ 0 := by
    intro γ hne
    have key : ∀ (n : ℕ) (hn : n < k c + 1), endMatrix B f g σ
        (γ + ∑ j : Fin n, η (outSide (w c ⟨j + 1, by omega⟩))) (e ⟨n, hn⟩) ≠ 0 := by
      intro n hn
      induction n with
      | zero =>
        rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        exact hne
      | succ n ih =>
        have h1 : (⟨n, by omega⟩ : Fin (k c + 1)) + 1 = ⟨n + 1, hn⟩ :=
          Fin.ext (by rw [Fin.val_add_one_of_lt (by simpa [Fin.lt_def] using hn)])
        have h2 := hstep _ _ (ih (by omega))
        rw [h1] at h2
        rwa [Fin.sum_univ_castSucc, ← add_assoc]
    have h2 := hstep _ _ (key (k c) (Nat.lt_succ_self _))
    rw [show (⟨k c, Nat.lt_succ_self _⟩ : Fin (k c + 1)) + 1 = 0 from Fin.last_add_one _, add_assoc,
      add_comm (Finset.sum _ _)] at h2
    rwa [hSdef, Fin.sum_univ_succ]
  have hS : S = 0 := by
    by_contra hS
    obtain ⟨γ, hγ⟩ := exists_endMatrix_ne_zero B σ hgf (e := e 0) hc
    have hall : ∀ n : ℕ, γ + n * S ∈ Set.range (σ (B.side (e 0))) := fun n =>
      mem_range_of_endMatrix_ne_zero B (f := f) (g := g) (by
        induction n with
        | zero => simpa using hγ
        | succ n ih =>
          rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
          exact hround _ ih)
    refine (Set.infinite_of_injective_forall_mem (fun n n' h => ?_) hall) (Set.finite_range _)
    simpa [hS] using h
  have h₂ : η 2 = -η 0 := hη 0
  have h₃ : η 3 = -η 1 := hη 1
  have hd : ∀ d : ZMod 4, η (outSide d) =
      -(η 0 * (((if d = 1 then 1 else 0) - if d = 1 + 2 then 1 else 0 : ℤ) : ℚ) +
        η 1 * (((if d = 2 then 1 else 0) - if d = 2 + 2 then 1 else 0 : ℤ) : ℚ)) := fun d => by
    have key : ∀ d : ZMod 4, outSide d = 1 ∧ d = 2 + 2 ∨ outSide d = 2 ∧ d = 1 ∨
        outSide d = 3 ∧ d = 2 ∨ outSide d = 0 ∧ d = 1 + 2 := by decide
    rcases key d with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] <;>
      simp (decide := true) [h₂, h₃]
  simp only [hSdef, hd, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Int.cast_sum, neg_eq_zero] at hS
  exact hS

end FurtherProofs.GraphManifold
