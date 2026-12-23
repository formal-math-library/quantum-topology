/-
The square at the seam: the copies named by one label modulo the number of all copies, split.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SquareClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SquareChain

/-!
# The square at the seam

At the end of the bridge the labelled generators are pairs of a generator of the knot, a residue
and a copy.  Named by one label modulo the number of all copies they form the copies of the
complex of the knot.  When the second map at the first position counts only into the copy of the
label, from one bound on, and into that of the label moved by the step, below another, the second
map at the seam becomes split, and its two parts may be replaced by any counts that agree with its
entries there below the level, such as those of class maps on all multiplicities.

## Main results

* `KnotFloer.SurgeryFormula.IsNaturalitySquare.exists_seamSquare`: the split square.
-/

noncomputable section

open Function FloerAnalysis FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {X G₂ Q Q' G₀ : Type*} {n m : ℕ} {step : ℤ} {c : X → X → ℤ → ZMod 2}
  {d : Q → Q → ℤ → ZMod 2} {f : X → Q → ℤ → ZMod 2} {c₂ : G₂ → G₂ → ℤ → ZMod 2}
  {d' : Q' → Q' → ℤ → ZMod 2} {f' : G₂ → Q' → ℤ → ZMod 2} {g : X → G₂ → ℤ → ZMod 2}
  {k : Q → Q' → ℤ → ZMod 2} {H : X → Q' → ℤ → ZMod 2} {c₀ : G₀ → G₀ → ℤ → ZMod 2}

/-- **The square at the seam.**  A square below `n` whose map of the copies keeps the names and
whose source counts only into two copies of each label within the bounds becomes, in the names,
a square to the split map, with any counts that agree with the entries there. -/
theorem IsNaturalitySquare.exists_seamSquare [Finite Q] [Finite Q'] [Finite G₀] [NeZero m]
    (S : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} c d f c₂ d' f' g k H) (e : Q' ≃ G₀ × ZMod m)
    (hd' : ∀ p q j, d' p q j = copiesCoeff c₀ m (e p) (e q) j) (hk : IsHatBijective d d' k)
    {copy : Q → ZMod m} (hcopy : ∀ q q' j, k q q' j ≠ 0 → (e q').2 = copy q)
    {lab : X → ℤ} {lab' : G₂ → ℤ} (hstep : (step : ZMod m) ≠ 0) {M N : ℤ}
    (hc : ∀ x y, ∀ j < (n : ℤ), c x y j ≠ 0 → lab y = lab x)
    (hc₂ : ∀ x y, ∀ j < (n : ℤ), c₂ x y j ≠ 0 → lab' y = lab' x)
    (hg : ∀ x y, ∀ j < (n : ℤ), g x y j ≠ 0 → lab' y = lab x)
    (hf : ∀ x q, ∀ j < (n : ℤ), f x q j ≠ 0 →
      copy q = lab x ∧ M ≤ lab x ∨ copy q = (lab x : ZMod m) + step ∧ lab x < N)
    {ev eh : G₂ → G₀ → ℤ → ZMod 2}
    (hev : ∀ x y, ∀ j < (n : ℤ),
      ev x y j = if M ≤ lab' x then f' x (e.symm (y, (lab' x : ZMod m))) j else 0)
    (heh : ∀ x y, ∀ j < (n : ℤ),
      eh x y j = if lab' x < N then f' x (e.symm (y, ((lab' x + step : ℤ) : ZMod m))) j else 0) :
    ∃ Hs, IsNaturalitySquare {j : ℤ | j < (n : ℤ)} c d f c₂ (copiesCoeff c₀ m)
        (splitCoeff lab' ev eh m step) g (comapCoeff id e.symm k) Hs ∧
      IsHatBijective d (copiesCoeff c₀ m) (comapCoeff id e.symm k) := by
  have hcopies : comapCoeff e.symm e.symm d' = copiesCoeff c₀ m := funext₃ fun p q j => by
    simp [comapCoeff, hd']
  have S' := S.comap (ι := id) (κ := id) (ι' := id) (κ' := e.symm) injective_id injective_id
    injective_id e.symm.injective (fun _ y _ _ => ⟨y, rfl⟩) (fun _ y _ _ => ⟨y, rfl⟩)
    (fun _ y _ _ => ⟨y, rfl⟩) (fun _ y _ _ => ⟨y, rfl⟩) (fun _ y _ _ => ⟨e y, e.symm_apply_apply y⟩)
    (fun _ y _ _ => ⟨y, rfl⟩) (fun _ y _ _ => ⟨e y, e.symm_apply_apply y⟩)
    (fun _ y _ _ => ⟨e y, e.symm_apply_apply y⟩)
  rw [hcopies] at S'
  obtain ⟨Hs, S''⟩ := S'.exists_split (lab := lab) (lab' := lab') (copy := copy)
    (fun j hj i _ hi => lt_of_le_of_lt hi hj) hstep hc hc₂ hg
    (fun q p j _ hne => by simpa using hcopy q (e.symm p) j hne) hf
  refine ⟨Hs, S''.congr (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun x q j hj => ?_) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl), ?_⟩
  · simp only [splitCoeff, comapCoeff, hev x _ j hj, heh x _ j hj, id_eq]
  · rw [← hcopies]
    exact isHatBijective_comapCoeff injective_id e.symm.injective hk (fun _ y _ _ => ⟨y, rfl⟩)
      (fun _ y _ _ => ⟨e y, e.symm_apply_apply y⟩) (fun _ y _ _ => ⟨e y, e.symm_apply_apply y⟩)
      (fun _ y _ _ => ⟨y, rfl⟩) (fun _ y _ _ => ⟨e y, e.symm_apply_apply y⟩)
      (fun _ y _ _ => ⟨y, rfl⟩)

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
