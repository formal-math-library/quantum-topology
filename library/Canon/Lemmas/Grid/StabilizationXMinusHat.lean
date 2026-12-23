/-
A stabilization next to an `X` does not change the minus and hat homology of a marked grid
diagram.
-/
import Canon.Lemmas.Grid.MinusHatEquivCore
import Canon.Lemmas.Grid.SignRestriction
import Canon.Lemmas.Grid.SignedStabilizationInstances
import Canon.Lemmas.Grid.StabilizationLabelledDegree
import Canon.Lemmas.Grid.SymmetryMinusHat

/-!
# Stabilization next to an `X`: the minus and hat homology

Let `G'` arise from `G` by a stabilization next to an `X` (`Grid.Diagram.StabX`), with new column
`p`, so that the column `c` of `G` is the column `p.succAbove c` of `G'`.

## Main results

* `Grid.Diagram.StabX.minusHatEquiv`: for signs of `G` that are the restriction of the signs of
  `G'` along the insertion of the centre of the block (`Grid.IsSignRestriction`), the inclusion
  of the chains of `G` among those of `G'`, followed in the first pattern of the block by the
  signed count of the rectangles through the `X` of the new column, satisfies the hypotheses of
  the core lemma `Grid.Diagram.minusHatEquiv_of_quasiIso`.
* `Grid.Diagram.minusHatEquiv_of_stabilizationX`: the same conclusion for all signs that can
  serve, from the conditions of a stabilization (`Grid.Diagram.IsStabilization`) in which the new
  column stands next to the column of the `X` of the split row, spelled out.
-/

namespace Grid

namespace Diagram

open MonomialGenerators

variable {n l : ℕ} {k : Type*} [CommRing k] {G : Diagram n} {G' : Diagram (n + 1)}
  {j : Fin n} {p rO rX : Fin (n + 1)}

/-- The conditions of a stabilization (`Grid.Diagram.IsStabilization`) in which the new column
stands next to the column of the `X` of the split row, for given rows and a given new column, make
up a stabilization `Grid.Diagram.StabX`. -/
theorem StabX.of_exists_column
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc))
    (hc : ∃ c : Fin n, G.X c = j ∧
      ((p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p))
    (hO : ∀ i : Fin n, G'.O (p.succAbove i) = splitRow j rO (G.O i))
    (hX : ∀ i : Fin n, G'.X (p.succAbove i) = splitRow j rX (G.X i))
    (hOp : G'.O p = rX) (hXp : G'.X p = rO) : G.StabX G' j p rO rX := by
  obtain ⟨c, hc, hp⟩ := hc
  refine ⟨hr, ?_, hO, hX, hOp, hXp⟩
  have hc' : G.X.symm j = c := by rw [← hc, Equiv.symm_apply_apply]
  rw [hc']
  rcases lt_or_ge c.castSucc p with h | h
  · right
    rw [Fin.succAbove_of_castSucc_lt p c h] at hp
    rw [Fin.lt_def, Fin.val_castSucc] at h
    refine Fin.ext ?_
    rw [Fin.val_castSucc] at hp
    rw [Fin.val_succ]
    omega
  · left
    rw [Fin.succAbove_of_le_castSucc p c h] at hp
    rw [Fin.le_def, Fin.val_castSucc] at h
    refine Fin.ext ?_
    rw [Fin.val_succ] at hp
    rw [Fin.val_castSucc]
    omega

/-- A stabilization next to an `X` does not change the minus and hat homology, for signs of the
original diagram that are the restriction of the signs of the stabilized diagram: the column `c`
of `G` is the column `p.succAbove c` of `G'`. -/
theorem StabX.minusHatEquiv (h : G.StabX G' j p rO rX) {m : Fin l → Fin n}
    (hm : Function.Injective m) (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (p.succAbove c)) = e (G.comp c))
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S')
    (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S') :
    G.MinusHatEquiv k G' m (p.succAbove ∘ m) e e' S S' := by
  have hm' : Function.Injective (p.succAbove ∘ m) := Fin.succAbove_right_injective.comp hm
  rcases h.blockOne_or_blockTwo with hB | hB
  · have hA := h.signedStabOne hB hS' hSS'
    refine minusHatEquiv_of_quasiIso hm hm' e e' hS hS'
      (G'.signedCountOpThrough k S' p 0 ∘ₗ stabEmbed k p (G.X.symm j) j) (Or.inr ?_) ?_ ?_ ?_ ?_
    · refine LinearMap.ext fun c => ?_
      simp only [blockedBoundary_eq_signedCountOp, LinearMap.comp_apply, LinearMap.neg_apply]
      rw [hA.phi_comm c, neg_neg]
    · intro i
      refine LinearMap.ext fun z => ?_
      have hU := congrArg (fun f => f (stabEmbed k p (G.X.symm j) j z))
        (G'.mulVar_comp_signedCountOpThrough (k := k) S' p 0 (p.succAbove (m i)))
      simp only [LinearMap.comp_apply] at hU
      simp only [LinearMap.comp_apply, Function.comp_apply]
      rw [stabEmbed_mulVar, hU]
    · intro d s c hc
      have h1 := h.stabEmbed_mem_piece_of_blockOne_of_comp (k := k) hB
        (a := fun c => s (e c)) (a' := fun c => s (e' c)) (fun i => congrArg s (hee' i)) d c hc
      have h2 := G'.signedCountOpThrough_mem_piece (k := k) S' p 0 _ _ h1
      have hdeg : ((d, fun c => s (e' c)) + (-1, -Pi.single (G'.comp p) 1) +
          (1, fun comp => -∑ i ∈ G'.columns comp, (((0 : Fin (n + 1) → ℤ) i : ℤ) : ℚ)) +
          (0, Pi.single (G'.comp p) 1) : ℤ × (G'.Component → ℚ)) =
          (d, fun c => s (e' c)) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add]
          ring
        · funext comp
          simp only [Prod.snd_add, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Int.cast_zero,
            Finset.sum_const_zero, neg_zero, add_zero]
          ring
      rw [piece_congr hdeg] at h2
      exact h2
    · intro c _ hc
      simp only [blockedBoundary_eq_signedCountOp] at hc ⊢
      exact hA.phi_injective c hc
    · intro c' hc'
      simp only [blockedBoundary_eq_signedCountOp] at hc' ⊢
      exact hA.phi_surjective c' hc'
  · have hA := h.signedStabTwo hB hS' hSS'
    refine minusHatEquiv_of_quasiIso hm hm' e e' hS hS' (stabEmbed k p (G.X.symm j) j)
      (Or.inl ?_) ?_ ?_ ?_ ?_
    · refine LinearMap.ext fun c => ?_
      simp only [blockedBoundary_eq_signedCountOp, LinearMap.comp_apply]
      rw [hA.phi_comm c]
    · intro i
      refine LinearMap.ext fun z => ?_
      simp only [LinearMap.comp_apply, Function.comp_apply]
      rw [stabEmbed_mulVar]
    · intro d s c hc
      exact h.stabEmbed_mem_gradedPiece_of_blockTwo_of_comp (k := k) hB
        (a := fun c => s (e c)) (a' := fun c => s (e' c)) (fun i => congrArg s (hee' i)) d c hc
    · intro c _ hc
      simp only [blockedBoundary_eq_signedCountOp] at hc ⊢
      exact hA.phi_injective c hc
    · intro c' hc'
      simp only [blockedBoundary_eq_signedCountOp] at hc' ⊢
      exact hA.phi_surjective c' hc'

/-- **Stabilization next to an `X`**: the column `c` of `G` is the column `p.succAbove c` of
`G'`, where `p` is the new column. -/
theorem minusHatEquiv_of_stabilizationX
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc))
    (hc : ∃ c : Fin n, G.X c = j ∧
      ((p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p))
    (hO : ∀ i : Fin n, G'.O (p.succAbove i) = splitRow j rO (G.O i))
    (hX : ∀ i : Fin n, G'.X (p.succAbove i) = splitRow j rX (G.X i))
    (hOp : G'.O p = rX) (hXp : G'.X p = rO)
    {m : Fin l → Fin n} (hm : Function.Injective m)
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (p.succAbove c)) = e (G.comp c))
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    G.MinusHatEquiv k G' m (p.succAbove ∘ m) e e' S S' := by
  have h : G.StabX G' j p rO rX := StabX.of_exists_column hr hc hO hX hOp hXp
  obtain ⟨T, T', hTT'⟩ := exists_signAssignment_isSignRestriction n (G.X.symm j).succ j.succ
  exact ((G.minusHatEquiv_of_isSignFunction m e hS (T.isSignFunction k)).trans
    (h.minusHatEquiv hm e e' hee' (T.isSignFunction k) (T'.isSignFunction k) hTT')).trans
    (G'.minusHatEquiv_of_isSignFunction (p.succAbove ∘ m) e' (T'.isSignFunction k) hS')

end Diagram

end Grid
