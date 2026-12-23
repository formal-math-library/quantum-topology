/-
The chain map of the cyclic closed third move is a homotopy equivalence.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveNormalForm
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveSimplification
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CyclicMoveBack
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CyclicMoveCylinders
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.EntryEquivalence

/-!
# The cyclic closed third move backwards

Over the Gaussian integers at `ω = i` the chain map of the cyclic closed third move is a homotopy
equivalence, so the move has a map in the other direction too.

## Main results

* `ClarkMorrisonWalker.CyclicClosure.exists_homotopyEquiv_moveMap`.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram Diagram.PD

set_option synthInstance.maxSize 32768

/-- The contraction of the second side. -/
def contractBack {R : Type} [CommRing R] {ω : Rˣ}
    (k : stateObject R ω frame₁ circ₁ ⟶ stateObject R ω frame₁ low₁)
    (l : stateObject R ω frame₁ high₁ ⟶ stateObject R ω frame₁ circ₁) :
    ∀ i j : Fin 8, stateObject R ω frame₁ (num₁ i) ⟶ stateObject R ω frame₁ (num₁ j)
  | 1, 0 => k
  | 2, 1 => l
  | _, _ => 0

/-- **The chain map of the cyclic closed third move is a homotopy equivalence**, over the Gaussian
integers at `ω = i`. -/
theorem exists_homotopyEquiv_moveMap :
    ∃ e : HomotopyEquiv (recordComplex GaussianInt gaussianI frame₀)
      (recordComplex GaussianInt gaussianI frame₁), e.hom = moveMap gaussianI_sq := by
  obtain ⟨k, l, hk, hl, hc, hsplit⟩ := exists_split_circ₁
  let H : ∀ a b, stateObject GaussianInt gaussianI frame₁ a ⟶ stateObject _ _ frame₁ b :=
    spread (X := stateObject _ _ frame₁) (Y := stateObject _ _ frame₁) num₁ num₁ (contractBack k l)
  have hH : ∀ i j, H (num₁ i) (num₁ j) = contractBack k l i j := fun i j =>
    spread_apply (X := stateObject _ _ frame₁) (Y := stateObject _ _ frame₁) num₁_bijective.1
      num₁_bijective.1 _ i j
  have hz : ∀ i j : Fin 8, (i, j) ≠ (1, 0) → (i, j) ≠ (2, 1) → contractBack k l i j = 0 := by
    intro i j h₁ h₂
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl h₁ | exact absurd rfl h₂
  obtain ⟨ψ, ⟨hψ⟩, hψe⟩ := exists_hom_homotopic_id H fun a b hab => by
    obtain ⟨i, rfl⟩ := num₁_bijective.2 a
    obtain ⟨j, rfl⟩ := num₁_bijective.2 b
    rw [hH]
    refine hz i j ?_ ?_
    · rintro ⟨⟩
      exact hab (by decide +kernel)
    · rintro ⟨⟩
      exact hab (by decide +kernel)
  obtain ⟨ρ, ⟨hρ⟩, hρe⟩ := exists_simplification (R := GaussianInt) (ω := gaussianI)
  have sums : ∀ i j,
      (∑ t, frame₁.toCode.1.edgeMap frame₁.toCode.2 GaussianInt gaussianI (num₁ i) t ≫
        H t (num₁ j) + ∑ t, H (num₁ i) t ≫
          frame₁.toCode.1.edgeMap frame₁.toCode.2 GaussianInt gaussianI t (num₁ j)) =
      ∑ t, diff₁ i t ≫ contractBack k l t j + ∑ t, contractBack k l i t ≫ diff₁ t j := fun i j =>
    congrArg₂ (· + ·)
      ((sum_numbered num₁_bijective _).trans (Finset.sum_congr rfl fun t _ =>
        congrArg₂ (· ≫ ·) (edgeMap₁ i t) (hH t j)))
      ((sum_numbered num₁_bijective _).trans (Finset.sum_congr rfl fun t _ =>
        congrArg₂ (· ≫ ·) (hH i t) (edgeMap₁ t j)))
  have e01 : diff₁ 0 1 = (sad₁ low₁ circ₁ : stateObject GaussianInt gaussianI frame₁ low₁ ⟶ _) :=
    one_smul GaussianInt _
  have e12 : diff₁ 1 2 = (sad₁ circ₁ high₁ : stateObject GaussianInt gaussianI frame₁ circ₁ ⟶ _) :=
    one_smul GaussianInt _
  have : IsIso (moveEntry 3 3 : stateObject GaussianInt gaussianI frame₀ (num₀ 3) ⟶ _) :=
    isIso_unit_smul (-1) homS
  have : IsIso (moveEntry 4 4 : stateObject GaussianInt gaussianI frame₀ (num₀ 4) ⟶ _) :=
    isIso_unit_smul (-1) homP
  have : IsIso (moveEntry 5 6 : stateObject GaussianInt gaussianI frame₀ (num₀ 5) ⟶ _) :=
    isIso_unit_smul (-1) homU
  have : IsIso (moveEntry 6 5 : stateObject GaussianInt gaussianI frame₀ (num₀ 6) ⟶ _) :=
    isIso_unit_smul 1 homV
  have : IsIso (moveEntry 7 7 : stateObject GaussianInt gaussianI frame₀ (num₀ 7) ⟶ _) :=
    isIso_unit_smul (-1) homT
  obtain ⟨B, hB, hBf, hfB, hfB'⟩ := exists_back (X := fun i => stateObject GaussianInt gaussianI
      frame₀ (num₀ i)) (Y := fun i => stateObject GaussianInt gaussianI frame₁ (num₁ i))
    diff₁ (contractBack k l) (fun i j => chainEntry ψ (num₁ i) (num₁ j)) moveEntry
    (fun i j h => by rw [diff₁, h, if_neg Bool.false_ne_true]) hz
    (fun i => (hψe _ _).trans (congrArg₂ (· - ·) (chainEntry_id_self _) (sums i i)))
    (fun i j h => (hψe _ _).trans ((congrArg₂ (· - ·)
      (chainEntry_id_of_ne fun e => h (num₁_bijective.1 e)) (sums i j)).trans (zero_sub _)))
    (fun i j => moveEntry_eq_zero) (by rw [e01]; exact hk) (by rw [e12]; exact hl)
    ((congrArg (· ≫ k) (one_smul GaussianInt homC)).trans hc)
    (smul_path_add_eq_zero (square_SH.trans (one_smul _ _).symm) (by simp [edgeSign, negEdges]))
    (smul_path_add_eq_zero (((sad₁_comp low₁ (crossingNo₁ 1) (crossingNo₁ 0) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (sad₁_comp low₁ (crossingNo₁ 0)
        (crossingNo₁ 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm).trans
          (one_smul _ _).symm) (by simp [edgeSign, negEdges]))
    (fun s' h h' => by rw [e12] at h ⊢; exact hsplit s' h h')
  obtain ⟨χ, h₁, h₂, h₃⟩ := exists_matrix_inverse (fun u : Fin 8 => 3 ≤ u.val) moveEntry
    simplifyEntry includeEntry (fun i j => chainEntry ψ (num₁ i) (num₁ j)) B hB
    (simplifyEntry_through gaussianI_sq) (include_simplifyEntry gaussianI_sq) include_comp_move
    hBf hfB hfB'
  let χ' : ∀ b a, stateObject GaussianInt gaussianI frame₁ b ⟶ stateObject _ _ frame₀ a :=
    spread (X := stateObject _ _ frame₁) (Y := stateObject _ _ frame₀) num₁ num₀ χ
  have hχ : ∀ j i, χ' (num₁ j) (num₀ i) = χ j i := fun j i =>
    spread_apply (X := stateObject _ _ frame₁) (Y := stateObject _ _ frame₀) num₁_bijective.1
      num₀_bijective.1 _ j i
  have hf : ∀ i j, chainEntry (moveMap gaussianI_sq) (num₀ i) (num₁ j) = moveEntry i j := fun i j =>
    (chainEntry_moveMap _ _ _).trans (entry_num i j)
  have hρ' : ∀ i j, chainEntry ρ (num₀ i) (num₀ j) = simplifyEntry i j := fun i j =>
    (hρe _ _).trans (simplifyMatrix_num i j)
  refine exists_homotopyEquiv_of_entries (moveMap gaussianI_sq) hρ hψ χ' (fun b b' => ?_)
    (fun a a' => ?_) fun b a => ?_
  · obtain ⟨j, rfl⟩ := num₁_bijective.2 b
    obtain ⟨k, rfl⟩ := num₁_bijective.2 b'
    exact (sum_numbered num₀_bijective _).trans ((Finset.sum_congr rfl fun i _ =>
      congrArg₂ (· ≫ ·) (hχ j i) (hf i k)).trans (h₁ j k))
  · obtain ⟨i, rfl⟩ := num₀_bijective.2 a
    obtain ⟨k, rfl⟩ := num₀_bijective.2 a'
    exact (sum_numbered num₀_bijective _).trans ((Finset.sum_congr rfl fun t _ =>
      congrArg₂ (· ≫ ·) (hρ' i t) ((sum_numbered num₁_bijective _).trans (Finset.sum_congr rfl
        fun j _ => congrArg₂ (· ≫ ·) (hf t j) (hχ j k)))).trans ((h₂ i k).trans (hρ' i k).symm))
  · obtain ⟨j, rfl⟩ := num₁_bijective.2 b
    obtain ⟨k, rfl⟩ := num₀_bijective.2 a
    exact (sum_numbered num₀_bijective _).trans ((Finset.sum_congr rfl fun t _ =>
      congrArg₂ (· ≫ ·) (hχ j t) (hρ' t k)).trans ((h₃ j k).trans (hχ j k).symm))

end ClarkMorrisonWalker.CyclicClosure
