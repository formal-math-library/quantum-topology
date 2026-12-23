/-
The relations of categorified gl_m in foams.
-/
import Canon.Lemmas.FoamCategories.Bending.BentInverses
import Canon.Lemmas.FoamCategories.Bending.SigmaLift
import Canon.Lemmas.FoamCategories.Bending.SquareEdges
import Canon.Lemmas.FoamCategories.Bending.TopCap
import Canon.Lemmas.FoamCategories.Bending.TopCup

/-!
# Inverses of the bent squares and the relations of `gl_m` in foams

The bent crossing, caps and cups lift the elements of the squares into thin ladders, so the bent
squares have the inverses asked for by Rouquier's presentation and the foams of the diagrams of
categorified `gl_m` keep its relations.

* `FoamCat.exists_isBentInverse`: the inverse where both squares are present.
* `FoamCat.exists_capDuals`, `FoamCat.exists_cupDuals`: the duals where one upright is full.
* `FoamCat.respectsRelations`: the relations in foams.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ} {A B : ℕ}

/-- The bent crossing is a foam. -/
theorem bentSigma_mem (hA : A + 2 ≤ n) (hB : B + 2 ≤ n) :
    bentSigma k L A B R ∈ foamCells k n (bentLabels L A B R)
      (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) := by
  have hE := wordAct_eRung (n := n) L A (B + 1) 1 R (by omega)
  have hF := wordAct_fRung (n := n) L A (B + 1) 1 R (by omega)
  rw [bentSigma]
  refine mul_mem_cells (mul_mem_cells
    (whisk_mem _ _ (o' := bentLabels L A B R)
      (cupFEFoam_mem L (A + 1) B R (by omega) (by omega)) ?_ rfl rfl)
    (whisk_mem _ _ (crossSameFoam_mem L A B R hA)
      (by simpa [bentLabels, Nat.add_comm 1 (B + 1)] using hF) ?_
      rfl))
    (whisk_mem _ [] (capEFFoam_mem L A (B + 1) R (by omega) (by omega)) rfl ?_ (by simp))
  · rw [wordAct_append, hF, hE]
  · simp [eeWeb, Nat.add_comm 1 B]
  · simp [eeWeb, Nat.add_comm 1 B]

/-- The dotted caps are foams. -/
theorem bentCap_mem (hA : A + 1 ≤ n) (hB : B + 2 ≤ n) (l : ℕ) :
    bentCap k L A (B + 1) R l ∈ foamCells k n (bentLabels L A B R)
      (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1) [] := by
  have hF := wordAct_fRung (n := n) L A (B + 1) 1 R (by omega)
  rw [bentCap]
  exact mul_mem_cells (pow_mem_cells (whisk_mem [] _ (dotFoam_mem (k := k) (n := n) L A (B + 1) R)
    (by simpa [bentLabels, Nat.add_comm 1 (B + 1)] using hF) (by simp) (by simp)) l)
    (capEFFoam_mem L A (B + 1) R hA (by omega))

/-- The dotted cups are foams. -/
theorem bentCup_mem (hA : A + 2 ≤ n) (hB : B + 1 ≤ n) (l : ℕ) :
    bentCup k L (A + 1) B R l ∈ foamCells k n (bentLabels L A B R) []
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) := by
  rw [bentCup]
  exact mul_mem_cells (cupFEFoam_mem L (A + 1) B R (by omega) hB)
    (pow_mem_cells (whisk_mem _ [] (dotFoam_mem (k := k) (n := n) L (A + 1) B R) rfl (by simp)
      (by simp)) l)

section Lifts

variable [IsDomain k] {Γ : Quiver.{0} (Fin 2)} [Fintype (WordOf (bentLetters A B))]
  {hR : ThinRelationsHold k n L R (orientedDatum (k := k) Γ)}

/-- The cup into `E F` lifts its word. -/
theorem lifts_topCup (hA : A + 1 ≤ n) (hB : B + 2 ≤ n)
    (hm : cupEFFoam k L A (B + 1) R ∈ foamCells k n (bentLabels L A B R) []
      (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)) :
    Lifts (thinModel (bentBase A B) hR _).action
      (intoWord (bentBase A B) hR (weightBent A B) (W := ⟨[]⟩)
        (WebsFrom.hom (bentWeightIn k L A B R)
          (mem_thinCells (bentWeightIn_mem hA (by omega)) (thinWord_weightBent hA (by omega)))))
      (intoWord (bentBase A B) hR (splitBent A B)
        (W := ⟨eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1⟩)
        (WebsFrom.hom (bentSplitIn k L A B R)
          (mem_thinCells (bentSplitIn_mem hA hB) (thinWord_splitBent hA hB))))
      (tauWord _ (leftWord 0 (B + 1))) ((Mat_.embedding _).map (bentHom hm)) := by
  obtain ⟨X, hX, e⟩ := exists_drawn_topCup (k := k) (L := L) (R := R) hA hB (hR := hR)
    (y := weightBent A B) (z := splitBent A B) rfl rfl
  refine lifts_word hX _ _ (mem_thinCells hm rfl) ?_
  change FoamEq k n (thinLabels L R (bentBase A B)) [] (thinWord n L (splitBent A B).1
    (bentBase A B)) _ _
  rw [thinLabels_bentBase, thinWord_splitBent hA hB]
  exact e

/-- The cap of `F E` lifts its word. -/
theorem lifts_topCap (hA : A + 2 ≤ n) (hB : B + 1 ≤ n)
    (hm : capFEFoam k L (A + 1) B R ∈ foamCells k n (bentLabels L A B R)
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) []) :
    Lifts (thinModel (bentBase A B) hR _).action
      (intoWord (bentBase A B) hR (backBent A B)
        (W := ⟨fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1⟩)
        (WebsFrom.hom (bentBackIn k L A B R)
          (mem_thinCells (bentBackIn_mem hA hB) (thinWord_backBent hA hB))))
      (intoWord (bentBase A B) hR (weightBent A B) (W := ⟨[]⟩)
        (WebsFrom.hom (bentWeightIn k L A B R)
          (mem_thinCells (bentWeightIn_mem (by omega) hB) (thinWord_weightBent (by omega) hB))))
      (tauWord _ (leftWord 0 B) * tauWord _ (leftWord B (A + 1)))
      ((Mat_.embedding _).map (bentHom hm)) := by
  obtain ⟨X, hX, e⟩ := exists_topCap (k := k) (L := L) (R := R) hA hB hR
    (y := backBent A B) (z := weightBent A B) rfl rfl
  refine lifts_word hX _ _ (mem_thinCells hm rfl) ?_
  change FoamEq k n (thinLabels L R (bentBase A B)) (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
    (thinWord n L (weightBent A B).1 (bentBase A B)) _ _
  rw [thinLabels_bentBase, thinWord_weightBent (by omega) hB]
  exact e

end Lifts

variable [IsDomain k]

/-- **The inverse of the bent crossing where both squares are present.** -/
theorem exists_isBentInverse (hA : A + 2 ≤ n) (hB : B + 2 ≤ n) :
    ∃ (ψ : FoamCell k) (φ χ : ℕ → FoamCell k), IsBentInverse n L A B R ψ φ χ := by
  classical
  obtain ⟨Γ, h₁, h₀, hG⟩ := exists_thinRelationsHold k n
  obtain ⟨eS, eB, eW, wS, wB, wW, hS, hBk, hW, nS, sS, cS, nB, sB, cB, nW, sW, cW⟩ :=
    exists_bentNamings A B
  let : Fintype (WordOf (bentLetters A B)) := Fintype.ofEquiv _ seqEquivWord
  obtain ⟨X, hX, eX⟩ := exists_drawn_bentSigma (hR := hG L R) hA hB h₁ h₀
  obtain ⟨π₁, P₁, r₁, hP₁⟩ := exists_isRetractAt_bentSplit (hR := hG L R) (by omega) hB sS nS cS
  obtain ⟨π₂, P₂, r₂, hP₂⟩ := exists_isRetractAt_bentBack (hR := hG L R) hA (by omega) sB nB cB
  obtain ⟨π₀, P₀, r₀, hP₀⟩ :=
    exists_isRetractAt_bentWeight (hR := hG L R) (A := A) (B := B) (by omega) (by omega) sW nW cW
  have hN : Multiset.card (bentLetters A B) = A + 1 + (B + 1) := by simp; omega
  have hx : ∀ i < A + 1, bentColour A B (bentNames A B i) = 0 := fun i hi => by
    rw [bentColour_bentNames (by omega), if_pos hi]
  have hy : ∀ j < B + 1, bentColour A B (bentNames A B (A + 1 + j)) = 1 := fun j hj => by
    rw [bentColour_bentNames (by omega), if_neg (by omega)]
  have hσm := bentSigma_mem (k := k) (n := n) (L := L) (R := R) hA hB
  have hσ := lifts_word hX
    (mem_thinCells (bentSplitIn_mem (by omega) hB) (thinWord_splitBent (by omega) hB))
    (mem_thinCells (bentBackIn_mem hA (by omega)) (thinWord_backBent hA (by omega)))
    (W := ⟨eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1⟩)
    (W' := ⟨fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1⟩)
    (g := bentSigma k L A B R) (mem_thinCells hσm rfl)
    (by rw [thinLabels_bentBase, thinWord_backBent hA (by omega)]; exact eX)
  rw [← one_smul k ((Mat_.embedding _).map _)] at hσ
  have hUt := mem_thinCells (k := k) (n := n) (L := L) (R := R) (A := A) (B := B)
    (cupEFFoam_mem (k := k) (n := n) L A (B + 1) R (by omega) (by omega)) rfl
  have hCt := mem_thinCells (k := k) (n := n) (L := L) (R := R) (A := A) (B := B)
    (capFEFoam_mem (k := k) (n := n) L (A + 1) B R (by omega) (by omega)) rfl
  rcases Nat.le_total B A with hBA | hAB
  · obtain ⟨ψ, φ, hψ, hφ, e₅, e₁, e₂, e₃, e₄, e₀⟩ := exists_foamInverse_of_le 0 1 (bentNames A B)
      (fun j => bentNames A B (A + 1 + j)) (A + 1) (B + 1) (by decide) h₁ h₀ hN hx hy
      isBlockPair_bentNames hS hBk hW (by omega) (by omega) r₁ r₂ r₀ hP₁ hP₂ hP₀
      (one_mul 1)
      (mem_thinCells hσm rfl) (fun m => mem_thinCells (bentCap_mem (by omega) hB m) rfl) hUt hσ
      (fun m _ => lifts_bentCap (by omega) hB sS (fun l => bentCap_mem (by omega) hB l) m
        (by omega))
      (lifts_topCup (by omega) hB (cupEFFoam_mem L A (B + 1) R (by omega) (by omega)))
    simp only [thinLabels_bentBase, Nat.add_sub_add_right] at hψ hφ e₅ e₁ e₂ e₃ e₄ e₀
    have z : B - A = 0 := by omega
    exact ⟨ψ, φ, fun _ => 0, hψ, fun l _ => hφ l, fun l hl => absurd hl (by omega), e₅,
      by rwa [z, Finset.sum_range_zero, add_zero], e₂, e₃, e₄,
      fun l hl => absurd hl (by omega), fun l hl => absurd hl (by omega),
      fun l hl => absurd hl (by omega), fun h => e₀ (by omega), fun h => absurd h (by omega)⟩
  · obtain ⟨ψ, χ, hψ, hχ, e₁, e₅, e₂, e₃, e₄, e₀⟩ := exists_foamInverse_of_ge 0 1 (bentNames A B)
      (fun j => bentNames A B (A + 1 + j)) (A + 1) (B + 1) (by decide) h₁ h₀ hN hx hy
      isBlockPair_bentNames hS hBk hW (by omega) (by omega) r₁ r₂ r₀ hP₁ hP₂ hP₀
      (one_mul 1)
      (mem_thinCells hσm rfl) (fun m => mem_thinCells (bentCup_mem hA (by omega) m) rfl) hCt hσ
      (fun m _ => lifts_bentCup hA (by omega) sB (fun l => bentCup_mem hA (by omega) l) m
        (by omega))
      (lifts_topCap hA (by omega) (capFEFoam_mem L (A + 1) B R (by omega) (by omega)))
    simp only [thinLabels_bentBase, Nat.add_sub_add_right,
      Nat.add_sub_cancel] at hψ hχ e₅ e₁ e₂ e₃ e₄ e₀
    have z : A - B = 0 := by omega
    exact ⟨ψ, fun _ => 0, χ, hψ, fun l hl => absurd hl (by omega), fun l _ => hχ l,
      by rwa [z, Finset.sum_range_zero, add_zero], e₅, fun l hl => absurd hl (by omega),
      fun l hl => absurd hl (by omega), fun l hl => absurd hl (by omega), e₂, e₃, e₄,
      fun h => absurd h (by omega), fun h => e₀ (by omega)⟩

/-- **The duals of the dotted caps where the left upright is full.** -/
theorem exists_capDuals (hA : A + 1 = n) (hB : B + 2 ≤ n) :
    ∃ φ : ℕ → FoamCell k,
      (∀ l < A - B, φ l ∈ foamCells k n (bentLabels L A B R) []
        (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)) ∧
      FoamEq k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
        (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
        (∑ l ∈ Finset.range (A - B), bentCap k L A (B + 1) R l * φ l) 1 ∧
      (∀ l < A - B, ∀ l' < A - B, FoamEq k n (bentLabels L A B R) [] []
        (φ l * bentCap k L A (B + 1) R l') (if l' = l then 1 else 0)) ∧
      FoamEq k n (bentLabels L A B R) [] (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
        (φ (A - B - 1)) ((-1 : k) ^ (B + 1) • cupEFFoam k L A (B + 1) R) := by
  classical
  obtain ⟨Γ, h₁, h₀, hG⟩ := exists_thinRelationsHold k n
  obtain ⟨eS, eB, eW, wS, wB, wW, hS, hBk, hW, nS, sS, cS, nB, sB, cB, nW, sW, cW⟩ :=
    exists_bentNamings A B
  let : Fintype (WordOf (bentLetters A B)) := Fintype.ofEquiv _ seqEquivWord
  obtain ⟨π₁, P₁, r₁, hP₁⟩ :=
    exists_isRetractAt_bentSplit (hR := hG L R) (by omega) hB sS nS cS
  obtain ⟨π₀, P₀, r₀, hP₀⟩ :=
    exists_isRetractAt_bentWeight (hR := hG L R) (A := A) (B := B) (by omega) (by omega) sW nW cW
  exact exists_capDuals_of_lifts h₁ h₀ (by simp; omega)
    (fun i hi => by rw [bentColour_bentNames (by omega), if_pos hi])
    (fun j hj => by rw [bentColour_bentNames (by omega), if_neg (by omega)])
    isBlockPair_bentNames hS hBk hW thinLabels_bentBase (by omega) sB (not_wordFits_backBent hA)
    r₁ r₀ hP₁ hP₀ (fun l => mem_thinCells (bentCap_mem (by omega) hB l) rfl)
    (mem_thinCells (cupEFFoam_mem L A (B + 1) R (by omega) (by omega)) rfl)
    (fun m _ => lifts_bentCap (by omega) hB sS (fun l => bentCap_mem (by omega) hB l) m
      (by simp))
    (lifts_topCup (by omega) hB (cupEFFoam_mem L A (B + 1) R (by omega) (by omega)))

/-- **The duals of the dotted cups where the right upright is full.** -/
theorem exists_cupDuals (hA : A + 2 ≤ n) (hB : B + 1 = n) :
    ∃ χ : ℕ → FoamCell k,
      (∀ l < B - A, χ l ∈ foamCells k n (bentLabels L A B R)
        (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) []) ∧
      FoamEq k n (bentLabels L A B R) (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
        (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
        (∑ l ∈ Finset.range (B - A), χ l * bentCup k L (A + 1) B R l) 1 ∧
      (∀ l < B - A, ∀ l' < B - A, FoamEq k n (bentLabels L A B R) [] []
        (bentCup k L (A + 1) B R l' * χ l) (if l' = l then 1 else 0)) ∧
      FoamEq k n (bentLabels L A B R) (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) []
        (χ (B - A - 1)) ((-1 : k) ^ B • capFEFoam k L (A + 1) B R) := by
  classical
  obtain ⟨Γ, h₁, h₀, hG⟩ := exists_thinRelationsHold k n
  obtain ⟨eS, eB, eW, wS, wB, wW, hS, hBk, hW, nS, sS, cS, nB, sB, cB, nW, sW, cW⟩ :=
    exists_bentNamings A B
  let : Fintype (WordOf (bentLetters A B)) := Fintype.ofEquiv _ seqEquivWord
  obtain ⟨π₂, P₂, r₂, hP₂⟩ :=
    exists_isRetractAt_bentBack (hR := hG L R) hA (by omega) sB nB cB
  obtain ⟨π₀, P₀, r₀, hP₀⟩ :=
    exists_isRetractAt_bentWeight (hR := hG L R) (A := A) (B := B) (by omega) (by omega) sW nW cW
  exact exists_cupDuals_of_lifts h₁ h₀ (by simp; omega)
    (fun i hi => by rw [bentColour_bentNames (by omega), if_pos hi])
    (fun j hj => by rw [bentColour_bentNames (by omega), if_neg (by omega)])
    isBlockPair_bentNames hS hBk hW thinLabels_bentBase (by omega) sS (not_wordFits_splitBent hB)
    r₂ r₀ hP₂ hP₀ (fun l => mem_thinCells (bentCup_mem hA (by omega) l) rfl)
    (mem_thinCells (capFEFoam_mem L (A + 1) B R (by omega) (by omega)) rfl)
    (fun m _ => lifts_bentCup hA (by omega) sB (fun l => bentCup_mem hA (by omega) l) m
      (by simp; omega))
    (lifts_topCap hA (by omega) (capFEFoam_mem L (A + 1) B R (by omega) (by omega)))

/-- **Categorified `gl_m` keeps its relations in foams.** -/
theorem respectsRelations {m : ℕ} : RespectsRelations k n m :=
  respectsRelations_of_bent (fun _ _ _ _ hA hB => exists_isBentInverse hA hB)
    (fun _ _ _ _ hA hB => exists_capDuals hA hB) fun _ _ _ _ hA hB => exists_cupDuals hA hB

end FoamCat
