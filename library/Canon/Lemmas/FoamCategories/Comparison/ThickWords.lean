/-
The thick web of a product of divided powers, written out.
-/
import Canon.Lemmas.FoamCategories.Comparison.ThickTerms

/-!
# Thick words

The thick web of a product of divided powers is the sequence of its thick rungs, one for each
block, read off from the weight under the block; a block of no letters gives no step.  The
idempotent of the product splits through exactly this word.

## Main definitions

* `FoamCat.thickRung`: the rung of a block of letters.
* `FoamCat.thickWord`: the rungs of a product of blocks.

## Main results

* `FoamCat.thickRung_of_cut_up`, `FoamCat.thickRung_of_cut_down`: its labels at a node.
* `FoamCat.thickWord_append`: thick words of concatenations.
* `FoamCat.HasRetractOfDeg.thickRung_spec`: a block of `r` letters splits through its rung in the
  degree `-r (r - 1) / 2`.
* `FoamCat.HasRetractOfDeg.thickWord_spec`: **a product splits through its thick word**, in the
  degree `KacMoody.divShift`.
-/

universe u

noncomputable section

namespace FoamCat

open PresentedBicategory KacMoody

section Defs

variable {m : ℕ}

/-- **The thick rung of a block** of `r` letters `E_i` (`ε = 1`) or `F_i` (`ε = -1`) on the
labels of a weight: the rung of colour `r` at the node. -/
def thickRung (a : ℤˣ × Fin (m - 1) × ℕ) (lam : Fin m → ℤ) : List WebStep :=
  if a.1 = 1 then
    eRung ((labels lam).take a.2.1) (lam (leftUpright a.2.1)).toNat
      ((lam (rightUpright a.2.1)).toNat - a.2.2) a.2.2
  else
    fRung ((labels lam).take a.2.1) ((lam (leftUpright a.2.1)).toNat - a.2.2)
      (lam (rightUpright a.2.1)).toNat a.2.2

/-- **The thick word of a product of blocks** starting at a weight: their rungs one after the
other, the last block first. -/
def thickWord : List (ℤˣ × Fin (m - 1) × ℕ) → (Fin m → ℤ) → List WebStep
  | [], _ => []
  | a :: w, lam => thickRung a (wordAct (act (glRoot m)) (plainWord w) lam) ++ thickWord w lam

@[simp] theorem thickWord_nil (lam : Fin m → ℤ) : thickWord [] lam = [] := rfl

theorem thickWord_cons (a : ℤˣ × Fin (m - 1) × ℕ) (w : List (ℤˣ × Fin (m - 1) × ℕ))
    (lam : Fin m → ℤ) :
    thickWord (a :: w) lam =
      thickRung a (wordAct (act (glRoot m)) (plainWord w) lam) ++ thickWord w lam := rfl

/-- Thick words of concatenations. -/
theorem thickWord_append : ∀ (w w' : List (ℤˣ × Fin (m - 1) × ℕ)) (lam : Fin m → ℤ),
    thickWord (w ++ w') lam =
      thickWord w (wordAct (act (glRoot m)) (plainWord w') lam) ++ thickWord w' lam
  | [], _, _ => rfl
  | a :: w, w', lam => by
    rw [List.cons_append, thickWord_cons, thickWord_append w w', thickWord_cons, plainWord_append,
      wordAct_append, List.append_assoc]

variable {L R : List ℕ} {A r f : ℕ} {i : Fin (m - 1)} {lam : Fin m → ℤ}

/-- The rung of an upward block at a node with labels `A`, `r + f`. -/
theorem thickRung_of_cut_up (hi : L.length = i) (hd : labels lam = L ++ A :: (r + f) :: R) :
    thickRung (1, i, r) lam = eRung L A f r := by
  obtain ⟨hL, hl, hr, -⟩ := toNat_of_cut hi hd
  simp [thickRung, hL, hl, hr]

/-- The rung of a downward block at a node with labels `A + r`, `f`. -/
theorem thickRung_of_cut_down (hi : L.length = i) (hd : labels lam = L ++ (A + r) :: f :: R) :
    thickRung (-1, i, r) lam = fRung L A f r := by
  obtain ⟨hL, hl, hr, -⟩ := toNat_of_cut hi hd
  rw [thickRung, if_neg (by decide : ¬ ((-1 : ℤˣ) = 1))]
  simp [hL, hl, hr]

end Defs

namespace HasRetractOfDeg

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- **The idempotent of a block splits through its thick rung**, which leads where the block
leads. -/
theorem thickRung_spec (hR : RespectsRelations k n m) (ε : ℤˣ) (i : Fin (m - 1)) (r : ℕ)
    {lam : Fin m → ℤ} (h : IsBounded n lam)
    (h' : IsBounded n (wordAct (act (glRoot m)) (List.replicate r (ε, i)) lam)) :
    HasRetractOfDeg k n (weightLabels n lam) (rungWord n (List.replicate r (ε, i)) lam)
        (thickRung (ε, i, r) lam) (diagramFoam n k lam (blockIdem k (glRoot m) lam ε i r [] []))
        (-(r.choose 2 : ℤ)) ∧
      wordAct (webAct n) (thickRung (ε, i, r) lam) (weightLabels n lam) =
        weightLabels n (wordAct (act (glRoot m)) (List.replicate r (ε, i)) lam) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨L, A, f, R, hd, hi, hA, hf⟩ := exists_cut_block i r h h'
    obtain ⟨-, hb, hl, -⟩ := rungWord_replicate_of_cut hi h hd hA
    rw [thickRung_of_cut_up hi hd]
    refine ⟨(hR.hasRetract_block_up hi h hd hA hf).1, ?_⟩
    rw [weightLabels_of_cut h hd, wordAct_eRung_ladder hA, weightLabels, if_pos hb, hl]
    simp
  · obtain ⟨nu, rfl⟩ : ∃ nu, lam = wtUp (glRoot m) i nu r :=
      ⟨lam - r • glRoot m i, by rw [wtUp_eq, sub_add_cancel]⟩
    have e : wordAct (act (glRoot m)) (List.replicate r (-1, i)) (wtUp (glRoot m) i nu r) = nu := by
      rw [wordAct_replicate, wtUp_eq]
      simp
    rw [e] at h' ⊢
    obtain ⟨L, A, f, R, hd, hi, hA, hf⟩ := exists_cut_block i r h'
      (by rw [wordAct_replicate_up]; exact h)
    obtain ⟨-, hb, hl, -⟩ := rungWord_replicate_of_cut hi h' hd hA
    rw [wordAct_replicate_up] at hb hl
    rw [thickRung_of_cut_down hi hl]
    refine ⟨hR.hasRetract_block_down hi h' hd hA hf, ?_⟩
    rw [weightLabels, if_pos hb, hl, weightLabels_of_cut h' hd, ladderLabels]
    simpa using wordAct_fRung (n := n) L A f r R hf

/-- **The idempotent of a product of divided powers splits through its thick word**, which leads
where the product leads. -/
theorem thickWord_spec (hR : RespectsRelations k n m) :
    ∀ (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam : Fin m → ℤ), WordBounded n (plainWord w) lam →
      HasRetractOfDeg k n (weightLabels n lam) (rungWord n (plainWord w) lam) (thickWord w lam)
          (diagramFoam n k lam (seqIdem k (glRoot m) lam w []))
          (divShift (QuantumGroup.glCartan m) w) ∧
        wordAct (webAct n) (thickWord w lam) (weightLabels n lam) =
          weightLabels n (wordAct (act (glRoot m)) (plainWord w) lam)
  | [], lam, _ => ⟨⟨1, 1, one_mem_cells _ _, one_mem_cells _ _,
      FoamHomogeneous.of_eq FoamHomogeneous.isDeg_one (by simp [divShift]),
      FoamHomogeneous.of_eq FoamHomogeneous.isDeg_one (by simp [divShift]),
      by simp [FoamEq], by simp [FoamEq, seqIdem]⟩, rfl⟩
  | a :: w, lam, h => by
    rw [thickWord_cons, show a :: w = [a] ++ w from rfl, plainWord_append] at *
    obtain ⟨hw, ha⟩ := (Translation.good_append _ _).1 h
    obtain ⟨hW', eW'⟩ := thickWord_spec hR w lam hw
    obtain ⟨hW, eW⟩ := thickRung_spec hR a.1 a.2.1 a.2.2 hw.target
      (by simpa [plainWord] using ha.target)
    refine ⟨?_, ?_⟩
    · rw [← plainWord_append]
      refine Eq.mp (congrArg (HasRetractOfDeg k n _ _ _ _) ?_)
        (seqIdem_append hw hW' (by simpa [plainWord, seqIdem] using hW) eW')
      simp [divShift, add_comm, show (QuantumGroup.glCartan m).d a.2.1 = 1 from rfl]
    · rw [wordAct_append, eW', wordAct_append, eW]
      simp [plainWord]

end HasRetractOfDeg

end FoamCat

end
