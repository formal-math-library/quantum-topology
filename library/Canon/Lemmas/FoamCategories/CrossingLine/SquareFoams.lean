/-
Inverse foams between the two orders of two blocks at a node.
-/
import Canon.Lemmas.FoamCategories.Bending.BentRelations
import Canon.Lemmas.FoamCategories.Comparison.RetractBimodules
import Canon.Lemmas.FoamCategories.Comparison.WhiskeredSteps
import Canon.Lemmas.FoamCategories.Invariance.TwoForms

/-!
# The square at a balanced weight

At a weight with `⟨h_i, λ⟩ = s - q` the sideways crossings of the blocks `E_i^(q) F_i^(s)` and
`F_i^(s) E_i^(q)` are inverse to one another up to a sign.  Their foams, carried to the thick
words by the composed retracts, are inverse foams between the two square webs, so these have
isomorphic modules over the ring of the ends.

* `FoamCat.exists_squareFoams`: **the inverse foams**.
* `FoamCat.nonempty_quotEquiv_square`: **the isomorphism of modules**.
-/

noncomputable section

namespace FoamCat

open PresentedBicategory KacMoody FoamHomogeneous

variable {k : Type} [Field k] {n m : ℕ}

/-- Foams of two diagrams that compose to the idempotent between idempotents carry over to foams
with product one between the thick words. -/
theorem foamEq_retract_comp {lam : Fin m → ℤ} {w w' : List (ℤˣ × Fin (m - 1) × ℕ)}
    (hw : WordBounded n (plainWord w) lam) (hw' : WordBounded n (plainWord w') lam)
    {γ δ : GlCell k m} (hγ : γ ∈ glCells k lam (plainWord w) (plainWord w'))
    (hδ : δ ∈ glCells k lam (plainWord w') (plainWord w))
    (e : FoamEq k n (weightLabels n lam) (rungWord n (plainWord w) lam)
      (rungWord n (plainWord w) lam)
      (diagramFoam n k lam (seqIdem k (glRoot m) lam w [] * γ *
        seqIdem k (glRoot m) lam w' [] * δ * seqIdem k (glRoot m) lam w []))
      (diagramFoam n k lam (seqIdem k (glRoot m) lam w []))) :
    FoamEq k n (weightLabels n lam) (thickWord w lam) (thickWord w lam)
      (retractUp k n w lam * diagramFoam n k lam γ * retractDown k n w' lam *
        (retractUp k n w' lam * diagramFoam n k lam δ * retractDown k n w lam)) 1 := by
  obtain ⟨hu, hv, -, -, h₁, h₂⟩ := retractUp_spec (k := k) respectsRelations w lam hw
  obtain ⟨hu', hv', -, -, -, h₂'⟩ := retractUp_spec (k := k) respectsRelations w' lam hw'
  have hg := diagramFoam_mem (n := n) hγ
  have hd := diagramFoam_mem (n := n) hδ
  have hI := h₂.mem_cells (mul_mem_cells hv hu)
  have hI' := h₂'.mem_cells (mul_mem_cells hv' hu')
  have eu : FoamEq k n (weightLabels n lam) (thickWord w lam) (rungWord n (plainWord w) lam)
      (retractUp k n w lam * diagramFoam n k lam (seqIdem k (glRoot m) lam w []))
      (retractUp k n w lam) :=
    ((FoamEq.mul_left hu h₂.symm).trans (FoamEq.of_eq (mul_assoc _ _ _).symm)).trans
      ((h₁.mul_right hu).trans (FoamEq.of_eq (one_mul _)))
  have ev : FoamEq k n (weightLabels n lam) (rungWord n (plainWord w) lam) (thickWord w lam)
      (diagramFoam n k lam (seqIdem k (glRoot m) lam w []) * retractDown k n w lam)
      (retractDown k n w lam) :=
    ((h₂.symm.mul_right hv).trans (FoamEq.of_eq (mul_assoc _ _ _))).trans
      ((FoamEq.mul_left hv h₁).trans (FoamEq.of_eq (mul_one _)))
  have a₁ : FoamEq k n (weightLabels n lam) (thickWord w lam) (thickWord w lam)
      (retractUp k n w lam * diagramFoam n k lam γ * retractDown k n w' lam *
        (retractUp k n w' lam * diagramFoam n k lam δ * retractDown k n w lam))
      (retractUp k n w lam * diagramFoam n k lam γ *
        diagramFoam n k lam (seqIdem k (glRoot m) lam w' []) *
          (diagramFoam n k lam δ * retractDown k n w lam)) :=
    (FoamEq.of_eq (show _ = retractUp k n w lam * diagramFoam n k lam γ *
      (retractDown k n w' lam * retractUp k n w' lam) *
        (diagramFoam n k lam δ * retractDown k n w lam) by simp only [mul_assoc])).trans
      ((FoamEq.mul_left (mul_mem_cells hu hg) h₂').mul_right (mul_mem_cells hd hv))
  have a₂ : FoamEq k n (weightLabels n lam) (thickWord w lam) (thickWord w lam)
      (retractUp k n w lam * diagramFoam n k lam γ *
        diagramFoam n k lam (seqIdem k (glRoot m) lam w' []) *
          (diagramFoam n k lam δ * retractDown k n w lam))
      (retractUp k n w lam * diagramFoam n k lam (seqIdem k (glRoot m) lam w [] * γ *
        seqIdem k (glRoot m) lam w' [] * δ * seqIdem k (glRoot m) lam w []) *
          retractDown k n w lam) := by
    refine (((eu.symm.mul_right hg).mul_right hI').mul_right (mul_mem_cells hd hv)).trans
      ((FoamEq.mul_left (mul_mem_cells (mul_mem_cells (mul_mem_cells hu hI) hg) hI')
        (FoamEq.mul_left hd ev.symm)).trans (FoamEq.of_eq ?_))
    simp only [map_mul, mul_assoc]
  refine a₁.trans (a₂.trans (((FoamEq.mul_left hu e).mul_right hv).trans ?_))
  exact (eu.mul_right hv).trans h₁

variable {i : Fin (m - 1)} {lam : Fin m → ℤ} {q s : ℕ}

/-- **The foams between the two squares at a balanced weight are inverse.** -/
theorem exists_squareFoams
    (hqs : (QuantumGroup.ReductiveDatum.gl m).coroot i lam = (s : ℤ) - q)
    (h₁ : WordBounded n (plainWord (twoBlock 1 i q s)) lam)
    (h₂ : WordBounded n (plainWord (twoBlock (-1) i s q)) lam) :
    ∃ u v : FoamCell k,
      u ∈ foamCells k n (weightLabels n lam) (thickWord (twoBlock 1 i q s) lam)
        (thickWord (twoBlock (-1) i s q) lam) ∧
      v ∈ foamCells k n (weightLabels n lam) (thickWord (twoBlock (-1) i s q) lam)
        (thickWord (twoBlock 1 i q s) lam) ∧
      FoamEq k n (weightLabels n lam) (thickWord (twoBlock 1 i q s) lam)
        (thickWord (twoBlock 1 i q s) lam) (u * v) 1 ∧
      FoamEq k n (weightLabels n lam) (thickWord (twoBlock (-1) i s q) lam)
        (thickWord (twoBlock (-1) i s q) lam) (v * u) 1 := by
  have hα2 : (QuantumGroup.ReductiveDatum.gl m).coroot i (glRoot m i) = 2 :=
    coroot_simpleRoot (C := QuantumGroup.glCartan m)
      (hα := fun p r => (QuantumGroup.ReductiveDatum.gl m).coroot_root p r) i
  have hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) (twoBlock 1 i q s) =
      lam - (QuantumGroup.ReductiveDatum.gl m).coroot i lam • glRoot m i :=
    add_wtDiv_twoBlock (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (by simpa using hqs)
  have hw' : lam + QuantumGroup.Udot.wtDiv (glRoot m) (twoBlock (-1) i s q) =
      lam - (QuantumGroup.ReductiveDatum.gl m).coroot i lam • glRoot m i :=
    add_wtDiv_twoBlock (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (by
      simp only [Units.val_neg, Units.val_one, neg_one_mul]
      omega)
  have hsign : ((-1 : k) ^ (q * s)) * (-1) ^ (q * s) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  let S := swapDiag k (glRoot m) i q s lam
  let B : GlCell k m := ((-1 : k) ^ (q * s)) • swapDiagBack k (glRoot m) i q s lam
  have hS : S ∈ glCells k lam (plainWord (twoBlock 1 i q s)) (plainWord (twoBlock (-1) i s q)) :=
    swapDiag_mem_cells i q s lam
  have hB : B ∈ glCells k lam (plainWord (twoBlock (-1) i s q)) (plainWord (twoBlock 1 i q s)) :=
    Submodule.smul_mem _ _ (swapDiagBack_mem_cells i q s lam)
  have e₁ := swapCell_swapCellBack (k := k)
    (h := (QuantumGroup.ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m)
    (R := fun lam x y => coreRel k (glRoot m) (glQ k m) lam x y ∪
      extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam x y)
    i (glQ_self k i) hα2 (by omega) hw hw'
  have e₂ := swapCellBack_swapCell (k := k)
    (h := (QuantumGroup.ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m)
    (R := fun lam x y => coreRel k (glRoot m) (glQ k m) lam x y ∪
      extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam x y)
    i (glQ_self k i) hα2 (by omega) hw hw'
  simp only [KacMoody.divIdem, swapCell, swapCellBack, cell_comp_cell, ← cell_smul] at e₁ e₂
  replace e₁ := genFoam_mem_ideal wordAct_dom_eq_cod foamationImage_mem
    (respectsRelations (n := n)) (cell_eq_cell_iff.1 e₁)
  replace e₂ := genFoam_mem_ideal wordAct_dom_eq_cod foamationImage_mem
    (respectsRelations (n := n)) (cell_eq_cell_iff.1 e₂)
  rw [map_sub, map_smul] at e₁ e₂
  refine ⟨retractUp k n (twoBlock 1 i q s) lam * diagramFoam n k lam S *
      retractDown k n (twoBlock (-1) i s q) lam,
    retractUp k n (twoBlock (-1) i s q) lam * diagramFoam n k lam B *
      retractDown k n (twoBlock 1 i q s) lam, ?_, ?_,
    foamEq_retract_comp h₁ h₂ hS hB ?_, foamEq_retract_comp h₂ h₁ hB hS ?_⟩
  · exact mul_mem_cells (mul_mem_cells (retractUp_spec respectsRelations _ lam h₁).1
      (diagramFoam_mem hS)) (retractUp_spec respectsRelations _ lam h₂).2.1
  · exact mul_mem_cells (mul_mem_cells (retractUp_spec respectsRelations _ lam h₂).1
      (diagramFoam_mem hB)) (retractUp_spec respectsRelations _ lam h₁).2.1
  · have e := FoamEq.smul ((-1 : k) ^ (q * s)) e₁
    simp only [smul_smul, hsign, one_smul] at e
    simp only [S, B, map_smul, map_mul, mul_assoc, smul_mul_assoc, mul_smul_comm] at e ⊢
    exact e
  · have e := FoamEq.smul ((-1 : k) ^ (q * s)) e₂
    simp only [smul_smul, hsign, one_smul] at e
    simp only [S, B, map_smul, map_mul, mul_assoc, smul_mul_assoc, mul_smul_comm] at e ⊢
    exact e

variable [CharZero k] {l l' : List ℕ} {K : Type*} [Field K] [Algebra k K] {x : Fin n → K}

/-- **The modules of the two squares are isomorphic** over the ring of the ends. -/
theorem nonempty_quotEquiv_square
    (hqs : (QuantumGroup.ReductiveDatum.gl m).coroot i lam = (s : ℤ) - q)
    (h₁ : WordBounded n (plainWord (twoBlock 1 i q s)) lam)
    (h₂ : WordBounded n (plainWord (twoBlock (-1) i s q)) lam)
    (hlam : weightLabels n lam = some l)
    (hW : wordAct (webAct n) (thickWord (twoBlock 1 i q s) lam) (some l) = some l')
    (hW' : wordAct (webAct n) (thickWord (twoBlock (-1) i s q) lam) (some l) = some l')
    (hx : AlgebraicIndependent k x) (hl : l.sum ≤ n) (N : ℕ) :
    Nonempty ((wordStabilisation hW k N).Quot ≃ₗ[MvPolynomial (Σ b, Fin (endColour l l' b)) k]
      (wordStabilisation hW' k N).Quot) := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := exists_squareFoams (k := k) hqs h₁ h₂
  rw [hlam] at hu hv huv hvu
  refine ⟨LinearEquiv.ofLinearMap (foamQuotMap hW hW' hx hl N u hu)
    (foamQuotMap hW' hW hx hl N v hv) ?_ ?_⟩
  · rw [← foamQuotMap_mul hW' hW hW' N (mul_mem_cells hv hu),
      foamQuotMap_congr hW' hW' hvu (hm' := one_mem_cells _ _), foamQuotMap_one]
  · rw [← foamQuotMap_mul hW hW' hW N (mul_mem_cells hu hv),
      foamQuotMap_congr hW hW huv (hm' := one_mem_cells _ _), foamQuotMap_one]

end FoamCat

end
