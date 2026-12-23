/-
The steps between two blocks on the retracts composed from blocks.
-/
import Canon.Lemmas.FoamCategories.Comparison.RetractBimodules
import Canon.Lemmas.FoamCategories.Comparison.StepNonzero
import Canon.Lemmas.FoamCategories.Comparison.WhiskeredSteps
import Canon.Lemmas.FoamCategories.SkewHowe.BoundedModules

/-!
# Steps on composed retracts

A diagram between two products of blocks whose foam, cut down by the idempotents, has a non-zero
map of bimodules still has one between the thick words, carried by the composed retracts.  So the
cup and the cap between two blocks do.

* `FoamCat.foamQuotMap_retract_ne_zero`: diagrams between products of blocks.
* `FoamCat.isDeg_retract`: the degree of the transferred foam.
* `FoamCat.foamEq_retract_sandwich`: the idempotents around a diagram can be left out.
* `FoamCat.retract_stepPair`: **the opposite steps between two blocks on their thick words**.
* `FoamCat.foamQuotMap_retract_cupDiagram_ne_zero`,
  `FoamCat.foamQuotMap_retract_capDiagram_ne_zero`: cup and cap between two blocks.
-/

noncomputable section

namespace FoamCat

open PresentedBicategory SymModel KacMoody FoamHomogeneous

variable {k : Type} [Field k] [CharZero k] {K : Type*} [Field K] [Algebra k K] {n m : ℕ}
  {x : Fin n → K} {hx : AlgebraicIndependent k x} {lam : Fin m → ℤ} {l l' : List ℕ}
  {hl : l.sum ≤ n}

/-- **A visible diagram between products of blocks is visible between their thick words.** -/
theorem foamQuotMap_retract_ne_zero {w w' : List (ℤˣ × Fin (m - 1) × ℕ)}
    (hw : WordBounded n (plainWord w) lam) (hw' : WordBounded n (plainWord w') lam)
    (hlam : weightLabels n lam = some l) {γ : GlCell k m}
    (hγ : γ ∈ glCells k lam (plainWord w) (plainWord w'))
    (h : wordAct (webAct n) (thickWord w lam) (some l) = some l')
    (h' : wordAct (webAct n) (thickWord w' lam) (some l) = some l')
    (hm : retractUp k n w lam * diagramFoam n k lam γ * retractDown k n w' lam ∈
      foamCells k n (some l) (thickWord w lam) (thickWord w' lam)) {N : ℕ}
    (hT : wordAct (webAct n) (rungWord n (plainWord w) lam) (some l) = some l')
    (hT' : wordAct (webAct n) (rungWord n (plainWord w') lam) (some l) = some l')
    (hr : diagramFoam n k lam (seqIdem k (glRoot m) lam w [] * γ *
        seqIdem k (glRoot m) lam w' []) ∈
      foamCells k n (some l) (rungWord n (plainWord w) lam) (rungWord n (plainWord w') lam))
    (hne : foamQuotMap hT hT' hx hl N _ hr ≠ 0) :
    foamQuotMap h h' hx hl N _ hm ≠ 0 := by
  obtain ⟨hu, hv, -, -, -, hvu⟩ := retractUp_spec (k := k) respectsRelations w lam hw
  obtain ⟨hu', hv', -, -, -, hvu'⟩ := retractUp_spec (k := k) respectsRelations w' lam hw'
  have hg := diagramFoam_mem (n := n) hγ
  rw [hlam] at hu hv hvu hu' hv' hvu' hg
  refine foamQuotMap_ne_zero_of_mul hT h h' hT' hv hm hu' hr ?_ hne
  rw [map_mul, map_mul]
  refine (FoamEq.of_eq (show _ = retractDown k n w lam * retractUp k n w lam *
    diagramFoam n k lam γ * (retractDown k n w' lam * retractUp k n w' lam) by
      simp only [mul_assoc])).trans ?_
  exact ((hvu.mul_right hg).mul_right (mul_mem_cells hv' hu')).trans
    (FoamEq.mul_left (mul_mem_cells (hvu.mem_cells (mul_mem_cells hv hu)) hg) hvu')

omit [CharZero k] in
/-- The degree of a diagram carried to the thick words: its own, moved by those of the retracts. -/
theorem isDeg_retract {w w' : List (ℤˣ × Fin (m - 1) × ℕ)}
    (hw : WordBounded n (plainWord w) lam) (hw' : WordBounded n (plainWord w') lam)
    {γ : GlCell k m} (hγ : γ ∈ glCells k lam (plainWord w) (plainWord w')) {d : ℤ}
    (hd : γ ∈ PreCell.homogeneousPart k (glDegree m) d) :
    IsDeg (retractUp k n w lam * diagramFoam n k lam γ * retractDown k n w' lam)
      (d + divShift (QuantumGroup.glCartan m) w' - divShift (QuantumGroup.glCartan m) w) := by
  obtain ⟨-, -, du, -, -, -⟩ := retractUp_spec (k := k) respectsRelations w lam hw
  obtain ⟨-, -, -, dv, -, -⟩ := retractUp_spec (k := k) respectsRelations w' lam hw'
  exact of_eq (isDeg_mul (isDeg_mul du (isDeg_diagramFoam hγ hd)) dv) (by ring)

omit [CharZero k] in
/-- The idempotents around a diagram can be left out between the thick words. -/
theorem foamEq_retract_sandwich {w w' : List (ℤˣ × Fin (m - 1) × ℕ)}
    (hw : WordBounded n (plainWord w) lam) (hw' : WordBounded n (plainWord w') lam)
    {γ : GlCell k m} (hγ : γ ∈ glCells k lam (plainWord w) (plainWord w')) :
    FoamEq k n (weightLabels n lam) (thickWord w lam) (thickWord w' lam)
      (retractUp k n w lam * diagramFoam n k lam
        (seqIdem k (glRoot m) lam w [] * γ * seqIdem k (glRoot m) lam w' []) *
        retractDown k n w' lam)
      (retractUp k n w lam * diagramFoam n k lam γ * retractDown k n w' lam) := by
  obtain ⟨hu, hv, -, -, h₁, h₂⟩ := retractUp_spec (k := k) respectsRelations w lam hw
  obtain ⟨hu', hv', -, -, h₁', h₂'⟩ := retractUp_spec (k := k) respectsRelations w' lam hw'
  have hg := diagramFoam_mem (n := n) hγ
  have e₁ : FoamEq k n (weightLabels n lam) (thickWord w lam) (rungWord n (plainWord w) lam)
      (retractUp k n w lam * diagramFoam n k lam (seqIdem k (glRoot m) lam w []))
      (retractUp k n w lam) :=
    ((FoamEq.mul_left hu h₂.symm).trans (FoamEq.of_eq (mul_assoc _ _ _).symm)).trans
      ((h₁.mul_right hu).trans (FoamEq.of_eq (one_mul _)))
  have e₂ : FoamEq k n (weightLabels n lam) (rungWord n (plainWord w') lam) (thickWord w' lam)
      (diagramFoam n k lam (seqIdem k (glRoot m) lam w' []) * retractDown k n w' lam)
      (retractDown k n w' lam) :=
    ((h₂'.symm.mul_right hv').trans (FoamEq.of_eq (mul_assoc _ _ _))).trans
      ((FoamEq.mul_left hv' h₁').trans (FoamEq.of_eq (mul_one _)))
  have hi' := h₂'.mem_cells (mul_mem_cells hv' hu')
  rw [map_mul, map_mul]
  refine (FoamEq.of_eq (show _ = retractUp k n w lam *
    diagramFoam n k lam (seqIdem k (glRoot m) lam w []) * diagramFoam n k lam γ *
    (diagramFoam n k lam (seqIdem k (glRoot m) lam w' []) * retractDown k n w' lam) by
      simp only [mul_assoc])).trans ?_
  exact ((e₁.mul_right hg).mul_right (mul_mem_cells hi' hv')).trans
    (FoamEq.mul_left (mul_mem_cells hu hg) e₂)

variable (ε : ℤˣ) (i : Fin (m - 1)) (a b : ℕ)

/-- **The cup between two blocks is visible between the thick words.** -/
theorem foamQuotMap_retract_cupDiagram_ne_zero (htot : (labels lam).sum ≤ n)
    (hlam : weightLabels n lam = some l)
    (hd₀ : WordBounded n (plainWord (twoBlock ε i a b)) lam)
    (hd : WordBounded n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam)
    (h : wordAct (webAct n) (thickWord (twoBlock ε i a b) lam) (some l) = some l')
    (h' : wordAct (webAct n) (thickWord (twoBlock ε i (a + 1) (b + 1)) lam) (some l) = some l')
    (hm : retractUp k n (twoBlock ε i a b) lam *
        diagramFoam n k lam (cupDiagram k (glRoot m) lam ε i a b) *
        retractDown k n (twoBlock ε i (a + 1) (b + 1)) lam ∈
      foamCells k n (some l) (thickWord (twoBlock ε i a b) lam)
        (thickWord (twoBlock ε i (a + 1) (b + 1)) lam)) (N : ℕ) :
    foamQuotMap h h' hx hl N _ hm ≠ 0 := by
  have e := (HasRetractOfDeg.thickWord_spec (k := k) respectsRelations _ lam hd₀).2
  have e' := (HasRetractOfDeg.thickWord_spec (k := k) respectsRelations _ lam hd).2
  rw [hlam] at e e'
  have hT : wordAct (webAct n) (rungWord n (plainWord (twoBlock ε i a b)) lam) (some l) =
      some l' := by rw [← hlam, wordAct_rungWord_of_bounded hd₀, ← e, h]
  have hT' : wordAct (webAct n) (rungWord n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam)
      (some l) = some l' := by rw [← hlam, wordAct_rungWord_of_bounded hd, ← e', h']
  exact foamQuotMap_retract_ne_zero hd₀ hd hlam
    (cupDiagram_mem_cells_twoBlock lam ε a b) h h' hm hT hT' _
    (foamQuotMap_cupStep_ne_zero ε i a b hl hlam N hx htot hd hT hT'
      (hlam ▸ diagramFoam_mem (cupStep_mem_cells lam ε i a b)))

/-- **The cap between two blocks is visible between the thick words.** -/
theorem foamQuotMap_retract_capDiagram_ne_zero (htot : (labels lam).sum ≤ n)
    (hlam : weightLabels n lam = some l)
    (hd₀ : WordBounded n (plainWord (twoBlock ε i a b)) lam)
    (hd : WordBounded n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam)
    (h : wordAct (webAct n) (thickWord (twoBlock ε i (a + 1) (b + 1)) lam) (some l) = some l')
    (h' : wordAct (webAct n) (thickWord (twoBlock ε i a b) lam) (some l) = some l')
    (hm : retractUp k n (twoBlock ε i (a + 1) (b + 1)) lam *
        diagramFoam n k lam (capDiagram k (glRoot m) lam ε i a b) *
        retractDown k n (twoBlock ε i a b) lam ∈
      foamCells k n (some l) (thickWord (twoBlock ε i (a + 1) (b + 1)) lam)
        (thickWord (twoBlock ε i a b) lam)) (N : ℕ) :
    foamQuotMap h h' hx hl N _ hm ≠ 0 := by
  have e := (HasRetractOfDeg.thickWord_spec (k := k) respectsRelations _ lam hd₀).2
  have e' := (HasRetractOfDeg.thickWord_spec (k := k) respectsRelations _ lam hd).2
  rw [hlam] at e e'
  have hT : wordAct (webAct n) (rungWord n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam)
      (some l) = some l' := by rw [← hlam, wordAct_rungWord_of_bounded hd, ← e', h]
  have hT' : wordAct (webAct n) (rungWord n (plainWord (twoBlock ε i a b)) lam) (some l) =
      some l' := by rw [← hlam, wordAct_rungWord_of_bounded hd₀, ← e, h']
  exact foamQuotMap_retract_ne_zero hd hd₀ hlam
    (by rw [plainWord_twoBlock, plainWord_twoBlock]; exact capDiagram_mem_cells lam ε i a b)
    h h' hm hT hT' _
    (foamQuotMap_capStep_ne_zero ε i a b hl hlam N hx htot hd hT hT'
      (hlam ▸ diagramFoam_mem (capStep_mem_cells lam ε i a b)))

/-- **The opposite steps between two blocks on their thick words**: the cup and the cap carried
there have degrees with the sum two and maps of bimodules that are not zero. -/
theorem retract_stepPair (hab : (ε : ℤ) * (QuantumGroup.ReductiveDatum.gl m).coroot i lam =
      (b : ℤ) - a) (htot : (labels lam).sum ≤ n) (hlam : weightLabels n lam = some l)
    (hd₀ : WordBounded n (plainWord (twoBlock ε i a b)) lam)
    (hd : WordBounded n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam)
    (h : wordAct (webAct n) (thickWord (twoBlock ε i a b) lam) (some l) = some l')
    (h' : wordAct (webAct n) (thickWord (twoBlock ε i (a + 1) (b + 1)) lam) (some l) = some l') :
    let f := retractUp k n (twoBlock ε i a b) lam *
      diagramFoam n k lam (cupDiagram k (glRoot m) lam ε i a b) *
      retractDown k n (twoBlock ε i (a + 1) (b + 1)) lam
    let g := retractUp k n (twoBlock ε i (a + 1) (b + 1)) lam *
      diagramFoam n k lam (capDiagram k (glRoot m) lam ε i a b) *
      retractDown k n (twoBlock ε i a b) lam
    ∃ (hf : f ∈ foamCells k n (some l) (thickWord (twoBlock ε i a b) lam)
        (thickWord (twoBlock ε i (a + 1) (b + 1)) lam))
      (hg : g ∈ foamCells k n (some l) (thickWord (twoBlock ε i (a + 1) (b + 1)) lam)
        (thickWord (twoBlock ε i a b) lam)) (d d' : ℤ),
      IsDeg f d ∧ IsDeg g d' ∧ d + d' = 2 ∧
        ∀ N : ℕ, foamQuotMap h h' hx hl N f hf ≠ 0 ∧ foamQuotMap h' h hx hl N g hg ≠ 0 := by
  intro f g
  obtain ⟨hu, hv, -, -, -, -⟩ := retractUp_spec (k := k) respectsRelations _ lam hd₀
  obtain ⟨hu', hv', -, -, -, -⟩ := retractUp_spec (k := k) respectsRelations _ lam hd
  have hup : cupDiagram k (glRoot m) lam ε i a b ∈ glCells k lam (plainWord (twoBlock ε i a b))
      (plainWord (twoBlock ε i (a + 1) (b + 1))) := cupDiagram_mem_cells_twoBlock lam ε a b
  have hcap : capDiagram k (glRoot m) lam ε i a b ∈ glCells k lam
      (plainWord (twoBlock ε i (a + 1) (b + 1))) (plainWord (twoBlock ε i a b)) := by
    rw [plainWord_twoBlock, plainWord_twoBlock]
    exact capDiagram_mem_cells lam ε i a b
  have hfu := diagramFoam_mem (n := n) hup
  have hfc := diagramFoam_mem (n := n) hcap
  rw [hlam] at hu hv hu' hv' hfu hfc
  have hf := mul_mem_cells (mul_mem_cells hu hfu) hv'
  have hg := mul_mem_cells (mul_mem_cells hu' hfc) hv
  have hα := fun p q => (QuantumGroup.ReductiveDatum.gl m).coroot_root p q
  refine ⟨hf, hg, _, _,
    isDeg_retract hd₀ hd hup (cupDiagram_mem_homogeneousPart _ hα lam ε i a b hab),
    isDeg_retract hd hd₀ hcap (capDiagram_mem_homogeneousPart _ hα lam ε i a b hab), ?_,
    fun N => ⟨foamQuotMap_retract_cupDiagram_ne_zero ε i a b htot hlam hd₀ hd h h' hf N,
      foamQuotMap_retract_capDiagram_ne_zero ε i a b htot hlam hd₀ hd h' h hg N⟩⟩
  rw [glCartan_d]
  ring

end FoamCat

end
