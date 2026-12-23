/-
The retracts of products of divided powers against whiskering.
-/
import Canon.Lemmas.FoamCategories.Comparison.ThickWords

/-!
# Whiskered steps between thick webs

Choose for each block the foams of a retract of its idempotent onto its thick rung and compose
them along the blocks.  For every product of blocks this gives foams onto its thick word that are
compatible with concatenation, so a foam between two products inside a larger one goes to the
whiskering, by the thick words beside it, of the foam between their thick words.

## Main definitions

* `FoamCat.retractUp`, `FoamCat.retractDown`: the foams out of and onto the thick word of a
  product.

## Main results

* `FoamCat.retractUp_append`, `FoamCat.retractDown_append`: concatenations.
* `FoamCat.retractUp_spec`: **they split the idempotent of the product**.
* `FoamCat.HasRetract.whisk_right_transfer`, `FoamCat.HasRetract.whisk_left_transfer`: composed
  retracts against whiskering.
* `FoamCat.retractUp_whisk_retractDown`: **a whiskered step goes to the whiskered step**.
-/

universe u

noncomputable section

namespace FoamCat

open PresentedBicategory KacMoody FoamHomogeneous

namespace HasRetract

variable {k : Type u} [CommRing k] {n : ℕ} {o o' : Option (List ℕ)}
  {TA TA' WA WA' TB TB' WB WB' : List WebStep}

/-- A foam in the left part of a composed retract goes to the whiskering of its transfer. -/
theorem whisk_right_transfer {uA vA' uB vB f : FoamCell k}
    (huA : uA ∈ foamCells k n o' WA TA) (hvA' : vA' ∈ foamCells k n o' TA' WA')
    (huB : uB ∈ foamCells k n o WB TB) (hvB : vB ∈ foamCells k n o TB WB)
    (h₁ : FoamEq k n o WB WB (uB * vB) 1)
    (hf : f ∈ foamCells k n o' TA TA') (hWB : wordAct (webAct n) WB o = o') :
    FoamEq k n o (WA ++ WB) (WA' ++ WB)
      (whisk k [] WB uA * whisk k TA [] uB * whisk k [] TB f *
        (whisk k TA' [] vB * whisk k [] WB vA'))
      (whisk k [] WB (uA * f * vA')) := by
  have mA : whisk k [] WB uA ∈ foamCells k n o (WA ++ WB) (TA ++ WB) :=
    whisk_mem [] WB huA hWB (by simp) (by simp)
  have mA' : whisk k [] WB vA' ∈ foamCells k n o (TA' ++ WB) (WA' ++ WB) :=
    whisk_mem [] WB hvA' hWB (by simp) (by simp)
  have mf : whisk k [] WB f ∈ foamCells k n o (TA ++ WB) (TA' ++ WB) :=
    whisk_mem [] WB hf hWB (by simp) (by simp)
  have mB : whisk k TA' [] vB ∈ foamCells k n o (TA' ++ TB) (TA' ++ WB) :=
    whisk_mem TA' [] hvB rfl (by simp) (by simp)
  have ex : FoamEq k n o (TA ++ WB) (TA' ++ TB) (whisk k TA [] uB * whisk k [] TB f)
      (whisk k [] WB f * whisk k TA' [] uB) := (FoamEq.exchange huB hWB hf).symm
  have e₁ : FoamEq k n o (TA' ++ WB) (TA' ++ WB) (whisk k TA' [] uB * whisk k TA' [] vB) 1 := by
    simpa using h₁.whisk (X := TA' ++ WB) (Y := TA' ++ WB) TA' [] rfl (by simp) (by simp)
  refine (FoamEq.of_eq (by simp only [mul_assoc])).trans
    ((FoamEq.mul_left mA (ex.mul_right (mul_mem_cells mB mA'))).trans
      ((FoamEq.of_eq (by simp only [mul_assoc])).trans
        ((FoamEq.mul_left (mul_mem_cells mA mf) (e₁.mul_right mA')).trans ?_)))
  exact FoamEq.of_eq (by simp only [one_mul, map_mul])

/-- A foam in the right part of a composed retract goes to the whiskering of its transfer. -/
theorem whisk_left_transfer {uA vA uB vB' f : FoamCell k}
    (huA : uA ∈ foamCells k n o' WA TA) (hvA : vA ∈ foamCells k n o' TA WA)
    (huB : uB ∈ foamCells k n o WB TB) (hvB' : vB' ∈ foamCells k n o TB' WB')
    (h₁ : FoamEq k n o' WA WA (uA * vA) 1)
    (hf : f ∈ foamCells k n o TB TB') (hWB : wordAct (webAct n) WB o = o')
    (hWB' : wordAct (webAct n) WB' o = o') :
    FoamEq k n o (WA ++ WB) (WA ++ WB')
      (whisk k [] WB uA * whisk k TA [] uB * whisk k TA [] f *
        (whisk k TA [] vB' * whisk k [] WB' vA))
      (whisk k WA [] (uB * f * vB')) := by
  have hb := mul_mem_cells (mul_mem_cells huB hf) hvB'
  have mA : whisk k [] WB' vA ∈ foamCells k n o (TA ++ WB') (WA ++ WB') :=
    whisk_mem [] WB' hvA hWB' (by simp) (by simp)
  have mb : whisk k WA [] (uB * f * vB') ∈ foamCells k n o (WA ++ WB) (WA ++ WB') :=
    whisk_mem WA [] hb rfl (by simp) (by simp)
  have ex : FoamEq k n o (WA ++ WB) (TA ++ WB')
      (whisk k [] WB uA * whisk k TA [] (uB * f * vB'))
      (whisk k WA [] (uB * f * vB') * whisk k [] WB' uA) := FoamEq.exchange hb hWB huA
  have e₁ : FoamEq k n o (WA ++ WB') (WA ++ WB') (whisk k [] WB' uA * whisk k [] WB' vA) 1 := by
    simpa using h₁.whisk (X := WA ++ WB') (Y := WA ++ WB') [] WB' hWB' (by simp) (by simp)
  refine (FoamEq.of_eq (by simp only [map_mul, mul_assoc])).trans
    ((ex.mul_right mA).trans ((FoamEq.of_eq (mul_assoc _ _ _)).trans
      ((FoamEq.mul_left mb e₁).trans ?_)))
  exact FoamEq.of_eq (mul_one _)

end HasRetract

section Canonical

variable (k : Type u) [CommRing k] (n : ℕ) {m : ℕ}

open scoped Classical in
/-- The foams out of and onto the thick rung of a block, for a chosen retract of its idempotent in
the degree of the block if there is one. -/
def blockRetract (a : ℤˣ × Fin (m - 1) × ℕ) (lam : Fin m → ℤ) :
    FoamCell k × FoamCell k :=
  if h : HasRetractOfDeg k n (weightLabels n lam) (rungWord n (plainWord [a]) lam) (thickRung a lam)
      (diagramFoam n k lam (seqIdem k (glRoot m) lam [a] []))
      (divShift (QuantumGroup.glCartan m) [a]) then
    (h.choose, h.choose_spec.choose)
  else 0

/-- **The foam out of the thick word of a product of blocks**, composed from its blocks. -/
def retractUp : List (ℤˣ × Fin (m - 1) × ℕ) → (Fin m → ℤ) → FoamCell k
  | [], _ => 1
  | a :: w, lam =>
    whisk k [] (thickWord w lam)
        (blockRetract k n a (wordAct (act (glRoot m)) (plainWord w) lam)).1 *
      whisk k (rungWord n (plainWord [a]) (wordAct (act (glRoot m)) (plainWord w) lam)) []
        (retractUp w lam)

/-- **The foam onto the thick word of a product of blocks**, composed from its blocks. -/
def retractDown : List (ℤˣ × Fin (m - 1) × ℕ) → (Fin m → ℤ) → FoamCell k
  | [], _ => 1
  | a :: w, lam =>
    whisk k (rungWord n (plainWord [a]) (wordAct (act (glRoot m)) (plainWord w) lam)) []
        (retractDown w lam) *
      whisk k [] (thickWord w lam)
        (blockRetract k n a (wordAct (act (glRoot m)) (plainWord w) lam)).2

variable {k n}

/-- The foam out of the thick word of a concatenation. -/
theorem retractUp_append : ∀ (w w' : List (ℤˣ × Fin (m - 1) × ℕ)) (lam : Fin m → ℤ),
    retractUp k n (w ++ w') lam =
      whisk k [] (thickWord w' lam)
          (retractUp k n w (wordAct (act (glRoot m)) (plainWord w') lam)) *
        whisk k (rungWord n (plainWord w) (wordAct (act (glRoot m)) (plainWord w') lam)) []
          (retractUp k n w' lam)
  | [], _, _ => by simp [retractUp, rungWord, plainWord]
  | a :: w, w', lam => by
    rw [List.cons_append, retractUp, retractUp, retractUp_append w w' lam, thickWord_append,
      show plainWord (a :: w) = plainWord [a] ++ plainWord w by
        rw [← plainWord_append, List.singleton_append],
      rungWord_append, plainWord_append, wordAct_append]
    simp only [map_mul, whisk_whisk, List.nil_append, List.append_nil, mul_assoc]

/-- The foam onto the thick word of a concatenation. -/
theorem retractDown_append : ∀ (w w' : List (ℤˣ × Fin (m - 1) × ℕ)) (lam : Fin m → ℤ),
    retractDown k n (w ++ w') lam =
      whisk k (rungWord n (plainWord w) (wordAct (act (glRoot m)) (plainWord w') lam)) []
          (retractDown k n w' lam) *
        whisk k [] (thickWord w' lam)
          (retractDown k n w (wordAct (act (glRoot m)) (plainWord w') lam))
  | [], _, _ => by simp [retractDown, rungWord, plainWord]
  | a :: w, w', lam => by
    rw [List.cons_append, retractDown, retractDown, retractDown_append w w' lam, thickWord_append,
      show plainWord (a :: w) = plainWord [a] ++ plainWord w by
        rw [← plainWord_append, List.singleton_append],
      rungWord_append, plainWord_append, wordAct_append]
    simp only [map_mul, whisk_whisk, List.nil_append, List.append_nil, mul_assoc]

/-- The chosen retract of a block. -/
theorem blockRetract_spec (hR : RespectsRelations k n m) (a : ℤˣ × Fin (m - 1) × ℕ)
    {lam : Fin m → ℤ} (h : WordBounded n (plainWord [a]) lam) :
    (blockRetract k n a lam).1 ∈
        foamCells k n (weightLabels n lam) (thickRung a lam) (rungWord n (plainWord [a]) lam) ∧
      (blockRetract k n a lam).2 ∈
        foamCells k n (weightLabels n lam) (rungWord n (plainWord [a]) lam) (thickRung a lam) ∧
      IsDeg (blockRetract k n a lam).1 (-divShift (QuantumGroup.glCartan m) [a]) ∧
      IsDeg (blockRetract k n a lam).2 (divShift (QuantumGroup.glCartan m) [a]) ∧
      FoamEq k n (weightLabels n lam) (thickRung a lam) (thickRung a lam)
        ((blockRetract k n a lam).1 * (blockRetract k n a lam).2) 1 ∧
      FoamEq k n (weightLabels n lam) (rungWord n (plainWord [a]) lam)
        (rungWord n (plainWord [a]) lam)
        ((blockRetract k n a lam).2 * (blockRetract k n a lam).1)
        (diagramFoam n k lam (seqIdem k (glRoot m) lam [a] [])) := by
  have h₀ := HasRetractOfDeg.thickWord_spec hR [a] lam h |>.1
  rw [thickWord_cons, thickWord_nil, List.append_nil,
    show wordAct (act (glRoot m)) (plainWord []) lam = lam from rfl] at h₀
  rw [blockRetract, dif_pos h₀]
  exact h₀.choose_spec.choose_spec

/-- **The composed foams split the idempotent of the product.** -/
theorem retractUp_spec (hR : RespectsRelations k n m) :
    ∀ (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam : Fin m → ℤ), WordBounded n (plainWord w) lam →
      retractUp k n w lam ∈
          foamCells k n (weightLabels n lam) (thickWord w lam) (rungWord n (plainWord w) lam) ∧
        retractDown k n w lam ∈
          foamCells k n (weightLabels n lam) (rungWord n (plainWord w) lam) (thickWord w lam) ∧
        IsDeg (retractUp k n w lam) (-divShift (QuantumGroup.glCartan m) w) ∧
        IsDeg (retractDown k n w lam) (divShift (QuantumGroup.glCartan m) w) ∧
        FoamEq k n (weightLabels n lam) (thickWord w lam) (thickWord w lam)
          (retractUp k n w lam * retractDown k n w lam) 1 ∧
        FoamEq k n (weightLabels n lam) (rungWord n (plainWord w) lam)
          (rungWord n (plainWord w) lam) (retractDown k n w lam * retractUp k n w lam)
          (diagramFoam n k lam (seqIdem k (glRoot m) lam w []))
  | [], lam, _ => ⟨one_mem_cells _ _, one_mem_cells _ _, of_eq isDeg_one (by simp [divShift]),
      of_eq isDeg_one (by simp [divShift]), by simp [FoamEq, retractUp, retractDown],
      by simp [FoamEq, retractUp, retractDown, seqIdem]⟩
  | a :: w, lam, h => by
    rw [show a :: w = [a] ++ w from rfl, plainWord_append] at h
    obtain ⟨hw, ha⟩ := (Translation.good_append _ _).1 h
    obtain ⟨hu, hv, du, dv, h₁, h₂⟩ := retractUp_spec hR w lam hw
    set mu := wordAct (act (glRoot m)) (plainWord w) lam with hmu
    obtain ⟨hu', hv', du', dv', h₁', h₂'⟩ := blockRetract_spec hR a ha
    obtain ⟨hU, hV, hUV, hVU⟩ := HasRetractOfDeg.hcomp_data hu hv h₁ h₂ hu' hv' h₁' h₂'
      (wordAct_rungWord_of_bounded hw) (HasRetractOfDeg.thickWord_spec hR w lam hw).2
    have hword : rungWord n (plainWord (a :: w)) lam =
        rungWord n (plainWord [a]) mu ++ rungWord n (plainWord w) lam := by
      rw [show a :: w = [a] ++ w from rfl, plainWord_append, rungWord_append]
    have hidem : diagramFoam n k lam (seqIdem k (glRoot m) lam (a :: w) []) =
        whisk k [] (rungWord n (plainWord w) lam)
            (diagramFoam n k mu (seqIdem k (glRoot m) mu [a] [])) *
          whisk k (rungWord n (plainWord [a]) mu) []
            (diagramFoam n k lam (seqIdem k (glRoot m) lam w [])) := by
      rw [show a :: w = [a] ++ w from rfl, KacMoody.seqIdem_append, List.nil_append,
        show (seqIdem k (glRoot m) lam w (plainWord [a]) : GlCell k m) =
          whisk k (plainWord [a]) [] (seqIdem k (glRoot m) lam w []) by
            rw [whisk_seqIdem, List.append_nil],
        map_mul,
        diagramFoam_whisk hw (by simpa using seqIdem_mem_cells (k := k) (α := glRoot m) _ [a] []),
        diagramFoam_whisk (q := []) hw.source
          (by simpa using seqIdem_mem_cells (k := k) (α := glRoot m) lam w [])]
      simp [← hmu, rungWord]
    rw [hword, thickWord_cons, ← hmu, hidem]
    refine ⟨hU, hV, ?_, ?_, hUV, hVU⟩
    · exact of_eq (isDeg_mul (isDeg_whisk _ _ du') (isDeg_whisk _ _ du))
        (by rw [show a :: w = [a] ++ w from rfl, divShift_append]; ring)
    · exact of_eq (isDeg_mul (isDeg_whisk _ _ dv) (isDeg_whisk _ _ dv'))
        (by rw [show a :: w = [a] ++ w from rfl, divShift_append]; ring)

/-- **A whiskered step goes to the whiskering of the step** between the thick words. -/
theorem retractUp_whisk_retractDown (hR : RespectsRelations k n m)
    {wL w w' wR : List (ℤˣ × Fin (m - 1) × ℕ)} {lam : Fin m → ℤ} {γ : GlCell k m}
    (h : WordBounded n (plainWord (wL ++ (w ++ wR))) lam)
    (h' : WordBounded n (plainWord (wL ++ (w' ++ wR))) lam)
    (hγ : γ ∈ glCells k (wordAct (act (glRoot m)) (plainWord wR) lam) (plainWord w)
      (plainWord w')) :
    FoamEq k n (weightLabels n lam) (thickWord (wL ++ (w ++ wR)) lam)
      (thickWord (wL ++ (w' ++ wR)) lam)
      (retractUp k n (wL ++ (w ++ wR)) lam *
        diagramFoam n k lam (whisk k (plainWord wL) (plainWord wR) γ) *
        retractDown k n (wL ++ (w' ++ wR)) lam)
      (whisk k (thickWord wL (wordAct (act (glRoot m)) (plainWord (w ++ wR)) lam))
        (thickWord wR lam)
        (retractUp k n w (wordAct (act (glRoot m)) (plainWord wR) lam) *
          diagramFoam n k (wordAct (act (glRoot m)) (plainWord wR) lam) γ *
          retractDown k n w' (wordAct (act (glRoot m)) (plainWord wR) lam))) := by
  rw [plainWord_append] at h h'
  obtain ⟨hm, hl⟩ := (Translation.good_append _ _).1 h
  obtain ⟨hm', -⟩ := (Translation.good_append _ _).1 h'
  obtain ⟨hRb, hwb⟩ := (Translation.good_append _ _).1 (by rwa [plainWord_append] at hm)
  obtain ⟨-, hwb'⟩ := (Translation.good_append _ _).1 (by rwa [plainWord_append] at hm')
  set mu := wordAct (act (glRoot m)) (plainWord wR) lam with hmu
  have hkeep : wordAct (act (glRoot m)) (plainWord w') mu =
      wordAct (act (glRoot m)) (plainWord w) mu ∨ γ = 0 := by
    by_cases e : wordAct (act (glRoot m)) (plainWord w') mu =
        wordAct (act (glRoot m)) (plainWord w) mu
    · exact Or.inl e
    · exact Or.inr (eq_zero_of_mem_cells_of_wordAct_ne hγ (Ne.symm e))
  rcases hkeep with hkeep | rfl
  swap
  · exact FoamEq.of_eq (by simp)
  set nu := wordAct (act (glRoot m)) (plainWord (w ++ wR)) lam with hnu
  have hnu' : wordAct (act (glRoot m)) (plainWord (w' ++ wR)) lam = nu := by
    rw [hnu, plainWord_append, plainWord_append, wordAct_append, wordAct_append, ← hmu, hkeep]
  obtain ⟨uL, vL, -, -, eL, -⟩ := retractUp_spec hR wL nu hl
  obtain ⟨uR, vR, -, -, eR, -⟩ := retractUp_spec hR wR lam hRb
  obtain ⟨uM, -, -, -, -, -⟩ := retractUp_spec hR w mu hwb
  obtain ⟨-, vM', -, -, -, -⟩ := retractUp_spec hR w' mu hwb'
  obtain ⟨uM₀, -, -, -, -, -⟩ := retractUp_spec hR (w ++ wR) lam hm
  obtain ⟨-, vM₀', -, -, -, -⟩ := retractUp_spec hR (w' ++ wR) lam hm'
  have hγ' : diagramFoam n k mu γ ∈ foamCells k n (weightLabels n mu)
      (rungWord n (plainWord w) mu) (rungWord n (plainWord w') mu) := diagramFoam_mem hγ
  have hRact : wordAct (webAct n) (rungWord n (plainWord wR) lam) (weightLabels n lam) =
      weightLabels n mu := wordAct_rungWord_of_bounded hRb
  have hWR := (HasRetractOfDeg.thickWord_spec hR wR lam hRb).2
  have hW := (HasRetractOfDeg.thickWord_spec hR (w ++ wR) lam hm).2
  have hW' := (HasRetractOfDeg.thickWord_spec hR (w' ++ wR) lam hm').2
  rw [hnu'] at hW'
  have hfoam : diagramFoam n k lam (whisk k (plainWord wL) (plainWord wR) γ) =
      whisk k (rungWord n (plainWord wL) nu) []
        (whisk k [] (rungWord n (plainWord wR) lam) (diagramFoam n k mu γ)) := by
    rw [diagramFoam_whisk hRb hγ, whisk_whisk, ← plainWord_append, ← hnu]
    simp [hmu]
  have hmid : FoamEq k n (weightLabels n lam) (thickWord (w ++ wR) lam) (thickWord (w' ++ wR) lam)
      (retractUp k n (w ++ wR) lam *
        whisk k [] (rungWord n (plainWord wR) lam) (diagramFoam n k mu γ) *
        retractDown k n (w' ++ wR) lam)
      (whisk k [] (thickWord wR lam)
        (retractUp k n w mu * diagramFoam n k mu γ * retractDown k n w' mu)) := by
    rw [retractUp_append, retractDown_append, thickWord_append, thickWord_append]
    exact HasRetract.whisk_right_transfer uM vM' uR vR eR hγ' hWR
  have hwhisk : whisk k [] (rungWord n (plainWord wR) lam) (diagramFoam n k mu γ) ∈
      foamCells k n (weightLabels n lam) (rungWord n (plainWord (w ++ wR)) lam)
        (rungWord n (plainWord (w' ++ wR)) lam) :=
    whisk_mem [] _ hγ' hRact (by rw [plainWord_append, rungWord_append, ← hmu]; rfl)
      (by rw [plainWord_append, rungWord_append, ← hmu]; rfl)
  have houter := HasRetract.whisk_left_transfer uL vL uM₀ vM₀' eL hwhisk hW hW'
  rw [retractUp_append wL (w ++ wR), retractDown_append wL (w' ++ wR),
    thickWord_append wL (w ++ wR),
    thickWord_append wL (w' ++ wR), ← hnu, hnu', hfoam]
  refine houter.trans ((hmid.whisk (thickWord wL nu) [] rfl (by simp) (by simp)).trans ?_)
  exact FoamEq.of_eq (by simp [whisk_whisk])

end Canonical

end FoamCat

end
