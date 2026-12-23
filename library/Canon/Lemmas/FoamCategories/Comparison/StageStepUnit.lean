/-
The step of a crossing layer of a stage.
-/
import Canon.Lemmas.FoamCategories.Comparison.ForwardForms
import Canon.Lemmas.FoamCategories.Comparison.LayerLadders
import Canon.Lemmas.FoamCategories.Comparison.RetractSteps
import Canon.Lemmas.FoamCategories.Comparison.StageNaturality
import Canon.Lemmas.FoamCategories.Comparison.StageStrands

/-!
# The step of a crossing layer of a stage

At a layer of a stage that is a crossing of two forward strands a step between neighbouring states
is the cup or the cap between two products of divided powers, cut down to their thick words, which
are the words of the layer.  Both read as resolutions among the strands that stay, so the step acts
as a unit multiple of the differential of the crossing.

* `FoamCat.wordBounded_nodeWord`: a word defined on labels passes through bounded weights.
* `FoamCat.decide_strandCrossingSign_forward`: the sign of a crossing of forward strands.
* `FoamCat.exists_unit_stageStep`: **the step is a unit times the differential of the crossing**.
* `FoamCat.exists_unit_layerStep`: **the same in the middle of a layer.**
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory KacMoody Diagram.Layered FoamHomogeneous

section Bounds

variable {n M m : ℕ}

/-- Erasing zeros keeps the sum. -/
theorem sum_eraseZeros (l : List ℕ) : (eraseZeros l).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases hc : c = 0
    · simp [eraseZeros, hc] at ih ⊢
      exact ih
    · simp [eraseZeros, hc] at ih ⊢
      exact ih

/-- A block of letters between bounded weights passes through bounded weights. -/
theorem wordBounded_replicate (σ : ℤˣ) (i : Fin (m - 1)) : ∀ (r : ℕ) {nu : Fin m → ℤ},
    IsBounded M nu → IsBounded M (nu + ((r : ℤ) * (σ : ℤ)) • glRoot m i) →
      WordBounded M (List.replicate r (σ, i)) nu
  | 0, _, h, _ => h
  | r + 1, nu, h, h' => by
    have hr : IsBounded M (nu + ((r : ℤ) * (σ : ℤ)) • glRoot m i) := fun z => by
      have h₁ := h z
      have h₂ := h' z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul] at h₁ h₂ ⊢
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg, mul_one, mul_neg, one_mul, neg_mul] at h₂ ⊢ <;>
        rcases le_total 0 (glRoot m i z) with hz | hz <;> constructor <;> nlinarith [Nat.zero_le r]
    refine ⟨wordBounded_replicate σ i r h hr, ?_⟩
    show IsBounded M (wordAct (act (glRoot m)) ((σ, i) :: List.replicate r (σ, i)) nu)
    rw [← List.replicate_succ, wordAct_replicate]
    exact h'

/-- **A word defined on labels passes through bounded weights.** -/
theorem wordBounded_nodeWord (hnM : n ≤ M) : ∀ {w : List (ℤˣ × ℕ × ℕ)} {l l' : List ℕ},
    l.length = m → (∀ c ∈ l, c ≤ n) → wordLabels n w l = some l' →
      WordBounded M (plainWord (nodeWord m w)) (labelsWeight m l) ∧ ∀ c ∈ l', c ≤ n
  | [], l, l', hl, hb, h => by
    obtain rfl : l = l' := by simpa using h
    refine ⟨fun z => ⟨Int.natCast_nonneg _, Int.ofNat_le.2 ?_⟩, hb⟩
    rw [List.getD_eq_getElem _ _ (hl ▸ z.isLt)]
    exact (hb _ (List.getElem_mem _)).trans hnM
  | e :: w, l, l', hl, hb, h => by
    rw [wordLabels_cons] at h
    obtain ⟨l₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hw, hb₁⟩ := wordBounded_nodeWord hnM hl hb h₁
    obtain ⟨e₁, hl₁⟩ := weight_of_wordLabels hl h₁
    obtain ⟨e₂, hl₂⟩ := weight_of_rungLabels hl₁ h₂
    obtain ⟨σ, j, r⟩ := e
    have hj : j < m - 1 ∧ ∀ c ∈ l', c ≤ n := by
      revert h₂
      unfold rungLabels
      split
      · rename_i A B hA hB
        obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hA
        obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hB
        simp only at hj hj'
        intro h₂
        refine ⟨by omega, ?_⟩
        have hA' := hb₁ _ (List.getElem_mem hj)
        have hB' := hb₁ _ (List.getElem_mem hj')
        simp only at h₂ hA' hB'
        split_ifs at h₂ <;> simp only [Option.some.injEq] at h₂ <;> subst h₂ <;> intro c hc <;>
          rcases List.mem_or_eq_of_mem_set hc with hc | rfl <;>
          first
            | omega
            | (rcases List.mem_or_eq_of_mem_set hc with hc | rfl
               · exact hb₁ c hc
               · omega)
      · intro h₂
        simp at h₂
    have hn : nodeWord m ((σ, j, r) :: w) = (σ, ⟨j, hj.1⟩, r) :: nodeWord m w := by
      simp [nodeWord, hj.1]
    have hl' : IsBounded M (labelsWeight m l') := fun z => by
      refine ⟨Int.natCast_nonneg _, Int.ofNat_le.2 ?_⟩
      rw [List.getD_eq_getElem _ _ (hl₂ ▸ z.isLt)]
      exact (hj.2 _ (List.getElem_mem _)).trans hnM
    have ea : wordAct (act (glRoot m)) (plainWord (nodeWord m w)) (labelsWeight m l) =
        labelsWeight m l₁ := (wordAct_plainWord_nodeWord w hl rfl h₁ :)
    refine ⟨?_, hj.2⟩
    rw [hn, ← List.singleton_append, plainWord_append, WordBounded, Translation.good_append, ea]
    refine ⟨hw, ?_⟩
    rw [show plainWord [((σ, ⟨j, hj.1⟩, r) : ℤˣ × Fin (m - 1) × ℕ)] =
      List.replicate r (σ, ⟨j, hj.1⟩) by simp [plainWord]]
    refine wordBounded_replicate σ _ r (ea ▸ hw.target) ?_
    convert hl' using 1
    refine Eq.trans ?_ (Eq.symm e₂)
    simp [nodeWord, hj.1, QuantumGroup.Udot.wtDiv, mul_comm]
    rfl

end Bounds

variable {k : Type} [Field k] [CharZero k] {K : Type} [Field K] [Algebra k K] {n M m : ℕ}

/-- The opposite steps between two blocks, their thick words given by other names. -/
theorem retract_stepPair_of_eq {x : Fin M → K} {hx : AlgebraicIndependent k x} {lam : Fin m → ℤ}
    {l l' : List ℕ} {hl : l.sum ≤ M} (i : Fin (m - 1)) {A B : ℕ}
    (hab : (QuantumGroup.ReductiveDatum.gl m).coroot i lam = (B : ℤ) - A)
    (htot : (labels lam).sum ≤ M) (hlam : weightLabels M lam = some l)
    {W₀ W₁ : List (ℤˣ × Fin (m - 1) × ℕ)} (e₀ : W₀ = twoBlock 1 i A B)
    (e₁ : W₁ = twoBlock 1 i (A + 1) (B + 1)) (hd₀ : WordBounded M (plainWord W₀) lam)
    (hd : WordBounded M (plainWord W₁) lam) {X₀ X₁ : List WebStep} (t₀ : thickWord W₀ lam = X₀)
    (t₁ : thickWord W₁ lam = X₁) (h : wordAct (webAct M) X₀ (some l) = some l')
    (h' : wordAct (webAct M) X₁ (some l) = some l') :
    let f := retractUp k M W₀ lam *
      diagramFoam M k lam (cupDiagram k (glRoot m) lam 1 i A B) * retractDown k M W₁ lam
    let g := retractUp k M W₁ lam *
      diagramFoam M k lam (capDiagram k (glRoot m) lam 1 i A B) * retractDown k M W₀ lam
    ∃ (hf : f ∈ foamCells k M (some l) X₀ X₁) (hg : g ∈ foamCells k M (some l) X₁ X₀) (d d' : ℤ),
      IsDeg f d ∧ IsDeg g d' ∧ d + d' = 2 ∧
        ∀ N : ℕ, foamQuotMap h h' hx hl N f hf ≠ 0 ∧ foamQuotMap h' h hx hl N g hg ≠ 0 := by
  subst e₀ e₁ t₀ t₁
  exact retract_stepPair (hl := hl) 1 i A B (by simpa using hab) htot hlam hd₀ hd h h'

/-- **A multiple of a diagram between the idempotents acts on the thick words as the multiple of
the diagram.** -/
theorem foamQuotMap_retract_sandwichFamily {x : Fin M → K} {hx : AlgebraicIndependent k x}
    {lam : Fin m → ℤ} {l l' : List ℕ} {hl : l.sum ≤ M} (hlam : weightLabels M lam = some l)
    {W W' : List (ℤˣ × Fin (m - 1) × ℕ)} (hw : WordBounded M (plainWord W) lam)
    (hw' : WordBounded M (plainWord W') lam) {X X' : List WebStep} (eX : thickWord W lam = X)
    (eX' : thickWord W' lam = X') {h : wordAct (webAct M) X (some l) = some l'}
    {h' : wordAct (webAct M) X' (some l) = some l'} {D : (Fin m → ℤ) → GlCell k m}
    (hD : D lam ∈ glCells k lam (plainWord W) (plainWord W')) (r : k) (N : ℕ)
    (hm : retractUp k M W lam *
        diagramFoam M k lam (sandwichFamily (α := glRoot m) W W' (fun mu => r • D mu) lam) *
        retractDown k M W' lam ∈ foamCells k M (some l) X X')
    (hf : retractUp k M W lam * diagramFoam M k lam (D lam) * retractDown k M W' lam ∈
      foamCells k M (some l) X X') :
    foamQuotMap h h' hx hl N _ hm =
      (C r : MvPolynomial (Σ b, Fin (endColour l l' b)) k) • foamQuotMap h h' hx hl N _ hf := by
  have e := foamEq_retract_sandwich (k := k) hw hw' (Submodule.smul_mem _ r hD)
  rw [hlam, eX, eX'] at e
  have he : retractUp k M W lam * diagramFoam M k lam (r • D lam) * retractDown k M W' lam =
      r • (retractUp k M W lam * diagramFoam M k lam (D lam) * retractDown k M W' lam) := by
    rw [map_smul, mul_smul_comm, smul_mul_assoc]
  rw [← foamQuotMap_smul h h' (hx := hx) (hl := hl) N r (Submodule.smul_mem _ r hf)]
  exact foamQuotMap_congr h h' (e.trans (FoamEq.of_eq he))

variable {s : ℕ} {p q : List (Strand n)} {x y : Strand n} {over : Bool}
  {u v : List (Option (Strand n))}

/-- A crossing of two forward strands is positive when the first strand is behind, so the step of
the mirror crossing is the one of the differential. -/
theorem decide_strandCrossingSign_forward (hx : x.forward = true) (hy : y.forward = true) :
    decide (strandCrossingSign x y over = 1) = !over := by
  cases over <;> simp [strandCrossingSign, hx, hy]

/-- **The step of a crossing layer of a stage.**  Between neighbouring states the diagram of the
step (a cap at a positive, a cup at a negative crossing), cut down to the words of the layer, acts
on the middle piece as a unit multiple of the differential of the crossing. -/
theorem exists_unit_stageStep {z : Fin M → K} {hz : AlgebraicIndependent k z} (hnM : n ≤ M)
    (hp : p.length < 2 * s - 1) (hd : (p ++ [x, y] ++ q).length ≤ 2 * s)
    (he : Even (p ++ [x, y] ++ q).length)
    (hpath : IsTokenPath u [((p.map some, Piece.cross x y over,
      q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none) : TokenLayer n)] v)
    (τ τ' : StageStates [((p.map some, Piece.cross x y over,
      q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none) : TokenLayer n)])
    (hτ : ∀ i, TokenLayer.Fitting _ (τ i)) (hτ' : ∀ i, TokenLayer.Fitting _ (τ' i))
    {positive : Bool} (hs : CrossingStep positive (τ ⟨0, Nat.one_pos⟩) (τ' ⟨0, Nat.one_pos⟩))
    {hl : (u.map tokenLabel).sum ≤ M}
    {h : wordAct (webAct M) (TokenLayer.word _ (τ ⟨0, Nat.one_pos⟩)) (some (u.map tokenLabel)) =
      some (v.map tokenLabel)}
    {h' : wordAct (webAct M) (TokenLayer.word _ (τ' ⟨0, Nat.one_pos⟩))
      (some (u.map tokenLabel)) = some (v.map tokenLabel)}
    (e : MarkedWeb.SegmentEquiv (wordWeb h) (stageWeb hpath Nat.one_pos τ hτ))
    (e' : MarkedWeb.SegmentEquiv (wordWeb h') (stageWeb hpath Nat.one_pos τ' hτ'))
    {r : k} (hr : r ≠ 0)
    (hm :
      let lam := stageWeight s (p ++ [x, y] ++ q)
      let t := ((τ ⟨0, Nat.one_pos⟩).1 : ℕ)
      let t' := ((τ' ⟨0, Nat.one_pos⟩).1 : ℕ)
      let W := crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour t
      let W' := crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour t'
      retractUp k M W lam * diagramFoam M k lam (sandwichFamily (α := glRoot (2 * s)) W W'
          (fun mu => r • crossingStepDiagram k positive ⟨p.length, hp⟩ y.colour x.colour t t' mu)
          lam) * retractDown k M W' lam ∈
        foamCells k M (some (u.map tokenLabel)) (TokenLayer.word _ (τ ⟨0, Nat.one_pos⟩))
          (TokenLayer.word _ (τ' ⟨0, Nat.one_pos⟩))) :
    ∃ c : kˣ, ∀ P : MvPolynomial (crossingWeb y.colour x.colour (τ ⟨0, Nat.one_pos⟩)).Var k,
      foamQuotMap h h' hz hl n _ hm (bimoduleClass h n
          (e.invMap.polyMap k ((stageStrandReading hpath τ hτ).coreHom k P))) =
        bimoduleClass h' n (e'.invMap.polyMap k ((stageStrandReading hpath τ' hτ').coreHom k
          ((c : k) • ColouredKR.crossingDifferential k n y.colour x.colour positive
            (τ ⟨0, Nat.one_pos⟩) (τ' ⟨0, Nat.one_pos⟩) (Finsupp.single ∅ P) ∅))) := by
  obtain ⟨hx, hy, ht⟩ := hτ ⟨0, Nat.one_pos⟩
  obtain ⟨-, -, ht'⟩ := hτ' ⟨0, Nat.one_pos⟩
  have hb₁ := (τ ⟨0, Nat.one_pos⟩).2
  have hb₂ := (τ' ⟨0, Nat.one_pos⟩).2
  have hn : 0 < n := x.colour_pos.trans x.colour_lt
  have hlen := length_stageObject (s := s) he hd
  have hob : ∀ c ∈ stageObject s (p ++ [x, y] ++ q), c ≤ n := fun c hc =>
    le_of_mem_stageObject _ hc
  have hlab : labels (stageWeight s (p ++ [x, y] ++ q)) = stageObject s (p ++ [x, y] ++ q) :=
    labels_labelsWeight hlen
  have hu : u.map tokenLabel = eraseZeros (stageObject s (p ++ [x, y] ++ q)) := by
    rw [hpath.1, ← map_tokenLabel_stageTokens hn]
    refine congrArg _ ?_
    simp [TokenLayer.dom, TokenLayer.tokensIn, Piece.cross, stageTokens,
      show p.length + (q.length + 1 + 1) = p.length + 2 + q.length by omega]
  have hlam : weightLabels M (stageWeight s (p ++ [x, y] ++ q)) = some (u.map tokenLabel) := by
    rw [weightLabels, if_pos, hlab, hu]
    exact ((wordBounded_nodeWord hnM (w := []) hlen hob rfl).1 :)
  have htot : (labels (stageWeight s (p ++ [x, y] ++ q))).sum ≤ M := by
    rw [hlab, ← sum_eraseZeros, ← hu]
    exact hl
  have key : ∀ t : CrossingState y.colour x.colour, y.colour + t.1 ≤ n →
      WordBounded M (plainWord (crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour t.1))
          (stageWeight s (p ++ [x, y] ++ q)) ∧
        thickWord (crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour t.1)
            (stageWeight s (p ++ [x, y] ++ q)) =
          TokenLayer.word (p.map some, Piece.cross x y over,
            q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none) t := by
    intro t htn
    rw [← nodeWord_crossingLetters hp]
    exact ⟨(wordBounded_nodeWord hnM hlen hob (wordLabels_crossing s p x y q hx hy t htn)).1,
      thickWord_crossing s p x y over q _ hx hy t htn hlen⟩
  obtain ⟨hw, eX⟩ := key _ ht
  obtain ⟨hw', eX'⟩ := key _ ht'
  have hco : (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot ⟨p.length, hp⟩
      (stageWeight s (p ++ [x, y] ++ q)) = (x.colour : ℤ) - y.colour :=
    coroot_stageWeight_forward hp hx hy
  have hscale : ∀ (c : kˣ) (Q : MvPolynomial (crossingWeb y.colour x.colour
      (τ' ⟨0, Nat.one_pos⟩)).Var k),
      (C r : MvPolynomial (Σ b, Fin (endColour (u.map tokenLabel) (v.map tokenLabel) b)) k) •
        bimoduleClass h' n (e'.invMap.polyMap k
          ((stageStrandReading hpath τ' hτ').coreHom k ((c : k) • Q))) =
      bimoduleClass h' n (e'.invMap.polyMap k ((stageStrandReading hpath τ' hτ').coreHom k
        (((Units.mk0 r hr * c : kˣ) : k) • Q))) := fun c Q => by
    rw [← bimoduleClass_boundaryInclusion_mul]
    simp [smul_eq_C_mul, MarkedWeb.boundaryInclusion, mul_assoc]
  cases positive
  · simp only [CrossingStep, Bool.false_eq_true, if_false] at hs
    obtain ⟨hf, hg, d, d', df, dg, hsum, hne⟩ := retract_stepPair_of_eq (k := k) (hx := hz)
      (hl := hl) ⟨p.length, hp⟩
      (A := y.colour + (τ ⟨0, Nat.one_pos⟩).1 - x.colour) (B := (τ ⟨0, Nat.one_pos⟩).1)
      (by omega) htot hlam rfl (congrArg₂ (twoBlock 1 _) (by omega) (by omega)) hw hw' eX eX' h h'
    obtain ⟨c, hc⟩ := StrandReading.exists_unit_strandStep k (positive := false) (N := n)
      (t := τ ⟨0, Nat.one_pos⟩) (t' := τ' ⟨0, Nat.one_pos⟩) (by simpa [CrossingStep] using hs)
      ht ht'
      (stageStrandReading hpath τ hτ) (stageStrandReading hpath τ' hτ') e e' hf hg df.mem dg.mem
      hsum (hne n).1 (hne n).2
    refine ⟨Units.mk0 r hr * c, fun P => ?_⟩
    rw [← hscale c, ← hc P, foamQuotMap_retract_sandwichFamily hlam hw hw' eX eX'
      (D := crossingStepDiagram k false ⟨p.length, hp⟩ y.colour x.colour
        (τ ⟨0, Nat.one_pos⟩).1 (τ' ⟨0, Nat.one_pos⟩).1) ?_ r n hm hf, LinearMap.smul_apply]
    · rfl
    show cupDiagram k (glRoot (2 * s)) _ 1 ⟨p.length, hp⟩ _ _ ∈ _
    rw [show crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour
        ((τ' ⟨0, Nat.one_pos⟩).1 : ℕ) = twoBlock 1 _
          (y.colour + (τ ⟨0, Nat.one_pos⟩).1 - x.colour + 1) ((τ ⟨0, Nat.one_pos⟩).1 + 1) from
      congrArg₂ (twoBlock 1 _) (by omega) (by omega), plainWord_twoBlock, plainWord_twoBlock]
    exact cupDiagram_mem_cells _ _ _ _ _
  · simp only [CrossingStep, if_true] at hs
    obtain ⟨hg, hf, d', d, dg, df, hsum, hne⟩ := retract_stepPair_of_eq (k := k) (hx := hz)
      (hl := hl) ⟨p.length, hp⟩
      (A := y.colour + (τ' ⟨0, Nat.one_pos⟩).1 - x.colour) (B := (τ' ⟨0, Nat.one_pos⟩).1)
      (by omega) htot hlam rfl (congrArg₂ (twoBlock 1 _) (by omega) (by omega)) hw' hw eX' eX h' h
    obtain ⟨c, hc⟩ := StrandReading.exists_unit_strandStep k (positive := true) (N := n)
      (t := τ ⟨0, Nat.one_pos⟩) (t' := τ' ⟨0, Nat.one_pos⟩) (by simpa [CrossingStep] using hs)
      ht ht'
      (stageStrandReading hpath τ hτ) (stageStrandReading hpath τ' hτ') e e' hf hg df.mem dg.mem
      (by omega) (hne n).2 (hne n).1
    refine ⟨Units.mk0 r hr * c, fun P => ?_⟩
    rw [← hscale c, ← hc P, foamQuotMap_retract_sandwichFamily hlam hw hw' eX eX'
      (D := crossingStepDiagram k true ⟨p.length, hp⟩ y.colour x.colour
        (τ ⟨0, Nat.one_pos⟩).1 (τ' ⟨0, Nat.one_pos⟩).1) ?_ r n hm hf, LinearMap.smul_apply]
    · rfl
    show capDiagram k (glRoot (2 * s)) _ 1 ⟨p.length, hp⟩ _ _ ∈ _
    rw [show crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour
        ((τ ⟨0, Nat.one_pos⟩).1 : ℕ) = twoBlock 1 _
          (y.colour + (τ' ⟨0, Nat.one_pos⟩).1 - x.colour + 1) ((τ' ⟨0, Nat.one_pos⟩).1 + 1) from
      congrArg₂ (twoBlock 1 _) (by omega) (by omega), plainWord_twoBlock, plainWord_twoBlock]
    exact capDiagram_mem_cells _ _ _ _ _

/-- **The step in the middle of a layer.**  The diagram of the step of the mirror crossing, cut
down to the words of the layer, acts through the equivalences of the layer as the map of the middle
piece for a unit multiple of the differentials. -/
theorem exists_unit_layerStep {z : Fin M → K} {hz : AlgebraicIndependent k z} (hn : 0 < n)
    (hnM : n ≤ M) (hp : p.length < 2 * s - 1) (hd : (p ++ [x, y] ++ q).length ≤ 2 * s)
    (he : Even (p ++ [x, y] ++ q).length) {l : TokenLayer n}
    (hl : l = (p.map some, Piece.cross x y over,
      q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none))
    {t t' : TokenLayer.State l} (ht : TokenLayer.Fitting l t) (ht' : TokenLayer.Fitting l t')
    {T T' : CrossingState y.colour x.colour} (eT : HEq t T) (eT' : HEq t' T')
    (hs : CrossingStep (decide (strandCrossingSign x y over = 1)) T T')
    {hm : ((TokenLayer.dom l).map tokenLabel).sum ≤ M} {r : k} (hr : r ≠ 0)
    (hρ :
      let lam := stageWeight s (p ++ [x, y] ++ q)
      let W := crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour (T.1 : ℕ)
      let W' := crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour (T'.1 : ℕ)
      retractUp k M W lam * diagramFoam M k lam (sandwichFamily (α := glRoot (2 * s)) W W'
          (fun mu => r • crossingStepDiagram k (!over) ⟨p.length, hp⟩ y.colour x.colour (T.1 : ℕ)
            (T'.1 : ℕ) mu) lam) * retractDown k M W' lam ∈
        foamCells k M (some ((TokenLayer.dom l).map tokenLabel)) (TokenLayer.word l t)
          (TokenLayer.word l t')) :
    ∃ c : kˣ, ∀ P, foamQuotMap (wordAct_layer hn hnM l t ht) (wordAct_layer hn hnM l t' ht')
        hz hm n _ hρ (bimoduleClass _ n (layerPieceHom hn hnM l t ht (.inr (.inr ())) P)) =
      bimoduleClass _ n (layerPieceHom hn hnM l t' ht' (.inr (.inr ()))
        (TokenLayer.pieceStep
          (fun a b o u u' => (c : k) • ColouredKR.crossingDifferential k n a b o u u') l t t'
          (.inr (.inr ())) (Finsupp.single ∅ P) ∅)) := by
  subst hl
  obtain rfl := eq_of_heq eT
  obtain rfl := eq_of_heq eT'
  obtain ⟨hx, hy, -⟩ := id ht
  have e₀ : decide (strandCrossingSign x y over = 1) = !over :=
    decide_strandCrossingSign_forward hx hy
  have h₁ : wordAct (webAct M) (TokenLayer.word _ (singleState _ t ⟨0, Nat.one_pos⟩))
      (some ((TokenLayer.dom ((p.map some, Piece.cross x y over,
        q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none) :
          TokenLayer n)).map tokenLabel)) = _ := wordAct_layer hn hnM _ t ht
  have h₁' : wordAct (webAct M) (TokenLayer.word _ (singleState _ t' ⟨0, Nat.one_pos⟩))
      (some ((TokenLayer.dom ((p.map some, Piece.cross x y over,
        q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none) :
          TokenLayer n)).map tokenLabel)) = _ := wordAct_layer hn hnM _ t' ht'
  let e : MarkedWeb.SegmentEquiv (wordWeb h₁) (stageWeb (isTokenPath_singleton _) Nat.one_pos
      (singleState _ t) (fitting_singleState _ t ht)) := layerEquiv hn hnM _ t ht
  let e' : MarkedWeb.SegmentEquiv (wordWeb h₁') (stageWeb (isTokenPath_singleton _) Nat.one_pos
      (singleState _ t') (fitting_singleState _ t' ht')) := layerEquiv hn hnM _ t' ht'
  rw [e₀] at hs
  obtain ⟨c, hc⟩ := exists_unit_stageStep (k := k) (hz := hz) (hl := hm) hnM hp hd he
    (isTokenPath_singleton _) (singleState _ t) (singleState _ t') (fitting_singleState _ t ht)
    (fitting_singleState _ t' ht') (positive := !over) hs (h := h₁) (h' := h₁') e e' hr hρ
  refine ⟨c, fun P => ?_⟩
  refine (congrArg (fun Q => foamQuotMap _ _ hz hm n _ hρ (bimoduleClass _ n Q))
    (layerPieceHom_cross hn hnM t ht P)).trans ((hc P).trans ?_)
  refine (congrArg (bimoduleClass _ n) ((layerPieceHom_cross hn hnM t' ht' _).trans ?_)).symm
  rw [← e₀]
  rfl

end FoamCat

end
