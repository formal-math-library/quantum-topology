/-
The signs of solutions on unions with long necks which only differ on one half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedHalf

/-!
# Relative signs survive gluing

Two solutions on a half of a twisted space are glued to the same solution on another half along a
long neck.  Then the product of the signs of the glued forms is the relative sign of the linearised
problems with insertions on the half.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsCountData.eventually_insertionSign_mul_eq`: the signs of
  the glued forms.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c₀ : N → ℍ[ℝ]}
  {κ : Type} {L : TwistedHalf f A c₀} {R : TwistedHalf f' A' c₀} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [Fintype κ] {hf : IsLocalFrameOn J E' ∞ f univ}
  {hf' : IsLocalFrameOn J E' ∞ f' univ} {S : SliceTerm hf pairTwist} {S' : SliceTerm hf' pairTwist}
  {V V' : Set N} {n : List (Place L.toPiece)} {n' : List (Place R.toPiece)}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin n.length) κ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin n'.length) κ ℂ}
  {x : Fin 4 → L.toPiece → ℍ[ℝ]} {a : Bool → Fin 4 → L.toPiece → ℍ[ℝ]}
  {p : Bool → Fin n.length → L.toPiece} {y b : Fin 4 → R.toPiece → ℍ[ℝ]}
  {p' : Fin n'.length → R.toPiece} {K c δ : ℝ≥0}
  {l₁ : Bool → TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn →L[ℝ]
    Fin n.length → ℍ[ℝ] × ℂ}
  {l₂ : TwistedJets (twistForm pairTwist) imaginaryForms R.toPiece.isLocalFrameOn →L[ℝ]
    Fin n'.length → ℍ[ℝ] × ℂ}

/-- The signs of solutions on a union which only differ on the left half. -/
private theorem eventually_sign_mul_eq (hL : L.IsCountData S V n P₁ C₁)
    (hR : R.IsCountData S' V' n' P₂ C₂)
    (ha : ∀ j, IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime x (a j) (p j))
    (hb : IsRegularToward R.toPiece.isLocalFrameOn P₂ C₂ R.neckTime y b p')
    (hxy : ∀ m t t' z, 1 ≤ t → 1 ≤ t' → x m (L.neck (t, z)) = y m (R.neck (t', z)))
    (hn : IsNear L.toPiece.frame (a true) (a false)) (hδ : 0 < δ)
    (hPK : P₁.majorant.bound + P₂.majorant.bound ≤ 4 * K)
    (h₁ : ∀ᶠ r in atTop, ∀ j, IsApproximateInsertion L.toPiece.isLocalFrameOn P₁ C₁
      (truncate L.neckTime r x (a j)) (fun v i => frameShift L.toPiece.frame (p j i) (v i)) (l₁ j)
        K c 1 δ)
    (h₂ : ∀ᶠ r in atTop, IsApproximateInsertion R.toPiece.isLocalFrameOn P₂ C₂
      (truncate R.neckTime r y b) (fun v i => frameShift R.toPiece.frame (p' i) (v i)) l₂ K c 1 δ)
    {β : ℝ} (hβ0 : 0 < β) (hβ : ∀ᶠ r in atTop, ∀ j D', IsLinearization L.toPiece.isLocalFrameOn P₁
      (truncate L.neckTime r x (a j)) D' →
        ‖border D' (l₁ j) (C₁.derivPoints pairTwist (a j) (p j))‖ ≤ β) :
    ∀ᶠ T in atTop, ∀ (X : TwistedSpace) i k σ P
      (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin n.length ⊕ Fin n'.length) κ ℂ),
      L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C → ∃ D D',
        IsLinearization L.toPiece.isLocalFrameOn P₁ (truncate L.neckTime (T / 4) x (a false)) D ∧
        IsLinearization L.toPiece.isLocalFrameOn P₁ (truncate L.neckTime (T / 4) x (a true)) D' ∧
        D' - D ∈ approximable _ _ ∧
        insertionSign P C (gluedForm i k L.neckTime R.neckTime σ (T / 4) x (a false) y b)
            (gluedPoints i k L.toPiece.frame R.toPiece.frame (p false) p' 0) X.isTwist
            X.isComplexField *
          insertionSign P C (gluedForm i k L.neckTime R.neckTime σ (T / 4) x (a true) y b)
            (gluedPoints i k L.toPiece.frame R.toPiece.frame (p true) p' 0) X.isTwist
            X.isComplexField =
          relSign (border D (l₁ false) (C₁.derivPoints pairTwist (a false) (p false)))
            (border D' (l₁ true) (C₁.derivPoints pairTwist (a true) (p true))) := by
  obtain ⟨D, hD0, hD⟩ := exists_abs_deriv_neck_le
  obtain ⟨S₁, hS₁⟩ := L.exists_isSobolevPiece_univ
  obtain ⟨S₂, hS₂⟩ := R.exists_isSobolevPiece_univ
  obtain ⟨r₁, hr₁⟩ := hL.exists_region_subset
  obtain ⟨r₂, hr₂⟩ := hR.exists_region_subset
  have h4 : Tendsto (fun T : ℝ => T / 4) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [h4.eventually h₁, h4.eventually h₂, h4.eventually hβ,
    eventually_gt_atTop (4 * r₁), eventually_gt_atTop (2 * r₂), eventually_ge_atTop 4,
    eventually_gt_atTop (1 + D + 16 * D * K + 8 * (c * (‖symbolSum‖ * D))),
    eventually_ge_atTop (128 * (c ^ 2 * (‖symbolSum‖ * D)) / δ),
    eventually_gt_atTop (4 * β ^ 2 * (c + 1) ^ 2 * (8 * c + 1) * (‖symbolSum‖ * D))]
    with T h₁ h₂ hβ hTr₁ hTr₂ hT4 hTD hTδ hTβ X i k σ P C h
  have hl := h.isLongNeck
  have hT0 : 0 < T := by linarith
  rw [div_le_iff₀ (NNReal.coe_pos.2 hδ), mul_comm T] at hTδ
  have hK₀ := X.isExhaustion.isEmbedded X.isLocalFrameOn (IsSobolevPiece.of_neckHalves
    X.isLocalFrameOn L.toPiece.isLocalFrameOn R.toPiece.isLocalFrameOn
    (hS₁.mono subset_rfl (le_max_left _ _)) (hS₂.mono subset_rfl (le_max_right S₁ S₂))
    (by linarith) hl.time hl.left hl.right) pairTwist
  have hK₁ := L.isExhaustion.isEmbedded L.toPiece.isLocalFrameOn hS₁ pairTwist
  have hd₁ := denseRange_smoothJet (he := L.toPiece.isLocalFrameOn) L.toPiece.isTwist
    L.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection L.isExhaustion
  have hs₁ : ∀ z ∈ ⋃ a, C₁.region a, L.neckTime z < T / 4 := fun z hz => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hz
    have h12 : L.neckTime z ≤ r₁ := hr₁ a ha
    linarith
  have hs₂ : ∀ z ∈ ⋃ a, C₂.region a, R.neckTime z < T / 2 := fun z hz => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hz
    have h12 : R.neckTime z ≤ r₂ := hr₂ a ha
    linarith
  have hxy' := fun m z => h.symm_eq_symm (hxy m) (z := z)
  have hA := fun j => hl.isConnection_gluedForm (r := T / 4) (by linarith) (by linarith) hxy'
    (ha j).hasEndLimit.isConnection (ha j).isSolution.isConnection hb.hasEndLimit.isConnection
    hb.isSolution.isConnection
  have hAB := fun j z hz => hl.gluedForm_left (r := T / 4) (a := a j) (b := b) (by linarith)
    (by linarith) hxy' (z := z) hz
  have hAB₂ := fun j z hz => hl.gluedForm_right (r := T / 4) (a := a j) (b := b) (by linarith)
    (by linarith) hxy' (z := z) hz
  obtain ⟨l, hA', hrel⟩ := hl.exists_relSign_eq hD h.isLocalOver hL.isEndTerm.isLocalOver
    hR.isEndTerm.isLocalOver h.isCarriedBy_left h.isCarriedBy_right (h.bound_eq.trans_le hPK)
    X.isTwist L.toPiece.isTwist R.toPiece.isTwist hK₀ hK₁
    (R.isExhaustion.isEmbedded R.toPiece.isLocalFrameOn hS₂ pairTwist) X.denseRange_smoothJet hd₁
    (denseRange_smoothJet R.toPiece.isTwist
      R.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection R.isExhaustion) hA
    h.isAdmissible hL.isAdmissible hR.isAdmissible (fun a k => hL.runsIn a k)
    (fun a k => hR.runsIn a k) h.isImage_left h.isImage_right
    (fun z hz => (hs₁ z hz).trans (by linarith)) hs₂ h₁ h₂ hAB hAB₂ (fun z hz m => by
      rw [truncate_eq_right _ _ (by linarith), truncate_eq_right _ _ (by linarith)])
    (ψ := fun j => gluedPoints i k L.toPiece.frame R.toPiece.frame (p j) p') (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) hTD hTδ hβ0 hTβ
  have hm := fun j => (hA' j).isSliceBound.memLp_deformationPotential (hA j)
  have hnT := fun j => (ha j).hasEndLimit.isNear_truncate L.isNeckTimeFunction
    (ha j).isSolution.isConnection (r := T / 4) (by linarith)
  have hnX := hl.isNear hT0 (hA true) (hA false) ((hnT true).trans (hn.trans (hnT false).symm))
    (hAB true) (hAB false) fun z hz m => (hAB₂ true z hz m).trans (hAB₂ false z hz m).symm
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, ∀ m z, ‖gluedForm i k L.neckTime R.neckTime σ (T / 4) x (a false) y b m
      z‖ ≤ B₀ := by
    obtain ⟨K₁, h1⟩ := (ha false).exists_norm_truncate_le (r := T / 4) (by linarith)
    obtain ⟨K₂, h2⟩ := hb.exists_norm_truncate_le (r := T / 4) (by linarith)
    exact ⟨max K₁ K₂, norm_gluedForm_le (fun m z => (h1 m z).trans (le_max_left _ _))
      fun m z => (h2 m z).trans (le_max_right _ _)⟩
  have hX := sub_mem (hnX.sliceDeriv_sub_mem_approximable (P := P) X.isExhaustion X.isEndSystem.smul
    hN hB₀ X.isTwist (hA true) (hA false) (hm true) (hm false) hK₀ X.denseRange_smoothJet
    h.hasCompactDomain) ((IsNear.refl _).sliceDeriv_sub_mem_approximable (P := P) X.isExhaustion
    X.isEndSystem.smul hN hB₀ X.isTwist (hA false) (hA false) (hm false) (hm false) hK₀
    X.denseRange_smoothJet h.hasCompactDomain)
  rw [sub_sub_sub_cancel_right] at hX
  have hS := fun j => isLinearization_sliceDeriv (P := P) X.isTwist (hA j) (hm j) hK₀
    X.denseRange_smoothJet
  have hS₁ := fun j => isLinearization_sliceDeriv (P := P₁) L.toPiece.isTwist (h₁ j).isConnection
    ((h₁ j).isSliceBound.memLp_deformationPotential (h₁ j).isConnection) hK₁ hd₁
  have hm' : ∀ j, C₁.derivPoints pairTwist (truncate L.neckTime (T / 4) x (a j))
      (fun i => frameShift L.toPiece.frame (p j i) ((0 : Fin n.length → ℍ[ℝ]) i)) =
        C₁.derivPoints pairTwist (a j) (p j) := fun j => by
    have h5 : (fun i => frameShift L.toPiece.frame (p j i) ((0 : Fin n.length → ℍ[ℝ]) i)) = p j :=
      funext fun i => frameShift_zero
    rw [h5]
    exact hL.isAdmissible.derivPoints_congr (fun a k => hL.runsIn a k) (h₁ j).isConnection
      (fun z hz m => truncate_eq_left _ _ (le_of_lt (hs₁ z hz)) m)
      fun i => hL.isAdmissible.domain_subset i ((ha j).mem_domain i)
  have hsgn := (hA' false).insertionSign_mul_eq (hA' true) h.isAdmissible X.isTwist X.isComplexField
    hK₀ X.denseRange_smoothJet (hS false) (hS true) (isAlmostComplex_sliceDeriv (hA false) X.isTwist
      hK₀ X.denseRange_smoothJet h.hasCompactDomain X.isExhaustion X.isComplexField (hm false) 0) hX
  simp only [hm'] at hrel
  obtain ⟨e1, e2⟩ := hrel _ _ _ _ (hS false) (hS true) (hS₁ false) (hS₁ true)
    (hβ _ _ (hS₁ false)) (hβ _ _ (hS₁ true)) hX
  exact ⟨_, _, hS₁ false, hS₁ true, e1, hsgn.trans e2⟩

variable {D : Bool → TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn →L[ℝ]
    TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame)}
  {l : Bool → TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn →L[ℝ]
    Fin n.length → ℍ[ℝ] × ℂ}

/-- The linearised problems at solutions on a half which are cut off far out. -/
private theorem truncate_spec (hL : L.IsCountData S V n P₁ C₁)
    (ha : ∀ j, IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime x (a j) (p j))
    (hδ : 0 < δ) (h₁ : ∀ᶠ r in atTop, ∀ j, IsApproximateInsertion L.toPiece.isLocalFrameOn P₁ C₁
      (truncate L.neckTime r x (a j)) (fun v i => frameShift L.toPiece.frame (p j i) (v i)) (l₁ j)
        K c 1 δ)
    (hl : ∀ j, IsInsertionLinearization P₁ C₁ (a j) (p j) (D j) (l j)) :
    (∀ j, (border (D j) (l₁ j) (C₁.derivPoints pairTwist (a j) (p j))).IsInvertible ∧
      (border (D j) (l j) (C₁.derivPoints pairTwist (a j) (p j))).IsInvertible ∧
      relSign (border (D j) (l₁ j) (C₁.derivPoints pairTwist (a j) (p j)))
        (border (D j) (l j) (C₁.derivPoints pairTwist (a j) (p j))) = 1) ∧
    ∀ j, ∀ U ∈ 𝓝 (D j), ∀ᶠ r in atTop, ∀ D', IsLinearization L.toPiece.isLocalFrameOn P₁
      (truncate L.neckTime r x (a j)) D' → D' ∈ U := by
  obtain ⟨S₁, hS₁⟩ := L.exists_isSobolevPiece_univ
  obtain ⟨N, hN⟩ := L.exists_structureFunction_le
  obtain ⟨r₁, hr₁⟩ := hL.exists_region_subset
  have hK₁ := L.isExhaustion.isEmbedded L.toPiece.isLocalFrameOn hS₁ pairTwist
  have hd₁ := denseRange_smoothJet (he := L.toPiece.isLocalFrameOn) L.toPiece.isTwist
    L.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection L.isExhaustion
  have hm : ∀ j, MemLp (deformationPotential L.toPiece.isLocalFrameOn (a j)) ∞
      (frameVolume L.toPiece.frame) := fun j => by
    obtain ⟨K, hK⟩ := (ha j).exists_norm_le
    exact memLp_top_deformationPotential
      (fun n => ((ha j).isSolution.isConnection n).1.continuous) hN hK
  refine ⟨fun j => (ha j).relSign_border_eq_one L.toPiece.isTwist L.isNeckTimeFunction
    hL.isEndTerm.isLocalOver (hm j) hK₁ hd₁ hL.isAdmissible (fun a k => hL.runsIn a k) hr₁ hδ
    (ψ := fun v i => frameShift L.toPiece.frame (p j i) (v i)) (funext fun i => frameShift_zero)
    (h₁.mono fun r h => h j) (hl j), fun j U hU => ?_⟩
  filter_upwards [(ha j).hasEndLimit.eventually_mem L.toPiece.isTwist L.isNeckTimeFunction
    hL.isEndTerm.isLocalOver (ha j).isSolution.isConnection (ha j).isSolution.selfDualCurvature_add
    (hm j) hK₁ hd₁ (hl j).isLinearization hU, h₁] with r h3 h4 D' hD'
  exact h3 D' ((h4 j).isSliceBound.memLp_deformationPotential (h4 j).isConnection) hD'

/-- **The signs of solutions on unions** which only differ on the left half: their product is the
relative sign on the half. -/
theorem TwistedHalf.IsCountData.eventually_insertionSign_mul_eq (hL : L.IsCountData S V n P₁ C₁)
    (hR : R.IsCountData S' V' n' P₂ C₂)
    (ha : ∀ j, IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime x (a j) (p j))
    (hb : IsRegularToward R.toPiece.isLocalFrameOn P₂ C₂ R.neckTime y b p')
    (hxy : ∀ m t t' z, 1 ≤ t → 1 ≤ t' → x m (L.neck (t, z)) = y m (R.neck (t', z)))
    (hn : IsNear L.toPiece.frame (a true) (a false))
    (hX : ∃ᶠ T in atTop, ∃ (X : TwistedSpace) (i : _) (k : _) (σ : _) (P : _)
      (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin n.length ⊕ Fin n'.length) κ ℂ),
      L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C)
    (hl : ∀ j, IsInsertionLinearization P₁ C₁ (a j) (p j) (D j) (l j)) :
    D true - D false ∈ approximable _ _ ∧
      (∀ j, (border (D j) (l j) (C₁.derivPoints pairTwist (a j) (p j))).IsInvertible) ∧
      ∀ᶠ T in atTop, ∀ (X : TwistedSpace) i k σ P
        (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin n.length ⊕ Fin n'.length) κ ℂ),
        L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C →
          insertionSign P C (gluedForm i k L.neckTime R.neckTime σ (T / 4) x (a false) y b)
              (gluedPoints i k L.toPiece.frame R.toPiece.frame (p false) p' 0) X.isTwist
              X.isComplexField *
            insertionSign P C (gluedForm i k L.neckTime R.neckTime σ (T / 4) x (a true) y b)
              (gluedPoints i k L.toPiece.frame R.toPiece.frame (p true) p' 0) X.isTwist
              X.isComplexField =
            relSign (border (D false) (l false) (C₁.derivPoints pairTwist (a false) (p false)))
              (border (D true) (l true) (C₁.derivPoints pairTwist (a true) (p true))) := by
  obtain ⟨K₁, c₁, δ₁, l₁, hδ₁, hP₁, h₁⟩ := hL.exists_isApproximateInsertion ha
  obtain ⟨K₂, c₂, δ₂, l₂, hδ₂, hP₂, h₂⟩ := hR.exists_isApproximateInsertion (α := Unit) fun _ => hb
  have h₁ := (h₁ 1 one_pos).mono fun r h j => (h j).mono (le_max_left K₁ K₂) (le_max_left c₁ c₂)
    le_rfl (min_le_left δ₁ δ₂)
  have h₂ := (h₂ 1 one_pos).mono fun r h => (h ()).mono (le_max_right K₁ K₂) (le_max_right c₁ c₂)
    le_rfl (min_le_right δ₁ δ₂)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hPK : P₁.majorant.bound + P₂.majorant.bound ≤ 4 * max K₁ K₂ :=
    (add_le_add (hP₁.trans (le_max_left _ _)) (hP₂.trans (le_max_right _ _))).trans (by
      rw [← two_mul]
      gcongr
      norm_num)
  obtain ⟨hcond, hlim⟩ := truncate_spec hL ha hδ h₁ hl
  set m := fun j => C₁.derivPoints pairTwist (a j) (p j)
  set β := ‖border (D false) (l₁ false) (m false)‖ + ‖border (D true) (l₁ true) (m true)‖ + 1
  have hβ : ∀ᶠ r in atTop, ∀ j D', IsLinearization L.toPiece.isLocalFrameOn P₁
      (truncate L.neckTime r x (a j)) D' → ‖border D' (l₁ j) (m j)‖ ≤ β :=
    eventually_all.2 fun j => hlim j _ (eventually_norm_border_le (by
      cases j
      · linarith [norm_nonneg (border (D true) (l₁ true) (m true))]
      · linarith [norm_nonneg (border (D false) (l₁ false) (m false))]))
  have hsgn := eventually_sign_mul_eq hL hR ha hb hxy hn hδ hPK h₁ h₂ (by positivity) hβ
  have hlim2 : ∀ W ∈ 𝓝 (D false, D true), ∀ᶠ T in atTop, ∀ D₁ D₁',
      IsLinearization L.toPiece.isLocalFrameOn P₁ (truncate L.neckTime (T / 4) x (a false)) D₁ →
      IsLinearization L.toPiece.isLocalFrameOn P₁ (truncate L.neckTime (T / 4) x (a true)) D₁' →
        (D₁, D₁') ∈ W := fun W hW => by
    obtain ⟨U, hU, U', hU', h3⟩ := mem_nhds_prod_iff.1 hW
    have h4 : Tendsto (fun T : ℝ => T / 4) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
    filter_upwards [h4.eventually (hlim false U hU), h4.eventually (hlim true U' hU')]
      with T h5 h6 D₁ D₁' h7 h8 using h3 ⟨h5 D₁ h7, h6 D₁' h8⟩
  have hDD : D true - D false ∈ approximable _ _ := by
    refine (Submodule.isClosed_topologicalClosure _).mem_of_frequently_of_tendsto
      (frequently_iff.2 fun {W} hW => ?_)
      ((continuous_snd.sub continuous_fst).tendsto (D false, D true))
    obtain ⟨T, ⟨X, i, k, σ, P, C, h⟩, h3, h4⟩ := (hX.and_eventually (hsgn.and (hlim2 W hW))).exists
    obtain ⟨D₁, D₁', e1, e2, e3, -⟩ := h3 X i k σ P C h
    exact ⟨(D₁, D₁'), h4 D₁ D₁' e1 e2, e3⟩
  refine ⟨hDD, fun j => (hcond j).2.1, ?_⟩
  filter_upwards [hsgn, hlim2 _ (eventually_relSign_border_eq (hcond false).2.1 (hcond false).1
    (hcond false).2.2 (hcond true).2.1 (hcond true).1 (hcond true).2.2 hDD)]
    with T h3 h4 X i k σ P C h
  obtain ⟨D₁, D₁', e1, e2, e3, e4⟩ := h3 X i k σ P C h
  exact e4.trans (h4 D₁ D₁' e1 e2 e3)

end FurtherProofs.PropertyP
