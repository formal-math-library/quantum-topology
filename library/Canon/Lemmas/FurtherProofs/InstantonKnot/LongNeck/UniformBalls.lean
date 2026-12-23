/-
One bound for the volumes of balls in the spaces of solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.UniformBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.BoundedTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Constants
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.DualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.UniformAverages
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.UniformBalls
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.CylinderSections

/-!
# Volumes of balls on long necks

The solutions on longer and longer necks have regular limits on both halves.  Then the constants in
the estimates at these solutions have one bound, after gauge transformations.  So one bound holds
for the volumes of balls with one radius in the spaces of these solutions.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isSliceBound`: the constants.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_volume_ball_le`: the volumes.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace selfDualForm twoPartsConst)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [T2Space L] [SigmaCompactSpace L] [MeasurableSpace L] [BorelSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [T2Space R] [SigmaCompactSpace R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {P' : Perturbation F'}
  {P'' : Perturbation F''}

omit [T2Space R] [SigmaCompactSpace R] [MeasurableSpace R] [BorelSpace R] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] in
/-- The terms on the left half are bounded by the constant there. -/
private theorem IsHalfProblem.enorm_toFun_le {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {r : ℝ} {X : LongNeck T' s T'' s' T r} {P : Perturbation F}
    {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
    [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
    [NormedSpace ℝ Φ'] {c : Λ → (M → FormSpace) → Φ} {c' : Λ' → (L → FormSpace) → Φ'}
    {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
    (h : X.IsHalfProblem ((P.family Λ).problem c) ((P'.family Λ').problem c') π ϖ)
    {A : M → FormSpace} (hA : F.IsConnection A) {y : M} (hy : X.time y < r) :
    ‖P.toFun A y‖ₑ ≤ P'.bound := by
  obtain ⟨x, hx, rfl⟩ := X.left.image_source_eq_target.ge (X.isNeckHalf_left.target_eq.ge hy)
  replace hx : s x < 2 * r := X.isNeckHalf_left.source_eq.le hx
  obtain ⟨B, hB, hBA⟩ := exists_isConnection_left (X := X) h.isIdentification hA
    (max_lt (mul_pos two_pos X.pos) hx)
  have h1 := h.term_eq 0 hA hB hx fun y hy => (hBA y (hy ▸ le_max_right 0 (s y))).eq_of_nhds.symm
  simp only [Family.problem_term, Perturbation.family_term] at h1
  exact (congrArg enorm h1).trans_le (P'.enorm_le x hB)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

section Term

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P Q : Perturbation F}
  (h : Q.toFun = P.toFun)
include h

/-- The problem only depends on the term of the perturbation. -/
private theorem problem_family_congr {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (c : Λ → (M → FormSpace) → Φ) : (Q.family Λ).problem c = (P.family Λ).problem c := by
  cases P
  cases h
  rfl

/-- So do the volumes of balls. -/
private theorem volume_ball_le_congr [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
    {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass} {k : ℕ} {ρ V : ℝ≥0∞}
    (hQ : ∀ q, Q.problem.volume (W.ofDimension Q.problem x k) k {p | edist p q < ρ} ≤ V) (q) :
    P.problem.volume (W.ofDimension P.problem x k) k {p | edist p q < ρ} ≤ V := by
  cases P
  cases h
  exact hQ q

end Term

variable [J.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [Finite η] [Finite κ] [Finite κ']
  [∀ k, ConnectedSpace (K k).Slice] [∀ k, ConnectedSpace (N k).Slice]
  [∀ k, ConnectedSpace (N' k).Slice]
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, BoundarylessManifold I (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P : ∀ i, Perturbation (F i)}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- **The constants of the estimates** at the solutions on longer and longer necks have one bound,
after gauge transformations, if the solutions have regular limits on both halves. -/
theorem IsStretching.exists_isSliceBound
    (h : IsStretching l X W' W'' W (P'.family Λ') (P''.family Λ'')
      (fun i => (P i).family (Λ' × Λ'')) c' c'' c) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
    (hb : ∃ b : ℝ≥0, ∀ᶠ i in l, (P i).majorant.bound ≤ b)
    {S : ∀ i, Set (M i → FormSpace)} (hS : ∀ i, ∀ A ∈ S i, (F i).IsSolution (P i).toFun A)
    (hS' : W'.HasLimitsBefore l P' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B | ∃ A ∈ S i, ∃ B', (X i).HasHalves F' F'' A B B'})
    (hS'' : W''.HasLimitsBefore l P'' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B' | ∃ A ∈ S i, ∃ B, (X i).HasHalves F' F'' A B B'}) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ A ∈ S i, ∃ g ∈ (F i).gaugeGroup,
      (P i).IsSliceBound ((F i).gaugeTransform g A) C ∧
        (P i).HasDualBound ((F i).gaugeTransform g A) univ C := by
  have hc : ∀ k, ConnectedSpace (Sum.elim K N k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N k).Slice)
  have hc' : ∀ k, ConnectedSpace (Sum.elim K N' k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N' k).Slice)
  obtain ⟨R₁, h₁⟩ := h.isCylindrical_left.isAdapted
  obtain ⟨R₂, h₂⟩ := h.isCylindrical_right.isAdapted
  have hSc (i : ι) (A) (hA : A ∈ S i) := (Perturbation.isSolution_iff.1 (hS i A hA)).1
  obtain ⟨D₁, hD₁⟩ := hS'.exists_isBoundedOn h₁ (Sum.rec hK hN) hc
  obtain ⟨D₂, hD₂⟩ := hS''.exists_isBoundedOn h₂ (Sum.rec hK hN') hc'
  obtain ⟨D, hD⟩ := exists_norm_gaugeTransform_le h.tendsto h.joinsEnds hSc
    ⟨D₁, hD₁.mono fun i hi A hA B B' hB => hi B ⟨A, hA, B', hB⟩⟩
    ⟨D₂, hD₂.mono fun i hi A hA B B' hB => hi B' ⟨A, hA, B, hB⟩⟩
  obtain ⟨c₀, hc₀⟩ := h.exists_hasDualBound hK hN hN' hSc hS' hS''
  obtain ⟨b, hb⟩ := hb
  obtain ⟨S₁, hS₁⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨S₂, hS₂⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨B₁, hB₁⟩ := W'.isEndSystem.exists_isCurvatureBound fun k =>
    (W'.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨B₂, hB₂⟩ := W''.isEndSystem.exists_isCurvatureBound fun k =>
    (W''.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨C, hC₁, hC₂, hC₃, hC₄, hC₅, hC₆⟩ : ∃ C : ℝ≥0, twoPartsConst 4 1 (max S₁ S₂) + 1 ≤ C ∧
      max B₁ B₂ ≤ C ∧ D ≤ C ∧ max P'.bound P''.bound ≤ C ∧ b ≤ C ∧ c₀ ≤ C := by
    refine ⟨max (twoPartsConst 4 1 (max S₁ S₂) + 1) (max (max B₁ B₂).toNNReal (max D.toNNReal
      (max (max P'.bound P''.bound) (max b c₀)))), by simp, ?_, ?_, by simp, by simp, by simp⟩
    · exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (by simp))
    · exact (Real.le_coe_toNNReal D).trans (NNReal.coe_le_coe.2 (by simp))
  refine ⟨C, ?_⟩
  filter_upwards [hb, hD, hc₀, h.tendsto.eventually_gt_atTop 1] with i hb hD hc₀ hr A hA
  obtain ⟨g, hg, hgD⟩ := hD A hA
  obtain ⟨hAc, hA0⟩ := Perturbation.isSolution_iff.1 (hS i A hA)
  obtain ⟨w, hw, hwA⟩ := IsGaugeEquivalent.symm (F := F i) (A := A) ⟨g, hg, rfl⟩
  have h1 := Perturbation.HasDualBound.of_gaugeTransform (u := w) (hwA.symm ▸ hc₀ A hA)
    (hAc.gaugeTransform hg) hw
  have hX := h.joinsEnds i
  have hP := h.isGluedProblem i
  have h2 := (X i).isSobolevPiece hr (hS₁.mono subset_rfl (le_max_left S₁ S₂))
    (hS₂.mono subset_rfl (le_max_right S₁ S₂))
  have h3 := (X i).isCurvatureBound (F := (F i).imaginaryForms)
    (hX.isIdentification_left.forms.restrict _ _) (hX.isIdentification_right.forms.restrict _ _)
    (hB₁.mono (le_max_left B₁ B₂)) (hB₂.mono (le_max_right B₁ B₂))
  refine ⟨g, hg, ⟨⟨h3.mono hC₂, fun J => ((F i).imaginaryForms.isEmbedded h2 J).trans ?_,
    fun x => (hgD x).trans hC₃, fun j x => ?_, ?_⟩, hb.trans hC₅⟩, h1.mono subset_rfl hC₆⟩
  · gcongr
  · have h4 : ‖(P i).toFun A x‖ₑ ≤ C := by
      rcases lt_or_ge ((X i).time x) (r i) with h5 | h5
      · exact (hP.left.enorm_toFun_le hAc h5).trans
          (ENNReal.coe_le_coe.2 ((le_max_left _ _).trans hC₄))
      · refine (hP.right.enorm_toFun_le hAc (y := x) ?_).trans
          (ENNReal.coe_le_coe.2 ((le_max_right _ _).trans hC₄))
        rw [swap_time]
        linarith
    have h5 : ‖(F i).selfDualCurvature A j x‖ ≤ ‖selfDualForm ((F i).selfDualCurvature A) x‖ :=
      PiLp.norm_apply_le (selfDualForm ((F i).selfDualCurvature A) x) j.succ
    rw [eq_neg_of_add_eq_zero_left (congrFun hA0 x), norm_neg] at h5
    rw [selfDualCurvature_gaugeTransform (hAc.1.isDiffAt x) (hg.1.isSmoothAt x)
      (ne_zero_of_mem_gaugeGroup hg x)]
    simpa [hg.2 x] using h5.trans (NNReal.coe_le_coe.2 (enorm_le_coe.1 h4))
  · exact ((h1.hasGap (hAc.gaugeTransform hg)).mono hC₆).hasPrimitives

/-- **The volumes of balls** in the spaces of solutions on longer and longer necks have one
bound. -/
theorem IsStretching.exists_volume_ball_le
    (h : IsStretching l X W' W'' W (P'.family Λ') (P''.family Λ'')
      (fun i => (P i).family (Λ' × Λ'')) c' c'' c) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular) (hE : finrank ℝ E = 4)
    {d : ℤ} {k : ℕ}
    (hP : ∀ᶠ i in l, (W i).IsRegularUpTo (P i) d) (hk : k ≤ d)
    {x : ∀ k, (Sum.elim N N' k : SliceDatum J).CriticalClass} {S : ∀ i, Set (M i → FormSpace)}
    (hS : ∀ i, ∀ A ∈ S i, (F i).IsSolution (P i).toFun A)
    (hx : ∀ᶠ i in l, ∀ A, ((), A) ∈
      (P i).problem.solutions ((W i).ofDimension (P i).problem x k) → A ∈ S i)
    (hS' : W'.HasLimitsBefore l P' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B | ∃ A ∈ S i, ∃ B', (X i).HasHalves F' F'' A B B'})
    (hS'' : W''.HasLimitsBefore l P'' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B' | ∃ A ∈ S i, ∃ B, (X i).HasHalves F' F'' A B B'}) :
    ∃ ρ V : ℝ≥0, 0 < ρ ∧ ∀ᶠ i in l, ∀ q, (P i).problem.volume
      ((W i).ofDimension (P i).problem x k) k {p | edist p q < ρ} ≤ V := by
  obtain ⟨Q, hQ, hQb⟩ := h.exists_averages
  have h1 : IsStretching l X W' W'' W (P'.family Λ') (P''.family Λ'')
      (fun i => (Q i).family (Λ' × Λ'')) c' c'' c :=
    { h with isGluedProblem := fun i => problem_family_congr (hQ i) (c i) ▸ h.isGluedProblem i }
  obtain ⟨C, hC⟩ := h1.exists_isSliceBound hK hN hN' ⟨_, hQb.mono fun i hi => hi.2.le⟩
    (fun i => hQ i ▸ hS i) hS' hS''
  refine ⟨ballRadius C, (ballVolume C k).toNNReal, ballRadius_pos C, ?_⟩
  filter_upwards [hC, hx, hP, hQb] with i hi hx hP hQb
  rw [ENNReal.coe_toNNReal (ballVolume_lt_top C k).ne]
  have h2 : (Q i).problem = (P i).problem := problem_family_congr (hQ i) _
  have h3 : (W i).IsRegularUpTo (Q i) d :=
    { hP with
      isCylindrical := hQb.1
      isRegularTo := h2 ▸ hP.isRegularTo }
  rw [← h2] at hx
  exact volume_ball_le_congr (hQ i) (h3.volume_ball_le hk hE fun z => hi _ (hx _ z.2))

end FurtherProofs.InstantonKnot.LongNeck
