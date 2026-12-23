/-
Small zeros of the equation with gauge fixing on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SmoothZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SmallVectors

/-!
# Small zeros on long necks

Two matched solutions on the halves of longer and longer necks are glued.  The small zeros of the
equation with gauge fixing near the glued connections are solutions, and different ones are not
gauge equivalent.  Here the bounds do not depend on the length of the neck.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_exists_isSolution`: small zeros
  are solutions.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_isClose`: they are close to the
  glued connections.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_eventually_eq_of_isGaugeEquivalent`:
  small zeros with equivalent sums agree.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  {z' : Λ' × (L → FormSpace)} {z'' : Λ'' × (R → FormSpace)}

/-- The parameters of small variations. -/
theorem tendsto_add_fst {Λ : Type*} [NormedAddCommGroup Λ] {Y : ι → Type*}
    [∀ i, NormedAddCommGroup (Y i)] {x : ∀ i, Λ × Y i} (hx : Tendsto (fun i => ‖x i‖) l (𝓝 0))
    (l₀ : Λ) : Tendsto (fun i => l₀ + (x i).1) l (𝓝 l₀) := by
  have h := (squeeze_zero_norm (fun i => norm_fst_le (x i)) hx).const_add l₀
  rwa [add_zero] at h

namespace IsStretching

variable (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
  (hz' : (Q'.problem c').IsSolution z') (hz'' : (Q''.problem c'').IsSolution z'')
  (hab : W'.AreMatched W'' z'.2 z''.2) (hC' : ∃ C, F'.HasGap z'.2 C)
  (hC'' : ∃ C, F''.HasGap z''.2 C)
  {x : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets} (hx : Tendsto (fun i => ‖x i‖) l (𝓝 0))
include h hz' hz'' hab hC' hC'' hx

/-- **Small zeros** of the equation with gauge fixing are solutions. -/
theorem eventually_exists_isSolution {S : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets →
      Lp (ImaginaryForm 4) 2 (T i).volume × (Φ' × Φ'')}
    (hS : ∀ᶠ i in l,
      ((Q i).problem (c i)).IsSliceMap ((z'.1, z''.1), (X i).glue z'.2 z''.2) (S i))
    (h0 : ∀ᶠ i in l, S i (x i) = 0) : ∀ᶠ i in l, ∃ w, (F i).imaginaryForms.IsJet (x i).2.1 w ∧
      ((Q i).problem (c i)).IsSolution ((z'.1, z''.1) + (x i).1,
        (X i).glue z'.2 z''.2 + fun p => toForm (w p)) ∧
        (F i).theory.fixing ((Q i).metric (z'.1, z''.1)) ((X i).glue z'.2 z''.2)
          (fun p => toForm (w p)) = 0 := by
  obtain ⟨_, hC'⟩ := hC'
  obtain ⟨_, hC''⟩ := hC''
  have hm := tendsto_add_fst hx (z'.1, z''.1)
  obtain ⟨C, hC⟩ := h.exists_isMetricBound hz' hz'' hab hC' hC'' hm
  obtain ⟨D, V, hV, hD⟩ := exists_eLpNorm_intertwiningError_le h.tendsto h.joinsEnds
    h.isGluedProblem h.isCylindrical_left h.isCylindrical_right (z'.1, z''.1)
  obtain ⟨S', -, hS', h0'⟩ := Family.exists_isSliceMap_of_isSolution W' h.isCondition_left hz'
  obtain ⟨S'', -, hS'', h0''⟩ := Family.exists_isSliceMap_of_isSolution W'' h.isCondition_right hz''
  obtain ⟨hA', hA''⟩ := hab.exists_isNear_glue h.tendsto h.joinsEnds
  have hA (i : ι) := isField_glue (X i) (h.joinsEnds i).isIdentification_left
    (h.joinsEnds i).isIdentification_right hz'.isField hz''.isField
  set B := max C (C * (D * (C * C)))
  have hB : 0 < zeroRadius B := zeroRadius_pos B
  have h1 : Tendsto (fun i => 4 * (C : ℝ) ^ 2 * ‖x i‖) l (𝓝 0) := by
    simpa using hx.const_mul (4 * (C : ℝ) ^ 2)
  filter_upwards [hC, hD, hm.eventually_mem hV, hS, h0,
    h1.eventually_le_const (NNReal.coe_pos.2 hB), eventually_eLpNorm_equation_le h.isGluedProblem
      hz'.isField hz''.isField hA hA' hA'' hS' hS'' h0' h0'' hm
        (δ := (zeroRadius B / (C + 1) : ℝ≥0)) (by positivity)] with i hC hD hV hS h0 h1 h2
  obtain ⟨P, -, hP, -⟩ := (Q i).exists_perturbation ((z'.1, z''.1) + (x i).1)
  have h3 : C * eLpNorm (((Q i).problem (c i)).equation ((z'.1, z''.1) + (x i).1,
      (X i).glue z'.2 z''.2)) 2 (T i).volume ≤ zeroRadius B := by
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, ← mul_div_assoc]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    rw [mul_comm]
    gcongr
    exact le_self_add
  have h4 : 4 * (C : ℝ) ^ 2 * ‖(x i).2‖ ≤ zeroRadius B :=
    (mul_le_mul_of_nonneg_left (norm_snd_le (x i)) (by positivity)).trans h1
  exact hS.exists_isSolution (l := (x i).1) (J := (x i).2) (hA i) hP
    (Q i).isCompact_core (fun _ hx => (Q i).metric_eq_one _ hx)
    (fun _ hx => (Q i).metric_eq_one _ hx) (W i).isEndSystem
    (F' := fun k => ((W i).toEnd k).bundle.toMetricBundle)
    (fun k => ((W i).toEnd k).isIdentification) hC.isJetField hC.isJetField_inv
    (hC.isSliceBound.mono (le_max_left _ _)) (hD _ hV P fun A _ => congrFun hP A)
    (le_max_right _ _) h3 hC.isEmbedded h4 h0

omit [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ''] in
/-- Sums with small forms are close to the glued solutions. -/
theorem eventually_isClose {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)} (hz : ∀ᶠ i in l,
      (F i).theory.IsTranslate ((z'.1, z''.1), (X i).glue z'.2 z''.2) (x i) (z i) ∧
        (F i).theory.IsField (z i).2) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ i in l, (T i).IsClose univ (z i).2 ((X i).glue z'.2 z''.2) δ := by
  obtain ⟨_, hC'⟩ := hC'
  obtain ⟨_, hC''⟩ := hC''
  obtain ⟨C, hC⟩ := h.exists_isMetricBound hz' hz'' hab hC' hC'' (m := fun _ => (z'.1, z''.1))
    tendsto_const_nhds
  set K := C * (C * ((C + 1) * (4 * C ^ 2)))
  have h1 : Tendsto (fun i => (K + 1) * ‖x i‖) l (𝓝 0) := by simpa using hx.const_mul (K + 1 : ℝ)
  filter_upwards [hC, hz, h1.eventually_le_const (NNReal.coe_pos.2 hδ)] with i hC ⟨hzx, hz⟩ h1
  obtain ⟨w, hw, hzw⟩ := hzx
  have h2 : (fun p => (z i).2 p - (X i).glue z'.2 z''.2 p) = fun p => toForm (w p) := by
    rw [hzw]
    exact add_sub_cancel_left _ _
  have h3 : ((K + 1 : ℝ≥0) : ℝ≥0∞) * ‖(x i).2‖ₑ ≤ δ := by
    rw [enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact (mul_le_mul_of_nonneg_left (norm_snd_le (x i)) (K + 1).2).trans h1
  obtain ⟨h4, h5⟩ := Problem.eLpNorm_toForm_le hC.isEmbedded hw
  obtain ⟨b₁, hb₁⟩ := hz.2
  obtain ⟨b₂, hb₂⟩ := (isField_glue (X i) (h.joinsEnds i).isIdentification_left
    (h.joinsEnds i).isIdentification_right hz'.isField hz''.isField).2
  refine ⟨⟨b₁ + b₂, fun p => norm_sub_le_of_le (hb₁ p) (hb₂ p)⟩, fun p hp => ?_,
    fun p hp => (hp (mem_univ p)).elim⟩
  rw [h2]
  rcases hp with rfl | rfl
  · exact h4.trans ((le_mul_of_one_le_left' (by simp)).trans h3)
  · refine h5.trans (le_trans ?_ h3)
    gcongr
    exact le_self_add

omit hx

omit [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ''] in
/-- **Small zeros with equivalent sums** agree. -/
theorem exists_eventually_eq_of_isGaugeEquivalent : ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ᶠ i in l,
    ∀ (J J' : (F i).imaginaryForms.jets) (w w' : M i → ImaginaryForm 4),
      (F i).imaginaryForms.IsJet J.1 w → (F i).imaginaryForms.IsJet J'.1 w' → ‖J‖ ≤ ρ → ‖J'‖ ≤ ρ →
        (F i).theory.fixing ((Q i).metric (z'.1, z''.1)) ((X i).glue z'.2 z''.2)
          (fun p => toForm (w p)) = 0 →
        (F i).theory.fixing ((Q i).metric (z'.1, z''.1)) ((X i).glue z'.2 z''.2)
          (fun p => toForm (w' p)) = 0 →
        (F i).IsGaugeEquivalent ((X i).glue z'.2 z''.2 + fun p => toForm (w p))
          ((X i).glue z'.2 z''.2 + fun p => toForm (w' p)) → J = J' := by
  obtain ⟨_, hC'⟩ := hC'
  obtain ⟨_, hC''⟩ := hC''
  obtain ⟨C, hC⟩ := h.exists_isMetricBound hz' hz'' hab hC' hC'' (m := fun _ => (z'.1, z''.1))
    tendsto_const_nhds
  refine ⟨_, QuaternionBundle.sliceUniqueRadius_pos C,
    hC.mono fun i hi J J' w w' hw hw' hJ hJ' => ?_⟩
  obtain ⟨χ, hχ⟩ := (W i).isEndSystem.exists_isSlowCutoff
  exact hi.eq_of_isGaugeEquivalent (Q i).isCompact_core (fun _ hx => (Q i).metric_eq_one _ hx) hχ
    ((X i).isConnection_glue (h.joinsEnds i).isIdentification_left
      (h.joinsEnds i).isIdentification_right hz'.isField.1 hz''.isField.1) hw hw' hJ hJ'

end IsStretching

end LongNeck

end FurtherProofs.InstantonKnot
