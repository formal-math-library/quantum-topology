/-
Solutions near glued connections are small zeros of the slice map.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Close
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.NearLinearization
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SliceContinuity
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedSlice

/-!
# Solutions near glued connections

Two matched solutions on the halves of longer and longer necks are glued.  The solutions near the
glued connections are, up to gauge transformations, the sums with small zeros of the equation with
gauge fixing, and the distances do not depend on the length of the neck.

The metric which fixes the gauge does not depend on the solution.  So the gauge is fixed twice: for
the metric of the solution, and then for this metric.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isSliceMap`: the equation with gauge
  fixing.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_norm_slice_le`: small variations have
  small values.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_eventually_exists_zero`: the zeros.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}

/-- Glued connections are bounded. -/
theorem isField_glue {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ} (X : LongNeck T' s T'' s' T r)
    (hF' : F'.IsIdentification F.toMetricBundle X.left)
    (hF'' : F''.IsIdentification F.toMetricBundle X.right) {a : L → FormSpace} {b : R → FormSpace}
    (ha : F'.theory.IsField a) (hb : F''.theory.IsField b) : F.theory.IsField (X.glue a b) := by
  obtain ⟨C, hC⟩ := ha.2
  obtain ⟨D, hD⟩ := hb.2
  refine ⟨X.isConnection_glue hF' hF'' ha.1 hb.1, C + D, fun y => norm_add_le_of_le ?_ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (X.weight_nonneg y)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (X.weight_le_one y)).trans (hC _)
  · rw [norm_smul, Real.norm_of_nonneg (X.swap.weight_nonneg y)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (X.swap.weight_le_one y)).trans (hD _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L] [MeasurableSpace E₂]
  [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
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

namespace IsStretching

variable (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
  (hz' : (Q'.problem c').IsSolution z') (hz'' : (Q''.problem c'').IsSolution z'')
  (hab : W'.AreMatched W'' z'.2 z''.2)
include h hz' hz'' hab

/-- **The equation with gauge fixing** near glued solutions. -/
theorem exists_isSliceMap : ∃ S : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets →
    Lp (ImaginaryForm 4) 2 (T i).volume × (Φ' × Φ''), ∀ᶠ i in l, ContDiff ℝ 2 (S i) ∧
      ((Q i).problem (c i)).IsSliceMap ((z'.1, z''.1), (X i).glue z'.2 z''.2) (S i) := by
  obtain ⟨S', -, hS', h0'⟩ := Family.exists_isSliceMap_of_isSolution W' h.isCondition_left hz'
  obtain ⟨S'', -, hS'', h0''⟩ := Family.exists_isSliceMap_of_isSolution W'' h.isCondition_right hz''
  obtain ⟨hA', hA''⟩ := hab.exists_isNear_glue h.tendsto h.joinsEnds
  have hA (i : ι) := isField_glue (X i) (h.joinsEnds i).isIdentification_left
    (h.joinsEnds i).isIdentification_right hz'.isField hz''.isField
  refine (skolem (P := fun i S => ContDiff ℝ 2 S ∧
    ((Q i).problem (c i)).IsSliceMap ((z'.1, z''.1), (X i).glue z'.2 z''.2) S)).1 ?_
  filter_upwards [eventually_eLpNorm_equation_le h.isGluedProblem hz'.isField hz''.isField hA hA'
    hA'' hS' hS'' h0' h0'' (m := fun _ => (z'.1, z''.1)) tendsto_const_nhds one_pos] with i hi
  obtain ⟨C, hC⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
  have h1 : StronglyMeasurable
      (((Q i).problem (c i)).equation ((z'.1, z''.1), (X i).glue z'.2 z''.2)) :=
    Family.stronglyMeasurable_equation (z := ((z'.1, z''.1), (X i).glue z'.2 z''.2)) (hA i).1
  exact (Q i).exists_isSliceMap (h.isCondition i) (hA i)
    ⟨h1.aestronglyMeasurable, hi.trans_lt ENNReal.one_lt_top⟩ ((F i).imaginaryForms.isEmbedded hC)

variable {S : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets →
    Lp (ImaginaryForm 4) 2 (T i).volume × (Φ' × Φ'')}
  (hS : ∀ᶠ i in l,
    ((Q i).problem (c i)).IsSliceMap ((z'.1, z''.1), (X i).glue z'.2 z''.2) (S i))
include hS

/-- **Small variations of glued solutions have small values**, independently of the length of the
neck. -/
theorem exists_norm_slice_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ᶠ i in l, ∀ x, ‖x‖ ≤ ρ → ‖S i x‖ ≤ δ := by
  obtain rfl | _ := l.eq_or_neBot
  · exact ⟨1, one_pos, eventually_bot⟩
  obtain ⟨h1, h2⟩ := isSlicewise_of_isGluedProblem h.isGluedProblem h.tendsto h.joinsEnds
  obtain ⟨S', -, hS', h0'⟩ := Family.exists_isSliceMap_of_isSolution W' h.isCondition_left hz'
  obtain ⟨S'', -, hS'', h0''⟩ := Family.exists_isSliceMap_of_isSolution W'' h.isCondition_right hz''
  obtain ⟨hA', hA''⟩ := hab.exists_isNear_glue h.tendsto h.joinsEnds
  have hA (i : ι) := isField_glue (X i) (h.joinsEnds i).isIdentification_left
    (h.joinsEnds i).isIdentification_right hz'.isField hz''.isField
  obtain ⟨δ', hδ', h3⟩ := TendsToHalf.exists_isHalfMap (fun i => (h.isGluedProblem i).left) h1 hA'
    hA hz'.isField hS hS'
  obtain ⟨δ'', hδ'', h4⟩ := TendsToHalf.exists_isHalfMap (X := fun i => (X i).swap)
    (fun i => (h.isGluedProblem i).right) h2 hA'' hA hz''.isField hS hS''
  exact exists_norm_apply_le h3 h4 hδ' hδ'' h.tendsto hS'.continuous.continuousAt
    hS''.continuous.continuousAt h0' h0'' hδ

/-- **Solutions near glued solutions** are equivalent to sums with small zeros of the equation with
gauge fixing, within a distance which does not depend on the length of the neck. -/
theorem exists_eventually_exists_zero {C' C'' : ℝ≥0} (hC' : F'.HasGap z'.2 C')
    (hC'' : F''.HasGap z''.2 C'') {δ : ℝ≥0} (hδ : 0 < δ) : ∃ ρ : ℝ≥0, 0 < ρ ∧
    ∀ᶠ i in l, ∀ y, ((Q i).problem (c i)).IsSolution y → ‖y.1 - (z'.1, z''.1)‖ ≤ ρ →
      (∃ u ∈ (F i).gaugeGroup,
        (T i).IsClose univ ((F i).gaugeTransform u y.2) ((X i).glue z'.2 z''.2) ρ) →
        ∃ (x : (F i).imaginaryForms.jets) (w : M i → ImaginaryForm 4), ‖x‖ ≤ δ ∧
          (F i).imaginaryForms.IsJet x.1 w ∧
            (F i).IsGaugeEquivalent y.2 ((X i).glue z'.2 z''.2 + fun p => toForm (w p)) ∧
              S i (y.1 - (z'.1, z''.1), x) = 0 := by
  set l₀ := (z'.1, z''.1)
  -- the gauge for the metric of the glued solution
  obtain ⟨ρ₁, hρ₁, h1⟩ := h.exists_eventually_isGaugeEquivalent hz' hz'' hab hC' hC''
    (m := fun _ => l₀) tendsto_const_nhds hδ
  obtain ⟨D, hD⟩ := h.exists_isMetricBound hz' hz'' hab hC' hC'' (m := fun _ => l₀)
    tendsto_const_nhds
  set C := D * (D * ((D + 1) * (4 * D ^ 2)))
  obtain ⟨r₁, hr₁, h2⟩ := h.exists_norm_slice_le hz' hz'' hab hS (δ := ρ₁) hρ₁
  -- the gauge for the metric of the other solution
  set δ₁ : ℝ≥0 := min ⟨r₁, hr₁.le⟩ (min ρ₁ (ρ₁ / (C + 1)))
  have hδ₁ : 0 < δ₁ := lt_min hr₁ (lt_min hρ₁ (by positivity))
  obtain ⟨ρ₂, hρ₂, h3⟩ := (h.comp tendsto_fst).exists_eventually_isGaugeEquivalent hz' hz'' hab hC'
    hC'' (m := Prod.snd) (tendsto_snd (f := l) (g := 𝓝 l₀)) hδ₁
  obtain ⟨r₂, hr₂, h4⟩ := h.exists_norm_slice_le hz' hz'' hab hS (δ := ρ₂) hρ₂
  obtain ⟨p, hp, q, hq, h3⟩ := eventually_prod_iff.1 h3
  obtain ⟨r₃, hr₃, h5⟩ := Metric.mem_nhds_iff.1 hq
  refine ⟨min ρ₂ (min ⟨r₂, hr₂.le⟩ ⟨r₃ / 2, (half_pos hr₃).le⟩),
    lt_min hρ₂ (lt_min hr₂ (half_pos hr₃)), ?_⟩
  filter_upwards [hS, h1, hD, h2, hp, h4] with i hS h1 hD h2 hp h4 y hy hyl ⟨u, hu, hyu⟩
  set A := (X i).glue z'.2 z''.2
  have hA : (F i).IsConnection A := (X i).isConnection_glue (h.joinsEnds i).isIdentification_left
    (h.joinsEnds i).isIdentification_right hz'.isField.1 hz''.isField.1
  choose P _ hP _ using (Q i).exists_perturbation
  have h6 : (A + fun p => toForm ((0 : M i → ImaginaryForm 4) p)) = A :=
    (congrArg (A + ·) (funext fun x => toForm.map_zero)).trans (add_zero _)
  have h7 (m : Λ' × Λ'') (x : (F i).imaginaryForms.jets) (w : M i → ImaginaryForm 4)
      (hw : (F i).imaginaryForms.IsJet x.1 w) {ρ : ℝ≥0} (hρ : ‖S i (m, x)‖ ≤ ρ) :
      eLpNorm (((Q i).problem (c i)).equation (l₀ + m, A + fun p => toForm (w p))) 2
        (T i).volume ≤ ρ :=
    (hS.eLpNorm_equation_le hP hA m hw).trans
      (enorm_le_coe.2 ((norm_fst_le _).trans hρ))
  have h8 : l₀ + (y.1 - l₀) = y.1 := add_sub_cancel _ _
  have h9 (x : (F i).imaginaryForms.jets) : ‖((0 : Λ' × Λ''), x)‖ = ‖x‖ := by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  have h10 := hyu.eLpNorm_le
  have hyu' : (F i).IsGaugeEquivalent y.2 ((F i).gaugeTransform u y.2) := ⟨u, hu, rfl⟩
  -- the first form
  obtain ⟨x₁, w₁, hx₁, hw₁, he₁, -⟩ := h3 hp (h5 (mem_ball_iff_norm.2 ((hyl.trans
    ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hr₃)))) (by
      have h11 := h7 (y.1 - l₀) 0 0 .zero (h4 _ (by
        rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
        exact hyl.trans ((min_le_right _ _).trans (min_le_left _ _))))
      rwa [h6, h8] at h11) _ (hy.isField.1.gaugeTransform hu) (by
        rw [Problem.equation_eq_zero hP hy.isField.1 hyu' hy.equation_eq_zero]
        simp)
    ((h10 2 (by simp)).trans (by gcongr; exact min_le_left _ _))
    ((h10 4 (by simp)).trans (by gcongr; exact min_le_left _ _))
  -- the second form
  have h11 := hx₁.trans (min_le_left _ _)
  have h12 : ‖x₁‖ₑ ≤ ρ₁ := enorm_le_coe.2 (hx₁.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h13 : C * ‖x₁‖ₑ ≤ ρ₁ := by
    have h17 : C * ‖x₁‖₊ ≤ ρ₁ := by
      calc C * ‖x₁‖₊ ≤ (C + 1) * (ρ₁ / (C + 1)) := by
            gcongr
            · exact le_self_add
            · exact hx₁.trans ((min_le_right _ _).trans (min_le_right _ _))
        _ = ρ₁ := by field_simp
    rw [enorm_eq_nnnorm, ← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 h17
  have h14 : (A + fun x => toForm (w₁ x)) - A = fun x => toForm (w₁ x) := add_sub_cancel_left _ _
  obtain ⟨h15, h16⟩ := Problem.eLpNorm_toForm_le hD.isEmbedded hw₁
  obtain ⟨x₂, w₂, hx₂, hw₂, he₂, hf₂⟩ := h1 (by
      have h17 := h7 0 0 0 .zero (h2 _ (by
        rw [h9, norm_zero]
        exact hr₁.le))
      rwa [h6, add_zero] at h17) _ (hA.add (QuaternionBundle.isConnection_toForm hw₁.isSmooth)) (by
        have h17 := h7 0 x₁ w₁ hw₁ (h2 _ ((h9 _).trans_le h11))
        rwa [add_zero] at h17)
    (by rw [h14]; exact h15.trans h12) (by rw [h14]; exact h16.trans h13)
  have he := (hyu'.trans he₁).trans he₂
  refine ⟨x₂, w₂, hx₂, hw₂, he, hS.apply_eq_zero hw₂ ?_ ?_ hf₂⟩
  · rw [h8]
    exact Problem.equation_eq_zero hP hy.isField.1 he hy.equation_eq_zero
  · rw [h8]
    exact ((h.isCondition i).eq_of_isGaugeEquivalent y.1 hy.isField he).symm.trans
      hy.condition_eq_zero

end IsStretching

end FurtherProofs.InstantonKnot.LongNeck
