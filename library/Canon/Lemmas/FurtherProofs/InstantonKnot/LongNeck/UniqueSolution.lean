/-
Solutions near glued solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.LevelNumber
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SmallZeros

/-!
# Solutions on long necks

Two matched regular solutions on the halves of longer and longer necks are glued.  In the end there
is exactly one class of solutions near the glued ones, and it is regular.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isSolution`: the solutions.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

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
  [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  [FiniteDimensional ℝ Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  {z' : Λ' × (L → FormSpace)} {z'' : Λ'' × (R → FormSpace)}

namespace IsStretching

variable (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
  (hz' : (Q'.problem c').IsSolution z') (hz'' : (Q''.problem c'').IsSolution z'')
  (hi' : (Q'.problem c').IsRegular z') (hi'' : (Q''.problem c'').IsRegular z'')
  (hab : W'.AreMatched W'' z'.2 z''.2) (hC' : ∃ C, F'.HasGap z'.2 C)
  (hC'' : ∃ C, F''.HasGap z''.2 C)
include h hz' hz'' hab hC' hC'' hi' hi''

/-- **Solutions on long necks.**  Near two matched regular solutions on the halves there is in the
end exactly one class of solutions, and it is regular. -/
theorem exists_isSolution : ∃ (z : ∀ i, (Λ' × Λ'') × (M i → FormSpace))
    (x : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets),
    Tendsto (fun i => ‖x i‖) l (𝓝 0) ∧ Tendsto (fun i => (z i).1) l (𝓝 (z'.1, z''.1)) ∧
    (∀ᶠ i in l, (F i).theory.IsTranslate ((z'.1, z''.1), (X i).glue z'.2 z''.2) (x i) (z i) ∧
      ((Q i).problem (c i)).IsSolution (z i) ∧ ((Q i).problem (c i)).IsRegular (z i)) ∧
    (∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, (T i).IsClose univ (z i).2 ((X i).glue z'.2 z''.2) δ) ∧
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ᶠ i in l, ∀ y, ((Q i).problem (c i)).IsSolution y →
      ‖y.1 - (z'.1, z''.1)‖ ≤ ρ → (∃ u ∈ (F i).gaugeGroup,
        (T i).IsClose univ ((F i).gaugeTransform u y.2) ((X i).glue z'.2 z''.2) ρ) →
          y.1 = (z i).1 ∧ (F i).IsGaugeEquivalent y.2 (z i).2 := by
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨fun _ => 0, fun _ => 0, tendsto_bot, tendsto_bot, eventually_bot,
      fun _ _ => eventually_bot, 1, one_pos, eventually_bot⟩
  obtain ⟨S, hS⟩ := h.exists_isSliceMap hz' hz'' hab
  have hS1 := hS.mono fun _ => And.right
  have hs := isSlicewise_of_isGluedProblem h.isGluedProblem h.tendsto h.joinsEnds
  obtain ⟨D', hD'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨D'', hD''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨hA', hA''⟩ := hab.exists_isNear_glue h.tendsto h.joinsEnds
  -- the zeros
  obtain ⟨ρ₀, hρ₀, hu, hex⟩ := exists_zero_of_isRegular h.isGluedProblem h.tendsto hs.1 hs.2
    h.isCondition_left h.isCondition_right (F'.imaginaryForms.isEmbedded hD')
    (F''.imaginaryForms.isEmbedded hD'') hz' hz'' hi' hi'' (fun i => isField_glue (X i)
      (h.joinsEnds i).isIdentification_left (h.joinsEnds i).isIdentification_right hz'.isField
        hz''.isField) hA' hA'' hS1 (hS.mono fun i hi => hi.1.contDiffAt.differentiableAt (by simp))
  obtain ⟨x, hx⟩ := (skolem (P := fun i x => ‖x‖ ≤ ρ₀ ∧ S i x = 0)).1 (hex ρ₀ hρ₀)
  have hx0 : Tendsto (fun i => ‖x i‖) l (𝓝 0) := by
    refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
    filter_upwards [hu, hx, hex (min ρ₀ (ε / 2)) (lt_min hρ₀ (half_pos hε))] with
      i h1 h2 ⟨y, hy, h3⟩
    rw [norm_norm, h1 _ y h2.1 (hy.trans (min_le_left _ _)) h2.2 h3]
    exact (hy.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  obtain ⟨z, hz⟩ := (skolem (P := fun i z => (F i).theory.IsTranslate ((z'.1, z''.1),
    (X i).glue z'.2 z''.2) (x i) z ∧ ((Q i).problem (c i)).IsSolution z)).1
      ((h.eventually_exists_isSolution hz' hz'' hab hC' hC'' hx0 hS1
        (hx.mono fun _ => And.right)).mono fun i ⟨w, hw, hi, _⟩ => ⟨_, ⟨w, hw, rfl⟩, hi⟩)
  have hz1 := hz.mono fun i hi => And.intro hi.1 hi.2.isField
  have h1 := h.eventually_isRegular hz' hz'' hi' hi'' hab hx0 hz1
  refine ⟨z, x, hx0, (tendsto_add_fst hx0 _).congr' (hz.mono fun i hi => hi.1.fst_eq.symm),
    (hz.and h1).mono fun i hi => ⟨hi.1.1, hi.1.2, hi.2⟩,
    fun δ hδ => h.eventually_isClose hz' hz'' hab hC' hC'' hx0 hz1 hδ, ?_⟩
  -- the solutions near them
  obtain ⟨_, hC'⟩ := hC'
  obtain ⟨_, hC''⟩ := hC''
  obtain ⟨ρ, hρ, h2⟩ := h.exists_eventually_exists_zero hz' hz'' hab hS1 hC' hC''
    (δ := ⟨ρ₀, hρ₀.le⟩) hρ₀
  refine ⟨min ρ ⟨ρ₀, hρ₀.le⟩, lt_min hρ hρ₀, ?_⟩
  filter_upwards [h2, hu, hx, hz] with i h2 hu hx hz y hy hyl ⟨u, hu', hyu⟩
  obtain ⟨x', w, hx', hw, hyw, h3⟩ := h2 y hy (hyl.trans (min_le_left _ _))
    ⟨u, hu', hyu.mono subset_rfl (ENNReal.coe_le_coe.2 (min_le_left _ _))⟩
  have h4 : ‖(y.1 - (z'.1, z''.1), x')‖ ≤ ρ₀ := max_le (hyl.trans (min_le_right _ _)) hx'
  have h5 := hu (y.1 - (z'.1, z''.1), x') (x i) h4 hx.1 h3 hx.2
  have h6 : (F i).theory.IsTranslate ((z'.1, z''.1), (X i).glue z'.2 z''.2) (x i)
      (y.1, (X i).glue z'.2 z''.2 + fun p => toForm (w p)) := by
    rw [← h5]
    exact ⟨w, hw, Prod.ext (add_sub_cancel _ _).symm rfl⟩
  rw [hz.1.eq h6]
  exact ⟨rfl, hyw⟩

end IsStretching

end FurtherProofs.InstantonKnot.LongNeck
