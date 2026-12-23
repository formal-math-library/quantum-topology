/-
Zeros of slice maps near pairs which are glued from solutions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.SliceSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SecondCommutator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SecondSplit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Splitting

/-!
# Zeros near glued pairs

Let monopoles on the halves of longer and longer necks be regular and have the same limits on the
neck.  Near the glued pairs the equations with gauge fixing and the conditions have exactly one
zero.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.exists_zero`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4} {S'' : SpincBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {a : L → PairSpace} {b : R → PairSpace}

/-- Glued fields are fields. -/
private theorem IsNeckOf.isField_glue (hX : IsNeckOf X S W' W'') (ha : S'.theory.IsField a)
    (hb : S''.theory.IsField b) : S.theory.IsField (X.glue a b) := by
  obtain ⟨A, hA⟩ := ha.2
  obtain ⟨B, hB⟩ := hb.2
  refine ⟨X.isSmooth_glue (SpincBundle.isIdentification_pairs hX.isIdentification_plus_left)
    (SpincBundle.isIdentification_pairs hX.isIdentification_plus_right) ha.1 hb.1, A + B,
      fun y => norm_add_le_of_le ?_ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (X.weight_nonneg y)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (X.weight_le_one y)).trans (hA _)
  · rw [norm_smul, Real.norm_of_nonneg (X.swap.weight_nonneg y)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (X.swap.weight_le_one y)).trans (hB _)

/-- The condition on a half only depends on the field before the neck. -/
private theorem IsNeckOf.condition_eq (hX : IsNeckOf X S W' W'') {Λ Λ' Φ : Type*} {f : Λ → Λ'}
    {C : Λ → (M → PairSpace) → Φ} {C' : Λ' → (L → PairSpace) → Φ} {R₀ : ℝ}
    (hC : ∀ m v u, S.theory.IsField v → S'.theory.IsField u →
      (∀ x, s x < R₀ → v (X.left x) = u x) → C m v = C' (f m) u) (hR : 2 * R₀ ≤ r) (m : Λ)
    {u v : L → PairSpace} (hu : S'.theory.IsField u) (hv : S'.theory.IsField v)
    (huv : ∀ x, s x < R₀ → u x = v x) : C' (f m) u = C' (f m) v := by
  have h1 := hX.isField_glue hu (b := 0) ⟨MetricBundle.isSmooth_zero, 0, fun _ => norm_zero.le⟩
  have h2 {x : L} (hx : s x < R₀) := X.glue_left u (0 : R → PairSpace) (x := x) (by linarith)
  exact (hC m _ _ h1 hu fun x hx => h2 hx).symm.trans
    (hC m _ _ h1 hv fun x hx => (h2 hx).trans (huv x hx))

end Glue

section One

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum}
  {ε : κ → ℝ} {W : S.Ends N ε} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  {P : S.Family Λ} {C : Λ → (M → PairSpace) → Φ} {z : Λ × (M → PairSpace)}

/-- The slice map at a regular solution with limits. -/
private theorem exists_regular_sliceMap (hP : P.HasRegularEnds W C)
    {x : ∀ k, MonopoleFloer.Field (N k).Slice} (hx : ∀ k, (N k).IsGenerator (x k))
    (hz : (P.problem C).IsSolution z) (hzx : SpincBundle.IsAsymptotic W.toEnd z.2 x)
    (hr : (P.problem C).IsRegular z) : ∃ F : Λ × S.pairs.secondJets → S.targets.jets × Φ,
      (P.problem C).IsSecondSliceMap S.targets z F ∧ ContDiff ℝ 2 F ∧ F 0 = 0 ∧
        (fderiv ℝ F 0).IsInvertible := by
  obtain ⟨F, hF, hF', -⟩ := hzx.exists_isSecondSliceMap (l := z.1) W.isEndSystem hP.hasEnds hx
    (hz.equation_eq_zero ▸ HasCompactSupport.zero) hP.isCondition
  obtain ⟨L, hL, hi⟩ := hr
  have h1 : S.theory.fixing (P.metric (z.1 + 0)) z.2 0 = 0 := funext fun x => by
    have h2 := theory_fixing_smul (S := S) (P.metric (z.1 + 0)) z.2 (v := 0)
      MetricBundle.isSmooth_zero 0 x
    rwa [zero_smul, zero_smul] at h2
  refine ⟨F, hF, hF', eq_zero_of_isSolution hF (l := 0) (J := 0) (w := 0) .zero ?_ h1 ?_,
    (hzx.isCentre W.isEndSystem hP.hasEnds hx).isInvertible_fderiv (e := W.toEnd) W.isEndSystem hF
      (hF'.differentiable (by simp) 0) hL hi⟩
  · rw [← Prod.zero_eq_mk, add_zero]
    exact hz.equation_eq_zero
  · rw [add_zero, add_zero]
    exact hz.condition_eq_zero

end One

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Finite K] [Finite κ] [Finite κ']
  {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ}
  {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [FiniteDimensional ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ']
  {P : ∀ i, (S i).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ i, Λ × Λ' → (M i → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'} {c : ∀ k, (N₁ k).CriticalClass}
  {c' : ∀ k, (N₂ k).CriticalClass} {z : Λ × (L → PairSpace)} {z' : Λ' × (R → PairSpace)}
  {G : ∀ i, (Λ × Λ') × (S i).pairs.secondJets → (S i).targets.jets × (Φ × Φ')}

set_option maxHeartbeats 400000 in
/-- **Near glued pairs the slice maps have exactly one zero.** -/
theorem IsStretching.exists_zero (h : IsStretching l X W' W'' W P P' P'' C C' C'')
    (hz : IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' z z')
    (hr : (P'.problem C').IsRegular z) (hr' : (P''.problem C'').IsRegular z')
    (hG : ∀ i, ((P i).problem (C i)).IsSecondSliceMap (S i).targets
      ((z.1, z'.1), (X i).glue z.2 z'.2) (G i)) (hG' : ∀ i, Differentiable ℝ (G i)) :
    ∃ δ > 0, ∃ ζ : ∀ i, (Λ × Λ') × (S i).pairs.secondJets, Tendsto (fun i => ‖ζ i‖) l (𝓝 0) ∧
      ∀ᶠ i in l, G i (ζ i) = 0 ∧ ∀ y, ‖y‖ ≤ δ → G i y = 0 → y = ζ i := by
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨1, one_pos, fun _ => 0, tendsto_bot, eventually_bot⟩
  have hR := h.exists_isHalf
  have hx := hz.exists_limits
  obtain ⟨R₀, hR⟩ := hR
  obtain ⟨i₀, hi₀⟩ := (h.tendsto.eventually_ge_atTop (2 * R₀)).exists
  have hs := (h.isNeckOf i₀).isEndTime_left
  have hs' := (h.isNeckOf i₀).isEndTime_right
  obtain ⟨x, y₁, y₂, hx, hy₁, hy₂, ha, hb⟩ := hx
  have hc := IsEndTime.exists_hasHessianBound (i := Sum.inl) W'.isEndSystem hs
  have hc' := IsEndTime.exists_hasHessianBound (i := Sum.inl) W''.isEndSystem hs'
  obtain ⟨C₁, hc⟩ := hc
  obtain ⟨C₂, hc'⟩ := hc'
  have hC (i : ι) := (X i).hasHessianBound_time hc hc'
  have hm' : ∀ k, (Sum.elim N N₁ k).IsGenerator (match k with | .inl k => x k | .inr k => y₁ k) :=
    Sum.rec hx fun k => (hy₁ k).isGenerator
  have hm'' : ∀ k, (Sum.elim N N₂ k).IsGenerator (match k with | .inl k => x k | .inr k => y₂ k) :=
    Sum.rec hx fun k => (hy₂ k).isGenerator
  have h1 := exists_regular_sliceMap h.hasRegularEnds_left hm' hz.left ha hr
  have h2 := exists_regular_sliceMap h.hasRegularEnds_right hm'' hz.right hb hr'
  have hta := ha.tendsToConstants W'.isEndSystem fun k => (hm' k).smooth
  have htb := hb.tendsToConstants W''.isEndSystem fun k => (hm'' k).smooth
  obtain ⟨F', hF', hF₁, hF₀, hi⟩ := h1
  obtain ⟨F'', hF'', hF₂, hF₀', hi'⟩ := h2
  obtain ⟨v, J, t₀, hv, hJ, h3⟩ := hta
  obtain ⟨v', J', t₀', hv', hJ', h3'⟩ := htb
  have hta : TendsToConstants (fun k => W'.toEnd (.inl k)) x z.2 :=
    ⟨v, J, t₀, hv, hJ, fun k => h3 (.inl k)⟩
  have htb : TendsToConstants (fun k => W''.toEnd (.inl k)) x z'.2 :=
    ⟨v', J', t₀', hv', hJ', fun k => h3' (.inl k)⟩
  have hB := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨B, hB⟩ := hB
  have hu (i : ι) := (h.isNeckOf i).isField_glue hz.left.isField hz.right.isField
  have h4 : LongNeck.MapsTendToHalf l X hC
      (fun i => SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_left)
      (fun i => SpincBundle.isIdentification_targets (h.isNeckOf i).isIdentification_minus_left)
      (.fst ℝ Λ Λ') (.fst ℝ Φ Φ') G F' :=
    mapsTendToHalf_sliceMap (P := P) (C := C) (m := (z.1, z'.1)) (a := z.2) hB h.tendsto hC
      (fun i => (h.isNeckOf i).isIdentification_plus_left) _ _ (fun i => (hR i).1)
      (fun i => (hR i).2.2.1) (fun m => norm_fst_le m) hu
      (ha.isCentre W'.isEndSystem h.hasRegularEnds_left.hasEnds hm').isBounded
      (fun i y hy => (X i).glue_left z.2 z'.2 hy)
      (fun b hb δ hδ => hta.eventually_exists_glue_sub htb h.isNeckOf h.tendsto hC hb hδ) hG hF'
  have hB' := W''.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨B', hB'⟩ := hB'
  have h5 : LongNeck.MapsTendToHalf l (fun i => (X i).swap) (fun i => (hC i).neg)
      (fun i => SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_right)
      (fun i => SpincBundle.isIdentification_targets (h.isNeckOf i).isIdentification_minus_right)
      (.snd ℝ Λ Λ') (.snd ℝ Φ Φ') G F'' :=
    mapsTendToHalf_sliceMap (P := P) (C := C) (m := (z.1, z'.1)) (a := z'.2) hB' h.tendsto
      (fun i => (hC i).neg) (fun i => (h.isNeckOf i).isIdentification_plus_right) _ _
      (fun i => (hR i).2.1) (fun i => (hR i).2.2.2) (fun m => norm_snd_le m) hu
      (hb.isCentre W''.isEndSystem h.hasRegularEnds_right.hasEnds hm'').isBounded
      (fun i y hy => (X i).glue_right z.2 z'.2 hy)
      (fun b hb δ hδ => by
        have h6 := htb.eventually_exists_glue_sub hta (fun i => (h.isNeckOf i).swap) h.tendsto
          (fun i => (hC i).neg) hb hδ
        simpa only [LongNeck.swap_glue] using h6) hG hF''
  have h6 : ∀ ε > 0, ∀ᶠ i in l, (X i).CommutesWithCut (hC i) (fderiv ℝ F' 0) ε :=
    h.hasRegularEnds_left.hasEnds.isAdapted.eventually_commutesWithCut W'.isEndSystem hs
      hz.left.isField hF' (hF₁.differentiable (by simp) 0) (fun l u v hu hv =>
        (h.isNeckOf i₀).condition_eq (hR i₀).2.2.1 hi₀ (l, 0) hu hv) h.tendsto hC
  have h7 : ∀ ε > 0, ∀ᶠ i in l, (X i).swap.CommutesWithCut (hC i).neg (fderiv ℝ F'' 0) ε :=
    h.hasRegularEnds_right.hasEnds.isAdapted.eventually_commutesWithCut W''.isEndSystem hs'
      hz.right.isField hF'' (hF₂.differentiable (by simp) 0) (fun l u v hu hv =>
        (h.isNeckOf i₀).swap.condition_eq (hR i₀).2.2.2 hi₀ (0, l) hu hv) h.tendsto
          fun i => (hC i).neg
  have : CompleteSpace Λ := FiniteDimensional.complete ℝ Λ
  have : CompleteSpace Λ' := FiniteDimensional.complete ℝ Λ'
  have : CompleteSpace Φ := FiniteDimensional.complete ℝ Φ
  have : CompleteSpace Φ' := FiniteDimensional.complete ℝ Φ'
  exact LongNeck.exists_second_zero h.tendsto h4 h5 hG' (hF₁.hasStrictFDerivAt (by simp))
    (hF₂.hasStrictFDerivAt (by simp)) hF₀ hF₀' h6 h7 hi hi'

end FurtherProofs.MonopoleKnot
