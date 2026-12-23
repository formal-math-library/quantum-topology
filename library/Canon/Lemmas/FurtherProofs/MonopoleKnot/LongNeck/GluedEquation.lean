/-
The Seiberg-Witten equations at pairs which are glued from solutions on the halves.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.NeckEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SliceMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.Asymptotic

/-!
# The equations at glued pairs

Monopoles on the halves of a four-manifold with a long neck are glued.  The glued pair solves the
equations outside a compact part of the manifold, so near it the equations with gauge fixing are a
smooth map on the variations of class `L²_2`.

## Main result

* `FurtherProofs.MonopoleKnot.IsNeckOf.exists_isSecondSliceMap_glue`: the slice map.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] [BoundarylessManifold I' L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] [BoundarylessManifold I'' R] {T'' : MetricFrame I'' R 4}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {r R₀ : ℝ} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']

omit [FiniteDimensional ℝ E''] [BoundarylessManifold I'' R] in
/-- The equations at a pair which solves them on a half. -/
private theorem equation_left_eq_zero {P : S.Family Λ} {P' : S'.Family Λ'}
    {C : Λ → (M → PairSpace) → Φ} {C' : Λ' → (L → PairSpace) → Φ'} (X : LongNeck T' s T'' s' T r)
    (hp : S'.plus.IsIdentification S.plus X.left) {f : Λ → Λ'} (hP : P.IsHalf P' X.left s r R₀ f)
    (hR : R₀ ≤ r / 2) {u : M → PairSpace} {a : L → PairSpace} (hu : S.pairs.IsSmooth u)
    (hua : ∀ x, s x ≤ r / 2 → u (X.left x) = a x) {m : Λ}
    (h0 : (P'.problem C').equation (f m, a) = 0) {x : L} (hx : s x < r / 2) :
    (P.problem C).equation (m, u) (X.left x) = 0 := by
  have hr : r / 2 ≤ 2 * r := by linarith [X.pos]
  have h1 : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact hx.trans_le hr
  have h2 : ∀ᶠ y in 𝓝 x, s y < r / 2 :=
    (isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const).mem_nhds hx
  have h3 := SpincBundle.theory_equation_comp hp h1
    (h2.mono fun y hy => hP.metric_eq m y (hy.trans_le hr)) hu
  refine Eq.trans ?_ (congrFun h0 x)
  refine congrArg₂ (· + ·) (h3.symm.trans (SpincBundle.equation_congr
    (SpincBundle.stretchPair_congr (h2.mono fun y hy => hua y hy.le)))) ?_
  exact hP.term_eq m hR hr (fun y hy => (hua y hy.le).symm) x hx

variable {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum}
  {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {P : S.Family (Λ × Λ')} {P' : S'.Family Λ}
  {P'' : S''.Family Λ'} {C' : Λ → (L → PairSpace) → Φ} {C'' : Λ' → (R → PairSpace) → Φ'}
  {C : Λ × Λ' → (M → PairSpace) → Φ × Φ'} {a : L → PairSpace} {b : R → PairSpace} {m : Λ × Λ'}

variable [T2Space M]

/-- **Pairs which are glued from solutions** solve the equations outside a compact set. -/
theorem IsNeckOf.hasCompactSupport_equation (hX : IsNeckOf X S W' W'')
    (hW : HasOuterEnds X W' W'' W) (hl : P.IsHalf P' X.left s r R₀ Prod.fst)
    (hr : P.IsHalf P'' X.right s' r R₀ Prod.snd) (hR : R₀ ≤ r / 2) (ha : S'.pairs.IsSmooth a)
    (hb : S''.pairs.IsSmooth b) (h' : (P'.problem C').equation (m.1, a) = 0)
    (h'' : (P''.problem C'').equation (m.2, b) = 0) :
    HasCompactSupport ((P.problem C).equation (m, X.glue a b)) := by
  have hu := X.isSmooth_glue (SpincBundle.isIdentification_pairs hX.isIdentification_plus_left)
    (SpincBundle.isIdentification_pairs hX.isIdentification_plus_right) ha hb
  refine HasCompactSupport.intro (W.isEndSystem.isCompact_le 0) fun y hy => ?_
  obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (not_le.1 hy)
  · rw [hW.apply_left k p hp]
    refine equation_left_eq_zero X hX.isIdentification_plus_left hl hR hu
      (fun x hx => X.glue_left a b hx) h' ?_
    rw [W'.time_eq_neg_one hX.isEndTime_left k ((W.mem_source_map (.inl k) p).1 hp)]
    linarith [X.pos]
  · rw [hW.apply_right k p hp]
    refine equation_left_eq_zero X.swap hX.isIdentification_plus_right hr hR hu
      (fun x hx => X.glue_right a b hx) h'' ?_
    rw [W''.time_eq_neg_one hX.isEndTime_right k ((W.mem_source_map (.inr k) p).1 hp)]
    linarith [X.pos]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [Finite κ] [Finite κ'] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']

/-- **The slice map at a glued pair.**  Its zeros are solutions. -/
theorem IsNeckOf.exists_isSecondSliceMap_glue (hX : IsNeckOf X S W' W'')
    (hW : HasOuterEnds X W' W'' W) (hP : P.HasRegularEnds W C)
    (hl : P.IsHalf P' X.left s r R₀ Prod.fst) (hr : P.IsHalf P'' X.right s' r R₀ Prod.snd)
    (hR : R₀ ≤ r / 2) {x x' : ∀ k, MonopoleFloer.Field (N k).Slice}
    {y : ∀ k, MonopoleFloer.Field (N₁ k).Slice} {z : ∀ k, MonopoleFloer.Field (N₂ k).Slice}
    (hy : ∀ k, (N₁ k).IsGenerator (y k)) (hz : ∀ k, (N₂ k).IsGenerator (z k))
    (ha : SpincBundle.IsAsymptotic W'.toEnd a fun | .inl k => x k | .inr k => y k)
    (hb : SpincBundle.IsAsymptotic W''.toEnd b fun | .inl k => x' k | .inr k => z k)
    (h' : (P'.problem C').equation (m.1, a) = 0) (h'' : (P''.problem C'').equation (m.2, b) = 0) :
    ∃ F : (Λ × Λ') × S.pairs.secondJets → S.targets.jets × (Φ × Φ'),
      (P.problem C).IsSecondSliceMap S.targets (m, X.glue a b) F ∧ ContDiff ℝ 2 F ∧ ∀ v, F v = 0 →
        ∃ w, S.pairs.IsSecondJet v.2.1 w ∧ S.pairs.IsBounded w ∧
          (P.problem C).IsSolution ((m, X.glue a b) + (v.1, w)) := by
  refine (hX.isAsymptotic_glue hW ha hb).exists_isSecondSliceMap W.isEndSystem hP.hasEnds ?_
    (hX.hasCompactSupport_equation hW hl hr hR ha.1 hb.1 h' h'') hP.isCondition
  rintro (k | k)
  exacts [hy k, hz k]

end FurtherProofs.MonopoleKnot
