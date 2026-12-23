/-
Slice maps on long necks and on their halves.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SecondZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SliceMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Slicewise

/-!
# Slice maps on long necks

Let pairs over longer and longer necks tend to a pair on one half, with two derivatives.  On this
half the equations with gauge fixing and the conditions near these pairs tend to those of the half.

## Main results

* `FurtherProofs.MonopoleKnot.mapsTendToHalf_sliceMap`: slice maps on long necks and on a half.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {s : L → ℝ} {s' : R → ℝ} {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {P' : S'.Family Λ'} {C' : Λ' → (L → PairSpace) → Φ'}
  {f : Λ →L[ℝ] Λ'} {g : Φ →L[ℝ] Φ'} {a : L → PairSpace} {m : Λ} {R₀ b c : ℝ}
  {F : Λ' × S'.pairs.secondJets → S'.targets.jets × Φ'}

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {r : ℝ} {P : S.Family Λ}
  {C : Λ → (M → PairSpace) → Φ} {u : M → PairSpace}
  {G : Λ × S.pairs.secondJets → S.targets.jets × Φ}

section Condition

variable (X : LongNeck T' s T'' s' T r)
  (hC : ∀ m v u, S.theory.IsField v → S'.theory.IsField u →
    (∀ x, s x < R₀ → v (X.left x) = u x) → g (C m v) = C' (f m) u)
  (hu : S.theory.IsField u) (ha : S'.theory.IsField a)
  (hG : (P.problem C).IsSecondSliceMap S.targets (m, u) G)
  (hF : (P'.problem C').IsSecondSliceMap S'.targets (f m, a) F)
  (hR : R₀ ≤ (15 / 16 + b) * r) {e : S'.pairs.secondJets}
  (he : S'.pairs.IsSecondJet e.1 fun x => edge b (s x / r - 1) • (u (X.left x) - a x)) (l : Λ)
include hC hu ha hG hF hR he

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L] in
/-- The conditions on a long neck are those of the half, on sections with compact support. -/
private theorem condition_eq_of_isSecondJet {J : S.pairs.secondJets} {K : S'.pairs.secondJets}
    {w : M → PairSpace} (hJ : S.pairs.IsSecondJet J.1 w) (hw : HasCompactSupport w)
    (hK : S'.pairs.IsSecondJet K.1 fun x => edge b (s x / r - 1) • w (X.left x)) :
    g (G (l, J)).2 = (F (f l, K + e)).2 := by
  have h2 := hK.add he
  refine (congrArg g (hG.apply_eq l hJ).2).trans (Eq.trans ?_
    (hF.apply_eq (f l) (J := K + e) h2).2.symm)
  obtain ⟨A, hA⟩ := hu.2
  obtain ⟨B, hB⟩ := ha.2
  obtain ⟨D, hD⟩ := hJ.fst.isSmooth.continuous_norm.bounded_above_of_compact_support hw.norm
  simp only [norm_norm] at hD
  have h3 (x : L) (p : PairSpace) : ‖edge b (s x / r - 1) • p‖ ≤ ‖p‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg p) (abs_edge_le _ _)
  refine (hC (m + l) (u + w) _ ⟨hu.1.add hJ.fst.isSmooth, A + D, fun x =>
    norm_add_le_of_le (hA x) (hD x)⟩ ⟨ha.1.add h2.fst.isSmooth, B + (D + (A + B)), fun x =>
      norm_add_le_of_le (hB x) (norm_add_le_of_le ((h3 x _).trans (hD _)) ((h3 x _).trans
        (norm_sub_le_of_le (hA _) (hB x))))⟩ fun x hx => ?_).trans
          (congrArg (fun l => C' l _) (map_add f m l))
  have h4 : edge b (s x / r - 1) = 1 := edge_eq_one <| by
    have h5 := (div_le_iff₀ X.pos).2 (hx.le.trans hR)
    linarith
  change u (X.left x) + w (X.left x) = a x + (edge b (s x / r - 1) • w (X.left x) +
    edge b (s x / r - 1) • (u (X.left x) - a x))
  rw [h4, one_smul, one_smul]
  abel

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The conditions on a long neck are those of the half. -/
private theorem condition_eq (hc : T.HasHessianBound X.time c)
    (hp : S'.pairs.IsIdentification S.pairs X.left) (hb : b < 15 / 16) (J : S.pairs.secondJets) :
    g (G (l, J)).2 = (F (f l, (X.isSharedCutoff_edge hb).cutSecondJets (X.hasHessianBound_edge hc b)
      hp J + e)).2 :=
  MetricBundle.secondJets_induction (P := fun J => g (G (l, J)).2 =
    (F (f l, (X.isSharedCutoff_edge hb).cutSecondJets (X.hasHessianBound_edge hc b) hp J + e)).2)
    (isClosed_eq (g.continuous.comp (hG.continuous.snd.comp (by fun_prop)))
      (hF.continuous.snd.comp (by fun_prop))) (fun J w hw hJ =>
        condition_eq_of_isSecondJet X hC hu ha hG hF hR he l hJ hw
          ((X.isSharedCutoff_edge hb).isSecondJet_cutSecondJets (X.hasHessianBound_edge hc b) hp
            hJ)) J

end Condition

end One

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {P : ∀ i, (S i).Family Λ} {C : ∀ i, Λ → (M i → PairSpace) → Φ} {u : ∀ i, M i → PairSpace}
  {G : ∀ i, Λ × (S i).pairs.secondJets → (S i).targets.jets × Φ}

omit [∀ i, BoundarylessManifold I (M i)] in
/-- Cutting off late does not increase the norms much. -/
private theorem eventually_norm_cut_le (hr : Tendsto r l atTop)
    (hc : ∀ i, (T i).HasHessianBound (X i).time c)
    (hp' : ∀ i, S'.pairs.IsIdentification (S i).pairs (X i).left) (b : ℝ)
    (hb' : b + 1 / 8 < 15 / 16) : ∀ᶠ i in l,
      (∀ w, ‖((X i).isSharedCutoff_edge_self b).cutJets S'.targets.isIdentification_refl w‖ ≤
        8 * ‖w‖) ∧ ∀ v, ‖((X i).isSharedCutoff_edge hb').cutSecondJets
          ((X i).hasHessianBound_edge (hc i) (b + 1 / 8)) (hp' i) v‖ ≤ 8 * ‖v‖ := by
  filter_upwards [LongNeck.eventually_slope_le hr c] with i hi
  exact ⟨fun w => (((X i).isSharedCutoff_edge_self b).norm_cutJets_le _ w).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)), fun v =>
      (((X i).isSharedCutoff_edge hb').norm_cutSecondJets_le ((X i).hasHessianBound_edge (hc i) _)
        (hp' i) v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))⟩

set_option maxHeartbeats 400000 in
/-- **Slice maps on long necks tend to that of a half.** -/
theorem mapsTendToHalf_sliceMap {B : NNReal} (hB : PropertyP.IsSobolevPiece I' T'.frame univ B)
    (hr : Tendsto r l atTop) (hc : ∀ i, (T i).HasHessianBound (X i).time c)
    (hp : ∀ i, S'.plus.IsIdentification (S i).plus (X i).left)
    (hp' : ∀ i, S'.pairs.IsIdentification (S i).pairs (X i).left)
    (ht : ∀ i, S'.targets.IsIdentification (S i).targets (X i).left)
    (hP : ∀ i, (P i).IsHalf P' (X i).left s (r i) R₀ f)
    (hC : ∀ i m v u, (S i).theory.IsField v → S'.theory.IsField u →
      (∀ x, s x < R₀ → v ((X i).left x) = u x) → g (C i m v) = C' (f m) u)
    (hf : ∀ m, ‖f m‖ ≤ ‖m‖) (hu : ∀ i, (S i).theory.IsField (u i)) (ha : S'.pairs.IsBounded a)
    (hua : ∀ i x, s x ≤ r i / 2 → u i ((X i).left x) = a x)
    (he : ∀ b < 15 / 16, ∀ δ > 0, ∀ᶠ i in l, ∃ e : S'.pairs.secondJets, ‖e‖ ≤ δ ∧
      S'.pairs.IsSecondJet e.1 fun x => edge b (s x / r i - 1) • (u i ((X i).left x) - a x))
    (hG : ∀ i, ((P i).problem (C i)).IsSecondSliceMap (S i).targets (m, u i) (G i))
    (hF : (P'.problem C').IsSecondSliceMap S'.targets (f m, a) F) :
    LongNeck.MapsTendToHalf l X hc hp' ht f g G F := fun b hb hb' hb₁ => by
  refine isCompared_prod (k := fun i => ((X i).isSharedCutoff_edge hb).cutJets (ht i))
    (t := fun i => ((X i).isSharedCutoff_edge_self b).cutJets S'.targets.isIdentification_refl)
    (ρ := fun i => ((X i).isSharedCutoff_edge hb').cutSecondJets ((X i).hasHessianBound_edge (hc i)
      (b + 1 / 8)) (hp' i)) hf (eventually_norm_cut_le hr hc hp' b hb') fun ε hε => ?_
  have ha' : S'.theory.IsField a := ⟨ha.isSmooth, ha.exists_bound.imp fun _ h x => (h x).1⟩
  have h0 := exists_norm_cutJets_sliceMap_sub_le (C := C) (C' := C')
    (z := fun i => (m, u i)) (z' := (f m, a)) hB hp hP (fun i x hx => by
      rwa [(X i).isNeckHalf_left.source_eq]) (fun i => (hu i).1) (fun _ => rfl) ha hG hF 1
  obtain ⟨k, hk⟩ := h0
  have hk0 : 0 < |k| + 1 := by positivity
  filter_upwards [LongNeck.eventually_slope_le hr c, he _ hb' (min ε (ε / (|k| + 1)))
    (by positivity), hr.eventually_ge_atTop (16 * |R₀|)] with i hi ⟨e, he1, he2⟩ hri
  have hR : R₀ ≤ (15 / 16 + (b + 1 / 8)) * r i := by
    nlinarith [le_abs_self R₀, abs_nonneg R₀, (X i).pos]
  have h1 : k * ‖e‖ ≤ ε := by
    refine (mul_le_mul_of_nonneg_right ((le_abs_self k).trans (lt_add_one _).le)
      (norm_nonneg e)).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ hk0).1 (he1.trans (min_le_right _ _))
  have h2 := hk (hp' i) (ht i) S'.targets.isIdentification_refl ((X i).isSharedCutoff_edge hb)
    ((X i).isSharedCutoff_edge_self b) ((X i).isSharedCutoff_edge hb')
    ((X i).hasHessianBound_edge (hc i) _) hi.1 hi.1 hi.2 hR (by nlinarith [(X i).pos])
    (fun x hx => ?_) (fun x hx => ?_) he2 fun x hx => hua i x ?_
  · refine ⟨e, he1.trans (min_le_left _ _), h2.1.trans h1, fun m m' v v' => (h2.2 m m' v v').trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)), fun m v => ?_⟩
    exact condition_eq (X i) (hC i) (hu i) ha' (hG i) hF hR he2 m (hc i) (hp' i) hb' v
  · by_contra h3
    refine hx (edge_eq_zero ?_)
    have h4 := (le_div_iff₀ (X i).pos).2 (not_lt.1 h3)
    linarith
  · refine edge_eq_one ?_
    have h4 := (div_lt_iff₀ (X i).pos).2 hx
    linarith
  · linarith [le_abs_self R₀, abs_nonneg R₀]

end FurtherProofs.MonopoleKnot
