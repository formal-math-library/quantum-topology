/-
One bound for the terms on long necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Neck
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DefectMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermBound
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Intertwining

/-!
# One bound for the terms on long necks

The perturbation of the equation of anti-self-duality on a manifold with a long neck is that of the
two halves.  So its terms at two connections are intertwined by a section up to a multiple of the
defect of this section, with one constant for all lengths of the neck and for the parameters near a
given one.

## Main results

* `FurtherProofs.Orbifold.LongNeck.exists_eLpNorm_intertwiningError_le`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace lateTime lateTime_of_ge monotone_lateTime)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (edge edge_eq_one edge_eq_zero)

namespace LongNeck

open FurtherProofs.InstantonKnot (edge edge_eq_one edge_eq_zero)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I'' R] {T : MetricFrame I M 4} {T' : MetricFrame I' L 4}
  {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {X : LongNeck T' s T'' s' T r} {A B : M → FormSpace} {f : M → ℍ[ℝ]}
  {a : ℝ}

/-- A section on the left half, cut off at a place of the neck. -/
private def part (X : LongNeck T' s T'' s' T r) (a : ℝ) {V : Type*} [SMul ℝ V] (w : M → V) (x : L) :
    V := edge a (s x / r - 1) • w (X.left x)

omit [I''.Boundaryless] in
private theorem isSmooth_part (h : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (ha : a < 15 / 16) (hf : F.IsSmooth f) : F'.IsSmooth (X.part a f) :=
  (X.isSharedCutoff_edge ha).isSmooth_smul_comp h hf

omit [I.Boundaryless] [I'.Boundaryless] [I''.Boundaryless] in
private theorem part_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (w : M → V) {x : L}
    (hx : s x / r - 1 ≤ a - 1 / 16) : X.part a w x = w (X.left x) := by
  rw [part, edge_eq_one hx, one_smul]

omit [I''.Boundaryless] in
/-- The defect before the place of the cut. -/
private theorem defect_part (h : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (ha : a < 15 / 16) (hf : F.IsSmooth f) {x : L} (hx : s x / r - 1 < a - 1 / 16) :
    F'.defect (X.part a A) (X.part a B) (X.part a f) x = F.defect A B f (X.left x) := by
  have hs : Continuous fun x => s x / r - 1 :=
    (X.isNeckTime_left.contMDiff.continuous.div_const r).sub continuous_const
  have hx' : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    have h1 : s x / r < 2 := by linarith
    exact (div_lt_iff₀ X.pos).1 h1
  rw [← QuaternionBundle.defect_comp h hx' (hf.isDiffAt _)]
  have h1 : X.part a f =ᶠ[𝓝 x] f ∘ X.left := by
    filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hx] with y hy
      using part_eq f (le_of_lt hy)
  ext i : 1
  rw [QuaternionBundle.defect_apply, QuaternionBundle.defect_apply,
    MetricBundle.deriv_congr_of_eventuallyEq h1, part_eq A hx.le, part_eq B hx.le, part_eq f hx.le]
  rfl

omit [I.Boundaryless] [I'.Boundaryless] [I''.Boundaryless] in
/-- The defect after the place of the cut. -/
private theorem defect_part_eq_zero {x : L} (hx : a + 1 / 16 < s x / r - 1) :
    F'.defect (X.part a A) (X.part a B) (X.part a f) x = 0 := by
  have h1 : X.part a f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const ((X.isNeckTime_left.contMDiff.continuous.div_const
      r).sub continuous_const)).mem_nhds hx] with y hy
    exact (congrArg (· • f (X.left y)) (edge_eq_zero (le_of_lt hy))).trans (zero_smul _ _)
  ext i : 1
  rw [QuaternionBundle.defect_apply, MetricBundle.deriv_eq_zero_of_notMem_tsupport i
    (notMem_tsupport_iff_eventuallyEq.2 h1), h1.self_of_nhds]
  simp

omit [I''.Boundaryless] in
private theorem isConnection_part (h : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (ha : a < 15 / 16) (hA : F.IsConnection A) : F'.IsConnection (X.part a A) :=
  ⟨(X.isSharedCutoff_edge ha).isSmooth_smul_comp h.forms hA.1, fun x i => by simp [part, hA.2]⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {P : Problem F.theory Λ Φ}
  {P' : Problem F'.theory Λ' Φ'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}

omit [I''.Boundaryless] in
/-- The error of the terms on the left half. -/
private theorem enorm_error_le (h : X.IsHalfProblem P P' π ϖ) {l : Λ} {Q : Perturbation F}
    (hQ : ∀ A, F.IsConnection A → Q.toFun A = P.term l A) {Q' : Perturbation F'}
    (hQ' : Q'.toFun = P'.term (π l)) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hf : F.IsSmooth f) (ha : a < 15 / 16) {x : L} (hx : max 0 (s x) / r - 1 ≤ a - 1 / 16) :
    ‖Q.intertwiningError A B f (X.left x)‖ₑ ≤ Q'.majorant.toFun
      (fun y => ‖F'.defect (X.part a A) (X.part a B) (X.part a f) y‖ₑ) x := by
  have h0 {y : L} (hy : max 0 (s y) = max 0 (s x)) : s y / r - 1 ≤ a - 1 / 16 :=
    (sub_le_sub_right (div_le_div_of_nonneg_right (le_max_right 0 (s y)) X.pos.le) 1).trans
      (hy ▸ hx)
  have h1 : s x < 2 * r := (div_lt_iff₀ X.pos).1 (by linarith [h0 rfl])
  have h2 {A : M → FormSpace} (hA : F.IsConnection A) :
      Q.toFun A (X.left x) = Q'.toFun (X.part a A) x := by
    rw [hQ A hA, hQ']
    exact h.term_eq l hA (isConnection_part h.isIdentification ha hA) h1 fun y hy =>
      (part_eq A (h0 hy)).symm
  refine Eq.trans_le ?_ (Q'.enorm_mul_sub_le x (isConnection_part h.isIdentification ha hA)
    (isConnection_part h.isIdentification ha hB) (isSmooth_part h.isIdentification ha hf))
  rw [Perturbation.intertwiningError, h2 hA, h2 hB, part_eq f (h0 rfl)]

variable [SigmaCompactSpace L]

omit [I''.Boundaryless] [SigmaCompactSpace L] in
/-- Lebesgue norms over the left half. -/
private theorem eLpNorm_indicator_left (X : LongNeck T' s T'' s' T r) {W : Type*}
    [NormedAddCommGroup W] {w : M → W} (hw : AEStronglyMeasurable w T.volume) (p : ℝ≥0∞) :
    eLpNorm ({x | s x ≤ r}.indicator (w ∘ X.left)) p T'.volume =
      eLpNorm ({y | X.time y ≤ 0}.indicator w) p T.volume := by
  have h1 := X.isNeckHalf_left.toIsIdentification.eLpNorm_indicator_comp (p := p) (hw.indicator
    (isClosed_le X.isNeckTime.contMDiff.continuous
      (continuous_const (y := (0 : ℝ)))).measurableSet)
  have h0 : {y | X.time y < r} ∩ {y | X.time y ≤ 0} = {y | X.time y ≤ 0} :=
    inter_eq_right.2 fun y hy => (show X.time y ≤ 0 from hy).trans_lt X.pos
  rw [X.isNeckHalf_left.source_eq, X.isNeckHalf_left.target_eq, indicator_indicator, h0] at h1
  rw [← h1]
  congr 1
  funext x
  by_cases hx : s x < 2 * r
  · have h2 := X.isNeckHalf_left.apply_eq x hx
    rw [indicator_of_mem (show x ∈ {x | s x < 2 * r} from hx)]
    by_cases hx' : s x ≤ r
    · rw [indicator_of_mem (show x ∈ {x | s x ≤ r} from hx'), Function.comp_apply,
        Function.comp_apply, indicator_of_mem]
      exact h2.trans_le (sub_nonpos.2 hx')
    · rw [indicator_of_notMem (show x ∉ {x | s x ≤ r} from hx'), Function.comp_apply,
        indicator_of_notMem]
      exact fun h3 => hx' (sub_nonpos.1 (h2.symm.trans_le h3))
  · rw [indicator_of_notMem (show x ∉ {x | s x < 2 * r} from hx), indicator_of_notMem]
    exact fun h2 => hx ((show s x ≤ r from h2).trans_lt (by linarith [X.pos]))

omit [SigmaCompactSpace L] [I''.Boundaryless] in
/-- **The error of the terms on the left half** in the mean. -/
private theorem eLpNorm_error_le (h : X.IsHalfProblem P P' π ϖ) {l : Λ} {Q : Perturbation F}
    (hQ : ∀ A, F.IsConnection A → Q.toFun A = P.term l A) {Q' : Perturbation F'}
    (hQ' : Q'.toFun = P'.term (π l)) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hf : F.IsSmooth f) {τ : L → ℝ} (hτ : ∀ x, s x = -1 ∨ s x = lateTime (τ x - 1)) {R₀ : ℝ}
    (hR : R₀ ≤ r + 3) (hl : Q'.IsLocalOver fun x => max R₀ (τ x)) :
    eLpNorm ({y | X.time y ≤ 0}.indicator (Q.intertwiningError A B f)) 2 T.volume ≤
      Q'.majorant.bound * eLpNorm (F.defect A B f) 2 T.volume := by
  have hr := X.pos
  have hd : AEStronglyMeasurable (F.defect A B f) T.volume :=
    (QuaternionBundle.isSmooth_defect hA.1 hB.1 hf).stronglyMeasurable.aestronglyMeasurable
  have hms : MeasurableSet {x | s x ≤ r} :=
    (isClosed_le X.isNeckTime_left.contMDiff.continuous continuous_const).measurableSet
  have h2 : (1 / 2 : ℝ) < 15 / 16 := by norm_num
  set d : ℝ → L → FormSpace := fun a => F'.defect (X.part a A) (X.part a B) (X.part a f)
  set g : L → ℝ≥0∞ := {x | s x ≤ r}.indicator fun x => ‖d (1 / 2) x‖ₑ
  have hdg {x : L} (hx : s x ≤ r) : d (1 / 2) x = F.defect A B f (X.left x) := by
    refine defect_part h.isIdentification h2 hf ?_
    have h3 : s x / r ≤ 1 := (div_le_one hr).2 hx
    linarith
  have hg : Measurable g := by
    refine Measurable.indicator ?_ hms
    exact (QuaternionBundle.isSmooth_defect (isConnection_part h.isIdentification h2 hA).1
      (isConnection_part h.isIdentification h2 hB).1
        (isSmooth_part h.isIdentification h2 hf)).stronglyMeasurable.enorm
  have key {x : L} (hx : s x ≤ r) :
      ‖Q.intertwiningError A B f (X.left x)‖ₑ ≤ Q'.majorant.toFun g x := by
    rcases le_or_gt (τ x) (r + 3) with h3 | h3
    · refine (enorm_error_le h hQ hQ' hA hB hf h2 ?_).trans_eq (hl _ _ x fun y hy => ?_)
      · have h4 : max 0 (s x) / r ≤ 1 := (div_le_one hr).2 (max_le hr.le hx)
        linarith
      · refine (indicator_of_mem (s := {x | s x ≤ r}) ?_ fun x => ‖d (1 / 2) x‖ₑ).symm
        have h4 : τ y ≤ r + 3 := (le_max_right R₀ (τ y)).trans (hy.trans_le (max_le hR h3))
        rcases hτ y with h5 | h5
        · exact h5.trans_le (by linarith)
        · exact h5.trans_le ((monotone_lateTime (by linarith)).trans_eq
            ((lateTime_of_ge (t := r + 2) (by linarith)).trans (by ring)))
    · have h4 {y : L} (hy : τ y = τ x) : s y = -1 ∨ r < s y := (hτ y).imp_right fun h5 => by
        rw [h5, hy, lateTime_of_ge (by linarith)]
        linarith
      have h5 : s x = -1 := (h4 rfl).resolve_right hx.not_gt
      refine (enorm_error_le h hQ hQ' hA hB hf (a := -(1 / 2)) (by norm_num) ?_).trans_eq
        (hl _ _ x fun y hy => ?_)
      · rw [h5, max_eq_left (by norm_num), zero_div]
        norm_num
      · have h6 : τ y = τ x := by
          rcases max_eq_iff.1 (hy.trans (max_eq_right (by linarith : R₀ ≤ τ x))) with h7 | h7
          · linarith
          · exact h7.1
        rcases h4 h6 with h7 | h7
        · have h8 : s y ≤ r := by linarith
          refine Eq.trans ?_ (indicator_of_mem (show y ∈ {x | s x ≤ r} from h8) _).symm
          rw [hdg h8]
          refine congrArg enorm (defect_part h.isIdentification (by norm_num) hf ?_)
          have h9 : s y / r < 0 := div_neg_of_neg_of_pos (by linarith) hr
          linarith
        · refine Eq.trans ?_ (indicator_of_notMem (show y ∉ {x | s x ≤ r} from h7.not_ge) _).symm
          refine enorm_eq_zero.2 (defect_part_eq_zero ?_)
          have h8 : 1 < s y / r := (one_lt_div hr).2 h7
          linarith
  have hgn : eLpNorm g 2 T'.volume ≤ eLpNorm (F.defect A B f) 2 T.volume := by
    refine le_trans (le_of_eq ?_) (eLpNorm_indicator_le (s := {y | X.time y ≤ 0}) _)
    rw [← X.eLpNorm_indicator_left hd, ← eLpNorm_enorm]
    congr 1
    funext x
    by_cases hx : s x ≤ r
    · refine (indicator_of_mem (s := {x | s x ≤ r}) hx _).trans ?_
      rw [hdg hx, indicator_of_mem (s := {x | s x ≤ r}) hx]
      rfl
    · refine (indicator_of_notMem (s := {x | s x ≤ r}) hx _).trans ?_
      rw [indicator_of_notMem (s := {x | s x ≤ r}) hx]
      exact (enorm_zero (E := FormSpace)).symm
  rw [← X.eLpNorm_indicator_left (Q.aestronglyMeasurable_intertwiningError hA hB
    hf.stronglyMeasurable.aestronglyMeasurable)]
  refine (eLpNorm_mono_enorm (g := Q'.majorant.toFun g) fun x => ?_).trans
    ((Q'.majorant.eLpNorm_le hg one_le_two).trans (mul_le_mul' le_rfl hgn))
  by_cases hx : s x ≤ r
  · rw [indicator_of_mem (s := {x | s x ≤ r}) hx]
    exact key hx
  · rw [indicator_of_notMem (s := {x | s x ≤ r}) hx, enorm_zero]
    exact zero_le

end LongNeck

/-- The time on some of the ends of a manifold and the time on all ends. -/
private theorem IsEndTime.eq_or {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {n : ℕ}
    {T : MetricFrame I M (n + 1)} {κ η : Type*} {Φ : κ → T.End J} {e : η → κ} {s τ : M → ℝ}
    (h : IsEndTime (fun k => Φ (e k)) s) (hτ : IsEndSystem τ Φ) (x : M) :
    s x = -1 ∨ s x = lateTime (τ x - 1) := by
  by_cases hx : x ∈ ⋃ k, (Φ (e k)).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    refine .inr ?_
    rw [← (Φ (e k)).map.right_inv hk, h.apply_map k _ ((Φ (e k)).map.map_target hk),
      hτ.apply_map _ _ ((Φ (e k)).map.map_target hk)]
  · exact .inl (h.eq_neg_one x hx)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [SigmaCompactSpace R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*}
  {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {Q' : Family F' Λ'}
  {Q'' : Family F'' Λ''} {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

omit [SigmaCompactSpace L] [SigmaCompactSpace R] in
/-- **The terms on long necks have one bound.** -/
theorem LongNeck.exists_eLpNorm_intertwiningError_le (hr : Tendsto r l atTop)
    (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
    (hQ : ∀ i, (X i).IsGluedProblem ((Q i).problem (c i)) (Q'.problem c') (Q''.problem c''))
    (hQ' : Q'.IsCylindrical W') (hQ'' : Q''.IsCylindrical W'') (l₀ : Λ' × Λ'') :
    ∃ (D : ℝ≥0) (V : Set (Λ' × Λ'')), V ∈ 𝓝 l₀ ∧ ∀ᶠ i in l, ∀ m ∈ V, ∀ P : Perturbation (F i),
      (∀ A, (F i).IsConnection A → P.toFun A = (Q i).term m A) → ∀ (A B : M i → FormSpace)
        (f : M i → ℍ[ℝ]), (F i).IsConnection A → (F i).IsConnection B → (F i).IsSmooth f →
          eLpNorm (P.intertwiningError A B f) 2 (T i).volume ≤
            D * eLpNorm ((F i).defect A B f) 2 (T i).volume := by
  obtain ⟨P', hP', hb', hl'⟩ := Q'.exists_perturbation_bound
  obtain ⟨P'', hP'', hb'', hl''⟩ := Q''.exists_perturbation_bound
  obtain ⟨R', hR', hR'm⟩ := hQ'.exists_isLocalOver
  obtain ⟨R'', hR'', hR''m⟩ := hQ''.exists_isLocalOver
  obtain ⟨C', hC'⟩ := hb' l₀.1
  obtain ⟨C'', hC''⟩ := hb'' l₀.2
  refine ⟨C' + C'', {m | (P' m.1).majorant.bound ≤ C' ∧ (P'' m.2).majorant.bound ≤ C''},
    (continuousAt_fst.eventually hC').and (continuousAt_snd.eventually hC''), ?_⟩
  filter_upwards [hr.eventually_ge_atTop (R' - 3), hr.eventually_ge_atTop (R'' - 3)] with
    i hi hi' m hm P hP A B f hA hB hf
  have h1 := eLpNorm_error_le (hQ i).left hP (hP' m.1) hA hB hf
    (IsEndTime.eq_or (Φ := fun k => (W'.toEnd k).toEnd) (hX i).isEndTime_left W'.isEndSystem)
      (by linarith) (hl' _ hR' hR'm m.1)
  have h2 := eLpNorm_error_le (hQ i).right hP (hP'' m.2) hA hB hf
    (IsEndTime.eq_or (Φ := fun k => (W''.toEnd k).toEnd) (hX i).isEndTime_right W''.isEndSystem)
      (by linarith) (hl'' _ hR'' hR''m m.2)
  have hm' : MeasurableSet {y | (X i).time y ≤ 0} :=
    (isClosed_le (X i).isNeckTime.contMDiff.continuous continuous_const).measurableSet
  have he := P.aestronglyMeasurable_intertwiningError hA hB
    hf.stronglyMeasurable.aestronglyMeasurable
  rw [← indicator_self_add_compl {y | (X i).time y ≤ 0} (P.intertwiningError A B f),
    ENNReal.coe_add, add_mul]
  refine (eLpNorm_add_le (he.indicator hm') (he.indicator hm'.compl) one_le_two).trans (add_le_add
    (h1.trans (mul_le_mul' (ENNReal.coe_le_coe.2 hm.1) le_rfl))
      ((eLpNorm_mono_enorm fun y => ?_).trans (h2.trans
        (mul_le_mul' (ENNReal.coe_le_coe.2 hm.2) le_rfl))))
  refine enorm_indicator_le_of_subset (fun y hy => ?_) _ _
  exact neg_nonpos.2 (le_of_not_ge (show ¬(X i).time y ≤ 0 from hy))

end FurtherProofs.Orbifold
