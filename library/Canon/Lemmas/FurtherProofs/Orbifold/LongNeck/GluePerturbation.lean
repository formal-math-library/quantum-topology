/-
Perturbations on an orbifold with a long neck, glued from perturbations on its halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CarriedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedMajorant
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.HalfPerturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Glue

/-!
# Glued perturbations over orbifolds

Two perturbations on the halves of a manifold with a long neck, which on the neck only depend on the
slices and agree there, are parts of one perturbation.  Its bounds do not depend on the length of
the neck.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.IsCoarser X π π' π''`: functions on the halves of the neck
  `X` which determine a function on the whole.

## Main result

* `FurtherProofs.Orbifold.LongNeck.exists_perturbation`: the glued perturbation.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (max_min_neg)

noncomputable section

namespace FurtherProofs.Orbifold

open PropertyP (FormSpace Majorant halfCut toHalf toHalf_eq neckGlue AgreeOnNeck)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] [I'.Boundaryless] {n : ℕ} {s : L → ℝ}
  {σ : M → ℝ} {r : ℝ} {j : OpenPartialHomeomorph L M}

omit [I'.Boundaryless] [I.Boundaryless] in
/-- Points of a half on both manifolds. -/
theorem MetricFrame.IsNeckHalf.apply_symm {T : MetricFrame I M n} {T' : MetricFrame I' L n}
    (h : T'.IsNeckHalf T j s σ r) {y : M} (hy : σ y < r) :
    y ∈ j.target ∧ s (j.symm y) = σ y + r := by
  have h1 : y ∈ j.target := by rwa [h.target_eq]
  have h2 : s (j.symm y) < 2 * r := by simpa [h.source_eq] using j.map_target h1
  have h3 := h.apply_eq _ h2
  rw [j.right_inv h1] at h3
  exact ⟨h1, by linarith⟩

section Half

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {Q : Perturbation F'} (h : T'.IsNeckHalf T j s σ r)
  (hQ : Q.IsLocalOver fun x => max 0 (s x))
include h hQ

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I'.Boundaryless]
  [I.Boundaryless] in
/-- The averages on a compact set only depend on the values on a compact set. -/
theorem MetricFrame.IsNeckHalf.exists_isCompact_eqOn (hs : T'.IsNeckTime s) (hr : 1 ≤ r) {K : Set M}
    (hK : IsCompact K) (hKσ : ∀ y ∈ K, σ y ≤ 0) : ∃ C : Set M, IsCompact C ∧ ∀ f g : M → ℝ≥0∞,
      EqOn f g C → ∀ y ∈ K,
        Q.majorant.toFun ({x | s x < r + 1}.indicator (f ∘ j)) (j.symm y) =
          Q.majorant.toFun ({x | s x < r + 1}.indicator (g ∘ j)) (j.symm y) := by
  have hKj : K ⊆ j.target := fun y hy => (h.apply_symm (by linarith [hKσ y hy])).1
  obtain ⟨C, hC, hC'⟩ :=
    Q.exists_isCompact (hK.image_of_continuousOn (j.continuousOn_symm.mono hKj))
  have hCj : C ∩ {x | s x ≤ r} ⊆ j.source := fun x hx => by
    have h1 : s x ≤ r := hx.2
    rw [h.source_eq]
    show s x < 2 * r
    linarith
  refine ⟨j '' (C ∩ {x | s x ≤ r}), (hC.inter_right (isClosed_le hs.contMDiff.continuous
    continuous_const)).image_of_continuousOn (j.continuousOn.mono hCj), fun f g hfg y hy => ?_⟩
  have h1 : ∀ f : M → ℝ≥0∞, Q.majorant.toFun ({x | s x < r + 1}.indicator (f ∘ j)) (j.symm y) =
      Q.majorant.toFun ({x | s x ≤ r}.indicator (f ∘ j)) (j.symm y) := fun f =>
    hQ _ _ _ fun z hz => by
      have h2 : s z ≤ r := (le_max_right 0 _).trans
        ((show max 0 (s z) = max 0 (s (j.symm y)) from hz).trans_le (max_le (by linarith) (by
          rw [(h.apply_symm (by linarith [hKσ y hy])).2]
          linarith [hKσ y hy])))
      rw [indicator_of_mem (show z ∈ {x | s x < r + 1} by
        show s z < r + 1
        linarith), indicator_of_mem (by exact h2)]
  rw [h1, h1]
  refine hC' _ _ (fun z hz => ?_) (mem_image_of_mem _ hy)
  by_cases hz' : s z ≤ r
  · rw [indicator_of_mem (by exact hz'), indicator_of_mem (by exact hz')]
    exact hfg (mem_image_of_mem j ⟨hz, hz'⟩)
  · rw [indicator_of_notMem (by exact hz'), indicator_of_notMem (by exact hz')]


/-- The averages of a form in `L⁶`. -/
theorem MetricFrame.IsNeckHalf.eLpNorm_six_le
    (hF : F'.toMetricBundle.IsIdentification F.toMetricBundle j) (hs : T'.IsNeckTime s) (hr : 2 ≤ r)
    {D : ℝ≥0} (hD : ∀ t, |deriv halfCut t| ≤ D) {S : Set M} (hS : ∀ y ∈ S, σ y ≤ 0)
    {a : M → FormSpace} (ha : F.IsConnection a) :
    eLpNorm (S.indicator (Q.majorant.toFun ({x | s x < r + 1}.indicator ((fun y => ‖a y‖ₑ) ∘ j)) ∘
      j.symm)) 6 T.volume ≤
        ((1 + D) * Q.bound : ℝ≥0) * eLpNorm (F.forms.orderSize 1 a) 2 T.volume := by
  have ht : F'.IsConnection (toHalf j s r a) := h.isConnection_toHalf hF hs hr ha
  have hm : Measurable fun x => ‖toHalf j s r a x‖ₑ := ht.1.stronglyMeasurable.enorm
  have hm' : Measurable (F.forms.orderSize 1 a) :=
    ha.1.stronglyMeasurable.enorm.add ha.1.stronglyMeasurable_gradient.enorm
  have hS' : ∀ y ∈ S, y ∈ j.target ∧ s (j.symm y) < r + 1 := fun y hy => by
    obtain ⟨h1, h2⟩ := h.apply_symm (y := y) (by linarith [hS y hy])
    exact ⟨h1, by linarith [hS y hy]⟩
  have h1 : S.indicator (Q.majorant.toFun ({x | s x < r + 1}.indicator ((fun y => ‖a y‖ₑ) ∘ j)) ∘
      j.symm) = S.indicator (Q.majorant.toFun (fun x => ‖toHalf j s r a x‖ₑ) ∘ j.symm) :=
    indicator_congr fun y hy => hQ.majorant_indicator (f := fun y => ‖a y‖ₑ)
      (g := fun x => ‖toHalf j s r a x‖ₑ) (by linarith)
      (fun z hz => congrArg enorm (toHalf_eq hz.le)) (hS' y hy).2
  have h2 : eLpNorm (F'.forms.orderSize 1 (toHalf j s r a)) 2 T'.volume ≤
      (1 + D : ℝ≥0) * eLpNorm (F.forms.orderSize 1 a) 2 T.volume := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
      (f := F'.forms.orderSize 1 (toHalf j s r a))
      (g := j.source.indicator (F.forms.orderSize 1 a ∘ j)) (ae_of_all _ fun x =>
        h.orderSize_one_toHalf_le hF.forms hs hr hD ha.1 x) 2).trans ?_
    rw [ENNReal.smul_def, smul_eq_mul]
    exact mul_le_mul_right (h.toIsIdentification.eLpNorm_indicator_comp_le subset_rfl hm' 2) _
  rw [h1]
  refine (h.toIsIdentification.symm.eLpNorm_indicator_comp_le (fun y hy => (hS' y hy).1)
    (Q.majorant.measurable hm) 6).trans ((Q.eLpNorm_six_le ht).trans ?_)
  rw [mul_comm (1 + D), ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right h2 _

end Half

namespace LongNeck

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I'' R] [I''.Boundaryless] {s' : R → ℝ}

/-- On the halves of a manifold with a long neck the function `π` is constant where the functions
`π'` and `π''` are. -/
structure IsCoarser {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
    (X : LongNeck T' s T'' s' T r) (π : M → ℝ) (π' : L → ℝ) (π'' : R → ℝ) : Prop where
  left {x z : L} : s x ≤ r → s z < r + 1 → π' z = π' x → π (X.left z) = π (X.left x)
  right {x z : R} : s' x ≤ r → s' z < r + 1 → π'' z = π'' x → π (X.right z) = π (X.right x)

section Points

variable {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  (X : LongNeck T' s T'' s' T r)

omit [I''.Boundaryless] [I'.Boundaryless] [I.Boundaryless] in
/-- On the neck the slices of the whole are those of the halves. -/
private theorem isCoarser_time (hr : 2 ≤ r) : X.IsCoarser
    (fun y => max (-r) (min r (X.time y))) (fun x => max 0 (s x)) fun x => max 0 (s' x) := by
  have h1 {t u : ℝ} (ht : t ≤ r) (hu : u < r + 1) (h : max 0 u = max 0 t) :
      max (-r) (min r (u - r)) = max (-r) (min r (t - r)) := by
    have h2 (t : ℝ) : max (-r) (t - r) = max 0 t - r := by rw [← max_sub_sub_right, zero_sub]
    rw [min_eq_right (by linarith), min_eq_right (by linarith), h2, h2, h]
  refine ⟨fun {x z} hx hz h => ?_, fun {x z} hx hz h => ?_⟩
  · have h2 := h1 hx hz h
    rwa [← X.isNeckHalf_left.apply_eq x (by linarith),
      ← X.isNeckHalf_left.apply_eq z (by linarith)] at h2
  · have h2 := h1 hx hz h
    rw [← X.isNeckHalf_right.apply_eq x (by linarith),
      ← X.isNeckHalf_right.apply_eq z (by linarith), max_min_neg X.pos, max_min_neg X.pos] at h2
    exact neg_injective h2

omit [I''.Boundaryless] [I'.Boundaryless] [I.Boundaryless] in
/-- Points of the neck on the left half. -/
theorem mem_source_trans_iff {x : L} :
    x ∈ (X.left.trans X.right.symm).source ↔ 0 < s x ∧ s x < 2 * r := by
  rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
    OpenPartialHomeomorph.symm_source, X.isNeckHalf_left.source_eq, X.isNeckHalf_right.target_eq,
    mem_ofPred_eq, mem_ofPred_eq, and_comm]
  refine and_congr_left fun h => ?_
  rw [X.isNeckHalf_left.apply_eq x h]
  constructor <;> intro h1 <;> linarith

omit [I'.Boundaryless] [I''.Boundaryless] [I.Boundaryless] in
/-- Points of the neck on the right half. -/
private theorem right_symm_apply {x : L} (h0 : 0 < s x) (hx : s x < 2 * r) :
    X.right (X.right.symm (X.left x)) = X.left x ∧ s' (X.right.symm (X.left x)) = 2 * r - s x := by
  have h1 := X.isNeckHalf_left.apply_eq x hx
  obtain ⟨h2, h3⟩ := X.isNeckHalf_right.apply_symm (y := X.left x) (by linarith)
  exact ⟨X.right.right_inv h2, by linarith⟩

private theorem eq_of_max_eq {t t' : ℝ} (h0 : 0 < t) (h : max 0 t' = max 0 t) : t' = t := by
  rw [max_eq_right h0.le] at h
  rcases max_choice 0 t' with h1 | h1 <;> linarith

/-- **Smooth sections** which agree on the neck are glued to a smooth section. -/
theorem isSmooth_neckGlue (hr : 1 ≤ r) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    {F'' : MetricBundle T'' V} (hl : F'.IsIdentification F X.left)
    (hk : F''.IsIdentification F X.right) {f : L → V} {g : R → V}
    (hfg : AgreeOnNeck X.left X.right X.time f g) (hf : F'.IsSmooth f) (hg : F''.IsSmooth g) :
    F.IsSmooth (neckGlue X.left X.right X.time f g) := by
  have hσ := X.isNeckTime.contMDiff.continuous
  refine MetricBundle.isSmooth_iff.2 fun y => ?_
  rcases lt_or_ge (X.time y) 1 with hy | hy
  · have h1 := (X.isNeckHalf_left.apply_symm (y := y) (by linarith)).1
    refine ((hl.symm.isSmoothAt_comp_iff h1).2 (hf.isSmoothAt _)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hσ continuous_const).mem_nhds hy] with z hz
    exact hfg.neckGlue_eq_left hz
  · have h1 := (X.isNeckHalf_right.apply_symm (y := y) (by linarith)).1
    refine ((hk.symm.isSmoothAt_comp_iff h1).2 (hg.isSmoothAt _)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hσ).mem_nhds (show -1 < X.time y by linarith)]
      with z hz
    exact hfg.neckGlue_eq_right hz

end Points

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R]
  {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  (X : LongNeck T' s T'' s' T r) {P' : Perturbation F'} {P'' : Perturbation F''}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I'.Boundaryless]
  [I''.Boundaryless] [I.Boundaryless] in
/-- The perturbations on the halves agree on the neck, seen from the other side. -/
private theorem isCarriedBy_swap
    (h : P'.IsCarriedBy P'' (fun x => max 0 (s x)) (X.left.trans X.right.symm)) :
    P''.IsCarriedBy P' (fun x => max 0 (s' x)) (X.right.trans X.left.symm) := by
  have h1 : (X.left.trans X.right.symm).symm = X.right.trans X.left.symm := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  rw [← h1]
  refine h.symm fun x hx z hz => ?_
  obtain ⟨h2, h3⟩ := X.mem_source_trans_iff.1 hx
  have h4 := eq_of_max_eq h2 hz
  refine ⟨X.mem_source_trans_iff.2 (h4 ▸ ⟨h2, h3⟩), congrArg (max 0) ?_⟩
  exact (X.right_symm_apply (h4 ▸ h2) (h4 ▸ h3)).2.trans
    ((congrArg (2 * r - ·) h4).trans (X.right_symm_apply h2 h3).2.symm)

/-- The perturbation on a half is a part of the glued one. -/
private theorem isCarriedBy_left (hr : 2 ≤ r)
    (hl : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hk : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (hP' : P'.IsLocalOver fun x => max 0 (s x))
    (hP : P'.IsCarriedBy P'' (fun x => max 0 (s x)) (X.left.trans X.right.symm))
    {P : Perturbation F}
    (h₁ : ∀ A, F.IsConnection A → ∀ y, X.time y < 1 →
      P.toFun A y = P'.toFun (toHalf X.left s r A) (X.left.symm y))
    (h₂ : ∀ A, F.IsConnection A → ∀ y, -1 < X.time y →
      P.toFun A y = P''.toFun (toHalf X.right s' r A) (X.right.symm y))
    (h₃ : ∀ A a, F.IsConnection A → F.IsConnection a → ∀ y, X.time y < 1 →
      P.deriv A a y = P'.deriv (toHalf X.left s r A) (toHalf X.left s r a) (X.left.symm y))
    (h₄ : ∀ A a, F.IsConnection A → F.IsConnection a → ∀ y, -1 < X.time y →
      P.deriv A a y = P''.deriv (toHalf X.right s' r A) (toHalf X.right s' r a) (X.right.symm y)) :
    P'.IsCarriedBy P (fun x => max 0 (s x)) X.left := by
  have ht {A} (hA : F.IsConnection A) : F'.IsConnection (toHalf X.left s r A) :=
    X.isNeckHalf_left.isConnection_toHalf hl X.isNeckTime_left hr hA
  have ht' {A} (hA : F.IsConnection A) : F''.IsConnection (toHalf X.right s' r A) :=
    X.isNeckHalf_right.isConnection_toHalf hk X.isNeckTime_right hr hA
  have h0 {x} (hx : x ∈ X.left.source) : s x < 2 * r := by rwa [X.isNeckHalf_left.source_eq] at hx
  -- the fibres are slices on the neck
  have h5 {x} (hx : x ∈ X.left.source) : (X.time (X.left x) < 1 ∧ ∀ z,
      max 0 (s z) = max 0 (s x) → ∀ A : M → FormSpace, toHalf X.left s r A z = A (X.left z)) ∨
      -1 < X.time (X.left x) ∧ x ∈ (X.left.trans X.right.symm).source ∧ ∀ z,
        max 0 (s z) = max 0 (s x) → ∀ A : M → FormSpace,
          toHalf X.right s' r A (X.right.symm (X.left z)) = A (X.left z) := by
    have h6 := X.isNeckHalf_left.apply_eq x (h0 hx)
    rcases lt_or_ge (s x) (r + 1) with h7 | h7
    · refine .inl ⟨by linarith, fun z hz A => toHalf_eq ?_⟩
      exact (le_max_right 0 _).trans (hz.trans_le (max_le (by linarith) h7.le))
    · refine .inr ⟨by linarith, X.mem_source_trans_iff.2 ⟨by linarith, h0 hx⟩, fun z hz A => ?_⟩
      have h8 := eq_of_max_eq (by linarith) hz
      obtain ⟨h9, h10⟩ := X.right_symm_apply (x := z) (by linarith) (by linarith [h0 hx])
      rw [toHalf_eq (by linarith), h9]
  refine ⟨fun {A B x} hA hB hx hAB => ?_, fun {A a B b x} hA ha hB hb hx hAB hab => ?_⟩
  · rcases h5 hx with ⟨h6, h7⟩ | ⟨h6, h7, h8⟩
    · rw [h₁ A hA _ h6, X.left.left_inv hx]
      exact hP'.toFun_eq (ht hA) hB fun z hz => (h7 z hz A).trans (hAB z hz)
    · rw [h₂ A hA _ h6]
      exact hP.toFun_eq (ht' hA) hB h7 fun z hz => (h8 z hz A).trans (hAB z hz)
  · rcases h5 hx with ⟨h6, h7⟩ | ⟨h6, h7, h8⟩
    · rw [h₃ A a hA ha _ h6, X.left.left_inv hx]
      exact hP'.deriv_eq (ht hA) hB (ht ha) hb (fun z hz => (h7 z hz A).trans (hAB z hz))
        fun z hz => (h7 z hz a).trans (hab z hz)
    · rw [h₄ A a hA ha _ h6]
      exact hP.deriv_eq (ht' hA) (ht' ha) hB hb h7 (fun z hz => (h8 z hz A).trans (hAB z hz))
        fun z hz => (h8 z hz a).trans (hab z hz)

/-- **Perturbations glue**, with bounds which do not depend on the length of the neck. -/
theorem exists_perturbation
    (hr : 2 ≤ r)
    (hl : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hk : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (hP' : P'.IsLocalOver fun x => max 0 (s x)) (hP'' : P''.IsLocalOver fun x => max 0 (s' x))
    (hP : P'.IsCarriedBy P'' (fun x => max 0 (s x)) (X.left.trans X.right.symm)) {D : ℝ≥0}
    (hD : ∀ t, |deriv halfCut t| ≤ D) :
    ∃ P : Perturbation F, X.IsGluedPerturbation P P' P'' ∧
      P.majorant.bound = P'.majorant.bound + P''.majorant.bound ∧
      P.bound = (1 + D) * (P'.bound + P''.bound) ∧
      (∀ y, (X.time y ≤ 0 → (y ∈ P.support ↔ X.left.symm y ∈ P'.support)) ∧
        (0 < X.time y → (y ∈ P.support ↔ X.right.symm y ∈ P''.support))) ∧
      (P'.HasCompactDomain → P''.HasCompactDomain → P.HasCompactDomain) ∧
      (∀ {π π' π''}, X.IsCoarser π π' π'' → P'.IsLocalOver π' → P''.IsLocalOver π'' →
        P.IsLocalOver π) ∧
      ∀ {C}, P'.IsWithin {x | s x < r + 1 → X.left x ∈ C} →
        P''.IsWithin {x | s' x < r + 1 → X.right x ∈ C} → P.IsWithin C := by
  have hσ := X.isNeckTime.contMDiff.continuous
  have hs := X.isNeckTime_left.contMDiff.continuous
  have hs' := X.isNeckTime_right.contMDiff.continuous
  set t : (M → FormSpace) → L → FormSpace := toHalf X.left s r
  set t' : (M → FormSpace) → R → FormSpace := toHalf X.right s' r
  have ht {A} (hA : F.IsConnection A) : F'.IsConnection (t A) :=
    X.isNeckHalf_left.isConnection_toHalf hl X.isNeckTime_left hr hA
  have ht' {A} (hA : F.IsConnection A) : F''.IsConnection (t' A) :=
    X.isNeckHalf_right.isConnection_toHalf hk X.isNeckTime_right hr hA
  -- the perturbations agree on the neck
  have hn {y} (hy : |X.time y| < 1) : X.left.symm y ∈ (X.left.trans X.right.symm).source ∧
      X.left (X.left.symm y) = y ∧ ∀ z, max 0 (s z) = max 0 (s (X.left.symm y)) →
        ∀ A : M → FormSpace, t' A (X.right.symm (X.left z)) = t A z := by
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    obtain ⟨h1, h2⟩ := X.isNeckHalf_left.apply_symm (y := y) (by linarith)
    refine ⟨X.mem_source_trans_iff.2 ⟨by linarith, by linarith⟩, X.left.right_inv h1,
      fun z hz A => ?_⟩
    have h3 := eq_of_max_eq (by linarith) hz
    obtain ⟨h4, h5⟩ := X.right_symm_apply (x := z) (by linarith) (by linarith)
    exact (toHalf_eq (by linarith)).trans ((congrArg A h4).trans (toHalf_eq (by linarith)).symm)
  have hA' {A} (hA : F.IsConnection A) :
      AgreeOnNeck X.left X.right X.time (P'.toFun (t A)) (P''.toFun (t' A)) := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hn hy
    exact (hP.toFun_eq (ht' hA) (ht hA) h1 fun z hz => h3 z hz A).symm.trans
      (congrArg (fun z => P''.toFun (t' A) (X.right.symm z)) h2)
  have hAa {A a} (hA : F.IsConnection A) (ha : F.IsConnection a) :
      AgreeOnNeck X.left X.right X.time (P'.deriv (t A) (t a)) (P''.deriv (t' A) (t' a)) :=
    fun y hy => by
      obtain ⟨h1, h2, h3⟩ := hn hy
      exact (hP.deriv_eq (ht' hA) (ht' ha) (ht hA) (ht ha) h1 (fun z hz => h3 z hz A) fun z hz =>
        h3 z hz a).symm.trans (congrArg (fun z => P''.deriv (t' A) (t' a) (X.right.symm z)) h2)
  -- the majorant
  have hU : {x | s x < r + 1} ⊆ X.left.source := fun x hx => by
    have h1 : s x < r + 1 := hx
    rw [X.isNeckHalf_left.source_eq]
    show s x < 2 * r
    linarith
  have hU' : {x | s' x < r + 1} ⊆ X.right.source := fun x hx => by
    have h1 : s' x < r + 1 := hx
    rw [X.isNeckHalf_right.source_eq]
    show s' x < 2 * r
    linarith
  have hS : {y | X.time y ≤ 0} ⊆ X.left.target := fun y hy => by
    have h1 : X.time y ≤ 0 := hy
    rw [X.isNeckHalf_left.target_eq]
    show X.time y < r
    linarith
  have hS' : {y | 0 < X.time y} ⊆ X.right.target := fun y hy => by
    have h1 : 0 < X.time y := hy
    rw [X.isNeckHalf_right.target_eq]
    show -X.time y < r
    linarith
  set J₁ : Majorant T.volume := X.isNeckHalf_left.toIsIdentification.carryMajorant P'.majorant
    (isOpen_lt hs continuous_const).measurableSet hU
    (isClosed_le hσ continuous_const).measurableSet hS
  set J₂ : Majorant T.volume := X.isNeckHalf_right.toIsIdentification.carryMajorant P''.majorant
    (isOpen_lt hs' continuous_const).measurableSet hU'
    (isOpen_lt continuous_const hσ).measurableSet hS'
  set J := J₁ + J₂
  have hJ (f y) (hy : X.time y ≤ 0) : J.toFun f y =
      P'.majorant.toFun ({x | s x < r + 1}.indicator (f ∘ X.left)) (X.left.symm y) :=
    (Majorant.add_toFun _ _ f y).trans ((congrArg₂ (· + ·) (indicator_of_mem (by exact hy) _)
      (indicator_of_notMem (by exact not_lt.2 hy) _)).trans (add_zero _))
  have hJ' (f y) (hy : 0 < X.time y) : J.toFun f y =
      P''.majorant.toFun ({x | s' x < r + 1}.indicator (f ∘ X.right)) (X.right.symm y) :=
    (Majorant.add_toFun _ _ f y).trans ((congrArg₂ (· + ·) (indicator_of_notMem
      (by exact not_le.2 hy) _) (indicator_of_mem (by exact hy) _)).trans (zero_add _))
  -- the estimates
  choose c₁ hc₁ using P'.orderSize_le
  choose c₂ hc₂ using P''.orderSize_le
  choose c₃ hc₃ using P'.orderSize_deriv_le
  choose c₄ hc₄ using P''.orderSize_deriv_le
  set b : ℝ≥0 := (1 + D) * (P'.bound + P''.bound)
  have hb : P'.bound ≤ b := le_self_add.trans (le_mul_of_one_le_left' le_self_add)
  have hb' : P''.bound ≤ b := le_add_self.trans (le_mul_of_one_le_left' le_self_add)
  set c : ℕ → ℝ≥0 := fun m => c₁ m + c₂ m + c₃ m + c₄ m
  have hc (m : ℕ) : ((c₁ m : ℝ≥0∞) ≤ c m ∧ (c₂ m : ℝ≥0∞) ≤ c m) ∧
      (c₃ m : ℝ≥0∞) ≤ c m ∧ (c₄ m : ℝ≥0∞) ≤ c m := by
    simp only [ENNReal.coe_le_coe, c]
    exact ⟨⟨(le_self_add.trans le_self_add).trans le_self_add,
      (le_add_self.trans le_self_add).trans le_self_add⟩, le_add_self.trans le_self_add,
      le_add_self⟩
  have hat (y : M) : IsPerturbationAt F
      (fun A => neckGlue X.left X.right X.time (P'.toFun (t A)) (P''.toFun (t' A)))
      (fun A a => neckGlue X.left X.right X.time (P'.deriv (t A) (t a)) (P''.deriv (t' A) (t' a)))
      J.toFun b c y := by
    rcases le_or_gt (X.time y) 0 with hy | hy
    · exact X.isNeckHalf_left.isPerturbationAt hl X.isNeckTime_left hσ hr hP' (by linarith)
        (fun A hA z hz => (hA' hA).neckGlue_eq_left hz)
        (fun A a hA ha z hz => (hAa hA ha).neckGlue_eq_left hz) (fun f => hJ f y hy) hb
        (fun m A x R hA hR hi => (hc₁ m A x R hA hR hi).trans (mul_le_mul_left (hc m).1.1 _))
        fun m A a x R B hA ha hR hi hi' => (hc₃ m A a x R B hA ha hR hi hi').trans
          (mul_le_mul_left (mul_le_mul_left (hc m).2.1 _) _)
    · exact X.isNeckHalf_right.isPerturbationAt hk X.isNeckTime_right hσ.neg hr hP'' (by linarith)
        (fun A hA z hz => (hA' hA).neckGlue_eq_right (by linarith))
        (fun A a hA ha z hz => (hAa hA ha).neckGlue_eq_right (by linarith))
        (fun f => hJ' f y hy) hb'
        (fun m A x R hA hR hi => (hc₂ m A x R hA hR hi).trans (mul_le_mul_left (hc m).1.2 _))
        fun m A a x R B hA ha hR hi hi' => (hc₄ m A a x R B hA ha hR hi hi').trans
          (mul_le_mul_left (mul_le_mul_left (hc m).2.2 _) _)
  have hadd (a b : M → FormSpace) : t (a + b) = t a + t b := funext fun x => smul_add _ _ _
  have hadd' (a b : M → FormSpace) : t' (a + b) = t' a + t' b := funext fun x => smul_add _ _ _
  have hsmul (u : ℝ) (a : M → FormSpace) : t (u • a) = u • t a := funext fun x =>
    smul_comm (halfCut (s x - r)) u (a (X.left x))
  have hsmul' (u : ℝ) (a : M → FormSpace) : t' (u • a) = u • t' a := funext fun x =>
    smul_comm (halfCut (s' x - r)) u (a (X.right x))
  set P : Perturbation F :=
    { toFun := fun A => neckGlue X.left X.right X.time (P'.toFun (t A)) (P''.toFun (t' A))
      deriv := fun A a =>
        neckGlue X.left X.right X.time (P'.deriv (t A) (t a)) (P''.deriv (t' A) (t' a))
      majorant := J
      bound := b
      support := {y | X.time y ≤ 0 ∧ X.left.symm y ∈ P'.support ∨
        0 < X.time y ∧ X.right.symm y ∈ P''.support}
      isSmooth := fun hA => X.isSmooth_neckGlue (by linarith) hl.values hk.values (hA' hA)
        (P'.isSmooth (ht hA)) (P''.isSmooth (ht' hA))
      apply_zero := fun {A} y hA => by
        dsimp only [neckGlue]
        split_ifs
        · exact P'.apply_zero _ (ht hA)
        · exact P''.apply_zero _ (ht' hA)
      re_eq_zero := fun {A} y i hA => by
        dsimp only [neckGlue]
        split_ifs
        · exact P'.re_eq_zero _ i (ht hA)
        · exact P''.re_eq_zero _ i (ht' hA)
      eq_zero := fun {A} y hy => by
        dsimp only [neckGlue]
        split_ifs with h1
        · exact P'.eq_zero fun h2 => hy (Or.inl ⟨h1, h2⟩)
        · exact P''.eq_zero fun h2 => hy (Or.inr ⟨not_le.1 h1, h2⟩)
      enorm_mul_sub_le := fun y hA hB hf => (hat y).enorm_mul_sub_le hA hB hf
      enorm_le := fun y hA => (hat y).enorm_le hA
      enorm_gradient_le := fun y hA => (hat y).enorm_gradient_le hA
      isSmooth_deriv := fun hA ha => X.isSmooth_neckGlue (by linarith) hl.values hk.values
        (hAa hA ha) (P'.isSmooth_deriv (ht hA) (ht ha)) (P''.isSmooth_deriv (ht' hA) (ht' ha))
      deriv_add := fun {A a b} hA ha hb => by
        rw [hadd, hadd', P'.deriv_add (ht hA) (ht ha) (ht hb),
          P''.deriv_add (ht' hA) (ht' ha) (ht' hb)]
        funext y
        dsimp only [neckGlue, Pi.add_apply]
        split_ifs <;> rfl
      deriv_smul := fun {A a} u hA ha => by
        rw [hsmul, hsmul', P'.deriv_smul u (ht hA) (ht ha), P''.deriv_smul u (ht' hA) (ht' ha)]
        funext y
        dsimp only [neckGlue, Pi.smul_apply]
        split_ifs <;> rfl
      enorm_deriv_le := fun y hA ha => (hat y).enorm_deriv_le hA ha
      enorm_sub_le := fun y hA ha => (hat y).enorm_sub_le hA ha
      enorm_deriv_sub_le := fun y hA ha hb => (hat y).enorm_deriv_sub_le hA ha hb
      enorm_gradient_deriv_le := fun y hA ha => (hat y).enorm_gradient_deriv_le hA ha
      enorm_secondDifference_le := fun y hA ha hb hc =>
        (hat y).enorm_secondDifference_le hA ha hb hc
      exists_isCompact := fun {K} hK => by
        obtain ⟨C, hC, h1⟩ := X.isNeckHalf_left.exists_isCompact_eqOn hP' X.isNeckTime_left
          (by linarith) (hK.inter_right (isClosed_le hσ continuous_const)) fun y hy => hy.2
        obtain ⟨C', hC', h2⟩ := X.isNeckHalf_right.exists_isCompact_eqOn hP'' X.isNeckTime_right
          (by linarith) (hK.inter_right (isClosed_le hσ.neg continuous_const)) fun y hy => hy.2
        refine ⟨C ∪ C', hC.union hC', fun f g hfg y hy => ?_⟩
        rcases le_or_gt (X.time y) 0 with h3 | h3
        · rw [hJ f y h3, hJ g y h3]
          exact h1 f g (hfg.mono subset_union_left) y ⟨hy, h3⟩
        · rw [hJ' f y h3, hJ' g y h3]
          exact h2 f g (hfg.mono subset_union_right) y ⟨hy, by
            show -X.time y ≤ 0
            linarith⟩
      eLpNorm_six_le := fun {a} ha => by
        have hm : Measurable fun y => ‖a y‖ₑ := ha.1.stronglyMeasurable.enorm
        refine (eLpNorm_add_le (J₁.measurable hm).aestronglyMeasurable
          (J₂.measurable hm).aestronglyMeasurable (by norm_num)).trans ((add_le_add
          (X.isNeckHalf_left.eLpNorm_six_le hP' hl X.isNeckTime_left hr hD (fun y hy => hy) ha)
          (X.isNeckHalf_right.eLpNorm_six_le hP'' hk X.isNeckTime_right hr hD (fun y hy => ?_)
            ha)).trans_eq ?_)
        · show -X.time y ≤ 0
          linarith [show 0 < X.time y from hy]
        · rw [← add_mul, ← ENNReal.coe_add, ← mul_add]
      orderSize_le := fun m => ⟨c m, fun A y R hA hR hi => (hat y).orderSize_le m hA hR hi⟩
      orderSize_deriv_le := fun m => ⟨c m, fun A a y R B hA ha hR hi hi' =>
        (hat y).orderSize_deriv_le m hA ha hR hi hi'⟩ }
  have hloc {π π' π''} (hπ : X.IsCoarser π π' π'') (h' : P'.IsLocalOver π')
      (h'' : P''.IsLocalOver π'') : P.IsLocalOver π := fun f g y hfg => by
    show J.toFun f y = J.toFun g y
    rcases le_or_gt (X.time y) 0 with hy | hy
    · obtain ⟨h1, h2⟩ := X.isNeckHalf_left.apply_symm (y := y) (by linarith)
      rw [hJ f y hy, hJ g y hy]
      refine h' _ _ _ fun z hz => ?_
      simp only [indicator_apply]
      split_ifs with h3
      · exact hfg _ ((hπ.left (by linarith) h3 hz).trans (congrArg π (X.left.right_inv h1)))
      · rfl
    · obtain ⟨h1, h2⟩ := X.isNeckHalf_right.apply_symm (y := y) (by linarith)
      rw [hJ' f y hy, hJ' g y hy]
      refine h'' _ _ _ fun z hz => ?_
      simp only [indicator_apply]
      split_ifs with h3
      · exact hfg _ ((hπ.right (by linarith) h3 hz).trans (congrArg π (X.right.right_inv h1)))
      · rfl
  refine ⟨P, ⟨hl, hk, ?_, ?_, hloc (X.isCoarser_time hr) hP' hP''⟩, rfl, rfl,
    fun y => ⟨fun hy => ?_, fun hy => ?_⟩, fun ⟨C, hC, hC1⟩ ⟨C', hC', hC1'⟩ => ?_, hloc,
    fun {C} h' h'' => ⟨fun y hy => ?_, fun {f g} hfg y hy => ?_⟩⟩
  · exact X.isCarriedBy_left hr hl hk hP' hP (fun A hA y hy => (hA' hA).neckGlue_eq_left hy)
      (fun A hA y hy => (hA' hA).neckGlue_eq_right hy)
      (fun A a hA ha y hy => (hAa hA ha).neckGlue_eq_left hy)
      fun A a hA ha y hy => (hAa hA ha).neckGlue_eq_right hy
  · exact X.swap.isCarriedBy_left hr hk hl hP'' (X.isCarriedBy_swap hP)
      (fun A hA y hy => (hA' hA).neckGlue_eq_right (neg_lt.1 hy))
      (fun A hA y hy => (hA' hA).neckGlue_eq_left (neg_lt_neg_iff.1 hy))
      (fun A a hA ha y hy => (hAa hA ha).neckGlue_eq_right (neg_lt.1 hy))
      fun A a hA ha y hy => (hAa hA ha).neckGlue_eq_left (neg_lt_neg_iff.1 hy)
  · exact (or_iff_left fun h => hy.not_gt h.1).trans (and_iff_right hy)
  · exact (or_iff_right fun h => h.1.not_gt hy).trans (and_iff_right hy)
  · refine ⟨X.left '' (C ∩ {x | s x ≤ r + 1}) ∪ X.right '' (C' ∩ {x | s' x ≤ r + 1}),
      ((hC.inter_right (isClosed_le hs continuous_const)).image_of_continuousOn
        (X.left.continuousOn.mono fun x hx => ?_)).union
      ((hC'.inter_right (isClosed_le hs' continuous_const)).image_of_continuousOn
        (X.right.continuousOn.mono fun x hx => ?_)), fun f g hfg => funext fun y => ?_⟩
    · have h1 : s x ≤ r + 1 := hx.2
      rw [X.isNeckHalf_left.source_eq]
      show s x < 2 * r
      linarith
    · have h1 : s' x ≤ r + 1 := hx.2
      rw [X.isNeckHalf_right.source_eq]
      show s' x < 2 * r
      linarith
    · show J.toFun f y = J.toFun g y
      rcases le_or_gt (X.time y) 0 with hy | hy
      · rw [hJ f y hy, hJ g y hy, hC1 _ _ fun z hz => ?_]
        simp only [indicator_apply]
        split_ifs with h1
        · exact hfg (.inl ⟨z, ⟨hz, mem_ofPred.2 (le_of_lt h1)⟩, rfl⟩)
        · rfl
      · rw [hJ' f y hy, hJ' g y hy, hC1' _ _ fun z hz => ?_]
        simp only [indicator_apply]
        split_ifs with h1
        · exact hfg (.inr ⟨z, ⟨hz, mem_ofPred.2 (le_of_lt h1)⟩, rfl⟩)
        · rfl
  · rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨h3, h4⟩ := X.isNeckHalf_left.apply_symm (y := y) (by linarith)
      exact X.left.right_inv h3 ▸ h'.support_subset h2 (by linarith)
    · obtain ⟨h3, h4⟩ := X.isNeckHalf_right.apply_symm (y := y) (by linarith)
      exact X.right.right_inv h3 ▸ h''.support_subset h2 (by linarith)
  · show J.toFun f y = J.toFun g y
    rcases le_or_gt (X.time y) 0 with h1 | h1
    · rw [hJ f y h1, hJ g y h1]
      refine h'.eqOn (fun z hz => ?_) fun _ =>
        (X.left.right_inv (X.isNeckHalf_left.apply_symm (by linarith)).1).symm ▸ hy
      simp only [indicator_apply]
      split_ifs with h2
      · exact hfg (hz h2)
      · rfl
    · rw [hJ' f y h1, hJ' g y h1]
      refine h''.eqOn (fun z hz => ?_) fun _ =>
        (X.right.right_inv (X.isNeckHalf_right.apply_symm (by linarith)).1).symm ▸ hy
      simp only [indicator_apply]
      split_ifs with h2
      · exact hfg (hz h2)
      · rfl

end LongNeck

end FurtherProofs.Orbifold
