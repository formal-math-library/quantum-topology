/-
Bounds of products of forms on the halves, at the solutions of small dimension on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LeftSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.QuietPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearFormBound

/-!
# Products of forms on long necks

Let a form on each half of longer and longer necks see only a compact set.  Then the product of
these forms is bounded at the solutions of a small dimension, by norms in `L²` in which the points
count less if they are far from the cores.  The bound does not depend on the length of the neck.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_limits`: limits on both halves.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isFormBound_comap`: the bounds of the
  forms on the halves.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isFormBound`: the bound of their
  product.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {F' : QuaternionBundle T'} {ι : Type*}
  {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- **Limits on one half** without bubbles. -/
private theorem eventually_norm_sub_le {κ Λ Φ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F'.Ends N ε} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {P : Problem F'.theory Λ Φ} {z : ι → Λ × (L → FormSpace)}
    {z' : Λ × (L → FormSpace)} {t : ι → ℝ} {u : ∀ k, (N k).CriticalClass}
    (h : W.IsLimitBefore P l z t z' u 0) (ht : Tendsto t l atTop) (hr : Tendsto r l atTop)
    (hs : ∀ c, 0 < c → ∀ x, W.time x < c → s x < c) {A : ∀ i, M i → FormSpace}
    (hA : ∀ i x, s x ≤ 2 * r i - 1 → (z i).2 x = A i ((X i).left x)) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∃ g ∈ F'.gaugeGroup, ∀ x, W.time x ≤ c →
      ‖F'.gaugeTransform g (A i ∘ (X i).left) x - z'.2 x‖ ≤ δ := by
  filter_upwards [h.exists_isClose rfl (ENNReal.ofReal_pos.2 hδ), ht.eventually_ge_atTop c,
    hr.eventually_gt_atTop (max c 1)] with i ⟨a, ha, haz, g, hg, h1⟩ hc hr
  refine ⟨g, hg, fun x hx => ?_⟩
  have h2 : a x = (A i ∘ (X i).left) x := by
    refine (haz x (hx.trans hc)).trans (hA i x ?_)
    have h3 := hs (r i) (by linarith [le_max_right c 1]) x (by linarith [le_max_left c 1])
    linarith [le_max_right c 1]
  rw [← gaugeTransform_apply_congr g h2, ← ENNReal.ofReal_le_ofReal_iff hδ.le, ofReal_norm]
  exact h1.enorm_le x (notMem_empty x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [I₁.Boundaryless] [SigmaCompactSpace L] [T2Space L] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [J.Boundaryless]

section Half

variable {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F'.Ends N ε}
  {P' : Perturbation F'} {P : ∀ i, Perturbation (F i)} {S : ∀ i, Set (M i → FormSpace)} {d : ℤ}

section Sequence

variable {l : Ultrafilter ι} (hr : Tendsto r l atTop) (h2 : ∀ i, 2 ≤ r i)
  (hP : ∀ i, (X i).IsHalfTerm (P i) P') {A : ∀ i, M i → FormSpace}
  (hA : ∀ i, (F i).IsSolution (P i).toFun (A i)) {B : L → FormSpace}
  (hAB : ∀ c δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ g ∈ F'.gaugeGroup, ∀ x, W.time x ≤ c →
    ‖F'.gaugeTransform g (A i ∘ (X i).left) x - B x‖ ≤ δ) {k : ℕ}
  {b : ∀ i, Fin k → M i → FormSpace} (hb : ∀ i j, (F i).IsConnection (b i j))
  (hb2 : ∀ i j, eLpNorm (b i j) 2 (T i).volume ≠ ⊤)
  (hb0 : ∀ i j x, (F i).deformation (A i) (b i j) x + (P i).deriv (A i) (b i j) x = 0)
  (hb1 : ∀ i j, (T i).fadingNorm
    (fun n => (X i).left '' ((X i).left.source ∩ {x | W.time x ≤ n})) (b i j) ≤ 1)
include hr h2 hP hA hAB hb hb2 hb0 hb1

/-- **Forms on the left half** are bounded at solutions on longer and longer necks which converge
there. -/
private theorem exists_eventually_enorm_comap_le
    (hW : W.IsRegularUpTo P' d) (hd : d ≤ 7) (hE₁ : finrank ℝ E₁ = 4) (hE' : finrank ℝ E' = 3)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {Ω : SectionForm L FormSpace k} {Ω' : SectionForm L FormSpace (k + 1)}
    {𝒟 : Set (L → FormSpace)} (h𝒟 : F'.forms.IsExtDeriv 𝒟 Ω Ω') (h𝒟' : F'.IsBasic 𝒟 Ω)
    (h𝒟B : ∀ A ∈ W.solutions P', F'.IsNeighbourhood 𝒟 A) {y : ∀ k, (N k).CriticalClass}
    (hB : ((), B) ∈ P'.problem.solutions (W.ofDimension P'.problem y d)) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, ‖Ω.comap ((X i).leftSection FormSpace) (A i) (b i)‖ₑ ≤ C := by
  obtain ⟨C, hC'⟩ := hW.exists_isSliceBound hd hE₁ hE' hL
  obtain ⟨g, hg, hgB, hgy⟩ := hC' y B hB
  obtain ⟨χ, hχ⟩ := W.isEndSystem.exists_isSlowCutoff
  obtain ⟨i₀⟩ := l.neBot.nonempty
  have hs : Continuous s := (X i₀).isNeckTime_left.contMDiff.continuous
  have hA0 (i : ι) := Perturbation.isSolution_iff.1 (hA i)
  have hU {K : Set L} (hK : IsCompact K) : ∃ R : ℕ, K ⊆ {x | W.time x ≤ R} := by
    obtain ⟨R, hR⟩ := hK.bddAbove_image W.isEndSystem.contMDiff.continuous.continuousOn
    exact ⟨⌈R⌉₊, fun x hx => (hR (mem_image_of_mem _ hx)).trans (Nat.le_ceil R)⟩
  have hlt {K : Set L} (hK : IsCompact K) : ∀ᶠ i in l, ∀ x ∈ K, s x < r i := by
    simpa using eventually_lt_of_isCompact hr hs hK one_pos
  refine hgB.exists_eventually_enorm_le hE₁ hχ W.isEndSystem.isExhaustion
    (Perturbation.isSolution_of_problem hgy.1) hr
    (fun i => (hP i).isConnection_leftSection (h2 i) (hA0 i).1) (fun K hK => ?_)
    (fun K hK δ hδ => ?_) (fun i j => (hP i).isConnection_leftSection (h2 i) (hb i j))
    (fun i j => ?_) (fun K hK => ?_) (fun K hK => ?_) h𝒟 h𝒟' (h𝒟B _ ⟨y, hgy.1, hgy.2.1⟩)
  · filter_upwards [hlt hK] with i hi x hx
    exact ((hP i).equation_leftSection (h2 i) (hA0 i).1 (hi x hx)).trans (congrFun (hA0 i).2 _)
  · obtain ⟨R, hR⟩ := hU hK
    filter_upwards [hAB R δ hδ, hlt hK] with i ⟨u, hu, h⟩ h2
    refine ⟨u * g, F'.gaugeGroup.mul_mem hu hg, fun x hx => ?_⟩
    have h3 : (X i).leftSection FormSpace (A i) x = (A i ∘ (X i).left) x :=
      (X i).leftSection_apply (A i) (by linarith [h2 x hx])
    rw [gaugeTransform_mul hu hg, norm_gaugeTransform_sub_gaugeTransform (hg.2 x),
      gaugeTransform_apply_congr u h3]
    exact h x (hR hx)
  · exact (X i).eLpNorm_leftSection_ne_top (h2 i) (hb2 i j)
  · obtain ⟨R, hR⟩ := hU hK
    refine ⟨⟨Real.exp R, Real.exp_nonneg _⟩, .of_forall fun i j => ?_⟩
    refine ((X i).eLpNorm_leftSection_le (h2 i) _ _ K).trans ?_
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono
      (image_mono (inter_subset_inter_right _ hR)) le_rfl)).trans ?_
    refine ((T i).eLpNorm_le_fadingNorm
      (fun n : ℕ => (X i).left '' ((X i).left.source ∩ {x | W.time x ≤ n})) (b i j)
      R).trans ((mul_le_of_le_one_right' (hb1 i j)).trans_eq ?_)
    exact ENNReal.ofReal_eq_coe_nnreal _
  · filter_upwards [hlt hK] with i hi j x hx
    exact ((hP i).deformation_add_deriv_leftSection (h2 i) (hA0 i).1 (hb i j) (hb2 i j)
      (hi x hx)).trans (hb0 i j _)

end Sequence

variable [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]

/-- **Forms on the left half** are bounded at the solutions of small dimension on longer and longer
necks. -/
private theorem isFormBound_comap [l.IsCountablyGenerated]
    (h : ∀ (i : ℕ → ι) (A : ∀ n, M (i n) → FormSpace), Tendsto i (hyperfilter ℕ) l →
      (∀ n, 2 ≤ r (i n)) → (∀ n, A n ∈ S (i n)) → ∃ y, ∃ d' ≤ d, ∃ B,
        ((), B) ∈ P'.problem.solutions (W.ofDimension P'.problem y d') ∧
          ∀ c δ : ℝ, 0 < δ → ∀ᶠ n in hyperfilter ℕ, ∃ g ∈ F'.gaugeGroup, ∀ x, W.time x ≤ c →
            ‖F'.gaugeTransform g (A n ∘ (X (i n)).left) x - B x‖ ≤ δ) (hr : Tendsto r l atTop)
    (hP : ∀ i, (X i).IsHalfTerm (P i) P')
    (hS : ∀ i, ∀ A ∈ S i, (P i).problem.IsSolution ((), A) ∧
      ∃ d, (P i).problem.HasDimension ((), A) d)
    (hC : ∀ i, ∃ C, (F i).imaginaryForms.IsEmbedded C)
    (hW : W.IsRegularUpTo P' d) (hd : d ≤ 7) (hE₁ : finrank ℝ E₁ = 4) (hE' : finrank ℝ E' = 3)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {k : ℕ}
    {Ω : SectionForm L FormSpace k} {Ω' : SectionForm L FormSpace (k + 1)}
    {𝒟 : Set (L → FormSpace)} (hΩ : F'.forms.IsExtDeriv 𝒟 Ω Ω') (h𝒟 : F'.IsBasic 𝒟 Ω)
    (h𝒟' : ∀ A ∈ W.solutions P', F'.IsNeighbourhood 𝒟 A) :
    ∃ B : ℝ≥0, ∀ᶠ i in l, (P i).IsFormBound (S i)
      (fun n => (X i).left '' ((X i).left.source ∩ {x | W.time x ≤ n})) B
        (Ω.comap ((X i).leftSection FormSpace)) := by
  by_contra! hB
  obtain ⟨i, hi, hB⟩ := exists_seq_of_frequently fun n : ℕ =>
    (hB n).and_eventually (hr.eventually_ge_atTop 2)
  have h0 (n : ℕ) : ∃ A, ∃ b : Fin k → Unit × (F (i n)).imaginaryForms.smoothSections,
      A ∈ S (i n) ∧ (∀ j, b j ∈ (P (i n)).problem.tangentSpace ((), A)) ∧
        (∀ j, (T (i n)).fadingNorm
          (fun m => (X (i n)).left '' ((X (i n)).left.source ∩ {x | W.time x ≤ m}))
            (fun x => toForm ((b j).2.1 x)) ≤ 1) ∧
          n < ‖Ω.comap ((X (i n)).leftSection FormSpace) A fun j x => toForm ((b j).2.1 x)‖ₑ := by
    by_contra! h
    exact (hB n).1 (Perturbation.isFormBound_of_le_one fun A hA b hb hb1 => h A b hA hb hb1)
  choose A b hA hb hb1 hbn using h0
  obtain ⟨y, d', hd', B, hBs, hAB⟩ := h i A hi (fun n => (hB n).2) hA
  obtain ⟨C', hC'⟩ := exists_eventually_enorm_comap_le (X := fun n => X (i n)) (hr.comp hi)
    (fun n => (hB n).2) (fun n => hP (i n))
    (fun n => Perturbation.isSolution_of_problem (hS _ _ (hA n)).1) hAB
    (fun n j => isConnection_toForm (MetricBundle.isJet_smoothJet (b n j).2).isSmooth)
    (fun n j => (eLpNorm_toForm_smoothSection _).trans_ne enorm_ne_top) (fun n j x => by
      obtain ⟨hz, d, D, hD, -⟩ := hS _ _ (hA n)
      obtain ⟨C, hC⟩ := hC (i n)
      exact Perturbation.deformation_add_deriv_eq_zero hD hz.isField.1 hz.isField.2 hC (hb n j) x)
    hb1 (hW.mono hd') (hd'.trans hd) hE₁ hE' hL hΩ h𝒟 h𝒟' hBs
  obtain ⟨n, hn, hn'⟩ := (hC'.and (Nat.hyperfilter_le_atTop
    (eventually_ge_atTop ⌈C'⌉₊))).exists
  refine (hbn n).not_ge (hn.trans ?_)
  exact_mod_cast (Nat.le_ceil C').trans (Nat.cast_le.2 hn')

end Half

variable [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]

namespace IsStretching

variable [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [I₂.Boundaryless]
  [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R] {F'' : QuaternionBundle T''}
  {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P' : Perturbation F'}
  {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hE : finrank ℝ E = 4)
  (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3)
  {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass}
include hL hR hE hE₁ hE₂ hE'

/-- **Solutions of small dimension on longer and longer necks** have limits on both halves. -/
theorem exists_limits {l : Ultrafilter ι}
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hr : ∀ i, 1 < r i) (hP' : W'.IsRegularUpTo P' 0) (hP'' : W''.IsRegularUpTo P'' 0) {d : ℕ}
    (hd : d ≤ 7) {A : ∀ i, M i → FormSpace} (hA : ∀ i, ((), A i) ∈ (P i).problem.solutions
      ((W i).ofDimension (P i).problem (Sum.rec x y) d)) :
    (∃ y, ∃ d' ≤ (d : ℤ), ∃ B, ((), B) ∈ P'.problem.solutions (W'.ofDimension P'.problem y d') ∧
      ∀ c δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ g ∈ F'.gaugeGroup, ∀ x, W'.time x ≤ c →
        ‖F'.gaugeTransform g (A i ∘ (X i).left) x - B x‖ ≤ δ) ∧
    ∃ y, ∃ d' ≤ (d : ℤ), ∃ B, ((), B) ∈ P''.problem.solutions (W''.ofDimension P''.problem y d') ∧
      ∀ c δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ g ∈ F''.gaugeGroup, ∀ x, W''.time x ≤ c →
        ‖F''.gaugeTransform g (A i ∘ (X i).right) x - B x‖ ≤ δ := by
  have hA' (i : ι) := mem_solutions_prod (hA i)
  obtain ⟨B, B', t, t', z', z'', u, v, m, m', q, q', p, d', d'', e, hb, h1, h2, h3, g1, g2, g3, h4,
    -, -⟩ := h.exists_hasDimension hr (fun k => hP'.isMorse (.inl k))
      (fun k => hP'.isMorse (.inr k)) (fun k => hP''.isMorse (.inr k)) hL hR hE hE₁ hE₂ hE'
      (finrank_zero_of_subsingleton.trans_le (by norm_num))
      (finrank_zero_of_subsingleton.trans_le (by norm_num)) (hP'.isRegularOver (by norm_num))
      (hP''.isRegularOver (by norm_num)) (z := fun i => (((), ()), A i)) (d := fun _ => d)
      (fun i => (hA' i).1.isField) (fun i => (hA' i).1.equation_eq_zero) (fun i => (hA' i).2.1)
      (fun i => by simp) (fun i => (hA' i).2.2) ⟨d, fun _ => le_rfl⟩
  obtain ⟨i₀, h4⟩ := h4.exists
  have h5 := h3 rfl
  have h6 := g3 rfl
  obtain rfl : m = 0 := by omega
  obtain rfl : m' = 0 := by omega
  refine ⟨⟨u, d', by omega, z'.2, ⟨⟨hb.left.isField, hb.left.equation_eq_zero, rfl⟩,
    hb.left.mem_withLimits, h1⟩, fun c δ => ?_⟩, v, d'', by omega, z''.2, ⟨⟨hb.right.isField,
      hb.right.equation_eq_zero, rfl⟩, hb.right.mem_withLimits, g1⟩, fun c δ => ?_⟩
  · exact eventually_norm_sub_le hb.left.toIsLimitBefore hb.left.tendsto h.tendsto (fun c hc x hx =>
      (h.joinsEnds i₀).isEndTime_left.lt_of_lt hc (by linarith)) (fun i x hx =>
        ((hb.hasHalves i).eventuallyEq_left x hx).eq_of_nhds) c
  · exact eventually_norm_sub_le (X := fun i => (X i).swap) hb.right.toIsLimitBefore
      hb.right.tendsto h.tendsto (fun c hc x hx =>
        (h.joinsEnds i₀).isEndTime_right.lt_of_lt hc (by linarith)) (fun i x hx =>
          ((hb.hasHalves i).eventuallyEq_right x hx).eq_of_nhds) c

/-- **Forms on the halves** are bounded at the solutions of small dimension on longer and longer
necks. -/
theorem exists_isFormBound_comap [l.IsCountablyGenerated]
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    {d : ℕ} (hd : d ≤ 7) (hP' : W'.IsRegularUpTo P' d) (hP'' : W''.IsRegularUpTo P'' d) {k j : ℕ}
    {Ω' : SectionForm L FormSpace k} {dΩ' : SectionForm L FormSpace (k + 1)}
    {Ω'' : SectionForm R FormSpace j} {dΩ'' : SectionForm R FormSpace (j + 1)}
    {𝒟' : Set (L → FormSpace)} {𝒟'' : Set (R → FormSpace)} (hΩ' : F'.forms.IsExtDeriv 𝒟' Ω' dΩ')
    (hb' : F'.IsBasic 𝒟' Ω') (h𝒟' : ∀ A ∈ W'.solutions P', F'.IsNeighbourhood 𝒟' A)
    (hΩ'' : F''.forms.IsExtDeriv 𝒟'' Ω'' dΩ'') (hb'' : F''.IsBasic 𝒟'' Ω'')
    (h𝒟'' : ∀ A ∈ W''.solutions P'', F''.IsNeighbourhood 𝒟'' A) :
    ∃ B' B'' : ℝ≥0, ∀ᶠ i in l, (P i).IsFormBound {A | ((), A) ∈ (P i).problem.solutions
        ((W i).ofDimension (P i).problem (Sum.rec x y) d)}
      (fun n => (X i).left '' ((X i).left.source ∩ {x | W'.time x ≤ n}) ∪
        (X i).right '' ((X i).right.source ∩ {x | W''.time x ≤ n})) B'
          (Ω'.comap ((X i).leftSection FormSpace)) ∧
      (P i).IsFormBound {A | ((), A) ∈ (P i).problem.solutions
        ((W i).ofDimension (P i).problem (Sum.rec x y) d)}
      (fun n => (X i).left '' ((X i).left.source ∩ {x | W'.time x ≤ n}) ∪
        (X i).right '' ((X i).right.source ∩ {x | W''.time x ≤ n})) B''
          (Ω''.comap ((X i).swap.leftSection FormSpace)) := by
  have h0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
  have hd' : (d : ℤ) ≤ 7 := mod_cast hd
  let S (i : ι) : Set (M i → FormSpace) := {A | ((), A) ∈ (P i).problem.solutions
    ((W i).ofDimension (P i).problem (Sum.rec x y) d)}
  have hS (i : ι) (A) (hA : A ∈ S i) : (P i).problem.IsSolution ((), A) ∧
    ∃ d, (P i).problem.HasDimension ((), A) d := ⟨hA.1, _, hA.2.2⟩
  have hC (i : ι) : ∃ C, (F i).imaginaryForms.IsEmbedded C := by
    obtain ⟨C, hC⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
    exact ⟨_, (F i).imaginaryForms.isEmbedded hC⟩
  have h1 {i : ℕ → ι} {A : ∀ n, M (i n) → FormSpace} (hi : Tendsto i (hyperfilter ℕ) l)
      (hr : ∀ n, 2 ≤ r (i n)) (hA : ∀ n, A n ∈ S (i n)) :=
    (h.comp hi).exists_limits hL hR hE hE₁ hE₂ hE' (fun n => one_lt_two.trans_le (hr n))
      (hP'.mono h0) (hP''.mono h0) hd hA
  obtain ⟨B', hB'⟩ := isFormBound_comap (fun i A hi hr hA => (h1 hi hr hA).1) h.tendsto
    (fun i => (h.isGluedProblem i).left.isHalfTerm) hS hC hP' hd' hE₁ hE' hL hΩ' hb' h𝒟'
  obtain ⟨B'', hB''⟩ := isFormBound_comap (X := fun i => (X i).swap)
    (fun i A hi hr hA => (h1 hi hr hA).2) h.tendsto
      (fun i => (h.isGluedProblem i).right.isHalfTerm) hS hC hP'' hd' hE₂ hE' hR hΩ'' hb'' h𝒟''
  exact ⟨B', B'', (hB'.and hB'').mono fun i hi => ⟨hi.1.mono le_rfl (fun n => subset_union_left)
    le_rfl, hi.2.mono le_rfl (fun n => subset_union_right) le_rfl⟩⟩

/-- **Products of forms on the halves** are bounded at the solutions of small dimension on longer
and longer necks. -/
theorem exists_isFormBound [l.IsCountablyGenerated]
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    {k j : ℕ} (hkj : k + j ≤ 7) (hP' : W'.IsRegularUpTo P' (k + j : ℕ))
    (hP'' : W''.IsRegularUpTo P'' (k + j : ℕ)) {Ω' : SectionForm L FormSpace k}
    {dΩ' : SectionForm L FormSpace (k + 1)} {Ω'' : SectionForm R FormSpace j}
    {dΩ'' : SectionForm R FormSpace (j + 1)} (hΩ' : F'.IsIntegrand (W'.solutions P') Ω' dΩ')
    (hΩ'' : F''.IsIntegrand (W''.solutions P'') Ω'' dΩ'') :
    ∃ B : ℝ≥0, ∀ᶠ i in l, (P i).IsFormBound {A | ((), A) ∈ (P i).problem.solutions
        ((W i).ofDimension (P i).problem (Sum.rec x y) (k + j : ℕ))}
      (fun n => (X i).left '' ((X i).left.source ∩ {x | W'.time x ≤ n}) ∪
        (X i).right '' ((X i).right.source ∩ {x | W''.time x ≤ n})) B ((X i).wedge Ω' Ω'') := by
  obtain ⟨𝒟', h1, h2, -, h3⟩ := hΩ'.exists_isExtDeriv
  obtain ⟨𝒟'', h4, h5, -, h6⟩ := hΩ''.exists_isExtDeriv
  obtain ⟨B', B'', hB⟩ := h.exists_isFormBound_comap hL hR hE hE₁ hE₂ hE' hkj hP' hP'' h1 h2 h3 h4
    h5 h6
  exact ⟨(k + j).factorial * (B' * B''), hB.mono fun i hi => hi.1.wedge hi.2⟩

end IsStretching

end FurtherProofs.InstantonKnot.LongNeck
