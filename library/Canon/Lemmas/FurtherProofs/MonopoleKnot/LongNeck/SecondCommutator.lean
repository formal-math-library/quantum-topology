/-
Slice maps on the halves of long necks and cut-offs in the neck.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SecondSplit
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Slice maps and cut-offs in the neck

The equations of a family with gauge fixing, together with conditions which only see the beginning
of a half of a long neck, are one map on the pairs of class `L²_2`.  Its derivative almost commutes
with the cut-off in the middle of the neck.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsAdapted.eventually_commutesWithCut`: the
  theorem.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_one)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The derivative of a map with parameters and conditions almost commutes with two operators if its
parts do. -/
private theorem norm_prodMap_sub_le {A B Λ Φ : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {F : Λ × A → B × Φ} {D : Λ × A →L[ℝ] B × Φ}
    {k : B →L[ℝ] B} {K : A →L[ℝ] A} {b : ℝ} (hD : HasFDerivAt F D 0) (hb : 0 ≤ b)
    (h₁ : ∀ l, k ((F (l, 0)).1 - (F 0).1) = (F (l, 0)).1 - (F 0).1)
    (h₂ : ∀ J, ‖k (D (0, J)).1 - (D (0, K J)).1‖ ≤ b * ‖J‖)
    (h₃ : ∀ l J, (F (l, K J)).2 = (F (l, J)).2) (v : Λ × A) :
    ‖k.prodMap (.id ℝ Φ) (D v) - D ((ContinuousLinearMap.id ℝ Λ).prodMap K v)‖ ≤ b * ‖v‖ := by
  obtain ⟨l, J⟩ := v
  have h (J : A) : D (l, J) = D (l, 0) + D (0, J) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h4 (J : A) : HasDerivAt (fun s : ℝ => F (s • l, s • J)) (D (l, J)) 0 :=
    hasDerivAt_comp_smul hD (l, J)
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have h5 : HasDerivAt (fun s : ℝ => (F (s • l, 0)).1 - (F 0).1) (D (l, 0)).1 0 := by
      have h6 := h4 0
      simp only [smul_zero] at h6
      exact ((ContinuousLinearMap.fst ℝ B Φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h6).sub_const _
    have h6 : k (D (l, 0)).1 = (D (l, 0)).1 := (k.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h5).unique
      (h5.congr_of_eventuallyEq (.of_forall fun s => h₁ (s • l)))
    change ‖k (D (l, J)).1 - (D (l, K J)).1‖ ≤ _
    rw [h, h (K J), Prod.fst_add, Prod.fst_add, map_add, h6, add_sub_add_left_eq_sub]
    exact (h₂ J).trans (mul_le_mul_of_nonneg_left (norm_snd_le (l, J)) hb)
  · have h5 (J : A) := (ContinuousLinearMap.snd ℝ B Φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h4 J)
    have h6 : (D (l, K J)).2 = (D (l, J)).2 := (h5 (K J)).unique
      ((h5 J).congr_of_eventuallyEq (.of_forall fun s =>
        (congrArg (fun J => (F (s • l, J)).2) (map_smul K s J).symm).trans (h₃ (s • l) (s • J))))
    change ‖(D (l, J)).2 - (D (l, K J)).2‖ ≤ _
    rw [h6, sub_self, norm_zero]
    positivity

section One

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {m : Λ}
  {u : M → PairSpace}

/-- The perturbations are differentiable along a line of pairs. -/
private theorem differentiableAt_term (hu : S.pairs.IsSmooth u) {w : M → PairSpace}
    (hw : S.pairs.IsSmooth w) (x : M) :
    DifferentiableAt ℝ (fun t : ℝ => P.term m (fun y => u y + t • w y) x) 0 := by
  refine (differentiableAt_const _).add (.fun_sum fun k _ => .fun_const_smul ?_ _)
  by_cases hx : x ∈ (P.neckTerm k).map.target
  · have h1 := (P.neckTerm k).hasDerivAt_term (P.neckTerm k).weight hu hw
      ((P.neckTerm k).source_map ▸ (P.neckTerm k).map.map_target hx :).1
      ((P.neckTerm k).map.symm x).2
    rw [Prod.mk.eta, (P.neckTerm k).map.right_inv hx] at h1
    exact h1.differentiableAt
  · exact (differentiableAt_const (0 : PairSpace)).congr_of_eventuallyEq (.of_forall fun t =>
      if_neg hx)

variable {C : Λ → (M → PairSpace) → Φ}

/-- Off the core the equations do not depend on the parameter. -/
private theorem sliceEquation_eq [BoundarylessManifold I M] [T2Space M] (hu : S.pairs.IsSmooth u)
    {x : M} (hx : x ∉ P.core) (l l' : Λ) :
    (P.problem C).sliceEquation (l, u) (0, 0) x = (P.problem C).sliceEquation (l', u) (0, 0) x := by
  have h0 : S.pairs.IsSmooth (0 : M → PairSpace) := MetricBundle.isSmooth_zero
  have h1 (l : Λ) : S.theory.fixing (P.metric l) u 0 x = 0 := by
    simpa using theory_fixing_smul (S := S) (P.metric l) u h0 0 x
  have h2 (l : Λ) : S.theory.equation (P.metric l) u x = S.equation u x := by
    refine S.theory_equation_eq hu ?_
    filter_upwards [P.isCompact_core.isClosed.isOpen_compl.mem_nhds hx] with y hy
      using P.metric_eq_one l hy
  have h3 : P.term l u x = P.term l' u x := by
    refine congrArg₂ (· + ·) ((P.form_eq_zero l hx).trans (P.form_eq_zero l' hx).symm)
      (Finset.sum_congr rfl fun k _ => ?_)
    rcases P.support_subset k with h | h
    · rw [(P.neckTerm k).term_eq_zero u fun h' => hx (h h'), smul_zero, smul_zero]
    · rw [h l l']
  have h4 (l : Λ) :
      (P.problem C).sliceEquation (l, u) (0, 0) x = S.equation u x + P.term l u x := by
    change S.theory.equation (P.metric (l + 0)) (u + 0) x + P.term (l + 0) (u + 0) x +
      S.theory.fixing (P.metric l) u 0 x = _
    rw [add_zero, add_zero, h1, h2, add_zero]
  rw [h4, h4, h3]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {F : Λ × S.pairs.secondJets → S.targets.jets × Φ}
  {D : Λ × S.pairs.secondJets →L[ℝ] S.targets.jets × Φ} {χ : M → ℝ} {δ c : ℝ}
  (h : T.IsSharedCutoff T (.refl M) δ χ χ) (hc : T.HasHessianBound χ c)
  (hp : S.pairs.IsIdentification S.pairs (.refl M))
  (ht : S.targets.IsIdentification S.targets (.refl M))
  (hF : (P.problem C).IsSecondSliceMap S.targets (m, u) F) (hD : HasFDerivAt F D 0)
include hF

omit [NormedSpace ℝ Φ] in
/-- The change of the equations with the parameter lives in the core. -/
private theorem cutJets_sub_eq (hu : S.pairs.IsSmooth u) (hχ : ∀ x ∈ P.core, χ x = 1) (l : Λ) :
    h.cutJets ht ((F (l, 0)).1 - (F 0).1) = (F (l, 0)).1 - (F 0).1 := by
  refine S.targets.injective_jetValue ((h.jetValue_cutJets ht _).trans (Lp.ext ?_))
  have h0 : S.pairs.IsSecondJet (0 : S.pairs.secondJets).1 0 := .zero
  have h1 := map_sub S.targets.jetValue (F (l, 0)).1 (F 0).1
  filter_upwards [h.coeFn_cutLp (S.targets.jetValue ((F (l, 0)).1 - (F 0).1)),
    (hF.apply_eq l h0).1, (hF.apply_eq 0 h0).1,
    Lp.coeFn_sub (S.targets.jetValue (F (l, 0)).1) (S.targets.jetValue (F 0).1)] with x h2 h3 h4 h5
  refine h2.trans ?_
  by_cases hx : x ∈ P.core
  · rw [hχ x hx, one_smul]
    rfl
  · have h6 : S.targets.jetValue ((F (l, 0)).1 - (F 0).1) x = 0 := by
      rw [h1]
      exact h5.trans (sub_eq_zero.2 (h3.trans ((sliceEquation_eq hu hx _ _).trans h4.symm)))
    exact (congrArg (χ x • ·) h6).trans ((smul_zero _).trans h6.symm)

variable {N : Set M} (hu : S.theory.IsField u) (hN : ∀ x ∈ N, χ x = 1)
  (hC : ∀ l v w, S.theory.IsField v → S.theory.IsField w → (∀ x ∈ N, v x = w x) → C l v = C l w)
include hu hN hC

omit [NormedSpace ℝ Φ] in
/-- The conditions do not see the cut-off. -/
private theorem snd_eq (l : Λ) (J : S.pairs.secondJets) :
    (F (l, h.cutSecondJets hc hp J)).2 = (F (l, J)).2 :=
  MetricBundle.secondJets_induction
    (P := fun J => (F (l, h.cutSecondJets hc hp J)).2 = (F (l, J)).2)
    (isClosed_eq (hF.continuous.snd.comp (by fun_prop)) (hF.continuous.snd.comp (by fun_prop)))
    (fun J w hw hJ => by
      have hJ' := h.isSecondJet_cutSecondJets hc hp hJ
      refine (hF.apply_eq l hJ').2.trans (Eq.trans ?_ (hF.apply_eq l hJ).2.symm)
      obtain ⟨A, hA⟩ := hu.2
      obtain ⟨B, hB⟩ := hJ.fst.isSmooth.continuous_norm.bounded_above_of_compact_support hw.norm
      simp only [norm_norm] at hB
      refine hC _ _ _ ⟨hu.1.add hJ'.fst.isSmooth, A + B, fun x => norm_add_le_of_le (hA x) ?_⟩
        ⟨hu.1.add hJ.fst.isSmooth, A + B, fun x => norm_add_le_of_le (hA x) (hB x)⟩ fun x hx =>
          congrArg (u x + ·) (by simp [hN x hx])
      refine (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hB x))
      exact h.abs_le x) J

include hD

/-- The derivative of the slice map almost commutes with a cut-off. -/
private theorem norm_sub_le (hχ : ∀ x ∈ P.core, ∀ᶠ y in 𝓝 x, χ y = 1)
    (hA : ∀ x, ∃ A : Set M, (∀ y ∈ A, χ y = χ x) ∧ ∀ u v : M → PairSpace, (∀ y ∈ A, u y = v y) →
      P.term m u x = P.term m v x) (v : Λ × S.pairs.secondJets) :
    ‖(h.cutJets ht).prodMap (.id ℝ Φ) (D v) -
      D ((ContinuousLinearMap.id ℝ Λ).prodMap (h.cutSecondJets hc hp) v)‖ ≤ (δ + c) * ‖v‖ :=
  norm_prodMap_sub_le hD (add_nonneg h.nonneg hc.nonneg)
    (cutJets_sub_eq h ht hF hu.1 fun x hx => (hχ x hx).self_of_nhds)
    (norm_cutJets_sub_le h hc hp ht hF hD hu.1
      (fun x hx => hχ x (not_imp_comm.1 (P.metric_eq_one m) hx)) hA
      fun _ hw x => differentiableAt_term hu.1 hw x)
    (snd_eq h hc hp hF hu hN hC) v

end One

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {s : L → ℝ} {s' : R → ℝ} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : S'.Family Λ} {C : Λ → (L → PairSpace) → Φ}
  {a : L → PairSpace} {m : Λ} {R₀ c : ℝ} {F : Λ × S'.pairs.secondJets → S'.targets.jets × Φ}
  {κ K : Type*} {e : κ → S'.End} {k : K → κ} {τ : L → ℝ}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}

/-- **The derivative of the slice map of a half** almost commutes with the cut-off in the middle of
a long neck. -/
theorem SpincBundle.Family.IsAdapted.eventually_commutesWithCut (hP : P.IsAdapted e)
    (h : IsEndSystem τ fun k => (e k).toMetricEnd)
    (hs : IsEndTime (fun n => (e (k n)).toMetricEnd) s) (ha : S'.theory.IsField a)
    (hF : (P.problem C).IsSecondSliceMap S'.targets (m, a) F) (hF' : DifferentiableAt ℝ F 0)
    (hC : ∀ l u v, S'.theory.IsField u → S'.theory.IsField v → (∀ x, s x < R₀ → u x = v x) →
      C l u = C l v)
    (hr : Tendsto r l atTop) (hc : ∀ i, (T i).HasHessianBound (X i).time c) :
    ∀ ε > 0, ∀ᶠ i in l, (X i).CommutesWithCut (hc i) (fderiv ℝ F 0) ε := fun ε hε => by
  have hsc : Continuous s := hs.contMDiff.continuous
  have h0 := hP.exists_term_eq h hs
  obtain ⟨R₁, hR₁⟩ := h0
  have h0 := P.isCompact_core.bddAbove_image hsc.continuousOn
  obtain ⟨R₂, hR₂⟩ := h0
  have h1 : Tendsto (fun i => neckSlope / r i + (neckBend / r i ^ 2 + neckSlope * c / r i)) l
      (𝓝 0) := by
    simpa using (hr.const_div_atTop neckSlope).add ((((tendsto_pow_atTop two_ne_zero).comp
      hr).const_div_atTop neckBend).add (hr.const_div_atTop (neckSlope * c)))
  filter_upwards [h1.eventually_le_const hε, hr.eventually_ge_atTop (2 * R₀),
    hr.eventually_ge_atTop (2 * R₁), hr.eventually_ge_atTop (2 * (R₂ + 1))] with i h2 h3 h4 h5 v
  have h6 {t : ℝ} (ht : 2 * t ≤ r i) : neckLeft (t / r i - 1) = 1 := neckLeft_eq_one <| by
    have h7 := (div_le_iff₀ (X i).pos).2 (show t ≤ 1 / 2 * r i by linarith)
    exact sub_le_iff_le_add.2 (h7.trans (by norm_num))
  have h7 (t : ℝ) : neckLeft (t / r i - 1) = neckLeft (max R₁ t / r i - 1) := by
    rcases le_total t R₁ with h8 | h8
    · rw [max_eq_left h8, h6 h4, h6 ((mul_le_mul_of_nonneg_left h8 zero_le_two).trans h4)]
    · rw [max_eq_right h8]
  refine (norm_sub_le (N := {x | s x < R₀}) (X i).isSharedCutoff_self
    ((X i).isSharedCutoff.hasHessianBound ((X i).hasHessianBound (hc i)))
    S'.pairs.isIdentification_refl S'.targets.isIdentification_refl hF hF'.hasFDerivAt ha
    (fun x hx => h6 ?_) hC (fun x hx => ?_) (fun x => ⟨{y | max R₁ (s y) = max R₁ (s x)},
      fun y hy => ?_, fun u v huv => hR₁ m u v x huv⟩) v).trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  · have h8 : s x < R₀ := hx
    exact (mul_le_mul_of_nonneg_left h8.le zero_le_two).trans h3
  · have h8 : s x < R₂ + 1 := (hR₂ (mem_image_of_mem s hx)).trans_lt (lt_add_one R₂)
    filter_upwards [(isOpen_lt hsc continuous_const).mem_nhds h8] with y hy
    have h9 : s y < R₂ + 1 := hy
    exact h6 ((mul_le_mul_of_nonneg_left hy.le zero_le_two).trans h5)
  · have h8 : max R₁ (s y) = max R₁ (s x) := hy
    rw [h7, h8, ← h7]

end FurtherProofs.MonopoleKnot
