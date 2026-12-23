/-
Combinations of the functions of twin data, with their bounds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceRescale
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.SystemTerm

/-!
# Combinations of functions of twin data

Finite combinations of the functions of twin data are slice terms.  Their bounds are small for small
coefficients, and their gradients are linear in the coefficients.

## Main result

* `FurtherProofs.Orbifold.TwinBundle.exists_combinations`: the slice terms on finitely many
  bundles, and open sets of coefficients with small terms.
-/

open scoped Manifold NNReal
open Set TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)

namespace FurtherProofs.Orbifold

/-- **Strict bounds** of a sum over the coefficients also hold for coefficients which are changed a
little in a finite set. -/
private theorem exists_forall_sum_lt {𝒟 : Type*} {ω : 𝒟 → ℝ → ℝ} (hω : ∀ d, Continuous (ω d))
    (h0 : ∀ d, ω d 0 = 0) {c : 𝒟 →₀ ℝ} {η : ℝ} (h : c.sum ω < η) (𝒮 : Finset 𝒟) :
    ∃ δ > 0, ∀ c' : 𝒟 →₀ ℝ, c'.support ⊆ 𝒮 → (∀ d, |c' d| < δ) → (c + c').sum ω < η := by
  classical
  let s := c.support ∪ 𝒮
  have hs {c' : 𝒟 →₀ ℝ} (h : c'.support ⊆ 𝒮) :
      (c + c').sum ω = ∑ d : s, ω d (c d + c' d) := by
    rw [Finsupp.sum_of_support_subset _ (Finsupp.support_add.trans
      (Finset.union_subset_union_right h)) _ fun d _ => h0 d, ← Finset.sum_coe_sort]
    rfl
  have hf : Continuous fun x : s → ℝ => ∑ d : s, ω d (c d + x d) := by
    have h (d : s) : Continuous fun x : s → ℝ => ω d (c d + x d) := (hω d).comp (by fun_prop)
    exact continuous_finsetSum _ fun d _ => h d
  have h1 : ∑ d : s, ω d (c d + (0 : s → ℝ) d) < η := by
    have h2 := hs (c' := 0) (by simp)
    rw [add_zero] at h2
    exact h2.symm.trans_lt h
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (hf.continuousAt.eventually_lt_const h1)
  exact ⟨δ, hδ, fun c' h3 h4 => (hs h3).trans_lt (h2 ((dist_pi_lt_iff hδ).2 fun d => by
    simpa [Real.dist_eq] using h4 d))⟩

section SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The weight of a coefficient is at least its root. -/
private theorem le_weight_pow {a : ℝ≥0} {n : ℕ} (h0 : n ≠ 0) (hn : n ≤ 3) :
    a ≤ (a + a ^ (3⁻¹ : ℝ)) ^ n := by
  have h1 : (a ^ (3⁻¹ : ℝ)) ^ 3 = a := by
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    norm_num
  generalize a ^ (3⁻¹ : ℝ) = b at h1
  subst h1
  rcases le_total 1 b with h | h
  · exact (le_self_pow₀ (one_le_pow₀ h) h0).trans (pow_le_pow_left' le_self_add n)
  · exact (pow_le_pow_of_le_one zero_le h hn).trans (pow_le_pow_left' le_add_self n)

/-- **Finite combinations** of smooth terms, with bounds which are small for small coefficients. -/
private theorem exists_sum_bound_eq {𝒟 : Type*} {Q : 𝒟 → SliceTerm F}
    (hQ : ∀ d, (Q d).IsSmoothTerm) {c : 𝒟 → ℝ} {s : Finset 𝒟} (hc : ∀ d ∈ s, c d ≠ 0) :
    ∃ S : SliceTerm F, S.IsSmoothTerm ∧
      S.bound = ∑ d ∈ s, (‖c d‖₊ + ‖c d‖₊ ^ (3⁻¹ : ℝ)) * (Q d).bound ∧
      ∀ A, S.function A = ∑ d ∈ s, c d * (Q d).function A ∧
        S.toFun A = ∑ d ∈ s, c d • (Q d).toFun A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, SliceTerm.isSmoothTerm_ofField .zero, add_zero 0, fun A => ⟨rfl, rfl⟩⟩
  | insert i s hi ih =>
    obtain ⟨S, hS, hb, h⟩ := ih fun d hd => hc d (Finset.mem_insert_of_mem hd)
    have ht : 0 < ‖c i‖₊ + ‖c i‖₊ ^ (3⁻¹ : ℝ) :=
      add_pos_of_pos_of_nonneg (nnnorm_pos.2 (hc i (Finset.mem_insert_self i s))) zero_le
    have h1 : ‖c i‖₊ ≤ ‖c i‖₊ + ‖c i‖₊ ^ (3⁻¹ : ℝ) := le_self_add
    have h2 := le_weight_pow (a := ‖c i‖₊) two_ne_zero (by norm_num)
    have h3 := le_weight_pow (a := ‖c i‖₊) three_ne_zero le_rfl
    refine ⟨{ (Q i).toSliceField.rescale (c i) ht h1 h2 h3 + S.toSliceField with
        function := (c i • Q i + S).function
        abs_function_le := fun {A} hA => ?_
        function_gaugeTransform := (c i • Q i + S).function_gaugeTransform
        hasDerivAt_function := (c i • Q i + S).hasDerivAt_function },
      (SliceField.isSmoothTerm_rescale ht h1 h2 h3 (hQ i)).add hS, ?_, fun A => ?_⟩
    · refine (abs_add_le _ _).trans (add_le_add ?_ (S.abs_function_le hA))
      rw [SliceTerm.smul_function, abs_mul]
      exact mul_le_mul (NNReal.coe_le_coe.2 h1) ((Q i).abs_function_le hA) (abs_nonneg _)
        (NNReal.coe_nonneg _)
    · rw [Finset.sum_insert hi, ← hb]
      rfl
    · rw [Finset.sum_insert hi, Finset.sum_insert hi, ← (h A).1, ← (h A).2]
      exact ⟨rfl, rfl⟩

end SliceTerm

section OneBundle

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] [T2Space X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {R : Set X}

/-- Slice terms for all coefficients on one bundle. -/
private theorem exists_sum_terms (Y : TwinBundle T e R) {𝒟 : Type*}
    (D : 𝒟 → TwinData {y : U | y.1.1 ∈ R}) :
    ∃ (S : (𝒟 →₀ ℝ) → SliceTerm Y.bundle) (Q : 𝒟 → SliceTerm Y.bundle), ∀ c, (S c).IsSmoothTerm ∧
      (∀ a, Y.bundle.IsConnection a → (S c).function a =
        c.sum fun d r => r * (D d).eval e Y.sign (Y.trivialization.connection a)) ∧
        (S c).bound = (c.sum fun d r => (‖r‖₊ + ‖r‖₊ ^ (3⁻¹ : ℝ)) * (Q d).bound) ∧
          ∀ a x, (S c).toFun a x = c.sum fun d r => r • (Q d).toFun a x := by
  choose Q hQ using fun d => Y.exists_isTerm [(1, D d)]
  choose S hS hb h using fun c : 𝒟 →₀ ℝ => exists_sum_bound_eq (fun d => (hQ d).isSmoothTerm)
    (c := c) (s := c.support) fun d hd => Finsupp.mem_support_iff.1 hd
  refine ⟨S, Q, fun c => ⟨hS c, fun a ha => ?_, hb c, fun a x => ?_⟩⟩
  · refine (h c a).1.trans (Finset.sum_congr rfl fun d _ => ?_)
    simp [(hQ d).function_eq ha, TwinBundle.eval]
  · rw [(h c a).2, Finset.sum_apply]
    rfl

end OneBundle

variable {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, OrbifoldSpace (𝓡 3) (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)] {T : ∀ i, MetricFrame (𝓡 3) (X i) 3}
  {U : ∀ i, Opens (RegularPart (𝓡 3) (X i))} {o : ∀ i, Manifold.Orientation (𝓡 3) (U i)}
  {e : ∀ i, OrientedFrame (o i)} {R : ∀ i, Set (X i)}

/-- **Slice terms for all coefficients** on finitely many bundles.  There is an open set of
coefficients with small terms which are not zero where those for `c₀` are not small. -/
theorem TwinBundle.exists_combinations (Y : ∀ i, TwinBundle (T i) (e i) (R i)) {𝒟 : Type*}
    (D : 𝒟 → ∀ i, TwinData {y : U i | y.1.1 ∈ R i}) :
    ∃ S : (𝒟 →₀ ℝ) → ∀ i, SliceTerm (Y i).bundle, (∀ c i, (S c i).IsSmoothTerm) ∧
      (∀ c i a, (Y i).bundle.IsConnection a → (S c i).function a = c.sum fun d r =>
        r * (D d i).eval (e i) (Y i).sign ((Y i).trivialization.connection a)) ∧
        ∀ (c₀ : 𝒟 →₀ ℝ) {m : ι → ℝ} {ξ : ℝ≥0}, (∀ i, 0 < m i) → 0 < ξ →
          ∃ s : (𝒟 →₀ ℝ) → Prop, (∃ c, s c) ∧ (∀ c, s c → ∀ 𝒮 : Finset 𝒟, ∃ δ > 0,
            ∀ c' : 𝒟 →₀ ℝ, c'.support ⊆ 𝒮 → (∀ d, |c' d| < δ) → s (c + c')) ∧
              ∀ c, s c → ∀ i, (S c i).bound ≤ ξ ∧ ∀ a, (Y i).bundle.IsConnection a →
                (∃ x, m i ≤ ‖(S c₀ i).toFun a x‖) → (S c i).toFun a ≠ 0 := by
  cases nonempty_fintype ι
  choose S Q hS hf hb hS' using fun i => exists_sum_terms (Y i) fun d => D d i
  refine ⟨fun c i => S i c, fun c i => hS i c, fun c i => hf i c, fun c₀ {m ξ} hm hξ => ?_⟩
  let B (d : 𝒟) : ℝ≥0 := ∑ i, (Q i d).bound
  have hB (i : ι) (d : 𝒟) : (Q i d).bound ≤ B d :=
    Finset.single_le_sum (f := fun i => (Q i d).bound) (fun _ _ => zero_le) (Finset.mem_univ i)
  let w (d : 𝒟) (r : ℝ) : ℝ := (|r| + |r| ^ (3⁻¹ : ℝ)) * B d
  have hw (d : 𝒟) : Continuous (w d) :=
    (continuous_abs.add (continuous_abs.rpow_const fun _ => .inr (by norm_num))).mul_const _
  have hw0 (d : 𝒟) : w d 0 = 0 := by simp [w, Real.zero_rpow (by norm_num : (3⁻¹ : ℝ) ≠ 0)]
  obtain ⟨μ, hμ, hμm⟩ := Pi.exists_forall_pos_add_lt hm
  -- a small multiple of the given coefficients
  obtain ⟨r, hr, hrξ⟩ : ∃ r > (0 : ℝ), (r • c₀).sum w < ξ := by
    have h1 (r : ℝ) : (r • c₀).sum w = ∑ d ∈ c₀.support, w d (r * c₀ d) :=
      Finsupp.sum_of_support_subset _ Finsupp.support_smul _ fun d _ => hw0 d
    have h2 : Continuous fun r : ℝ => ∑ d ∈ c₀.support, w d (r * c₀ d) :=
      continuous_finsetSum _ fun d _ => (hw d).comp (continuous_mul_const _)
    simp only [h1]
    exact ((eventually_mem_nhdsWithin (s := Ioi 0)).and (((h2.tendsto' 0 0
      (by simp [hw0])).eventually_lt_const (NNReal.coe_pos.2 hξ)).filter_mono
        nhdsWithin_le_nhds)).exists
  refine ⟨fun c => (c - r • c₀).sum (fun d t => |t| * B d) < r * μ ∧ c.sum w < ξ,
    ⟨r • c₀, by simpa using mul_pos hr hμ, hrξ⟩, fun c hc 𝒮 => ?_, fun c hc i =>
      ⟨NNReal.coe_le_coe.1 ?_, fun a ha ⟨x, hx⟩ h0 => ?_⟩⟩
  · obtain ⟨δ₁, hδ₁, h1⟩ := exists_forall_sum_lt (fun d => continuous_abs.mul_const _)
      (fun d => by rw [abs_zero, zero_mul]) hc.1 𝒮
    obtain ⟨δ₂, hδ₂, h2⟩ := exists_forall_sum_lt hw hw0 hc.2 𝒮
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun c' hc' hcδ => ?_⟩
    have h3 (d : 𝒟) := lt_min_iff.1 (hcδ d)
    exact ⟨add_sub_right_comm c _ _ ▸ h1 c' hc' fun d => (h3 d).1, h2 c' hc' fun d => (h3 d).2⟩
  · refine le_trans ?_ hc.2.le
    rw [hb, Finsupp.sum, NNReal.coe_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hB i d)) (by positivity)
  · have h1 (c : 𝒟 →₀ ℝ) : (S i c).toFun a x =
        Finsupp.linearCombination ℝ (fun d => (Q i d).toFun a x) c := hS' i c a x
    have h2 : ‖Finsupp.linearCombination ℝ (fun d => (Q i d).toFun a x) (c - r • c₀)‖ < r * μ := by
      rw [Finsupp.linearCombination_apply]
      refine (norm_sum_le_of_le _ fun d _ => ?_).trans_lt hc.1
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1
        ((Q i d).enorm_le x ha))).trans (NNReal.coe_le_coe.2 (hB i d))) (abs_nonneg _)
    rw [map_sub, map_smul, ← h1, ← h1, h0, Pi.zero_apply, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg hr.le] at h2
    have h3 := hμm i
    exact absurd (lt_of_mul_lt_mul_left h2 hr.le) (by linarith)

end FurtherProofs.Orbifold
