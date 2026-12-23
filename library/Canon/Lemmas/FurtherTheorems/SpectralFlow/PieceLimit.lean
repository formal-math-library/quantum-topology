/-
The pieces of averaged evolutions converge as the volume grows.
-/
import Canon.Lemmas.LatticeDynamics.Generator
import Canon.Lemmas.FurtherTheorems.SpectralFlow.Comparison

/-!
# Limits of the pieces of averaged evolutions

For a path of interactions dominated by a summable weight, the evolutions of a local element in
the finite volumes, averaged against an integrable weight in time, converge as the volume grows,
uniformly in the parameter of the path.  So do their strictly local pieces.

* `FurtherTheorems.SpectralFlow.exists_forall_norm_smearedEvolution_sub_le`: averaged evolutions in
  two large volumes are close.
* `FurtherTheorems.SpectralFlow.exists_limitPiece`: the limit of the pieces of one index.
-/

open MeasureTheory Filter Finset LatticeDynamics
open scoped Topology

namespace FurtherTheorems.SpectralFlow

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A] {κ : Type*}
  {P : Finset V → StarSubalgebra ℂ A} {S : κ → Finset V} {b : κ → ℝ} {F : V → V → ℝ} {K : ℝ}

/-- **Comparison of averaged evolutions.** Averaged evolutions of a local element by two finite
sums of terms that both contain a certain finite set of terms are close. -/
theorem exists_forall_norm_smearedEvolution_sub_le (hP : IsLocalNet P) (hF : IsSummableWeight F)
    (hb : ∀ i, 0 ≤ b i) (hK0 : 0 ≤ K) (hK : HasPairSums S b F K) {W : ℝ → ℝ} (hW : Integrable W)
    (X₀ : Finset V) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : Finset κ, ∀ h : κ → A, (∀ i, h i ∈ P (S i)) → (∀ i, IsSelfAdjoint (h i)) →
      (∀ i, ‖h i‖ ≤ b i) → ∀ I I' : Finset κ, T₀ ⊆ I → T₀ ⊆ I' → ∀ a ∈ P X₀,
        ‖smearedEvolution W (∑ i ∈ I, h i) a - smearedEvolution W (∑ i ∈ I', h i) a‖ ≤ ε * ‖a‖ := by
  set L := ∫ t, |W t|
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have htail : Tendsto (fun k : ℕ => ∫ t in {t : ℝ | (k : ℝ) < |t|}, |W t|) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (μ := MeasureTheory.volume)
      (s := fun k : ℕ => {t : ℝ | (k : ℝ) < |t|})
      (fun k => measurableSet_lt measurable_const measurable_norm)
      (fun i j hij t (ht : (j : ℝ) < |t|) => lt_of_le_of_lt (Nat.cast_le.2 hij) ht)
      ⟨0, hW.abs.integrableOn⟩
    rwa [show (⋂ k : ℕ, {t : ℝ | (k : ℝ) < |t|}) = ∅ from
      Set.eq_empty_of_forall_notMem fun t ht => by
        obtain ⟨k, hk⟩ := exists_nat_ge |t|
        exact absurd (Set.mem_iInter.1 ht k : (k : ℝ) < |t|) (not_lt.2 hk),
      setIntegral_empty] at h
  obtain ⟨k, hk⟩ := (htail.eventually (eventually_le_nhds (show 0 < ε / 4 by positivity))).exists
  obtain ⟨T₀, hT₀⟩ := exists_forall_norm_heisenberg_sub_le hP hF hb hK0 hK X₀ k
    (show 0 < ε / 2 / (L + 1) by positivity)
  refine ⟨T₀, fun h hmem hsa hle I I' hI hI' a ha => ?_⟩
  have hH : ∀ J : Finset κ, IsSelfAdjoint (∑ i ∈ J, h i) := fun J => by
    simp [isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  have hs : MeasurableSet {t : ℝ | (k : ℝ) < |t|} :=
    measurableSet_lt measurable_const measurable_norm
  rw [smearedEvolution, smearedEvolution,
    ← integral_sub (integrable_heisenberg hW (hH I) a) (integrable_heisenberg hW (hH I') a)]
  refine (norm_integral_le_of_norm_le (((hW.abs.indicator hs).const_mul (2 * ‖a‖)).add
    (hW.abs.const_mul (ε / 2 / (L + 1) * ‖a‖))) (.of_forall fun t => ?_)).trans ?_
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, Pi.add_apply]
    by_cases ht : (k : ℝ) < |t|
    · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | (k : ℝ) < |t|} from ht)]
      have h1 := (norm_sub_le _ _).trans (add_le_add (norm_heisenberg_le (hH I) t a)
        (norm_heisenberg_le (hH I') t a))
      have h2 : 0 ≤ ε / 2 / (L + 1) * ‖a‖ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (W t)),
        mul_nonneg h2 (abs_nonneg (W t))]
    · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | (k : ℝ) < |t|} from ht)]
      have h1 := hT₀ h hmem hsa hle I I' hI hI' a ha t (not_lt.1 ht)
      nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (W t))]
  · rw [integral_add' ((hW.abs.indicator hs).const_mul _) (hW.abs.const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator hs]
    have h3 : ε / 2 / (L + 1) * L ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    calc 2 * ‖a‖ * (∫ t in {t : ℝ | (k : ℝ) < |t|}, |W t|) + ε / 2 / (L + 1) * ‖a‖ * L
        ≤ 2 * ‖a‖ * (ε / 4) + ε / 2 * ‖a‖ := by
          refine add_le_add (mul_le_mul_of_nonneg_left hk (by positivity)) ?_
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right h3 (norm_nonneg a)
      _ = ε * ‖a‖ := by ring

/-- Averages over the complements of one set in two volumes, of elements of the two volumes, differ
by at most the difference of the elements. -/
theorem norm_expect_sdiff_sub_le (hP : IsLocalNet P) {Λ Λ' B : Finset V} {x y : A} (hx : x ∈ P Λ)
    (hy : y ∈ P Λ') : ‖hP.expect (Λ \ B) x - hP.expect (Λ' \ B) y‖ ≤ ‖x - y‖ := by
  have key : ∀ {L L' : Finset V} {z : A}, L ⊆ L' → z ∈ P L →
      hP.expect (L' \ B) z = hP.expect (L \ B) z := fun {L L' z} h hz =>
    hP.expect_eq_of_commute (sdiff_subset_sdiff h le_rfl) fun v hv u hu =>
      hP.commute (disjoint_singleton_right.2 fun hvL => (Finset.mem_sdiff.1 hv).2
        (Finset.mem_sdiff.2 ⟨hvL, (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hv).1).2⟩)) z hz u hu
  rw [← key (subset_union_left (s₂ := Λ')) hx, ← key (subset_union_right (s₁ := Λ)) hy, ← map_sub]
  exact hP.norm_expect_le _ _

/-- The pieces of one index, in two volumes, of elements of the two volumes differ by at most twice
the difference of the elements. -/
theorem norm_localPiece_sub_le (hP : IsLocalNet P) {Λ Λ' : Finset V} {x y : A} (hx : x ∈ P Λ)
    (hy : y ∈ P Λ') (B : ℕ → Finset V) (n : ℕ) :
    ‖hP.localPiece Λ B x n - hP.localPiece Λ' B y n‖ ≤ 2 * ‖x - y‖ := by
  cases n with
  | zero =>
    exact (norm_expect_sdiff_sub_le hP hx hy).trans
      (le_mul_of_one_le_left (norm_nonneg _) one_le_two)
  | succ n =>
    rw [IsLocalNet.localPiece, IsLocalNet.localPiece, sub_sub_sub_comm, two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_expect_sdiff_sub_le hP hx hy) (norm_expect_sdiff_sub_le hP hx hy))

/-- The piece of one index depends continuously on the element. -/
theorem continuous_localPiece (hP : IsLocalNet P) (Λ : Finset V) (B : ℕ → Finset V) (n : ℕ) :
    Continuous fun x => hP.localPiece Λ B x n := by
  cases n with
  | zero => exact (hP.expect _).continuous
  | succ n => exact (hP.expect _).continuous.sub (hP.expect _).continuous

variable {b : Finset V → ℝ} {h : Finset V → ℝ → A} {a : ℝ → A}

/-- The averaged evolution in a volume containing the support of the element is in its algebra. -/
theorem smearedEvolution_powerset_mem (hP : IsLocalNet P) (hh : IsTermFamily P id b h) {W : ℝ → ℝ}
    (hW : Integrable W) {X₀ Λ : Finset V} (hΛ : X₀ ⊆ Λ) {c : A} (hc : c ∈ P X₀) (r : ℝ) :
    smearedEvolution W (∑ X ∈ Λ.powerset, h X r) c ∈ P Λ :=
  smearedEvolution_mem (hP.isClosed Λ) hW (hh.isSelfAdjoint_sum _ r)
    (sum_mem fun X hX => hP.mono (Finset.mem_powerset.1 hX) (hh.mem X r)) (hP.mono hΛ hc)

/-- **The limit of the pieces of one index.** The pieces of the averaged evolutions of a path of
local elements in the finite volumes converge as the volume grows, uniformly in the parameter. -/
theorem exists_limitPiece (hP : IsLocalNet P) (hF : IsSummableWeight F) (hK0 : 0 ≤ K)
    (hK : HasPairSums id b F K) (hh : IsTermFamily P id b h) {W : ℝ → ℝ} (hW : Integrable W)
    {X₀ : Finset V} (hmem : ∀ r, a r ∈ P X₀) (hsa : ∀ r, IsSelfAdjoint (a r)) (hac : Continuous a)
    {M : ℝ} (hM : ∀ r, ‖a r‖ ≤ M) {B : ℕ → Finset V} (hB : Monotone B) (n : ℕ) :
    ∃ L : ℝ → A, Continuous L ∧ (∀ r, L r ∈ P (B n) ∧ IsSelfAdjoint (L r)) ∧
      TendstoUniformly (fun (Λ : Finset V) r =>
        hP.localPiece Λ B (smearedEvolution W (∑ X ∈ Λ.powerset, h X r) (a r)) n) L atTop := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set p : Finset V → ℝ → A := fun Λ r =>
    hP.localPiece Λ B (smearedEvolution W (∑ X ∈ Λ.powerset, h X r) (a r)) n with hp
  have hcauchy : ∀ ε > 0, ∃ Λ₀ : Finset V, ∀ Λ Λ', Λ₀ ⊆ Λ → Λ₀ ⊆ Λ' → ∀ r,
      ‖p Λ r - p Λ' r‖ ≤ ε := fun ε hε => by
    obtain ⟨T₀, hT₀⟩ := exists_forall_norm_smearedEvolution_sub_le hP hF
      (fun X => (norm_nonneg _).trans (hh.norm_le X 0)) hK0 hK hW X₀
      (show 0 < ε / (2 * (M + 1)) by positivity)
    refine ⟨X₀ ∪ T₀.biUnion id, fun Λ Λ' hΛ hΛ' r => ?_⟩
    have hsub : ∀ {L : Finset V}, X₀ ∪ T₀.biUnion id ⊆ L → T₀ ⊆ L.powerset := fun hL X hX =>
      Finset.mem_powerset.2 ((Finset.subset_biUnion_of_mem id hX).trans
        (Finset.subset_union_right.trans hL))
    refine (norm_localPiece_sub_le hP
      (smearedEvolution_powerset_mem hP hh hW (Finset.subset_union_left.trans hΛ) (hmem r) r)
      (smearedEvolution_powerset_mem hP hh hW (Finset.subset_union_left.trans hΛ') (hmem r) r)
      B n).trans ?_
    refine (mul_le_mul_of_nonneg_left (hT₀ (fun X => h X r) (fun X => hh.mem X r)
      (fun X => hh.isSelfAdjoint X r) (fun X => hh.norm_le X r) _ _ (hsub hΛ) (hsub hΛ') (a r)
      (hmem r)) zero_le_two).trans ?_
    calc 2 * (ε / (2 * (M + 1)) * ‖a r‖) ≤ 2 * (ε / (2 * (M + 1)) * (M + 1)) := by
          gcongr; exact (hM r).trans (le_add_of_nonneg_right zero_le_one)
      _ = ε := by field_simp
  have hlim : ∀ r, ∃ l, Tendsto (fun Λ => p Λ r) atTop (𝓝 l) := fun r =>
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => by
      obtain ⟨Λ₀, h₀⟩ := hcauchy (ε / 2) (half_pos hε)
      exact ⟨Λ₀, fun Λ hΛ => by
        rw [dist_eq_norm]
        exact (h₀ Λ Λ₀ hΛ subset_rfl r).trans_lt (half_lt_self hε)⟩)
  choose L hL using hlim
  have huni : TendstoUniformly p L atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨Λ₀, h₀⟩ := hcauchy (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop Λ₀] with Λ hΛ r
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (le_of_tendsto (((hL r).sub_const _).norm) ?_) (half_lt_self hε)
    filter_upwards [eventually_ge_atTop Λ₀] with Λ' hΛ' using h₀ Λ' Λ hΛ' hΛ r
  refine ⟨L, huni.continuous (Frequently.of_forall fun Λ => ?_), fun r => ⟨?_, ?_⟩, huni⟩
  · exact (continuous_localPiece hP Λ B n).comp (continuous_smearedEvolution hW
      (hh.continuous_sum Λ.powerset) (fun r => hh.isSelfAdjoint_sum _ r) hac)
  · refine (hP.isClosed _).mem_of_tendsto (hL r) ?_
    filter_upwards [eventually_ge_atTop X₀] with Λ hΛ
    exact hP.mono inter_subset_right (hP.localPiece_mem hB
      (smearedEvolution_powerset_mem hP hh hW hΛ (hmem r) r) n)
  · exact tendsto_nhds_unique (hL r).star ((hL r).congr fun Λ =>
      (hP.isSelfAdjoint_localPiece (isSelfAdjoint_smearedEvolution W (hh.isSelfAdjoint_sum _ r)
        (hsa r)) n).star_eq.symm)

end FurtherTheorems.SpectralFlow
