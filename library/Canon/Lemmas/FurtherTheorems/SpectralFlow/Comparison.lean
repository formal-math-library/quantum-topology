/-
Comparison of the flows of two finite families of local terms.
-/
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Canon.Lemmas.LatticeDynamics.VolumeLimit

/-!
# Comparison of the flows of local terms

Let local terms be indexed by any type, with given supports and bounds whose sums over the terms
through two sites are dominated by a summable weight closed under convolution.  Two finite sums of
such terms that agree approximately on a large enough finite set of indices generate flows that
are close on local elements, however many other terms they have.  The set and the closeness needed
only depend on the supports and the bounds.

* `FurtherTheorems.SpectralFlow.IsTermFamily`: families of terms with given supports and bounds.
* `FurtherTheorems.SpectralFlow.exists_norm_commutator_conj_le`: the locality of the flows.
* `FurtherTheorems.SpectralFlow.exists_forall_norm_conj_sub_le`: the comparison.
* `FurtherTheorems.SpectralFlow.exists_forall_norm_heisenberg_sub_le`: the case of constant terms.
-/

open Set Filter Finset LatticeDynamics
open scoped Topology

namespace FurtherTheorems.SpectralFlow

variable {V : Type*} {A : Type*} [CStarAlgebra A] {κ : Type*}

/-- `U` is the propagator of `D`, the solution of `U' = -i D U` that is `1` at equal times. -/
structure IsEvolution (D : ℝ → A) (U : ℝ → ℝ → A) : Prop where
  /-- It starts at the unit. -/
  self : ∀ s, U s s = 1
  /-- It consists of unitaries. -/
  mem_unitary : ∀ s t, U s t ∈ unitary A
  /-- It solves the equation. -/
  hasDerivAt : ∀ s t, HasDerivAt (U s) (generatorField D t (U s t)) t
  /-- It is a cocycle. -/
  cocycle : ∀ r s t, U r t * U s r = U s t

/-- Continuous self-adjoint terms, the term `f i` in the algebra of the set `S i` and bounded by
`b i`. -/
structure IsTermFamily (P : Finset V → StarSubalgebra ℂ A) (S : κ → Finset V) (b : κ → ℝ)
    (f : κ → ℝ → A) : Prop where
  /-- The terms are local. -/
  mem : ∀ i t, f i t ∈ P (S i)
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ i t, IsSelfAdjoint (f i t)
  /-- The terms are continuous. -/
  continuous : ∀ i, Continuous (f i)
  /-- The terms are bounded. -/
  norm_le : ∀ i t, ‖f i t‖ ≤ b i

/-- The bounds of the terms through two sites add up to at most `K` times the weight. -/
def HasPairSums (S : κ → Finset V) (b : κ → ℝ) (F : V → V → ℝ) (K : ℝ) : Prop :=
  ∀ (x y : V) (I : Finset κ), (∀ i ∈ I, x ∈ S i ∧ y ∈ S i) → ∑ i ∈ I, b i ≤ K * F x y

variable {P : Finset V → StarSubalgebra ℂ A} {S : κ → Finset V} {b : κ → ℝ} {F : V → V → ℝ}
  {K : ℝ}

namespace IsTermFamily

variable {f : κ → ℝ → A} (hf : IsTermFamily P S b f) (I : Finset κ)
include hf

/-- A finite sum of the terms is continuous. -/
theorem continuous_sum : Continuous fun r => ∑ i ∈ I, f i r :=
  continuous_finsetSum _ fun i _ => hf.continuous i

/-- A finite sum of the terms is self-adjoint. -/
theorem isSelfAdjoint_sum (r : ℝ) : IsSelfAdjoint (∑ i ∈ I, f i r) := by
  simp [isSelfAdjoint_iff, star_sum, (hf.isSelfAdjoint _ r).star_eq]

/-- A finite sum of the terms has a propagator. -/
theorem exists_isEvolution : ∃ U, IsEvolution (fun r => ∑ i ∈ I, f i r) U := by
  obtain ⟨U, h1, h2, h3, h4, -⟩ := exists_propagator (C := ⟨∑ i ∈ I, b i,
    sum_nonneg fun i _ => (norm_nonneg _).trans (hf.norm_le i 0)⟩) (hf.continuous_sum I)
    (hf.isSelfAdjoint_sum I) fun r => norm_sum_le_of_le _ fun i _ => hf.norm_le i r
  exact ⟨U, h1, h2, h3, h4⟩

end IsTermFamily

variable [DecidableEq V]

/-- The share of a set in the interaction with `X₀`: one if they meet, and the weight between
them. -/
noncomputable def meeting (F : V → V → ℝ) (X₀ X : Finset V) : ℝ :=
  (if (X ∩ X₀).Nonempty then (1 : ℝ) else 0) + ∑ x ∈ X₀, ∑ y ∈ X, F x y

/-- The share is nonnegative. -/
theorem meeting_nonneg (hF : ∀ x y, 0 ≤ F x y) (X₀ X : Finset V) : 0 ≤ meeting F X₀ X :=
  add_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun x _ => sum_nonneg fun y _ => hF x y)

/-- The bounds of the terms times their shares in the interaction with a finite set are
summable. -/
theorem summable_mul_meeting (hF : IsSummableWeight F) (hb : ∀ i, 0 ≤ b i) (hK0 : 0 ≤ K)
    (hK : HasPairSums S b F K) (X₀ : Finset V) : Summable fun i => b i * meeting F X₀ (S i) := by
  classical
  obtain ⟨C, hC, hconv⟩ := hF.convolution
  have hdiag : ∀ y, F y y ≤ C := fun y => by
    have h := hconv y y {y}
    rw [sum_singleton] at h
    rcases (hF.nonneg y y).eq_or_lt with h0 | h0
    · rw [← h0]
      exact hC.le
    · exact le_of_mul_le_mul_right h h0
  have hone : ∀ (I : Finset κ) (y : V), ∑ i ∈ I, (if y ∈ S i then b i else 0) ≤ K * C :=
    fun I y => by
      rw [← sum_filter]
      refine (hK y y _ fun i hi => ?_).trans (mul_le_mul_of_nonneg_left (hdiag y) hK0)
      exact ⟨(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hi).2⟩
  refine summable_of_sum_le (fun i => mul_nonneg (hb i) (meeting_nonneg hF.nonneg _ _))
    (c := ∑ x ∈ X₀, (K * C + (∑' y, F x y) * (K * C))) fun I => ?_
  calc ∑ i ∈ I, b i * meeting F X₀ (S i)
      ≤ ∑ i ∈ I, ∑ x ∈ X₀, ((if x ∈ S i then b i else 0) +
          ∑ y ∈ I.biUnion S, F x y * if y ∈ S i then b i else 0) := by
        refine sum_le_sum fun i hi => ?_
        rw [meeting, mul_add, sum_add_distrib]
        refine add_le_add ?_ ?_
        · split_ifs with h
          · obtain ⟨x, hx⟩ := h
            rw [Finset.mem_inter] at hx
            rw [mul_one]
            refine le_trans (le_of_eq ?_) (single_le_sum (f := fun x => if x ∈ S i then b i else 0)
              (fun x _ => by split_ifs <;> [exact hb i; exact le_rfl]) hx.2)
            rw [if_pos hx.1]
          · rw [mul_zero]
            exact sum_nonneg fun x _ => by split_ifs <;> [exact hb i; exact le_rfl]
        · rw [mul_sum]
          refine (sum_congr rfl fun x _ => ?_).le
          simp only [mul_ite, mul_zero]
          rw [mul_sum, ← sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem S hi)]
          exact sum_congr rfl fun y _ => mul_comm _ _
    _ = ∑ x ∈ X₀, ((∑ i ∈ I, if x ∈ S i then b i else 0) +
          ∑ y ∈ I.biUnion S, F x y * ∑ i ∈ I, if y ∈ S i then b i else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_add_distrib, sum_comm (s := I) (t := I.biUnion S)]
        simp_rw [mul_sum]
    _ ≤ ∑ x ∈ X₀, (K * C + (∑' y, F x y) * (K * C)) := by
        refine sum_le_sum fun x _ => add_le_add (hone I x) ?_
        refine (sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hone I y) (hF.nonneg x y)).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((hF.summable x).sum_le_tsum _ fun y _ => hF.nonneg x y)
          (mul_nonneg hK0 hC.le)

/-- **Locality of the flows.** The commutator of a local element with an evolved one is bounded by
their norms and the weight between their sets, uniformly in the terms and in bounded times. -/
theorem exists_norm_commutator_conj_le (hP : IsLocalNet P) (hF : IsSummableWeight F)
    (hK0 : 0 ≤ K) (hK : HasPairSums S b F K) (T : ℝ) :
    ∃ M > 0, ∀ f, IsTermFamily P S b f → ∀ (I : Finset κ) (U : ℝ → ℝ → A),
      IsEvolution (fun r => ∑ i ∈ I, f i r) U → ∀ X₀, ∀ a ∈ P X₀, ∀ X, ∀ B ∈ P X,
      ∀ r t, |t - r| ≤ T →
        ‖B * (star (U r t) * a * U r t) - star (U r t) * a * U r t * B‖ ≤
          2 * ‖a‖ * M * (‖B‖ * meeting F X₀ X) := by
  classical
  obtain ⟨C, hC, hconv⟩ := hF.convolution
  set M : ℝ := 1 + (Real.exp (2 * K * C * |T|) - 1) / C with hM
  have hE0 : 0 ≤ (Real.exp (2 * K * C * |T|) - 1) / C :=
    div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hC.le
  refine ⟨M, add_pos_of_pos_of_nonneg one_pos hE0,
    fun f hf I U hU X₀ a ha X B hB r t ht => ?_⟩
  have hFnn : 0 ≤ ∑ x ∈ X₀, ∑ y ∈ X, F x y :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => hF.nonneg x y
  rw [meeting]
  by_cases hX : (X ∩ X₀).Nonempty
  · refine (norm_commutator_le _ _).trans ?_
    rw [if_pos hX]
    calc 2 * ‖B‖ * ‖star (U r t) * a * U r t‖ ≤ 2 * ‖B‖ * ‖a‖ := by
          gcongr
          exact norm_star_mul_mul_le (hU.mem_unitary r t) a
      _ = 2 * ‖a‖ * 1 * (‖B‖ * 1) := by ring
      _ ≤ 2 * ‖a‖ * M * (‖B‖ * (1 + ∑ x ∈ X₀, ∑ y ∈ X, F x y)) := by
        gcongr
        · exact le_add_of_nonneg_right hE0
        · exact le_add_of_nonneg_right hFnn
  · have hd : Disjoint X₀ X := by
      rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
      exact Finset.not_nonempty_iff_eq_empty.1 hX
    have h := norm_commutator_evolution_le hP.commute (ι := ↥I) (S := fun i => S i.1)
      (Φ := fun i => f i.1) (fun i => hf.mem i.1) (fun i => hf.isSelfAdjoint i.1)
      (fun i => hf.continuous i.1) (b := fun i => b i.1) (fun i => hf.norm_le i.1) (hU.self r)
      (hU.mem_unitary r) (fun q => by
        convert hU.hasDerivAt r q using 2
        funext z
        exact Finset.sum_coe_sort I fun i => f i z)
      hF.nonneg hC hconv hK0 (fun x y => by
        refine le_trans (le_of_eq ?_) (hK x y (I.filter fun i => x ∈ S i ∧ y ∈ S i)
          fun i hi => (Finset.mem_filter.1 hi).2)
        rw [Finset.sum_filter, Finset.sum_filter]
        exact Finset.sum_coe_sort I fun i => if x ∈ S i ∧ y ∈ S i then b i else 0)
      hd ha hB t
    rw [norm_sub_rev]
    refine h.trans ?_
    rw [if_neg hX, zero_add]
    have hexp : (Real.exp (2 * K * C * |t - r|) - 1) / C ≤ M := by
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      refine div_le_div_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1) hC.le
      exact mul_le_mul_of_nonneg_left (ht.trans (le_abs_self T)) (by positivity)
    calc 2 * ‖a‖ * ‖B‖ * ((Real.exp (2 * K * C * |t - r|) - 1) / C * ∑ x ∈ X₀, ∑ y ∈ X, F x y)
        ≤ 2 * ‖a‖ * ‖B‖ * (M * ∑ x ∈ X₀, ∑ y ∈ X, F x y) := by gcongr
      _ = _ := by ring

/-- **Comparison of flows.** Finite sums of terms with given supports and bounds that are close on
a certain finite set of indices have flows that are close on local elements. -/
theorem exists_forall_norm_conj_sub_le (hP : IsLocalNet P) (hF : IsSummableWeight F)
    (hb : ∀ i, 0 ≤ b i) (hK0 : 0 ≤ K) (hK : HasPairSums S b F K) (X₀ : Finset V) (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (T₀ : Finset κ) (δ : ℝ), 0 < δ ∧ ∀ f f', IsTermFamily P S b f → IsTermFamily P S b f' →
      ∀ I I' : Finset κ, T₀ ⊆ I → T₀ ⊆ I' → ∀ U U' : ℝ → ℝ → A,
      IsEvolution (fun r => ∑ i ∈ I, f i r) U → IsEvolution (fun r => ∑ i ∈ I', f' i r) U' →
      ∀ a ∈ P X₀, ∀ s t, |t - s| ≤ T → (∀ i ∈ T₀, ∀ r ∈ Set.uIcc s t, ‖f i r - f' i r‖ ≤ δ) →
        ‖star (U s t) * a * U s t - star (U' s t) * a * U' s t‖ ≤ ε * ‖a‖ := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_norm_commutator_conj_le hP hF hK0 hK T
  set c : κ → ℝ := fun i => b i * meeting F X₀ (S i) with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => mul_nonneg (hb i) (meeting_nonneg hF.nonneg _ _)
  set ε' : ℝ := ε / (|T| + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨T₀, hT₀⟩ := summable_iff_vanishing_norm.1 (summable_mul_meeting hF hb hK0 hK X₀)
    (ε' / (8 * M)) (by positivity)
  set δ : ℝ := ε' / (4 * (T₀.card + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨T₀, δ, hδ, fun f f' hf hf' I I' hI hI' U U' hU hU' a ha s t hst hclose => ?_⟩
  refine (norm_conj_sub_le (hf.continuous_sum I) (hf'.continuous_sum I') (hf.isSelfAdjoint_sum I)
    (hf'.isSelfAdjoint_sum I') hU.self hU.mem_unitary hU.hasDerivAt hU'.self hU'.mem_unitary
    hU'.hasDerivAt hU'.cocycle a s t (fun _ => ε' * ‖a‖) continuous_const fun r hr => ?_).trans ?_
  · set Y := star (U' r t) * a * U' r t with hY
    have hYa : ‖Y‖ ≤ ‖a‖ := norm_star_mul_mul_le (hU'.mem_unitary r t) a
    have htr : |t - r| ≤ T := (Set.abs_sub_right_of_mem_uIcc hr).trans hst
    have hterm : ∀ g, IsTermFamily P S b g → ∀ i, ‖g i r * Y - Y * g i r‖ ≤ 2 * ‖a‖ * M * c i :=
      fun g hg i => by
        refine (hM f' hf' I' U' hU' X₀ a ha _ _ (hg.mem i r) r t htr).trans ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg.norm_le i r)
          (meeting_nonneg hF.nonneg _ _)) (by positivity)
    have hrest : ∀ g, IsTermFamily P S b g → ∀ J : Finset κ,
        ‖∑ i ∈ J \ T₀, (g i r * Y - Y * g i r)‖ ≤ ε' / 4 * ‖a‖ := fun g hg J => by
      refine (norm_sum_le_of_le _ fun i _ => hterm g hg i).trans ?_
      rw [← mul_sum]
      have h1 : ∑ i ∈ J \ T₀, c i ≤ ε' / (8 * M) :=
        (le_abs_self _).trans (hT₀ _ Finset.sdiff_disjoint).le
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    have hcore : ‖∑ i ∈ T₀, ((f i r - f' i r) * Y - Y * (f i r - f' i r))‖ ≤ ε' / 2 * ‖a‖ := by
      refine (norm_sum_le_of_le _ fun i hi => (norm_commutator_le _ _).trans
        (show 2 * ‖f i r - f' i r‖ * ‖Y‖ ≤ 2 * δ * ‖a‖ by
          have := hclose i hi r hr
          gcongr)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      calc (T₀.card : ℝ) * (2 * δ * ‖a‖) ≤ (T₀.card + 1 : ℝ) * (2 * δ * ‖a‖) := by
            gcongr; exact le_add_of_nonneg_right zero_le_one
        _ = ε' / 2 * ‖a‖ := by simp only [δ]; field_simp; ring
    have hsplit : ((∑ i ∈ I, f i r) - ∑ i ∈ I', f' i r) * Y -
        Y * ((∑ i ∈ I, f i r) - ∑ i ∈ I', f' i r) =
        ∑ i ∈ T₀, ((f i r - f' i r) * Y - Y * (f i r - f' i r)) +
          ∑ i ∈ I \ T₀, (f i r * Y - Y * f i r) -
          ∑ i ∈ I' \ T₀, (f' i r * Y - Y * f' i r) := by
      rw [← sum_sdiff hI, ← sum_sdiff hI']
      simp only [sum_sub_distrib, ← sum_mul, ← mul_sum, sub_mul, mul_sub, add_mul, mul_add]
      abel
    rw [hsplit]
    calc _ ≤ ‖∑ i ∈ T₀, ((f i r - f' i r) * Y - Y * (f i r - f' i r))‖ +
          ‖∑ i ∈ I \ T₀, (f i r * Y - Y * f i r)‖ +
          ‖∑ i ∈ I' \ T₀, (f' i r * Y - Y * f' i r)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ε' / 2 * ‖a‖ + ε' / 4 * ‖a‖ + ε' / 4 * ‖a‖ :=
        add_le_add (add_le_add hcore (hrest f hf I)) (hrest f' hf' I')
      _ = ε' * ‖a‖ := by ring
  · rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul,
      abs_of_nonneg (mul_nonneg hε'0.le (norm_nonneg a)), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
    rw [hε', mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left ((hst.trans (le_abs_self T)).trans
      (le_add_of_nonneg_right zero_le_one)) hε.le

/-- The propagator of a constant generator. -/
theorem isEvolution_expPropagator {H : A} (hH : IsSelfAdjoint H) :
    IsEvolution (fun _ => H) fun s t => expPropagator H (t - s) where
  self s := by simp
  mem_unitary s t := expPropagator_mem_unitary hH _
  hasDerivAt s t := by
    simpa [generatorField] using (hasDerivAt_expPropagator H (t - s)).comp_sub_const t s
  cocycle r s t := by
    have hc : Commute (-((Complex.I * ((t - r : ℝ) : ℂ)) • H))
        (-((Complex.I * ((r - s : ℝ) : ℂ)) • H)) :=
      ((Commute.refl H).smul_left _).smul_right _ |>.neg_left.neg_right
    simp only [expPropagator]
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    rw [← NormedSpace.exp_add_of_commute hc]
    congr 1
    rw [← neg_add, ← add_smul]
    congr 2
    push_cast; ring

/-- **Comparison of dynamics.** The evolutions of a local element by two finite sums of terms that
are close on a certain finite set of indices are close for all bounded times. -/
theorem exists_forall_norm_heisenberg_sub_le (hP : IsLocalNet P) (hF : IsSummableWeight F)
    (hb : ∀ i, 0 ≤ b i) (hK0 : 0 ≤ K) (hK : HasPairSums S b F K) (X₀ : Finset V) (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T₀ : Finset κ, ∀ h : κ → A, (∀ i, h i ∈ P (S i)) → (∀ i, IsSelfAdjoint (h i)) →
      (∀ i, ‖h i‖ ≤ b i) → ∀ I I' : Finset κ, T₀ ⊆ I → T₀ ⊆ I' → ∀ a ∈ P X₀, ∀ t, |t| ≤ T →
        ‖heisenberg (∑ i ∈ I, h i) t a - heisenberg (∑ i ∈ I', h i) t a‖ ≤ ε * ‖a‖ := by
  obtain ⟨T₀, δ, hδ, h⟩ := exists_forall_norm_conj_sub_le hP hF hb hK0 hK X₀ T hε
  refine ⟨T₀, fun h' hmem hsa hle I I' hI hI' a ha t ht => ?_⟩
  have hfam : IsTermFamily P S b fun i _ => h' i :=
    ⟨fun i _ => hmem i, fun i _ => hsa i, fun i => continuous_const, fun i _ => hle i⟩
  have hH : ∀ J : Finset κ, IsSelfAdjoint (∑ i ∈ J, h' i) := fun J => hfam.isSelfAdjoint_sum J 0
  have := h _ _ hfam hfam I I' hI hI' _ _ (isEvolution_expPropagator (hH I))
    (isEvolution_expPropagator (hH I')) a ha 0 t (by simpa using ht) fun i _ r _ => by
      simpa using hδ.le
  simpa [heisenberg_eq_conj (hH _)] using this

end FurtherTheorems.SpectralFlow
