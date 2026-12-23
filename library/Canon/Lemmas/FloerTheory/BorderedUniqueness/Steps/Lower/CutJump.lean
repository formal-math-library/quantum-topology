/-
Functions with integral jumps along the cores of bands, and changes of cut functions in a witness.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCut
import Canon.Lemmas.FloerAnalysis.ISO.Witness
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Jumps along cores and changes of cuts

A function that is continuous off the cores of a band system and continuous modulo one is an
integral combination of the band cuts plus a continuous function.  A witness for one family of
cuts is one for another family whose cut functions are, up to non-zero integral factors, integral
combinations of those of the first with independent coefficients, plus continuous functions.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_eq_bandCut_add`: the combination.
* `FloerTheory.BorderedUniqueness.Lower.isWitness_of_relation`: the change of cuts.
-/

open Set Filter Topology Function FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- Integral values of a difference mean equal classes. -/
theorem exists_int_of_coe_eq {x y : ℝ} (h : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) :
    ∃ k : ℤ, x - y = k := by
  have h0 : ((x - y : ℝ) : AddCircle (1 : ℝ)) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
  exact ⟨k, by simpa using hk.symm⟩

/-- Reals that differ by an integer have one class. -/
theorem coe_eq_of_sub_eq {x y : ℝ} {k : ℤ} (h : x - y = k) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
  refine sub_eq_zero.1 ?_
  rw [← AddCircle.coe_sub]
  exact (AddCircle.coe_eq_zero_iff 1).2 ⟨k, by simp [h]⟩

variable {S : Type*} [TopologicalSpace S] {ι : Type*} {G : ι → ℝ × ℝ → S}

/-- On each side of a core near one of its points, a function continuous off the cores and modulo
one differs from one continuous function by a constant integer. -/
theorem exists_box_lift (hG : IsBandSystem G) {a : S → ℝ}
    (ha : ContinuousOn a (⋃ i, range fun θ => G i (θ, 0))ᶜ)
    (hcoe : Continuous fun x => (a x : AddCircle (1 : ℝ))) (i : ι) (θ : ℝ) :
    ∃ r > (0 : ℝ), r ≤ 1 ∧ ∃ (A : ℝ × ℝ → ℝ) (kp km : ℤ),
      ContinuousOn A (Metric.ball (θ, 0) r) ∧
      ∀ q ∈ Metric.ball ((θ, 0) : ℝ × ℝ) r, q.2 ≠ 0 →
        a (G i q) = A q - if 0 < q.2 then (kp : ℝ) else km := by
  classical
  set c₀ := a (G i (θ, 0)) - 1 / 2
  set e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) c₀
  set f : ℝ × ℝ → AddCircle (1 : ℝ) := fun q => (a (G i q) : AddCircle (1 : ℝ))
  have hf : Continuous f := hcoe.comp (hG.continuous i)
  have ht : f (θ, 0) ∈ e.target := by
    intro h
    obtain ⟨k, hk⟩ := exists_int_of_coe_eq (mem_singleton_iff.1 h)
    have : (k : ℝ) = 1 / 2 := by rw [← hk]; simp [c₀]
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      linarith
    · simp [hk0] at this
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.mem_nhds_iff.1 (hf.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht))
  set r := min ρ 1
  have hr : 0 < r := lt_min hρ one_pos
  have hsub : Metric.ball ((θ, 0) : ℝ × ℝ) r ⊆ f ⁻¹' e.target :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  set A : ℝ × ℝ → ℝ := fun q => e.symm (f q)
  have hA : ContinuousOn A (Metric.ball (θ, 0) r) :=
    e.continuousOn_symm.comp hf.continuousOn hsub
  have hint : ∀ q ∈ Metric.ball ((θ, 0) : ℝ × ℝ) r, ∃ k : ℤ, A q - a (G i q) = k := fun q hq =>
    exists_int_of_coe_eq (e.right_inv (hsub hq))
  have hstrip : ∀ q ∈ Metric.ball ((θ, 0) : ℝ × ℝ) r, q ∈ bandStrip := fun q hq => by
    have h1 : dist q.2 0 < r := lt_of_le_of_lt (le_max_right _ _) hq
    rw [Real.dist_0_eq_abs] at h1
    exact ⟨mem_univ _, abs_lt.1 (h1.trans_le (min_le_right _ _))⟩
  have hconst : ∀ V : Set (ℝ × ℝ), Convex ℝ V → V ⊆ Metric.ball (θ, 0) r →
      (∀ q ∈ V, q.2 ≠ 0) → ∃ k : ℤ, ∀ q ∈ V, a (G i q) = A q - k := by
    intro V hV hVb hV0
    rcases V.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
    · exact ⟨0, by simp⟩
    have : PreconnectedSpace V := Subtype.preconnectedSpace hV.isPreconnected
    have hc : ContinuousOn (fun q => A q - a (G i q)) V := by
      refine (hA.mono hVb).sub (ha.comp (hG.continuous i).continuousOn fun q hq hc => ?_)
      obtain ⟨l, θ', hl⟩ := mem_iUnion.1 hc
      exact hV0 q hq ((hG.eq_of_apply_eq l i (θ', 0) q ⟨mem_univ _, by norm_num⟩
        (hstrip q (hVb hq)) hl).2.1).symm
    obtain ⟨k, hk⟩ := hint q₀ (hVb hq₀)
    refine ⟨k, fun q hq => ?_⟩
    have := eq_of_forall_exists_int (A := V) hc.domRestrict (fun v => hint v.1 (hVb v.2))
      ⟨q, hq⟩ ⟨q₀, hq₀⟩
    simp only [Set.domRestrict_apply, hk] at this
    linarith
  obtain ⟨kp, hp⟩ := hconst (Metric.ball (θ, 0) r ∩ {q | 0 < q.2})
    ((convex_ball _ _).inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0))
    inter_subset_left fun q hq => hq.2.ne'
  obtain ⟨km, hm⟩ := hconst (Metric.ball (θ, 0) r ∩ {q | q.2 < 0})
    ((convex_ball _ _).inter (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0))
    inter_subset_left fun q hq => hq.2.ne
  refine ⟨r, hr, min_le_right _ _, A, kp, km, hA, fun q hq h0 => ?_⟩
  rcases h0.lt_or_gt with h | h
  · rw [if_neg h.not_gt]; exact hm q ⟨hq, h⟩
  · rw [if_pos h]; exact hp q ⟨hq, h⟩

variable [T2Space S] [Fintype ι]

/-- **Jumps along cores.**  A function continuous off the cores and modulo one is an integral
combination of the band cuts plus a continuous function. -/
theorem exists_eq_bandCut_add (hG : IsBandSystem G) {a : S → ℝ}
    (ha : ContinuousOn a (⋃ i, range fun θ => G i (θ, 0))ᶜ)
    (hcoe : Continuous fun x => (a x : AddCircle (1 : ℝ))) :
    ∃ (j : ι → ℤ) (r : C(S, ℝ)),
      (∀ x ∉ ⋃ i, range fun θ => G i (θ, 0), a x = (∑ i, (j i : ℝ) * bandCut G i x) + r x) ∧
      ∀ x, (a x : AddCircle (1 : ℝ)) =
        (((∑ i, (j i : ℝ) * bandCut G i x) + r x : ℝ) : AddCircle (1 : ℝ)) := by
  classical
  choose rad hrad hrad1 A kp km hA hval using fun i θ => exists_box_lift hG ha hcoe i θ
  -- the jump is locally constant along each core
  have hjump : ∀ i θ θ', dist θ' θ < rad i θ →
      Tendsto (fun t => a (G i (θ', t)) - a (G i (θ', -t))) (𝓝[>] 0)
        (𝓝 ((km i θ - kp i θ : ℤ) : ℝ)) := by
    intro i θ θ' hd
    have hmem : ((θ', 0) : ℝ × ℝ) ∈ Metric.ball (θ, 0) (rad i θ) := by
      simp [Prod.dist_eq, hd]
    have hc := (hA i θ).continuousAt (Metric.isOpen_ball.mem_nhds hmem)
    have hl : Tendsto (fun t : ℝ => A i θ (θ', t) - A i θ (θ', -t) +
        ((km i θ - kp i θ : ℤ) : ℝ)) (𝓝 0) (𝓝 ((km i θ - kp i θ : ℤ) : ℝ)) := by
      have h1 : Tendsto (fun t : ℝ => A i θ (θ', t)) (𝓝 0) (𝓝 (A i θ (θ', 0))) :=
        hc.tendsto.comp ((continuous_const.prodMk continuous_id).tendsto' 0 _ rfl)
      have h2 : Tendsto (fun t : ℝ => A i θ (θ', -t)) (𝓝 0) (𝓝 (A i θ (θ', 0))) :=
        hc.tendsto.comp ((continuous_const.prodMk continuous_neg).tendsto' 0 _ (by simp))
      simpa using (h1.sub h2).add_const ((km i θ - kp i θ : ℤ) : ℝ)
    refine (hl.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℝ) (hrad i θ))] with t ht htr
    rw [Metric.mem_ball, Real.dist_0_eq_abs] at htr
    have ht' : (0 : ℝ) < t := ht
    rw [hval i θ (θ', t) (by simp [Prod.dist_eq, hd, htr]) ht'.ne',
      hval i θ (θ', -t) (by simp [Prod.dist_eq, hd, htr]) (neg_ne_zero.2 ht'.ne'),
      if_pos ht', if_neg (by simp [ht'.le])]
    push_cast
    ring
  have hloc : ∀ i θ θ', dist θ' θ < rad i θ → km i θ' - kp i θ' = km i θ - kp i θ := by
    intro i θ θ' hd
    have := tendsto_nhds_unique (hjump i θ' θ' (by simp [hrad i θ'])) (hjump i θ θ' hd)
    exact_mod_cast this
  have hconst : ∀ i θ, km i θ - kp i θ = km i 0 - kp i 0 := fun i θ =>
    (IsLocallyConstant.iff_eventually_eq _).2 (fun x => Filter.mem_of_superset
      (Metric.ball_mem_nhds x (hrad i x)) fun y hy => hloc i x y hy)
      |>.apply_eq_of_preconnectedSpace θ 0
  set j : ι → ℤ := fun i => kp i 0 - km i 0 with hj
  obtain ⟨F, hF, -⟩ := exists_cutFamily_of_bandSystem hG
  set C := ⋃ i, range fun θ => G i (θ, 0) with hC
  have hCF : F.union = C := iUnion_congr hF
  have hCc : IsClosed C := hCF ▸ F.isClosed_union
  have hdense : Dense Cᶜ := hCF ▸ F.dense_compl_union
  set b : S → ℝ := fun x => a x - ∑ i, (j i : ℝ) * bandCut G i x with hb
  have hbc : ContinuousOn b Cᶜ := ha.sub (continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul ((isCutFunction_bandCut hG i).continuousOn.mono
      (compl_subset_compl.2 (subset_iUnion (fun i => range fun θ => G i (θ, 0)) i))))
  have hlim : ∀ x, ∃ y, Tendsto b (𝓝[Cᶜ] x) (𝓝 y) := by
    intro x
    by_cases hx : x ∈ C
    swap
    · exact ⟨b x, ((hbc x hx).continuousAt (hCc.isOpen_compl.mem_nhds hx)).tendsto.mono_left
        nhdsWithin_le_nhds⟩
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
    set B := Metric.ball ((θ, 0) : ℝ × ℝ) (rad i θ)
    set g : ℝ × ℝ → ℝ := fun q => A i θ q - (j i : ℝ) * bandRamp q.2 - km i θ with hg
    refine ⟨g (θ, 0), ?_⟩
    have hgc : ContinuousAt g (θ, 0) :=
      (((hA i θ).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hrad i θ)))).sub
        (continuousAt_const.mul (continuous_bandRamp.comp continuous_snd).continuousAt)).sub
        continuousAt_const
    intro N hN
    obtain ⟨O, hO, hOo, hθO⟩ := mem_nhds_iff.1 (inter_mem
      (Metric.ball_mem_nhds ((θ, 0) : ℝ × ℝ) (hrad i θ)) (hgc.preimage_mem_nhds hN))
    have hOs : O ⊆ bandStrip := fun q hq => by
      have h1 : dist q.2 0 < rad i θ := lt_of_le_of_lt (le_max_right _ _) (hO hq).1
      rw [Real.dist_0_eq_abs] at h1
      exact ⟨mem_univ _, abs_lt.1 (h1.trans_le (hrad1 i θ))⟩
    refine mem_map.2 (mem_nhdsWithin.2 ⟨G i '' O, hG.isOpen_image i O hOo hOs,
      mem_image_of_mem _ hθO, ?_⟩)
    rintro _ ⟨⟨q, hq, rfl⟩, hqC⟩
    have hq0 : q.2 ≠ 0 := fun h => hqC (mem_iUnion.2 ⟨i, (mem_core_iff hG i (hOs hq)).2 h⟩)
    have hsum : ∑ l, (j l : ℝ) * bandCut G l (G i q) = j i * bandCut G i (G i q) :=
      Finset.sum_eq_single i (fun l _ hl => by
        rw [bandCut_eq_zero, mul_zero]
        rintro ⟨p, hp, hpq⟩
        exact hl (hG.eq_of_apply_eq l i p q hp (hOs hq) hpq).1) (by simp)
    show b (G i q) ∈ N
    rw [show b (G i q) = g q by
      simp only [hb, hg, hsum, hval i θ q (hO hq).1 hq0, bandCut_apply hG i (hOs hq)]
      have := hconst i θ
      have hk : ((km i θ : ℤ) : ℝ) - kp i θ = km i 0 - kp i 0 := by exact_mod_cast this
      split_ifs <;> simp only [hj] <;> push_cast <;> linarith]
    exact (hO hq).2
  let r : C(S, ℝ) := ⟨extendFrom Cᶜ b, continuous_extendFrom hdense hlim⟩
  have hr : ∀ x ∉ C, a x = (∑ i, (j i : ℝ) * bandCut G i x) + r x := fun x hx => by
    show a x = _ + extendFrom Cᶜ b x
    rw [extendFrom_extends hbc x hx, hb]
    ring
  refine ⟨j, r, hr, fun x => ?_⟩
  have hsum : Continuous fun x => ((∑ i, (j i : ℝ) * bandCut G i x + r x : ℝ) :
      AddCircle (1 : ℝ)) := by
    simp only [AddCircle.coe_add]
    refine Continuous.add ?_ ((AddCircle.continuous_mk' 1).comp r.continuous)
    have h : (fun x => ((∑ i, (j i : ℝ) * bandCut G i x : ℝ) : AddCircle (1 : ℝ))) =
        fun x => ∑ i, j i • (bandCut G i x : AddCircle (1 : ℝ)) := funext fun x => by
      simp only [← zsmul_eq_mul]
      exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _
    rw [h]
    exact continuous_finsetSum _ fun i _ => ((isCutFunction_bandCut hG i).continuous_coe).zsmul _
  exact congrFun (Continuous.ext_on hdense hcoe hsum fun y hy => by simp only [hr y hy]) x

omit [TopologicalSpace S] [T2Space S] [Fintype ι] in
/-- A periodic lift needs only integral values and zeros at the base points. -/
theorem isPeriodicLift_of_exists_int {X : Type*} [TopologicalSpace X] {κ κ' : Type*} [Fintype κ]
    [Fintype κ'] {F : CutFamily X κ} {U : CutFamily X κ'} {b : Set X} {n : κ → ℤ} {m : κ' → ℤ}
    {L : C(X, ℝ)} (h : ∀ x, ∃ k : ℤ, liftValue F U n m L x = k)
    (hb : ∀ y ∈ b, liftValue F U n m L y = 0) : IsPeriodicLift F U b n m L :=
  ⟨fun x => by
    obtain ⟨k, hk⟩ := h x
    exact (coe_eq_of_sub_eq hk).symm, hb⟩

omit [T2Space S] in
/-- **A change of cuts keeps a witness** when, up to non-zero factors, the new cut functions are
combinations of the old ones with independent coefficients plus continuous functions, exactly so
at the base points and the witness. -/
theorem isWitness_of_relation {ι' κ : Type*} [Fintype ι'] [Fintype κ] {F : CutFamily S ι}
    {F' : CutFamily S ι'} {U : CutFamily S κ} {b Q : Set S} (h : IsWitness F U b Q)
    {N : ι' → ℤ} (hN : ∀ i, N i ≠ 0) {M : ι' → ι → ℤ} {r : ι' → C(S, ℝ)}
    (hmod : ∀ i x, ∃ k : ℤ, N i * F'.cut i x - (F.combo (M i) x + r i x) = k)
    (hexact : ∀ i, ∀ x ∈ b ∪ Q, N i * F'.cut i x = F.combo (M i) x + r i x)
    (hM : ∀ u : ι' → ℤ, (∀ l, ∑ i, u i * M i l = 0) → u = 0) : IsWitness F' U b Q := by
  classical
  intro n' m' L' hL' hQ
  set P : ℤ := ∏ i, N i ^ 2 with hP
  have hP0 : 0 < P := Finset.prod_pos fun i _ => sq_pos_iff.2 (hN i)
  have hdvd : ∀ i, N i ∣ P := fun i =>
    (dvd_pow_self _ two_ne_zero).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  choose q hq using hdvd
  have hq0 : ∀ i, q i ≠ 0 := fun i h0 => hP0.ne' (by rw [hq i, h0, mul_zero])
  set n : ι → ℤ := fun l => ∑ i, q i * n' i * M i l with hn
  set m : κ → ℤ := fun l => P * m' l with hm
  let L : C(S, ℝ) := ⟨fun x => P * L' x - ∑ i, (q i * n' i : ℤ) * r i x,
    (continuous_const.mul L'.continuous).sub
      (continuous_finsetSum _ fun i _ => continuous_const.mul (r i).continuous)⟩
  have hval : ∀ x, liftValue F U n m L x = P * liftValue F' U n' m' L' x +
      ∑ i, ((q i * n' i : ℤ) : ℝ) * (N i * F'.cut i x - (F.combo (M i) x + r i x)) := by
    intro x
    have h1 : F.combo n x = ∑ i, ((q i * n' i : ℤ) : ℝ) * F.combo (M i) x := by
      simp only [CutFamily.combo, hn, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    have h2 : (P : ℝ) * F'.combo n' x = ∑ i, ((q i * n' i : ℤ) : ℝ) * (N i * F'.cut i x) := by
      simp only [CutFamily.combo, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hq i]; push_cast; ring
    have h3 : U.combo m x = P * U.combo m' x := by
      simp only [CutFamily.combo, hm, Int.cast_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [liftValue, L, ContinuousMap.coe_mk, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, h2, h3, ← h1]
    ring
  have hzero : ∀ x ∈ b ∪ Q, liftValue F U n m L x = P * liftValue F' U n' m' L' x := fun x hx => by
    rw [hval, Finset.sum_eq_zero fun i _ => by rw [hexact i x hx, sub_self, mul_zero], add_zero]
  have hlift : IsPeriodicLift F U b n m L := by
    refine isPeriodicLift_of_exists_int (fun x => ?_) fun y hy => by
      rw [hzero y (Or.inl hy), hL'.2 y hy, mul_zero]
    choose k hk using fun i => hmod i x
    obtain ⟨k', hk'⟩ := hL'.exists_int x
    refine ⟨P * k' + ∑ i, q i * n' i * k i, ?_⟩
    rw [hval, hk']
    simp only [hk]
    push_cast
    ring
  obtain ⟨hn0, hm0⟩ := h n m L hlift fun y hy => by
    rw [hzero y (Or.inr hy)]
    exact mul_nonneg (by exact_mod_cast hP0.le) (hQ y hy)
  refine ⟨funext fun i => ?_, funext fun l => ?_⟩
  · have := congrFun (hM (fun i => q i * n' i) fun l => congrFun hn0 l) i
    exact (mul_eq_zero.1 this).resolve_left (hq0 i)
  · exact (mul_eq_zero.1 (congrFun hm0 l)).resolve_left hP0.ne'

end FloerTheory.BorderedUniqueness.Lower

end
