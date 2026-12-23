/-
Weighted sums over the ends of an oriented one-manifold.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds

/-!
# Weighted ends

The signs of the ends of an oriented one-manifold add up to zero, also with the values of a locally
constant function as weights.  If the function jumps at finitely many points, then the sum is the
sum of its jumps: without such a point the manifold has two ends more.

## Main definitions

* `FloerAnalysis.GLUB.HasJump C n p k`: past the point `p` the function `n` has grown by `k`.

## Main results

* `FloerAnalysis.GLUB.IsEndSystem.sum_sign_mul_eq_zero`: weights that are locally constant.
* `FloerAnalysis.GLUB.IsEndSystem.sum_sign_mul_eq_sum_jump`: weights with jumps.
-/

open Set Filter Topology Metric

noncomputable section

namespace FloerAnalysis.GLUB

universe u v

/-- Past the point `p`, in the direction of the coordinates, the function `n` has grown by `k`. -/
def HasJump {M : Type*} [TopologicalSpace M] (C : Set (Set M × (M → ℝ))) (n : M → ℤ) (p : M)
    (k : ℤ) : Prop :=
  ∃ c ∈ C, p ∈ c.1 ∧ ∃ a : ℤ, (∀ᶠ q in 𝓝 p, c.2 q < c.2 p → n q = a) ∧
    ∀ᶠ q in 𝓝 p, c.2 p < c.2 q → n q = a + k

/-- The coordinates of a one-manifold on an open part. -/
theorem IsOrientingFamily.comap {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {C : Set (Set M × (M → ℝ))} (hC : IsOrientingFamily C) {f : N → M} (hf : Continuous f)
    (hi : Function.Injective f) :
    IsOrientingFamily ((fun c : Set M × (M → ℝ) => (f ⁻¹' c.1, c.2 ∘ f)) '' C) where
  isOpen := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hC.isOpen c hc).preimage hf
  continuousOn := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hC.continuousOn c hc).comp hf.continuousOn fun _ h => h
  injOn := by
    rintro _ ⟨c, hc, rfl⟩ x hx y hy hxy
    exact hi (hC.injOn c hc hx hy hxy)
  exists_mem p := by
    obtain ⟨c, hc, hp⟩ := hC.exists_mem (f p)
    exact ⟨_, ⟨c, hc, rfl⟩, hp⟩
  agree := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ p hp
    obtain ⟨V, hV, h⟩ := hC.agree c hc c' hc' (f p) hp
    exact ⟨f ⁻¹' V, hf.continuousAt hV, fun a ha b hb => h _ ha _ hb⟩

namespace IsEndSystem

open EndsExtension

variable {M : Type u} [TopologicalSpace M] {C : Set (Set M × (M → ℝ))} {ι : Type v}
  {e : ι → ℝ → M} (h : IsEndSystem e)
  (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
include h hM

/-- **The signs of the ends, weighted by a locally constant function, add up to zero.** -/
theorem sum_sign_mul_eq_zero [Finite ι] [T2Space M] [SecondCountableTopology M]
    (hC : IsOrientingFamily C) {σ : ι → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hend : ∀ i, ∀ᶠ t in atTop, IsDirectedAt C (e i) (σ i) t) {n : M → ℤ}
    (hn : IsLocallyConstant n) {m : ι → ℤ} (hm : ∀ i, ∀ᶠ t in atTop, n (e i t) = m i) :
    ∑ᶠ i, σ i * m i = 0 := by
  classical
  have := Fintype.ofFinite ι
  choose g hne hsum hcomp using h.exists_partner hM hC hσ hend
  let N : EndsExtension e → ℤ := Sum.elim n m
  have hN : IsLocallyConstant N := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨p, rfl⟩ | ⟨i, rfl⟩ := point_or_tip x
    · rw [← isOpenEmbedding_point.map_nhds_eq, eventually_map]
      exact hn.eventually_eq p
    · obtain ⟨T, hT⟩ := eventually_atTop.1 ((hm i).and (eventually_ge_atTop 0))
      filter_upwards [(h.isOpen_nbhd hM i (hT T le_rfl).2).mem_nhds (mem_insert _ _)]
      rintro _ (rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
      · rfl
      · exact (hT t (mem_Ioi.1 ht).le).1
  have hg : ∀ i, m (g i) = m i := fun i =>
    hN.apply_eq_of_isPreconnected isPreconnected_connectedComponent ((hcomp i _).2 (.inr rfl))
      mem_connectedComponent
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_involution (fun i _ => g i) (fun i _ => ?_) (fun i _ _ => hne i)
    (fun i _ => Finset.mem_univ _) fun i _ => ?_
  · rw [hg, ← add_mul, hsum, zero_mul]
  · have hgi : tip (g i) ∈ connectedComponent (tip (e := e) i) := (hcomp i _).2 (.inr rfl)
    have hgg : tip (g (g i)) ∈ connectedComponent (tip (e := e) (g i)) := (hcomp _ _).2 (.inr rfl)
    rw [← connectedComponent_eq hgi] at hgg
    exact ((hcomp i _).1 hgg).resolve_right (hne (g i))

/-- **The ends at a removed point.**  Without the point `p`, at which `c` is a coordinate, the
one-manifold has two ends more: they run to `p` along the coordinate, from below and from above. -/
theorem exists_erase [Finite ι] [T2Space M] {c : Set M × (M → ℝ)} (hco : IsOpen c.1)
    (hcc : ContinuousOn c.2 c.1) (hci : InjOn c.2 c.1) {p : M} (hp : p ∈ c.1) :
    ∃ (T δ : ℝ) (l : ι ⊕ Bool → ℝ → {q // q ≠ p}), 0 < δ ∧ IsEndSystem l ∧
      (∀ i, ∀ t > 0, (l (.inl i) t : M) = e i (T + t)) ∧
      ∀ b, (∀ t > 0, (l (.inr b) t : M) ∈ c.1 ∧
        c.2 (l (.inr b) t) = c.2 p - (if b then 1 else -1) * (δ / (1 + t))) ∧
        Tendsto (fun t => (l (.inr b) t : M)) atTop (𝓝 p) := by
  have : Nonempty M := ⟨p⟩
  set φ := Function.invFunOn c.2 c.1
  have hline : ∀ t : ℝ, ∃ Φ : OpenPartialHomeomorph ℝ ℝ, t ∈ Φ.source := fun t =>
    ⟨.refl ℝ, mem_univ t⟩
  have hφc : ContinuousOn φ (c.2 '' c.1) := continuousOn_invFunOn_line hM hline hco hcc hci
  have hφm : ∀ r ∈ c.2 '' c.1, φ r ∈ c.1 ∧ c.2 (φ r) = r := fun r hr =>
    ⟨Function.invFunOn_mem hr, Function.invFunOn_eq hr⟩
  have hφp : φ (c.2 p) = p := hci.leftInvOn_invFunOn hp
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_image_of_injOn_line hM hline hco hcc hci).mem_nhds (mem_image_of_mem c.2 hp))
  have hK : IsCompact (φ '' closedBall (c.2 p) δ) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hφc.mono hball)
  obtain ⟨T₀, hT₀, hc₀⟩ := h.isCompact
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_all.2 fun i =>
    (h.tendsto i).eventually hK.compl_mem_cocompact).and (eventually_ge_atTop T₀))
  have hTT : T₀ ≤ T := (hT T le_rfl).2
  have hTi : ∀ i t, e i (T + max t 0) ∉ φ '' closedBall (c.2 p) δ := fun i t =>
    (hT _ (le_add_of_nonneg_right (le_max_right t 0))).1 i
  -- the places of the new ends on the coordinate
  let s : Bool → ℝ := fun b => if b then 1 else -1
  have hs : ∀ b, |s b| = 1 := fun b => by cases b <;> simp [s]
  let r : Bool → ℝ → ℝ := fun b t => c.2 p - s b * (δ / (1 + max t 0))
  have hd : ∀ t : ℝ, 0 < 1 + max t 0 := fun t => by positivity
  have hr : ∀ b t, r b t ∈ closedBall (c.2 p) δ ∧ r b t ≠ c.2 p := fun b t => by
    have h1 : 0 < δ / (1 + max t 0) := div_pos hδ (hd t)
    refine ⟨?_, fun h0 => ?_⟩
    · rw [mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, hs, one_mul,
        abs_of_pos h1]
      exact div_le_self hδ.le (by simp)
    · have h2 : s b * (δ / (1 + max t 0)) = 0 := by linarith [sub_eq_self.1 h0]
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have := hs b
        simp [h3] at this
      · exact h1.ne' h3
  have hrc : ∀ b, Continuous (r b) := fun b =>
    continuous_const.sub (continuous_const.mul (continuous_const.div (by fun_prop)
      fun t => (hd t).ne'))
  have hrp : ∀ b t, φ (r b t) ≠ p := fun b t h0 => (hr b t).2 (by
    rw [← (hφm _ (hball (hr b t).1)).2, h0])
  let l : ι ⊕ Bool → ℝ → {q // q ≠ p} := Sum.elim
    (fun i t => ⟨e i (T + max t 0), fun h0 => hTi i t ⟨_, mem_closedBall_self hδ.le, by
      rw [h0, hφp]⟩⟩) fun b t => ⟨φ (r b t), hrp b t⟩
  have hpos : ∀ t : ℝ, 0 < T + max t 0 := fun t =>
    add_pos_of_pos_of_nonneg (hT₀.trans_le hTT) (le_max_right t 0)
  have hlc : ∀ j, Continuous (l j) := by
    rintro (i | b)
    · exact ((h.continuousOn i).comp_continuous (by fun_prop) fun t => hpos t).subtype_mk _
    · exact (hφc.comp_continuous (hrc b) fun t => hball (hr b t).1).subtype_mk _
  have hlim : ∀ b, Tendsto (fun t => (l (.inr b) t : M)) atTop (𝓝 p) := fun b => by
    have h1 : Tendsto (r b) atTop (𝓝 (c.2 p)) := by
      have h2 : Tendsto (fun t : ℝ => δ / (1 + max t 0)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
          (tendsto_atTop_mono (fun t => le_max_left t 0) tendsto_id))
      simpa using tendsto_const_nhds.sub (h2.const_mul (s b))
    have h2 := (hφc.continuousAt (mem_of_superset (closedBall_mem_nhds (c.2 p) hδ) hball)).tendsto
    rw [hφp] at h2
    exact h2.comp h1
  refine ⟨T, δ, l, hδ, ⟨fun j => (hlc j).continuousOn, ?_, ?_, 1, one_pos, ?_⟩, fun i t ht => ?_,
    fun b => ⟨fun t ht => ?_, hlim b⟩⟩
  · rintro (i | b) (j | b') t t' ht ht' htt
    · have h1 := h.inj i j _ _ (hpos t) (hpos t') (congrArg Subtype.val htt)
      rw [max_eq_left ht.le, max_eq_left ht'.le] at h1
      exact ⟨congrArg _ h1.1, add_left_cancel h1.2⟩
    · exact absurd ⟨_, (hr b' t').1, (congrArg Subtype.val htt).symm⟩ (hTi i t)
    · exact absurd ⟨_, (hr b t).1, congrArg Subtype.val htt⟩ (hTi j t')
    · have h1 : r b t = r b' t' := by
        rw [← (hφm _ (hball (hr b t).1)).2, ← (hφm _ (hball (hr b' t').1)).2]
        exact congrArg c.2 (congrArg Subtype.val htt)
      have h2 : s b * (δ / (1 + t)) = s b' * (δ / (1 + t')) := by
        have := sub_right_injective h1
        rwa [max_eq_left ht.le, max_eq_left ht'.le] at this
      have h3 : 0 < δ / (1 + t) := by positivity
      have h4 : 0 < δ / (1 + t') := by positivity
      have h5 : δ / (1 + t) = δ / (1 + t') → t = t' := fun h5 => by
        have := mul_left_cancel₀ hδ.ne' ((div_eq_div_iff (by positivity) (by positivity)).1 h5)
        linarith
      cases b <;> cases b' <;> simp only [s, if_true, Bool.false_eq_true, if_false, one_mul,
        neg_one_mul, neg_inj] at h2
      exacts [⟨rfl, h5 h2⟩, by linarith, by linarith, ⟨rfl, h5 h2⟩]
  · intro j
    refine hasBasis_cocompact.tendsto_right_iff.2 fun K' hK' => ?_
    have hc' := hK'.image continuous_subtype_val
    have key : ∀ᶠ t in atTop, (l j t : M) ∉ Subtype.val '' K' := by
      rcases j with i | b
      · exact ((h.tendsto i).comp (tendsto_atTop_add_const_left _ T
          (tendsto_atTop_mono (fun t => le_max_left t 0) tendsto_id))).eventually
            hc'.compl_mem_cocompact
      · exact (hlim b).eventually (hc'.isClosed.isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ => q.2 hq)
    exact key.mono fun t ht hl => ht ⟨_, hl, rfl⟩
  · have hU : ⋃ j, l j '' Ioi 1 = Subtype.val ⁻¹'
        ((⋃ i, e i '' Ioi (T + 1)) ∪ c.1 ∩ c.2 ⁻¹' ball (c.2 p) (δ / 2)) := by
      ext q
      constructor
      · rintro ⟨_, ⟨i | b, rfl⟩, t, ht, rfl⟩
        · refine .inl (mem_iUnion.2 ⟨i, _, ?_, rfl⟩)
          exact add_lt_add_right (lt_max_of_lt_left ht) T
        · have h1 := hφm _ (hball (hr b t).1)
          refine .inr ⟨h1.1, ?_⟩
          rw [mem_preimage, show c.2 (l (.inr b) t) = _ from h1.2, mem_ball, Real.dist_eq,
            sub_sub_cancel_left, abs_neg, abs_mul, hs, one_mul, abs_of_pos (div_pos hδ (hd t))]
          exact div_lt_div_of_pos_left hδ two_pos (by linarith [mem_Ioi.1 ht, le_max_left t 0])
      · rintro (hq | ⟨hq, hqb⟩)
        · obtain ⟨i, t, ht, hqt⟩ := mem_iUnion.1 hq
          refine mem_iUnion.2 ⟨.inl i, t - T, lt_sub_iff_add_lt'.2 (mem_Ioi.1 ht), Subtype.ext ?_⟩
          change e i (T + max (t - T) 0) = q
          rw [max_eq_left (by linarith [mem_Ioi.1 ht]), add_sub_cancel, hqt]
        · have h0 : c.2 q - c.2 p ≠ 0 := sub_ne_zero.2 fun h0 => q.2 (hci hq hp h0)
          have h1 := abs_pos.2 h0
          have h2 : |c.2 q - c.2 p| < δ / 2 := hqb
          have h3 : 1 < δ / |c.2 q - c.2 p| - 1 := by
            rw [lt_sub_iff_add_lt, lt_div_iff₀ h1]
            linarith
          refine mem_iUnion.2 ⟨.inr (decide (c.2 q < c.2 p)), _, h3, Subtype.ext ?_⟩
          change φ (r _ _) = q
          have h4 : r (decide (c.2 q < c.2 p)) (δ / |c.2 q - c.2 p| - 1) = c.2 q := by
            change c.2 p - s _ * (δ / (1 + max (δ / |c.2 q - c.2 p| - 1) 0)) = c.2 q
            rw [max_eq_left (by linarith), add_sub_cancel, div_div_cancel₀ hδ.ne']
            rcases lt_or_gt_of_ne (sub_ne_zero.1 h0) with h4 | h4
            · simp [s, h4, abs_of_neg (sub_neg.2 h4)]
            · simp [s, h4.le.not_gt, abs_of_pos (sub_pos.2 h4)]
          rw [h4]
          exact hci.leftInvOn_invFunOn hq
    rw [hU, ← preimage_compl]
    refine Topology.IsInducing.subtypeVal.isCompact_preimage' ?_ fun q hq =>
      ⟨⟨q, ?_⟩, rfl⟩
    · refine (hc₀.union (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
        ((h.continuousOn i).mono fun t (ht : t ∈ Icc T₀ (T + 1)) =>
          hT₀.trans_le ht.1))).of_isClosed_subset (IsOpen.isClosed_compl ?_) fun q hq => ?_
      · exact (isOpen_iUnion fun i => h.isOpen_image hM i isOpen_Ioi (Ioi_subset_Ioi
          (by linarith))).union (hcc.isOpen_inter_preimage hco isOpen_ball)
      · by_cases hq' : q ∈ ⋃ i, e i '' Ioi T₀
        · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq'
          exact .inr (mem_iUnion.2 ⟨i, t, ⟨(mem_Ioi.1 ht).le, not_lt.1 fun ht' =>
            hq (.inl (mem_iUnion.2 ⟨i, t, ht', rfl⟩))⟩, rfl⟩)
        · exact .inl hq'
    · rintro rfl
      exact hq (.inr ⟨hp, mem_ball_self (half_pos hδ)⟩)
  · change e i (T + max t 0) = _
    rw [max_eq_left (le_of_lt ht)]
  · have h1 := hφm _ (hball (hr b t).1)
    refine ⟨h1.1, h1.2.trans ?_⟩
    change c.2 p - s b * (δ / (1 + max t 0)) = _
    rw [max_eq_left (le_of_lt ht)]

/-- **Weights with jumps.**  The signs of the ends, weighted by a function that is locally constant
off finitely many points, add up to the sum of its jumps there. -/
theorem sum_sign_mul_eq_sum_jump [Finite ι] [T2Space M] [SecondCountableTopology M]
    (hC : IsOrientingFamily C) {σ : ι → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hend : ∀ i, ∀ᶠ t in atTop, IsDirectedAt C (e i) (σ i) t) (Z : Finset M) {n : M → ℤ}
    (hn : ∀ p ∉ Z, ∀ᶠ q in 𝓝 p, n q = n p) {k : M → ℤ} (hk : ∀ p ∈ Z, HasJump C n p (k p))
    {m : ι → ℤ} (hm : ∀ i, ∀ᶠ t in atTop, n (e i t) = m i) :
    ∑ᶠ i, σ i * m i = ∑ p ∈ Z, k p := by
  classical
  induction hN : Z.card generalizing M ι with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hN
    exact h.sum_sign_mul_eq_zero hM hC hσ hend
      ((IsLocallyConstant.iff_eventually_eq _).2 fun p => hn p (Finset.notMem_empty p)) hm
  | succ N ih =>
    obtain ⟨p, hp⟩ : Z.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨c, hc, hpc, a, ha, hb⟩ := hk p hp
    obtain ⟨T, δ, l, hδ, hl, hli, hlb⟩ := h.exists_erase hM (hC.isOpen c hc) (hC.continuousOn c hc)
      (hC.injOn c hc) hpc
    have ho : IsOpenEmbedding fun q : {q // q ≠ p} => (q : M) :=
      isOpen_ne.isOpenEmbedding_subtypeVal
    have := ho.isEmbedding.secondCountableTopology
    have hM' : ∀ q : {q // q ≠ p}, ∃ Φ : OpenPartialHomeomorph {q // q ≠ p} ℝ, q ∈ Φ.source :=
      fun q => by
        obtain ⟨Φ, hΦ⟩ := hM q
        have : Nonempty {q // q ≠ p} := ⟨q⟩
        exact ⟨(ho.toOpenPartialHomeomorph _).trans Φ, by simpa using hΦ⟩
    have hC' := hC.comap (f := fun q : {q // q ≠ p} => (q : M)) continuous_subtype_val
      Subtype.val_injective
    have hcoord : ∀ b, ∀ᶠ t in atTop, (l (.inr b) t : M) ∈ c.1 ∧ if b then
        c.2 (l (.inr b) t) < c.2 p else c.2 p < c.2 (l (.inr b) t) := fun b => by
      filter_upwards [eventually_gt_atTop 0] with t ht
      have h1 : 0 < δ / (1 + t) := by positivity
      refine ⟨((hlb b).1 t ht).1, ?_⟩
      rw [((hlb b).1 t ht).2]
      cases b <;> simp [h1]
    have hsum := ih hl hM' hC' (σ := Sum.elim σ fun b => if b then 1 else -1) ?_ ?_
      (Z.subtype (· ≠ p)) (n := fun q => n q) ?_ (k := fun q => k q) ?_
      (m := Sum.elim m fun b => if b then a else a + k p) ?_ ?_
    · have := Fintype.ofFinite ι
      rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_bool,
        Finset.sum_subtype_eq_sum_filter, Finset.filter_ne'] at hsum
      rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ hp, ← hsum]
      simp
    · rintro (i | b)
      · exact hσ i
      · cases b <;> simp
    · rintro (i | b)
      · filter_upwards [(tendsto_atTop_add_const_left _ T tendsto_id).eventually (hend i),
          eventually_gt_atTop 0] with t ht ht0
        have h1 := ht.comp (θ := fun t => T + t) (by fun_prop) (k := 1) (.inl rfl) one_pos
          fun _ _ _ _ hst => by simpa using hst
        rintro _ ⟨c', hc', rfl⟩ hr
        refine (mul_one (σ i) ▸ h1.congr (γ' := fun t => (l (.inl i) t : M)) ?_) c' hc' hr
        filter_upwards [eventually_gt_nhds ht0] with s hs using (hli i s hs).symm
      · filter_upwards [eventually_gt_atTop 0] with t ht
        refine hC'.isDirectedAt ⟨c, hc, rfl⟩ ((hlb b).1 t ht).1
          ((hl.continuousOn (.inr b)).continuousAt (Ioi_mem_nhds ht)) (by cases b <;> simp) ht
          fun s hs s' hs' hss => ?_
        rw [sub_self] at hs hs'
        have h1 : δ / (1 + s') < δ / (1 + s) :=
          div_lt_div_of_pos_left hδ (by linarith [hs.1]) (by linarith)
        simp only [Function.comp_apply, ((hlb b).1 s hs.1).2, ((hlb b).1 s' hs'.1).2]
        cases b <;> simp [h1]
    · intro q hq
      rw [Finset.mem_subtype] at hq
      exact ho.continuous.continuousAt.eventually (hn q hq)
    · intro q hq
      obtain ⟨c', hc', hq', a', ha', hb'⟩ := hk q (Finset.mem_subtype.1 hq)
      exact ⟨_, ⟨c', hc', rfl⟩, hq', a', ho.continuous.continuousAt.eventually ha',
        ho.continuous.continuousAt.eventually hb'⟩
    · rintro (i | b)
      · filter_upwards [(tendsto_atTop_add_const_left _ T tendsto_id).eventually (hm i),
          eventually_gt_atTop 0] with t ht ht0
        rw [hli i t ht0]
        exact ht
      · filter_upwards [hcoord b, (hlb b).2.eventually (ha.and hb)] with t ht ht'
        cases b
        · exact ht'.2 ht.2
        · exact ht'.1 ht.2
    · rw [Finset.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem hp, hN]
      rfl

end IsEndSystem

end FloerAnalysis.GLUB
