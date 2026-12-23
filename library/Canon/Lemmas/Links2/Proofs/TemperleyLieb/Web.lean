/-
Webs of smooth arcs and the official Temperley–Lieb diagrams.
-/
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.FilledWeb

/-!
# Webs of smooth arcs as Temperley–Lieb diagrams

The official diagrams are compact smooth 1-manifolds in the unit square whose boundary are the
chosen points of two of its edges.  The webs of the proofs fill such diagrams; conversely an
official diagram is cut into a web at its boundary points and at one upright place of each circle.

## Main results

* `Published2.Links.TemperleyLieb.hasWeb_iff`: the sets filled by webs between the chosen points
  are the official diagrams which are upright at the boundary and somewhere on each circle.
-/

open Set Function Filter TemperleyLieb GilmerMasbaum
open scoped ContDiff Topology

namespace Published2.Links.TemperleyLieb

/-- Near its starts a web is upright. -/
theorem eventually_fst_eq_of_isWeb {A B : Set ℝ} {lo hi : ℝ} {Z : Type} [Finite Z]
    {γ : Z → ℝ → ℝ × ℝ} {rev mate : Z → Z} (h : IsWeb A B lo hi γ rev mate) (z : Z) :
    ∀ᶠ q in 𝓝[⋃ w, γ w '' Icc 0 1] γ z 0, q.1 = (γ z 0).1 := by
  rw [nhdsWithin_iUnion, eventually_iSup]
  intro w
  set T : Set ℝ := closure {t | (γ w t).1 ≠ (γ z 0).1} ∩ Icc 0 1 with hT
  have hTc : IsClosed (γ w '' T) :=
    ((isCompact_Icc.inter_left isClosed_closure).image (h.contDiff w).continuous).isClosed
  have hz : γ z 0 ∉ γ w '' T := by
    rintro ⟨t, ⟨htc, ht⟩, e⟩
    refine mem_closure_iff_frequently.1 htc ?_
    simp only [ne_eq]
    rcases ht.1.eq_or_lt with rfl | h0
    · exact (h.upright w).mono fun s hs => by simpa [← e] using hs
    rcases ht.2.eq_or_lt with rfl | h1
    · have ht : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 0) := by
        simpa using (continuous_const.sub continuous_id).tendsto (f := fun s : ℝ => 1 - s) 1
      filter_upwards [ht.eventually (h.upright (rev w))] with s hs
      simpa [h.rev_apply, ← e] using hs
    · rcases h.eq_or_eq w z t ⟨h0, h1⟩ 0 ⟨le_rfl, zero_le_one⟩ e with ⟨-, k⟩ | ⟨-, k⟩ <;> linarith
  filter_upwards [nhdsWithin_le_nhds (hTc.isOpen_compl.mem_nhds hz), self_mem_nhdsWithin]
  rintro _ hq ⟨t, ht, rfl⟩
  by_contra hne
  exact hq ⟨t, ⟨subset_closure hne, ht⟩, rfl⟩

/-- An arc which is upright at its ends runs on upright after a change outside the unit interval. -/
private theorem exists_upright {α : ℝ → ℝ × ℝ} (hα : ContDiff ℝ ∞ α)
    (h0 : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), (α t).1 = (α 0).1)
    (h1 : ∀ᶠ t in 𝓝[Icc 0 1] (1 : ℝ), (α t).1 = (α 1).1) :
    ∃ β : ℝ → ℝ × ℝ, ContDiff ℝ ∞ β ∧ EqOn β α (Icc 0 1) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (β t).1 = (β 0).1) ∧ ∀ᶠ t in 𝓝 (1 : ℝ), (β t).1 = (β 1).1 := by
  set x : ℝ → ℝ := fun t => (α (projIcc 0 1 zero_le_one t)).1 with hx
  have hxc : ∀ s ∈ Icc (0 : ℝ) 1, (∀ᶠ t in 𝓝[Icc 0 1] s, (α t).1 = (α s).1) →
      ∀ᶠ t in 𝓝 s, x t = x s := fun s hs h => by
    have hc : Continuous fun t : ℝ => (projIcc 0 1 zero_le_one t : ℝ) :=
      continuous_subtype_val.comp continuous_projIcc
    have ht := hc.tendsto s
    rw [projIcc_of_mem _ hs] at ht
    filter_upwards [(tendsto_nhdsWithin_iff.2
      ⟨ht, .of_forall fun t => (projIcc 0 1 zero_le_one t).2⟩).eventually h] with t ht
    simpa only [hx, projIcc_of_mem _ hs] using ht
  have hx0 := hxc 0 ⟨le_rfl, zero_le_one⟩ h0
  have hx1 := hxc 1 ⟨zero_le_one, le_rfl⟩ h1
  have heq : EqOn x (fun t => (α t).1) (Icc 0 1) := fun t ht => by simp [hx, projIcc_of_mem _ ht]
  have hxs : ContDiff ℝ ∞ x := contDiff_iff_contDiffAt.2 fun t => by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine (contDiffAt_const (c := x 0)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds ht] with s hs
      simp [hx, projIcc_of_le_left _ hs.le]
    · exact (contDiffAt_const (c := x 0)).congr_of_eventuallyEq hx0
    rcases lt_trichotomy t 1 with ht' | rfl | ht'
    · exact hα.fst.contDiffAt.congr_of_eventuallyEq
        (heq.eventuallyEq_of_mem (Icc_mem_nhds ht ht'))
    · exact (contDiffAt_const (c := x 1)).congr_of_eventuallyEq hx1
    · refine (contDiffAt_const (c := x 1)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht'] with s hs
      simp [hx, projIcc_of_right_le _ hs.le]
  exact ⟨fun t => (x t, (α t).2), hxs.prodMk hα.snd, fun t ht => Prod.ext (heq ht) rfl, hx0, hx1⟩

/-- A function which is least at the start of the unit interval goes up there. -/
private theorem pos_of_hasDerivAt {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, f 0 < f t) (h0 : d ≠ 0) : 0 < d := by
  refine lt_of_le_of_ne (ge_of_tendsto hf.tendsto_slope_zero_right ?_) h0.symm
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have := h t ht
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 ht.1.le) (by linarith)

/-- Smooth arcs with upright ends and circles with an upright piece make a web. -/
theorem hasWeb_of_isParametrisation {m n a c : ℕ} {arc : Fin a → ℝ → ℝ × ℝ}
    {circle : Fin c → ℝ → ℝ × ℝ} (h : IsParametrisation m n arc circle)
    (h₁ : ∀ p ∈ diagramBoundary m n, ∀ᶠ q in 𝓝[picture arc circle] p, q.1 = p.1)
    (h₂ : ∀ K ∈ circleComponents m n (picture arc circle),
      ∃ p ∈ K, ∀ᶠ q in 𝓝[picture arc circle] p, q.1 = p.1) :
    HasWeb (endPoints m) (endPoints n) 0 1 (picture arc circle) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hb : ∀ i, arc i 0 ∈ diagramBoundary m n ∧ arc i 1 ∈ diagramBoundary m n := fun i => by
    rw [← h.2.2.2.2.2]
    exact ⟨mem_iUnion.2 ⟨i, .inl rfl⟩, mem_iUnion.2 ⟨i, .inr rfl⟩⟩
  have harc : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, arc i s ∈ diagramBoundary m n →
      ∀ᶠ t in 𝓝[Icc 0 1] s, (arc i t).1 = (arc i s).1 := fun i s hs hD =>
    (tendsto_nhdsWithin_iff.2 ⟨((h.1 i).1.continuous.tendsto s).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t ht => .inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)⟩).eventually
      (h₁ _ hD)
  choose β hβ hβe hβ0 hβ1 using fun i => exists_upright (h.1 i).1 (harc i 0 h01 (hb i).1)
    (harc i 1 h11 (hb i).2)
  have hcirc : ∀ j, ∃ s, ∀ᶠ t in 𝓝 s, (circle j t).1 = (circle j s).1 := fun j => by
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := h₂ (range (circle j)) (by
      rw [h.circleComponents_picture]
      exact mem_range_self j)
    exact ⟨s, (tendsto_nhdsWithin_iff.2 ⟨(h.2.1 j).1.continuous.tendsto s,
      .of_forall fun t => .inr (mem_iUnion.2 ⟨j, t, rfl⟩)⟩).eventually hs⟩
  choose τ hτ using hcirc
  let δ : Fin a ⊕ Fin c → ℝ → ℝ × ℝ := Sum.elim β fun j t => circle j (τ j + t)
  have hδ : ∀ k, ContDiff ℝ ∞ (δ k) := Sum.rec hβ fun j =>
    (h.2.1 j).1.comp (contDiff_const.add contDiff_id)
  have hδ' : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, deriv (δ k) t ≠ 0 := by
    rintro (i | j) t ht
    · have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
      change deriv (β i) t ≠ 0
      rw [← ((hβ i).differentiable (by simp) t).derivWithin hu,
        derivWithin_congr (hβe i) (hβe i ht),
        ((h.1 i).1.differentiable (by simp) t).derivWithin hu]
      exact (h.1 i).2.1 t ht
    · change deriv (fun t => circle j (τ j + t)) t ≠ 0
      rw [deriv_comp_const_add]
      exact (h.2.1 j).2.2.1 _
  have hper : ∀ j t, δ (.inr j) (1 - t) = circle j (τ j - t) := fun j t => by
    rw [← (h.2.1 j).2.1 (τ j - t)]
    exact congrArg (circle j) (by ring)
  have hδ0 : ∀ k, ∀ᶠ t in 𝓝 (0 : ℝ), (δ k t).1 = (δ k 0).1 := by
    rintro (i | j)
    · exact hβ0 i
    · have : Tendsto (fun t => τ j + t) (𝓝 0) (𝓝 (τ j)) := by
        simpa using (continuous_const.add continuous_id).tendsto (f := fun t => τ j + t) 0
      filter_upwards [this.eventually (hτ j)] with t ht
      simpa [δ] using ht
  have hδ1 : ∀ k, ∀ᶠ t in 𝓝 (0 : ℝ), (δ k (1 - t)).1 = (δ k 1).1 := by
    rintro (i | j)
    · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 0) (𝓝 1) := by
        simpa using (continuous_const.sub continuous_id).tendsto (f := fun t : ℝ => 1 - t) 0
      exact this.eventually (hβ1 i)
    · have : Tendsto (fun t => τ j - t) (𝓝 0) (𝓝 (τ j)) := by
        simpa using (continuous_const.sub continuous_id).tendsto (f := fun t => τ j - t) 0
      filter_upwards [this.eventually (hτ j)] with t ht
      rw [hper, ht, ← sub_zero (τ j), ← hper, sub_zero]
  have hmeet : ∀ k k', ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, δ k s = δ k' t →
      k' = k ∧ t = s := by
    rintro (i | j) (i' | j') s hs t ht e
    · obtain ⟨rfl, rfl⟩ := h.2.2.1 i i' s (Ioo_subset_Icc_self hs) t ht
        ((hβe i (Ioo_subset_Icc_self hs)).symm.trans (e.trans (hβe i' ht)))
      exact ⟨rfl, rfl⟩
    · exact absurd ((hβe i (Ioo_subset_Icc_self hs)).symm.trans e)
        (h.2.2.2.2.1 i j' s (Ioo_subset_Icc_self hs) _)
    · exact absurd ((hβe i' ht).symm.trans e.symm) (h.2.2.2.2.1 i' j t ht _)
    · obtain ⟨rfl, k, hk⟩ := h.2.2.2.1 j j' _ _ e
      have hk' : (k : ℝ) = t - s := by linarith
      have k1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [ht.2, hs.1])
      have k2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith [ht.1, hs.2])
      obtain rfl : k = 0 := by omega
      exact ⟨rfl, by push_cast at hk'; linarith⟩
  have hin : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, (δ k t).2 ∈ Ioo (0 : ℝ) 1 := by
    rintro (i | j) t ht
    · rw [show δ (.inl i) t = arc i t from hβe i (Ioo_subset_Icc_self ht)]
      exact ((h.1 i).2.2 t ht).2
    · exact ((h.2.1 j).2.2.2 _).2
  let γ : (Fin a ⊕ Fin c) × Bool → ℝ → ℝ × ℝ := fun z t => δ z.1 (if z.2 then t else 1 - t)
  let μ : (Fin a ⊕ Fin c) × Bool → (Fin a ⊕ Fin c) × Bool :=
    fun z => (z.1, if z.1.isLeft then z.2 else !z.2)
  have hup : ∀ z, ∀ᶠ t in 𝓝 (0 : ℝ), (γ z t).1 = (γ z 0).1 := by
    rintro ⟨k, _ | _⟩
    · simpa [γ] using hδ1 k
    · exact hδ0 k
  have hγ : ∀ z, ContDiff ℝ ∞ (γ z) := fun z => (hδ z.1).comp (by split_ifs <;> fun_prop)
  have hγ' : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ z) t ≠ 0 := by
    rintro ⟨k, _ | _⟩ t ht
    · change deriv (fun t => δ k (1 - t)) t ≠ 0
      rw [deriv_comp_const_sub]
      exact neg_ne_zero.2 (hδ' k _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · exact hδ' k t ht
  have hslope : ∀ z, startSlope (γ z) ≠ 0 := fun z =>
    startSlope_ne_zero ((hγ z).differentiable (by simp) 0) (hup z) (hγ' z 0 h01)
  have hγa : ∀ i b, γ (.inl i, b) 0 = arc i (if b then 0 else 1) := by
    rintro i (_ | _)
    · simpa [γ, δ] using hβe i h11
    · exact hβe i h01
  have hγc : ∀ j b t, γ (.inr j, b) t = circle j (τ j + if b then t else -t) := by
    rintro j (_ | _) t
    · exact hper j t
    · rfl
  have hγi : ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1, (γ z t).2 ∈ Ioo (0 : ℝ) 1 := fun z t ht =>
    hin z.1 _ (by split_ifs; exacts [ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩])
  have hends : ∀ p ∈ diagramBoundary m n, ∃ b i, γ (.inl i, b) 0 = p := fun p hp => by
    rw [← h.2.2.2.2.2] at hp
    obtain ⟨i, rfl | rfl⟩ := mem_iUnion.1 hp
    exacts [⟨true, i, hγa i true⟩, ⟨false, i, hγa i false⟩]
  refine ⟨_, inferInstance, γ, fun z => (z.1, !z.2), μ, ?_, ?_⟩
  · refine
      { contDiff := hγ, immersed := hγ', upright := hup, inner := hγi
        rev_ne := fun z e => by simpa using congrArg Prod.snd e
        rev_rev := fun z => by simp
        rev_apply := fun ⟨k, b⟩ t => by cases b <;> simp [γ]
        mate_mate := by rintro ⟨i | j, b⟩ <;> simp [μ]
        mate_apply := ?_, turn := ?_, start_eq := ?_, eq_or_eq := ?_, start_inner := ?_, free := ?_
        bottom := ?_, top := ?_, crossing := ?_ }
    · rintro ⟨i | j, b⟩
      · rfl
      · simp [μ, hγc]
    · rintro ⟨i | j, b⟩ hz
      · exact absurd rfl hz
      · have : ∀ b, startSlope (γ (.inr j, !b)) = -startSlope (γ (.inr j, b)) := fun b => by
          have : (fun t => (γ (.inr j, !b) t).2) = fun t => (γ (.inr j, b) (-t)).2 :=
            funext fun t => by cases b <;> simp [hγc]
          rw [startSlope, this, deriv_comp_neg (f := fun t => (γ (.inr j, b) t).2), neg_zero]
          rfl
        change startSlope (γ (.inr j, b)) * startSlope (γ (.inr j, !b)) < 0
        rw [this, mul_neg, neg_lt_zero]
        exact mul_self_pos.2 (hslope _)
    · rintro ⟨i | j, b⟩ ⟨i' | j', b'⟩ e
      · rw [hγa, hγa] at e
        obtain ⟨rfl, e'⟩ := h.2.2.1 i i' _ (by split_ifs <;> simp) _ (by split_ifs <;> simp) e
        cases b <;> cases b' <;> simp at e' ⊢
      · rw [hγa, hγc] at e
        exact absurd e (h.2.2.2.2.1 i j' _ (by split_ifs <;> simp) _)
      · rw [hγa, hγc] at e
        exact absurd e.symm (h.2.2.2.2.1 i' j _ (by split_ifs <;> simp) _)
      · rw [hγc, hγc] at e
        obtain ⟨rfl, -⟩ := h.2.2.2.1 j j' _ _ e
        cases b <;> cases b' <;> simp [μ]
    · rintro ⟨k, b⟩ ⟨k', b'⟩ s hs t ht e
      obtain ⟨rfl, e'⟩ := hmeet k k' _
        (by split_ifs; exacts [hs, ⟨by linarith [hs.2], by linarith [hs.1]⟩]) _
        (by split_ifs; exacts [ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]) e
      cases b <;> cases b' <;> simp at e' ⊢ <;> linarith
    · rintro ⟨i | j, b⟩ hz
      · exact absurd rfl hz
      · rw [hγc]
        exact ((h.2.1 j).2.2.2 _).2
    · rintro ⟨i | j, b⟩ hz
      · have hD : γ (.inl i, b) 0 ∈ diagramBoundary m n := by
          rw [hγa]
          split_ifs
          exacts [(hb i).1, (hb i).2]
        have hd := ((hγ (.inl i, b)).snd.differentiable (by simp) 0).hasDerivAt
        refine hD.imp (fun k => ⟨k.1, k.2, pos_of_hasDerivAt hd (fun t ht => ?_) (hslope _)⟩)
          fun k => ⟨k.1, k.2, neg_pos.1 (pos_of_hasDerivAt hd.neg (fun t ht => ?_)
            (neg_ne_zero.2 (hslope _)))⟩
        · rw [show (γ (.inl i, b) 0).2 = 0 from k.2]
          exact (hγi _ t ht).1
        · simp only [Pi.neg_apply, neg_lt_neg_iff, show (γ (.inl i, b) 0).2 = 1 from k.2]
          exact (hγi _ t ht).2
      · exact absurd (congrArg Prod.snd hz) (by simp [μ])
    · intro u hu
      obtain ⟨b, i, e⟩ := hends (u, 0) (.inl ⟨hu, rfl⟩)
      exact ⟨(.inl i, b), rfl, e⟩
    · intro u hu
      obtain ⟨b, i, e⟩ := hends (u, 1) (.inr ⟨hu, rfl⟩)
      exact ⟨(.inl i, b), rfl, e⟩
    · intro z t ht e
      have := ((show MapsTo (fun t => (γ z t).2) (Ioo 0 1) (Icc 0 1) from fun t ht =>
        Ioo_subset_Icc_self (hγi z t ht)).closure (hγ z).continuous.snd)
      rw [closure_Ioo zero_ne_one, closure_Icc] at this
      rw [abs_of_nonneg (this ht).1] at e
      linarith [(this ht).2, show (γ z t).2 = 24 from e]
  · refine subset_antisymm (iUnion_subset fun z => ?_) (union_subset (iUnion_subset fun i => ?_)
      (iUnion_subset fun j => ?_))
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨i | j, b⟩ := z
      · have hs : (if b then t else 1 - t) ∈ Icc (0 : ℝ) 1 := by
          split_ifs
          exacts [ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]
        exact .inl (mem_iUnion.2 ⟨i, _, hs, (hβe i hs).symm⟩)
      · rw [hγc]
        exact .inr (mem_iUnion.2 ⟨j, _, rfl⟩)
    · rintro _ ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨(.inl i, true), t, ht, hβe i ht⟩
    · rintro _ ⟨s, rfl⟩
      refine mem_iUnion.2 ⟨(.inr j, true), Int.fract (s - τ j),
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      rw [hγc, ← (h.2.1 j).2.1.sub_zsmul_eq ⌊s - τ j⌋ (x := s), if_pos rfl, zsmul_one, Int.fract]
      exact congrArg (circle j) (by ring)

/-- A diagram lies over the interior of the unit interval. -/
theorem fst_mem_Ioo {m n : ℕ} {C : Set (ℝ × ℝ)} (hC : IsEmbeddedDiagram m n C) :
    ∀ p ∈ C, p.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨a, c, arc, circle, h, rfl⟩ := hC
  have hD : ∀ p ∈ diagramBoundary m n, p.1 ∈ Ioo (0 : ℝ) 1 := by
    have : ∀ (k : ℕ) (j : Fin k), ((j : ℝ) + 1) / (k + 1) ∈ Ioo (0 : ℝ) 1 := fun k j =>
      ⟨by positivity, (div_lt_one (by positivity)).2 (by exact_mod_cast Nat.succ_lt_succ j.2)⟩
    rintro ⟨x, y⟩ (⟨⟨j, rfl⟩, -⟩ | ⟨⟨j, rfl⟩, -⟩)
    exacts [this m j, this n j]
  rintro _ (hp | hp)
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    have hb := h.2.2.2.2.2 ▸ subset_iUnion (fun i => ({arc i 0, arc i 1} : Set (ℝ × ℝ))) i
    rcases ht.1.eq_or_lt with rfl | t0
    · exact hD _ (hb (.inl rfl))
    rcases ht.2.eq_or_lt with rfl | t1
    · exact hD _ (hb (.inr rfl))
    · exact ((h.1 i).2.2 t ⟨t0, t1⟩).1
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact ((h.2.1 j).2.2.2 t).1

/-- **Webs are official diagrams.**  For the unit square as the strip and the chosen points of its
edges as the free ends, a set over the interior of the unit interval is filled by a web exactly if
it is an official diagram, a compact smooth 1-manifold with these points as its boundary, which is
upright near every boundary point and near some point of each of its circles. -/
theorem hasWeb_iff {m n : ℕ} {C : Set (ℝ × ℝ)} :
    HasWeb (endPoints m) (endPoints n) 0 1 C ∧ (∀ p ∈ C, p.1 ∈ Ioo (0 : ℝ) 1) ↔
      IsEmbeddedDiagram m n C ∧ (∀ p ∈ diagramBoundary m n, ∀ᶠ q in 𝓝[C] p, q.1 = p.1) ∧
        ∀ K ∈ circleComponents m n C, ∃ p ∈ K, ∀ᶠ q in 𝓝[C] p, q.1 = p.1 := by
  constructor
  · rintro ⟨hw, hC⟩
    refine ⟨isEmbeddedDiagram_of_hasWeb hw hC, ?_⟩
    obtain ⟨Z, fZ, γ, r, μ, h, rfl⟩ := hw
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ (⟨hx, rfl : y = 0⟩ | ⟨hx, rfl : y = 1⟩)
      · obtain ⟨z, -, e⟩ := h.bottom x hx
        exact e ▸ eventually_fst_eq_of_isWeb h z
      · obtain ⟨z, -, e⟩ := h.top x hx
        exact e ▸ eventually_fst_eq_of_isWeb h z
    · rintro _ ⟨⟨x, hx, rfl⟩, -⟩
      obtain ⟨z, hz⟩ := mem_iUnion.1 hx
      exact ⟨γ z 0, (isPreconnected_Icc.image _
        (h.contDiff z).continuous.continuousOn).subset_connectedComponentIn hz
        (subset_iUnion (fun z => γ z '' Icc 0 1) z) ⟨0, by simp, rfl⟩,
        eventually_fst_eq_of_isWeb h z⟩
  · rintro ⟨hC, h₁, h₂⟩
    refine ⟨?_, fst_mem_Ioo hC⟩
    obtain ⟨a, c, arc, circle, h, rfl⟩ := hC
    exact hasWeb_of_isParametrisation h h₁ h₂

end Published2.Links.TemperleyLieb
