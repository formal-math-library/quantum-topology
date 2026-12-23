/-
Lemmas only: multi-periodic domains that vanish outside a closed set.
-/
import Canon.Lemmas.FloerAnalysis.ISO.LocalLift
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Mathlib.Topology.Perfect

/-!
# Domains inside small regions

Let a closed set contain no circle of any family but one.  A multi-periodic domain that is zero
outside it has no jump across any circle of the other families, as the jump is constant along a
circle, so it is constant on the components of the complement of the remaining family, each of
which holds a basepoint: it is zero.

## Main results

* `FloerTheory.TriangleLevels.eq_zero_of_eqOn_zero_off`: such a domain is zero.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold

noncomputable section

namespace FloerTheory.TriangleLevels

variable {N : ℕ} {D : MultiDiagram N}

/-- Two families such that a point lies on no other. -/
private theorem exists_pair (D : MultiDiagram N) (p : D.Surface) :
    ∃ a b, a ≠ b ∧ ∀ l, l ≠ a → l ≠ b → p ∉ familySet D.curve l := by
  have hne : ∀ a : Fin N, ∃ b, a ≠ b := fun a =>
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 D.two_le
    (exists_ne a).imp fun _ => Ne.symm
  by_cases h : ∃ a, p ∈ familySet D.curve a
  · obtain ⟨a, ha⟩ := h
    by_cases h' : ∃ b, a ≠ b ∧ p ∈ familySet D.curve b
    · obtain ⟨b, hab, hb⟩ := h'
      refine ⟨a, b, hab, fun l hla hlb hl => ?_⟩
      obtain ⟨ka, hka⟩ := mem_iUnion.1 ha
      obtain ⟨kb, hkb⟩ := mem_iUnion.1 hb
      obtain ⟨kl, hkl⟩ := mem_iUnion.1 hl
      exact (D.no_triple_point a b l hab hlb.symm hla.symm ka kb kl).le ⟨⟨hka, hkb⟩, hkl⟩
    · obtain ⟨b, hb⟩ := hne a
      exact ⟨a, b, hb, fun l hla _ hl => h' ⟨l, hla.symm, hl⟩⟩
  · obtain ⟨b, hb⟩ := hne ⟨0, lt_of_lt_of_le two_pos D.two_le⟩
    exact ⟨_, b, hb, fun l _ _ hl => h ⟨l, hl⟩⟩

/-- An open set that meets a circle meets it off the other families. -/
private theorem exists_mem_off (D : MultiDiagram N) {l : Fin N} {c : Fin D.d} {V : Set D.Surface}
    (hV : IsOpen V) {y : D.Surface} (hy : y ∈ range (D.curve l c)) (hyV : y ∈ V) :
    ∃ z ∈ range (D.curve l c), z ∈ V ∧ ∀ l', l' ≠ l → z ∉ familySet D.curve l' := by
  obtain ⟨t, rfl⟩ := hy
  have hinj := (D.isCurveFamily_curve l).injective c
  set X : Set Circle := D.curve l c ⁻¹' ⋃ l' ∈ {l' | l' ≠ l}, familySet D.curve l'
  have hfin : X.Finite := by
    refine ((Set.toFinite _).biUnion fun l' (hl' : l' ≠ l) =>
      (D.finite_inter hl'.symm).preimage hinj.injOn).subset fun s hs => ?_
    obtain ⟨l', hl', hs'⟩ := mem_iUnion₂.1 hs
    exact mem_iUnion₂.2 ⟨l', hl', mem_iUnion.2 ⟨c, mem_range_self s⟩, hs'⟩
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : Nontrivial Circle := ⟨⟨1, Circle.exp Real.pi, fun h => by
    have := congrArg Subtype.val h; norm_num at this⟩⟩
  obtain ⟨s, hsV, hsX⟩ := (dense_univ.sdiff_finite hfin).inter_open_nonempty _
    (hV.preimage ((D.isCurveFamily_curve l).continuous c)) ⟨t, hyV⟩
  exact ⟨_, mem_range_self s, hsV, fun l' hl' h => hsX.2 (mem_iUnion₂.2 ⟨l', hl', h⟩)⟩

/-- **Domains inside small regions.**  A multi-periodic domain that is zero off a closed set which
contains no circle of the families other than `i` is zero. -/
theorem eq_zero_of_eqOn_zero_off {φ : D.Surface → ℤ} (hφ : D.IsMultiPeriodicDomain φ)
    {K : Set D.Surface} (hK : IsClosed K) (i : Fin N)
    (hexit : ∀ l, l ≠ i → ∀ c, ¬ range (D.curve l c) ⊆ K)
    (hzero : ∀ q ∉ ⋃ a, familySet D.curve a, q ∉ K → φ q = 0)
    {q : D.Surface} (hq : q ∉ ⋃ a, familySet D.curve a) : φ q = 0 := by
  classical
  choose F hF using fun l : Fin N =>
    exists_cutFamily_of_circles (D.curve_isSmoothEmbedding l) (D.curve_disjoint l)
  have hU : ∀ l, (F l).union = familySet D.curve l := fun l => iUnion_congr (hF l)
  set O : Set D.Surface := (⋃ a, familySet D.curve a)ᶜ with hO
  have hOd : Dense O := D.dense_compl_curves
  have hclosed := isClosed_familySet D.isCurveFamily_curve
  -- near every point the domain and a combination of all the cut functions is continuous
  have hloc : ∀ p, ∃ (W : Set D.Surface) (n : Fin N → Fin D.d → ℤ) (E : D.Surface → ℝ),
      IsOpen W ∧ p ∈ W ∧ ContinuousOn E W ∧
        ∀ x ∈ W, x ∈ O → (φ x : ℝ) + ∑ l, (F l).combo (n l) x = E x := by
    intro p
    obtain ⟨a, b, hab, hp⟩ := exists_pair D p
    obtain ⟨U, hU', hpU, f, g, hf, hg, hfg⟩ := hφ.isSplit a p
    set C : Set D.Surface := ⋃ l ∈ {l | l ≠ a ∧ l ≠ b}, familySet D.curve l
    have hC : IsOpen (U \ C) :=
      hU'.sdiff ((Set.toFinite _).isClosed_biUnion fun l _ => hclosed l)
    have hpC : p ∈ U \ C := ⟨hpU, fun h => by
      obtain ⟨l, ⟨hla, hlb⟩, hl⟩ := mem_iUnion₂.1 h
      exact hp l hla hlb hl⟩
    obtain ⟨W, n, E, hW, hpW, hWU, hE, h⟩ := (F a).exists_localLift hC (f := f)
      (hf.mono fun x hx => ⟨hx.1.1, fun h => hx.2 (by rw [hU]; exact h)⟩) hpC
    obtain ⟨W', m, E', hW', hpW', -, hE', h'⟩ := (F b).exists_localLift hC (f := g)
      (hg.mono fun x hx => ⟨hx.1.1, fun h => by
        obtain ⟨l, hla, hl⟩ := mem_iUnion₂.1 h
        rcases eq_or_ne l b with rfl | hlb
        · exact hx.2 (by rw [hU]; exact hl)
        · exact hx.1.2 (mem_iUnion₂.2 ⟨l, ⟨hla, hlb⟩, hl⟩)⟩) hpC
    refine ⟨W ∩ W', Function.update (Function.update 0 a n) b m, fun x => E x + E' x,
      hW.inter hW', ⟨hpW, hpW'⟩, (hE.mono inter_subset_left).add (hE'.mono inter_subset_right),
      fun x hx hxO => ?_⟩
    have hxl : ∀ l, x ∉ (F l).union := fun l h => hxO (mem_iUnion.2 ⟨l, by rwa [← hU]⟩)
    have e : φ x = f x + g x := hfg x ⟨(hWU hx.1).1, fun h => by
      rcases h with h | h
      · exact hxO (mem_iUnion.2 ⟨a, h⟩)
      · obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 h
        exact hxO (mem_iUnion.2 ⟨l, hl⟩)⟩
    show _ = E x + E' x
    rw [Finset.sum_eq_add a b hab (fun l _ hl => by
      simp [Function.update_of_ne hl.1, Function.update_of_ne hl.2])
      (by simp) (by simp), e, Function.update_self, Function.update_of_ne hab,
      Function.update_self, ← h x hx.1 (hxl a), ← h' x hx.2 (hxl b)]
    push_cast
    ring
  choose W n E hW hmem hE h using hloc
  -- two local combinations agree at a point of a circle off the other families
  have hco : ∀ p p' l c, ∀ z ∈ range (D.curve l c), z ∈ W p → z ∈ W p' →
      (∀ l', l' ≠ l → z ∉ familySet D.curve l') → n p l c = n p' l c := by
    intro p p' l c z hz hzW hzW' hzoff
    have hc : ContinuousAt (fun x => E p x - E p' x -
        ∑ l' ∈ Finset.univ.erase l, (F l').combo (n p l' - n p' l') x) z := by
      refine (((hE p).continuousAt ((hW p).mem_nhds hzW)).sub
        ((hE p').continuousAt ((hW p').mem_nhds hzW'))).sub
          (tendsto_finsetSum _ fun l' hl' => (F l').continuousAt_combo_of_notMem _ ?_)
      rw [hU]
      exact hzoff l' (Finset.ne_of_mem_erase hl')
    have hK' : IsClosed (⋃ l' ∈ {l' | l' ≠ l}, familySet D.curve l') :=
      (Set.toFinite _).isClosed_biUnion fun l' _ => hclosed l'
    refine sub_eq_zero.1 ((F l).eq_zero_of_tendsto_combo (n p l - n p' l)
      (show z ∈ (F l).curve c by rwa [hF l c]) hK'
      (fun h => by obtain ⟨l', hl', hz'⟩ := mem_iUnion₂.1 h; exact hzoff l' hl' hz')
      ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (((hW p).inter (hW p')).mem_nhds ⟨hzW, hzW'⟩)] with x hx hxW
    have hxO : x ∈ O := fun hx' => by
      obtain ⟨l', hl'⟩ := mem_iUnion.1 hx'
      rcases eq_or_ne l' l with rfl | hne
      · exact hx (Or.inl (by rwa [hU]))
      · exact hx (Or.inr (mem_iUnion₂.2 ⟨l', hne, hl'⟩))
    have e₁ := h p x hxW.1 hxO
    have e₂ := h p' x hxW.2 hxO
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at e₁ e₂
    simp only [(F _).combo_sub, Finset.sum_sub_distrib]
    linarith
  -- so along each circle they are constant, and zero where it leaves the closed set
  have hn : ∀ l, l ≠ i → ∀ c, ∀ p ∈ range (D.curve l c), n p l c = 0 := by
    intro l hl c p hp
    obtain ⟨r, hr, hrK⟩ := not_subset.1 (hexit l hl c)
    have hconst : n p l c = n r l c := by
      refine (isPreconnected_range ((D.isCurveFamily_curve l).continuous c)).constant
        (f := fun z => n z l c) (fun z _ => ?_) hp hr
      refine (continuousWithinAt_const (b := n z l c)).congr_of_eventuallyEq ?_ rfl
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hW z).mem_nhds (hmem z))]
        with y hy hyW
      obtain ⟨s, hs, ⟨hsy, hsz⟩, hsoff⟩ :=
        exists_mem_off D ((hW y).inter (hW z)) hy ⟨hmem y, hyW⟩
      exact hco y z l c s hs hsy hsz hsoff
    obtain ⟨z, hz, ⟨hzW, hzK⟩, hzoff⟩ :=
      exists_mem_off D ((hW r).inter hK.isOpen_compl) hr ⟨hmem r, hrK⟩
    have hK' : IsClosed (K ∪ ⋃ l' ∈ {l' | l' ≠ l}, familySet D.curve l') :=
      hK.union ((Set.toFinite _).isClosed_biUnion fun l' _ => hclosed l')
    have hc : ContinuousAt (fun x => E r x -
        ∑ l' ∈ Finset.univ.erase l, (F l').combo (n r l') x) z := by
      refine ((hE r).continuousAt ((hW r).mem_nhds hzW)).sub
        (tendsto_finsetSum _ fun l' hl' => (F l').continuousAt_combo_of_notMem _ ?_)
      rw [hU]
      exact hzoff l' (Finset.ne_of_mem_erase hl')
    refine hconst.trans ((F l).eq_zero_of_tendsto_combo (n r l)
      (show z ∈ (F l).curve c by rwa [hF l c]) hK' (fun h => h.elim hzK fun h => by
        obtain ⟨l', hl', hz'⟩ := mem_iUnion₂.1 h; exact hzoff l' hl' hz')
      ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hW r).mem_nhds hzW)] with x hx hxW
    have hxO : x ∈ O := fun hx' => by
      obtain ⟨l', hl'⟩ := mem_iUnion.1 hx'
      rcases eq_or_ne l' l with rfl | hne
      · exact hx (Or.inl (by rwa [hU]))
      · exact hx (Or.inr (Or.inr (mem_iUnion₂.2 ⟨l', hne, hl'⟩)))
    have e := h r x hxW hxO
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      hzero x hxO fun hxK => hx (Or.inr (Or.inl hxK))] at e
    push_cast at e
    linarith
  -- so the domain is locally constant off the remaining family
  have hval : ∀ p ∉ familySet D.curve i, ∃ (v : ℤ) (V : Set D.Surface), IsOpen V ∧ p ∈ V ∧
      ∀ x ∈ V, x ∈ O → φ x = v := by
    intro p hp
    set G : D.Surface → ℝ := fun x => E p x - ∑ l, (F l).combo (n p l) x with hG
    have hc : ContinuousAt G p :=
      ((hE p).continuousAt ((hW p).mem_nhds (hmem p))).sub (tendsto_finsetSum _ fun l _ =>
        (F l).continuousAt_combo _ fun c hc => hn l (fun hl => hp (by
          rw [← hU]; exact (F i).mem_union.2 (hl ▸ ⟨c, hc⟩))) c p (by rwa [hF l c] at hc))
    obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 ((hc.eventually_mem
      (Metric.ball_mem_nhds (G p) (show (0 : ℝ) < 1 / 3 by norm_num))).and
        ((hW p).eventually_mem (hmem p)))
    obtain ⟨z, hzV, hzO⟩ := hOd.inter_open_nonempty V hVo ⟨p, hpV⟩
    have hφG : ∀ x ∈ V, x ∈ O → (φ x : ℝ) = G x := fun x hx hxO => by
      have := h p x (hV x hx).2 hxO
      simp only [hG]
      linarith
    refine ⟨φ z, V, hVo, hpV, fun x hx hxO => Int.eq_of_sub_eq_zero (Int.abs_lt_one_iff.1 ?_)⟩
    have h₁ := abs_lt.1 (Real.dist_eq _ _ ▸ Metric.mem_ball.1 (hV x hx).1)
    have h₂ := abs_lt.1 (Real.dist_eq _ _ ▸ Metric.mem_ball.1 (hV z hzV).1)
    rw [← Int.cast_lt (R := ℝ), Int.cast_abs, abs_lt]
    push_cast
    rw [hφG x hx hxO, hφG z hzV hzO]
    constructor <;> linarith
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hqi : q ∉ familySet D.curve i := fun hm => hq (mem_iUnion.2 ⟨i, hm⟩)
  obtain ⟨m, hm, -⟩ := D.component i q hqi
  choose! v V hVo hpV hv using hval
  have hv' : ∀ x ∈ O, v x = φ x := fun x hx =>
    (hv x (fun hm => hx (mem_iUnion.2 ⟨i, hm⟩)) x (hpV x fun hm => hx (mem_iUnion.2 ⟨i, hm⟩))
      hx).symm
  have hsub := connectedComponentIn_subset (familySet D.curve i)ᶜ q
  have hcv : ContinuousOn v (connectedComponentIn (familySet D.curve i)ᶜ q) := fun x hx => by
    refine (continuousWithinAt_const (b := v x)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hVo x (hsub hx)).mem_nhds (hpV x (hsub hx)))] with y hy hyV
    obtain ⟨z, ⟨hz₁, hz₂⟩, hzO⟩ := hOd.inter_open_nonempty _
      ((hVo x (hsub hx)).inter (hVo y (hsub hy))) ⟨y, hyV, hpV y (hsub hy)⟩
    exact (hv y (hsub hy) z hz₂ hzO).symm.trans (hv x (hsub hx) z hz₁ hzO)
  rw [← hv' q hq,
    isPreconnected_connectedComponentIn.constant hcv (mem_connectedComponentIn hqi) hm,
    hv' _ (D.w_notMem_familySet m)]
  exact (hφ i).2.1 _ (mem_range_self m)

end FloerTheory.TriangleLevels

end
