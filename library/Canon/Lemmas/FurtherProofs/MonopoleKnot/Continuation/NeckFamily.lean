/-
Families of monopole equations with weights on one neck.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Equations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.HasNecks

/-!
# Families with weights on one neck

The perturbation of the slices of a neck of finite length acts with a weight for each time.  If the
weight and the metric depend on a parameter, the equations are a family over the given ends.  The
metric may change between the parts of the neck where the perturbation acts.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.withWeight`: the perturbation of a neck with a
  weight of compact support.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.family`: the family with the perturbations of the
  ends and some others.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.isForm_term`: one-forms of the slices are self-dual
  forms.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks.of_isPerturbation`: other perturbations
  on the necks of a family.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_family`: families with weights on one neck.
-/

open scoped Manifold ContDiff Topology
open Set MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

/-- Two intervals around a compact part of an open interval. -/
private theorem exists_closedBall_subset {B U : Set ℝ} (hB : IsCompact B) (hne : B.Nonempty)
    (hU : IsOpen U) (hc : U.OrdConnected) (hBU : B ⊆ U) : ∃ x r r', 0 < r ∧ r < r' ∧
      B ⊆ Metric.closedBall x r ∧ Metric.closedBall x r' ⊆ U := by
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), sInf B - δ ∈ U ∧ sSup B + δ ∈ U :=
    ((continuous_const.sub continuous_id).continuousAt.eventually_mem
      (by simpa using hU.mem_nhds (hBU (hB.sInf_mem hne)))).and
        ((continuous_const.add continuous_id).continuousAt.eventually_mem
          (by simpa using hU.mem_nhds (hBU (hB.sSup_mem hne))))
  obtain ⟨δ, ⟨h2, h3⟩, hδ : 0 < δ⟩ :=
    ((h1.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  have h4 : sInf B ≤ sSup B := csInf_le hB.bddBelow (hB.sSup_mem hne)
  refine ⟨(sInf B + sSup B) / 2, (sSup B - sInf B) / 2 + δ / 2, (sSup B - sInf B) / 2 + δ,
    by linarith, by linarith, fun x hx => ?_, ?_⟩
  · have h5 := csInf_le hB.bddBelow hx
    have h6 := le_csSup hB.bddAbove hx
    rw [Real.closedBall_eq_Icc]
    constructor <;> linarith
  · rw [Real.closedBall_eq_Icc]
    convert hc.out h2 h3 using 2 <;> ring

/-- Bumps on disjoint intervals whose sum is one on a compact set. -/
private theorem exists_bumps {A V : Set ℝ} (hA : IsCompact A) (hV : IsOpen V) (hAV : A ⊆ V) :
    ∃ (ι : Type) (_ : Fintype ι) (φ : ι → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (φ i)) ∧
      (∀ i, HasCompactSupport (φ i)) ∧ (∀ i, tsupport (φ i) ⊆ V) ∧
      (∀ i, (tsupport (φ i)).OrdConnected) ∧
      Pairwise (Function.onFun Disjoint fun i => tsupport (φ i)) ∧ ∀ t ∈ A, ∑ i, φ i t = 1 := by
  obtain ⟨b, hbA, hb, hAb⟩ := hA.elim_finite_subcover_image (b := A)
    (c := connectedComponentIn V) (fun a _ => hV.connectedComponentIn)
    fun a ha => mem_biUnion ha (mem_connectedComponentIn (hAV ha))
  have hdis {a a' t : ℝ} (h : t ∈ connectedComponentIn V a) (h' : t ∈ connectedComponentIn V a') :
      connectedComponentIn V a = connectedComponentIn V a' :=
    (connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm
  have h1 (i : connectedComponentIn V '' b) : ∃ x r r', 0 < r ∧ r < r' ∧
      A ∩ i ⊆ Metric.closedBall x r ∧ Metric.closedBall x r' ⊆ i := by
    obtain ⟨_, a, ha, rfl⟩ := i
    refine exists_closedBall_subset ?_ ⟨a, hbA ha, mem_connectedComponentIn (hAV (hbA ha))⟩
      hV.connectedComponentIn isPreconnected_connectedComponentIn.ordConnected inter_subset_right
    convert hA.diff (isOpen_biUnion fun a' (_ : a' ∈ V \ connectedComponentIn V a) =>
      hV.connectedComponentIn (x := a')) using 1
    ext t
    refine and_congr_right fun ht => ⟨fun h2 h3 => ?_, fun h2 => ?_⟩
    · obtain ⟨a', ha', h3⟩ := mem_iUnion₂.1 h3
      exact ha'.2 (hdis h3 h2 ▸ mem_connectedComponentIn ha'.1)
    · by_contra h3
      exact h2 (mem_biUnion (show t ∈ V \ connectedComponentIn V a from ⟨hAV ht, h3⟩)
        (mem_connectedComponentIn (hAV ht)))
  choose x r r' hr hrr' hxr hxr' using h1
  let _ := (hb.image (connectedComponentIn V)).fintype
  let φ (i : connectedComponentIn V '' b) : ContDiffBump (x i) := ⟨r i, r' i, hr i, hrr' i⟩
  have h2 (i) : tsupport (φ i) ⊆ i := (φ i).tsupport_eq.trans_subset (hxr' i)
  have h3 {i i' : connectedComponentIn V '' b} {t : ℝ} (h : t ∈ i.1) (h' : t ∈ i'.1) : i = i' := by
    obtain ⟨_, a, ha, rfl⟩ := i
    obtain ⟨_, a', ha', rfl⟩ := i'
    exact Subtype.ext (hdis h h')
  refine ⟨_, inferInstance, fun i => φ i, fun i => (φ i).contDiff,
    fun i => (φ i).hasCompactSupport, fun i => (h2 i).trans ?_, fun i => ?_, fun i i' hi => ?_,
    fun t ht => ?_⟩
  · obtain ⟨_, a, ha, rfl⟩ := i
    exact connectedComponentIn_subset V a
  · rw [(φ i).tsupport_eq, Real.closedBall_eq_Icc]
    exact ordConnected_Icc
  · exact disjoint_left.2 fun t ht ht' => hi (h3 (h2 i ht) (h2 i' ht'))
  · obtain ⟨a, ha, hta⟩ := mem_iUnion₂.1 (hAb ht)
    rw [Finset.sum_eq_single ⟨_, mem_image_of_mem _ ha⟩ (fun i _ hi => ?_)
      fun h => absurd (Finset.mem_univ _) h]
    · exact (φ _).one_of_mem_closedBall (hxr _ ⟨ht, hta⟩)
    · exact image_eq_zero_of_notMem_tsupport fun h => hi (h3 (h2 i h) hta)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-- **Other perturbations on the necks** of a family, which act where those of the family do. -/
theorem Family.HasNecks.of_isPerturbation {P P' : S.Family Λ} (h : P.HasNecks W)
    (h' : P'.IsCylindrical W) (hG : P'.metric = P.metric)
    (hP : ∀ l m, P'.coefficient m l = 0 ∨ ∃ m', P.coefficient m' l ≠ 0 ∧
      (P.neckTerm m').toNeck.IsPerturbation (P'.neckTerm m).toNeck ∧
        (P'.neckTerm m).support ⊆ (P.neckTerm m').support) : P'.HasNecks W where
  toIsCylindrical := h'
  exists_isNeckSystem l := by
    obtain ⟨ι, t, O, J, hO⟩ := h.exists_isNeckSystem l
    have h1 (m : P'.Index) : P'.coefficient m l = 0 ∨ ∃ k, (P'.neckTerm m).support ⊆ O k ∧
        O k ⊆ (P'.neckTerm m).map.target ∧
          ∀ x ∈ O k, ((P'.neckTerm m).map.symm x).1 = t k x := by
      refine (hP l m).imp_right ?_
      rintro ⟨m', hm', h2, h3⟩
      obtain ⟨-, k, h4, h5, h6⟩ := (hO.coefficient_eq_zero_or m').resolve_left hm'
      exact ⟨k, h3.trans h4, h5.trans h2.target_eq.ge, fun x hx => (h2.symm_fst x).trans (h6 x hx)⟩
    refine ⟨ι, t, O, J, ⟨?_, hO.isProductSystem.isProduct, fun x => ?_,
      hO.isProductSystem.eq_of_mem, fun k => ⟨⋂ m, {s | P'.coefficient m l = 0 ∨
        Disjoint (P'.neckTerm m).support (O k) ∨ s ∉ tsupport (P'.neckTerm m).weight}, ?_, ?_⟩,
      hO.isProductSystem.isPreconnected⟩, fun k x hx => hG ▸ hO.metric_eq_one k hx, fun m => ?_⟩
    · rw [ofPred_forall]
      refine isOpen_iInter_of_finite fun m => ?_
      by_cases hm : P'.coefficient m l = 0
      · simp [hm]
      · simp only [hm, false_or]
        exact (P'.neckTerm m).isClosed_image.isOpen_compl
    · refine or_iff_not_imp_left.2 fun hx => ?_
      simp only [mem_ofPred_eq, not_forall, not_or, not_not] at hx
      obtain ⟨m, hm, hx⟩ := hx
      exact ((h1 m).resolve_left hm).imp fun k hk => hk.1 hx
    · refine isOpen_iInter_of_finite fun m => ?_
      by_cases hm : P'.coefficient m l = 0 ∨ Disjoint (P'.neckTerm m).support (O k)
      · rcases hm with hm | hm <;> simp [hm]
      · rw [not_or] at hm
        simp only [hm, false_or]
        exact (isClosed_tsupport _).isOpen_compl
    · ext x
      refine and_congr_right fun hx => ?_
      simp only [mem_ofPred_eq, mem_preimage, mem_iInter]
      refine forall_congr' fun m => or_congr_right' fun hm => ?_
      obtain ⟨k', h2, h3, h4⟩ := (h1 m).resolve_left hm
      by_cases hk : Disjoint (P'.neckTerm m).support (O k)
      · exact iff_of_true (disjoint_right.1 hk hx) (.inl hk)
      · obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.1 hk
        obtain rfl := hO.isProductSystem.eq_of_mem k k' y hy' (h2 hy)
        rw [or_iff_right hk, (Neck.isPerturbation_refl _).mem_support_iff, h4 x hx,
          and_iff_right (h3 hx)]
    · refine or_iff_not_imp_left.2 fun hm => ⟨disjoint_left.2 fun x hx => (hx m).resolve_left hm,
        (h1 m).resolve_left hm⟩

/-- The perturbations do not change if terms with compact support are added. -/
private theorem Family.IsAdapted.of_eq {P P' : S.Family Λ} (h : P.IsAdapted W.toEnd) {K : Set M}
    (hK : IsCompact K) (h' : ∀ l v, ∀ x ∉ K, P'.term l v x = P.term l v x) :
    P'.IsAdapted W.toEnd := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', hR'⟩ := (hK.image W.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max (max R R') 0, fun k l v t y ht => (h' l v _ fun hx => ?_).trans (hR k _ v t y
    ((le_max_left _ _).trans (le_max_left _ _) |>.trans_lt ht))⟩
  refine ((le_max_right R R').trans (le_max_left _ _) |>.trans_lt ht).not_ge
    (le_of_eq_of_le (W.isEndSystem.apply_map k (t, y) ?_).symm (hR' ⟨_, hx, rfl⟩))
  exact (W.mem_source_map k (t, y)).2 ((le_max_right _ _).trans_lt ht)

variable [T2Space M]

namespace Neck

variable (n : S.Neck) {w : ℝ → ℝ}

/-- The perturbation of a neck with a weight of compact support. -/
@[simps toNeck weight]
def withWeight (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (hs : tsupport w ⊆ n.times) :
    S.NeckTerm where
  toNeck := n
  weight := w
  contDiff_weight := hw
  tsupport_weight_subset := hs
  isClosed_image := ((hc.isCompact.prod isCompact_univ).image_of_continuousOn
    (n.map.continuousOn.mono (n.source_map ▸ prod_mono_left hs))).isClosed

/-- **A one-form of the slices** of a neck is a self-dual form. -/
theorem isForm_term {c : n.datum.Slice → Fin 3 → ℝ}
    (hc : IsTame n.datum.isLocalFrameOn n.datum.field fun _ => (c, 0)) {a b : ℝ}
    (hn : Icc a b ⊆ n.times) (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Icc a b)
    (v : M → PairSpace) : S.IsForm ((n.perturb hc).term w v) := by
  have h1 : HasCompactSupport w := isCompact_Icc.of_isClosed_subset (isClosed_tsupport w) hs
  let Q := (n.perturb hc).withWeight hw h1 (hs.trans hn)
  refine ⟨Q.isSmooth_term (v := 0) MetricBundle.isSmooth_zero, ?_, fun x => ?_⟩
  · exact .intro (NeckTerm.isCompact_support (Q := Q) h1) fun x hx => Q.term_eq_zero v hx
  · have h2 : toSpinor n.datum.isLocalFrameOn n.datum.contMDiff_field n.datum.field_ne_zero 0
        (n.map.symm x).2 = 0 := norm_eq_zero.1 ((norm_toSpinor _ _ _).trans norm_zero)
    rw [term]
    split_ifs
    · exact ⟨mul_zero _, smul_eq_zero_of_right _ h2⟩
    · exact ⟨rfl, rfl⟩

end Neck

section Family

variable [Fintype κ] (W) {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) {K : Set M}
  (hK : IsCompact K) (hG1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1)
  (hKe : ∀ k, Disjoint K (W.endTerm k).support) {J : Type} [Fintype J] {R : J → S.NeckTerm}
  (hR : ∀ j, HasCompactSupport (R j).weight) (hKR : ∀ j, Disjoint K (R j).support)
  {b : J → Λ → ℝ} (hb : ∀ j, ContDiff ℝ ∞ (b j))

/-- The family with the metrics `G`, the perturbations of the ends, and the perturbations `R j` of
slices with the coefficients `b j`. -/
@[simps metric Index neckTerm coefficient]
def Ends.family : S.Family Λ where
  metric := G
  isSmoothFamily_metric := hG
  core := K ∪ ⋃ j, (R j).support
  isCompact_core := hK.union (isCompact_iUnion fun j => NeckTerm.isCompact_support (hR j))
  metric_eq_one l x hx := hG1 l x fun h => hx (.inl h)
  form _ := 0
  contMDiffOn_form k := contMDiffOn_const.congr fun z _ => map_zero (S.targets.turn k z.2)
  isForm _ _ := ⟨rfl, rfl⟩
  form_eq_zero _ _ _ := rfl
  Index := Fin (Fintype.card κ) ⊕ J
  neckTerm := Sum.elim (fun m => W.endTerm ((Fintype.equivFin κ).symm m)) R
  coefficient := Sum.elim (fun _ _ => 1) b
  contDiff_coefficient := Sum.rec (fun _ => contDiff_const) hb
  support_subset := Sum.rec (fun _ => .inr fun _ _ => rfl)
    fun j => .inl (subset_union_of_subset_right (subset_iUnion (fun j => (R j).support) j) K)
  isSeparated l x := by
    by_cases hx : x ∈ K
    · refine .inr (Filter.eventually_all.2 fun m => ?_)
      have h1 : ∀ᶠ y in 𝓝 x,
          y ∉ (Sum.elim (fun m => W.endTerm ((Fintype.equivFin κ).symm m)) R m).support := by
        rcases m with m | j
        exacts [(W.endTerm _).isClosed_image.isOpen_compl.mem_nhds (disjoint_left.1 (hKe _) hx),
          (R j).isClosed_image.isOpen_compl.mem_nhds (disjoint_left.1 (hKR j) hx)]
      exact (h1.prod_inr_nhds l).mono fun z hz => .inr hz
    · exact .inl ((Filter.Eventually.prod_inr_nhds (hK.isClosed.isOpen_compl.mem_nhds hx) l).mono
        fun z hz => hG1 z.1 z.2 hz)

/-- The terms of the family. -/
theorem Ends.family_term (l : Λ) (v : M → PairSpace) (x : M) :
    (W.family hG hK hG1 hKe hR hKR hb).term l v x =
      ∑ k, (W.endTerm k).term (W.endTerm k).weight v x +
        ∑ j, b j l • (R j).term (R j).weight v x := by
  refine (zero_add _).trans ((Fintype.sum_sum_type _).trans (congrArg (· + _) ?_))
  refine Eq.trans ?_ ((Fintype.equivFin κ).symm.sum_comp fun k =>
    (W.endTerm k).term (W.endTerm k).weight v x)
  exact Finset.sum_congr rfl fun k _ => one_smul ℝ _

/-- The family has the perturbations of the ends if the others act on inner necks, at disjoint
places. -/
theorem Ends.isOver_family (h0 : ∀ l x, ((G l).toFun x).PosDef) (hi : ∀ j, (R j).IsInner)
    (hd : Pairwise (Function.onFun Disjoint fun j => (R j).support))
    (hRe : ∀ k j, Disjoint (W.endTerm k).support (R j).support) :
    (W.family hG hK hG1 hKe hR hKR hb).IsOver W where
  posDef := h0
  exists_endTerm k := ⟨.inl (Fintype.equivFin κ k),
    congrArg W.endTerm (Equiv.symm_apply_apply _ k), rfl⟩
  isInner := Sum.rec (fun m hm => absurd rfl (hm _)) fun j _ => hi j
  disjoint := by
    rintro (m | j) (m' | j') hm
    · exact (W.isEndSystem.disjoint ((Fintype.equivFin κ).symm.injective.ne
        (ne_of_apply_ne Sum.inl hm))).mono (fun x hx => (Ends.mem_of_mem_support_endTerm hx).1)
          fun x hx => (Ends.mem_of_mem_support_endTerm hx).1
    · exact hRe _ j'
    · exact (hRe _ j).symm
    · exact hd (ne_of_apply_ne Sum.inr hm)

end Family

/-- **Families with weights on one neck.**  For each parameter `l` the perturbation of the slices of
the neck acts with the weight `w + c l * w'`.  If it acts during an interval, the equation for this
parameter is one over the ends. -/
theorem exists_family [SigmaCompactSpace M] [Fintype κ] (W : S.Ends N ε) (n : S.Neck) {a b : ℝ}
    (hn : Icc a b ⊆ n.times) (hb : Bornology.IsBounded n.times)
    (hd : ∀ k, Disjoint (n.map '' (Icc a b ×ˢ univ)) (W.endTerm k).support) {w w' : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w') (hs : tsupport w ⊆ Icc a b)
    (hs' : tsupport w' ⊆ Icc a b) {c : Λ → ℝ} (hc : ContDiff ℝ ∞ c) {G : Λ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) (hG0 : ∀ l x, ((G l).toFun x).PosDef) {K : Set M}
    (hK : IsCompact K) (hG1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1)
    (hKn : Disjoint K (n.map '' ((tsupport w ∪ tsupport w') ×ˢ univ)))
    (hKe : ∀ k, Disjoint K (W.endTerm k).support) :
    ∃ P : S.Family Λ, P.HasNecks W ∧
      (∀ m, (P.neckTerm m).support ⊆ n.map '' ((tsupport w ∪ tsupport w') ×ˢ univ) ∪
        ⋃ k, (W.endTerm k).support) ∧
      (∀ l, P.equation l = (W.equation (G l)).add (n.term fun t => w t + c l * w' t)) ∧
      ∀ l, (tsupport fun t => w t + c l * w' t).OrdConnected → ∃ Q : S.Family Unit, Q.IsOver W ∧
        Q.equation () = P.equation l ∧ ∀ m, (Q.neckTerm m).support ⊆
          n.map '' ((tsupport w ∪ tsupport w') ×ˢ univ) ∪ ⋃ k, (W.endTerm k).support := by
  set A := tsupport w ∪ tsupport w'
  have hAI : A ⊆ Icc a b := union_subset hs hs'
  have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
    ((isClosed_tsupport w).union (isClosed_tsupport w')) hAI
  -- the times at which the neck lies off the changed metrics and the perturbations of the ends
  set Z := K ∪ ⋃ k, (W.endTerm k).support
  have hZ : IsClosed Z := hK.isClosed.union
    (isClosed_iUnion_of_finite fun k => (W.endTerm k).isClosed_image)
  set V := (Prod.fst '' (n.map.source ∩ n.map ⁻¹' Zᶜ)ᶜ)ᶜ
  have hV : IsOpen V := (isClosedMap_fst_of_compactSpace _
    (n.map.isOpen_inter_preimage hZ.isOpen_compl).isClosed_compl).isOpen_compl
  have hVn {p : ℝ × n.datum.Slice} (hp : p.1 ∈ V) : p ∈ n.map.source ∩ n.map ⁻¹' Zᶜ := by
    by_contra h
    exact hp ⟨p, h, rfl⟩
  have hAV : A ⊆ V := by
    rintro t ht ⟨p, hp, rfl⟩
    refine hp ⟨n.source_map.superset ⟨hn (hAI ht), mem_univ _⟩, fun h => ?_⟩
    refine h.elim (fun h => disjoint_left.1 hKn h ⟨p, ⟨ht, mem_univ _⟩, rfl⟩) fun h => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd k) ⟨p, ⟨hAI ht, mem_univ _⟩, rfl⟩ hk
  obtain ⟨y⟩ : Nonempty n.datum.Slice := inferInstance
  have hVt : V ⊆ n.times := fun t ht => (n.source_map.subset (hVn (p := (t, y)) ht).1).1
  have hZV {B : Set ℝ} (hB : B ⊆ V) : Disjoint Z (n.map '' (B ×ˢ univ)) := disjoint_right.2 (by
    rintro _ ⟨p, hp, rfl⟩
    exact (hVn (hB hp.1)).2)
  obtain ⟨ι, _, φ, hφ, hφc, hφV, hφo, hφd, hφ1⟩ := exists_bumps hA hV hAV
  have hZe (k : κ) : (W.endTerm k).support ⊆ Z :=
    subset_union_of_subset_right (subset_iUnion (fun k => (W.endTerm k).support) k) K
  -- one perturbation on each part of the neck
  let F : S.Family Λ := W.family hG hK hG1 hKe
    (R := fun i => n.withWeight (hφ i) (hφc i) ((hφV i).trans hVt)) hφc
    (fun i => (hZV (hφV i)).mono_left subset_union_left) (b := fun _ _ => 1) fun _ => contDiff_const
  have hF : F.IsOver W := W.isOver_family hG hK hG1 hKe _ _ _ hG0 (fun i => ⟨hb, hφo i⟩)
    (fun i i' hi => disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
      obtain rfl := n.map.injOn (hVn (hφV i' hq.1)).1 (hVn (hφV i hp.1)).1 hqp
      exact disjoint_left.1 (hφd hi) hp.1 hq.1)) fun k i => (hZV (hφV i)).mono_left (hZe k)
  -- the parts of both weights
  let ψ : ι ⊕ ι → ℝ → ℝ := Sum.elim (fun i => φ i * w) fun i => φ i * w'
  have hψ : ∀ j, ContDiff ℝ ∞ (ψ j) := Sum.rec (fun i => (hφ i).mul hw) fun i => (hφ i).mul hw'
  have hψφ : ∀ j, ∃ i, tsupport (ψ j) ⊆ tsupport (φ i) :=
    Sum.rec (fun i => ⟨i, tsupport_mul_subset_left⟩) fun i => ⟨i, tsupport_mul_subset_left⟩
  have hψA : ∀ j, tsupport (ψ j) ⊆ A :=
    Sum.rec (fun i => tsupport_mul_subset_right.trans subset_union_left)
      fun i => tsupport_mul_subset_right.trans subset_union_right
  have hψc (j) : HasCompactSupport (ψ j) := hA.of_isClosed_subset (isClosed_tsupport _) (hψA j)
  let P : S.Family Λ := W.family hG hK hG1 hKe
    (R := fun j => n.withWeight (hψ j) (hψc j) ((hψA j).trans (hAV.trans hVt))) hψc
    (fun j => (hZV ((hψA j).trans hAV)).mono_left subset_union_left)
    (b := Sum.elim (fun _ _ => 1) fun _ => c) (Sum.rec (fun _ => contDiff_const) fun _ => hc)
  have hP : P.HasNecks W := by
    refine hF.hasNecks.of_isPerturbation ⟨hG0, ⟨hF.isAdapted.of_eq F.isCompact_core
      fun l v x hx => ?_, ?_⟩, ?_⟩ rfl ?_
    · have h1 (i) : x ∉ (n.withWeight (hφ i) (hφc i) ((hφV i).trans hVt)).support :=
        fun h => hx (.inr (mem_iUnion.2 ⟨i, h⟩))
      refine (W.family_term hG hK hG1 hKe _ _ _ l v x).trans ((congrArg (_ + ·) ?_).trans
        (W.family_term hG hK hG1 hKe _ _ _ l v x).symm)
      refine (Finset.sum_eq_zero fun j _ => ?_).trans (Finset.sum_eq_zero fun i _ => ?_).symm
      · obtain ⟨i, hi⟩ := hψφ j
        rw [NeckTerm.term_eq_zero _ _ fun h => h1 i (image_mono (prod_mono_left hi) h), smul_zero]
      · rw [NeckTerm.term_eq_zero _ _ (h1 i), smul_zero]
    · rintro v a R hv (m | j)
      · exact hF.isCylindrical.hasEnds.isConstantFarOut hv (.inl m)
      · obtain ⟨R', hR'⟩ := hb.exists_norm_le
        refine ⟨R', fun s hs t _ hst => absurd (hR' s hs) (not_le.2 ?_)⟩
        exact hst.elim (fun h7 => h7.1.trans_le (le_abs_self s))
          fun h7 => (lt_neg_of_lt_neg h7.1).trans_le (neg_le_abs s)
    · have h1 (k : κ) (j) : Disjoint (W.endTerm k).support
          (n.withWeight (hψ j) (hψc j) ((hψA j).trans (hAV.trans hVt))).support :=
        (hZV ((hψA j).trans hAV)).mono_left (hZe k)
      rintro (m | j) (m' | j')
      · exact hF.isCylindrical.isPerturbation_or_disjoint (.inl m) (.inl m')
      · exact .inr (h1 _ j')
      · exact .inr (h1 _ j).symm
      · exact .inl (Neck.isPerturbation_refl n)
    · rintro l (m | j)
      · exact .inr ⟨.inl m, one_ne_zero, Neck.isPerturbation_refl _, subset_rfl⟩
      · obtain ⟨i, hi⟩ := hψφ j
        exact .inr ⟨.inr i, one_ne_zero, Neck.isPerturbation_refl _,
          image_mono (prod_mono_left hi)⟩
  have hPe (l : Λ) : P.equation l = (W.equation (G l)).add (n.term fun t => w t + c l * w' t) := by
    refine congrArg (Equation.mk (G l)) (funext₂ fun v x => ?_)
    refine (W.family_term hG hK hG1 hKe _ _ _ l v x).trans
      (congrArg₂ (· + ·) (Finset.sum_apply x _ _).symm ?_)
    have h1 {u : ℝ → ℝ} (hu : tsupport u ⊆ A) (t : ℝ) : ∑ i, (φ i * u) t = u t := by
      by_cases ht : t ∈ A
      · simp only [Pi.mul_apply, ← Finset.sum_mul, hφ1 t ht, one_mul]
      · simp [image_eq_zero_of_notMem_tsupport fun h => ht (hu h)]
    rw [n.term_eq_smul, add_smul, mul_smul, ← h1 (u := w) subset_union_left,
      ← h1 (u := w') subset_union_right, Finset.sum_smul, Finset.sum_smul, Finset.smul_sum]
    exact (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => (one_smul ℝ _).trans (n.term_eq_smul _ v x))
        (Finset.sum_congr rfl fun i _ => congrArg (c l • ·) (n.term_eq_smul _ v x)))
  have hsub (k : κ) : (W.endTerm k).support ⊆
      n.map '' (A ×ˢ univ) ∪ ⋃ k, (W.endTerm k).support :=
    subset_union_of_subset_right (subset_iUnion (fun k => (W.endTerm k).support) k) _
  refine ⟨P, hP, ?_, hPe, fun l hl => ?_⟩
  · rintro (m | j)
    exacts [hsub _, (image_mono (prod_mono_left (hψA j))).trans subset_union_left]
  · have hu : ContDiff ℝ ∞ fun t => w t + c l * w' t := hw.add (contDiff_const.mul hw')
    have huA : tsupport (fun t => w t + c l * w' t) ⊆ A := (tsupport_add w _).trans
      (union_subset_union_right _ tsupport_mul_subset_right)
    have huc : HasCompactSupport fun t => w t + c l * w' t :=
      hA.of_isClosed_subset (isClosed_tsupport _) huA
    let R (_ : Unit) : S.NeckTerm := n.withWeight hu huc (huA.trans (hAV.trans hVt))
    have hR : Disjoint Z (R ()).support := hZV (huA.trans hAV)
    refine ⟨W.family (MetricFrame.isSmoothFamily_const (G l)) hK (fun _ => hG1 l) hKe (R := R)
      (fun _ => huc) (fun _ => hR.mono_left subset_union_left) (b := fun _ _ => 1)
      fun _ => contDiff_const, W.isOver_family _ _ _ _ _ _ _ (fun _ => hG0 l) (fun _ => ⟨hb, hl⟩)
        (fun i i' hi => absurd (Subsingleton.elim i i') hi) fun k _ => hR.mono_left (hZe k),
      Eq.trans (congrArg (Equation.mk (G l)) (funext₂ fun v x => ?_)) (hPe l).symm, ?_⟩
    · refine (W.family_term _ _ _ _ _ _ _ _ v x).trans
        (congrArg₂ (· + ·) (Finset.sum_apply x _ _).symm ?_)
      exact (Fintype.sum_unique _).trans (one_smul ℝ _)
    · rintro (m | j)
      exacts [hsub _, (image_mono (prod_mono_left huA)).trans subset_union_left]

end FurtherProofs.MonopoleKnot.SpincBundle
