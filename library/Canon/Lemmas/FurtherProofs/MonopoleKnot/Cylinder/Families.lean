/-
Families of equations on unions of cylinders.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.AddTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.NeckSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits

/-!
# Families of equations on cylinders

On a union of cylinders we consider the equations for the metric of the cylinders, with several
perturbations of their slices, which far out are those of the data.  They have regular ends, and the
cylinders are the necks where the perturbations act.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.family`: the equations with the
  perturbations of the data with a weight.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsOn`: the families.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsOn.isCylindrical`: the ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsOn.isNeckSystem`: the necks.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

namespace Neck.IsPerturbation

variable {N N' N'' : S.Neck} {Q : S.NeckTerm}

/-- Two perturbations of one neck. -/
theorem of_left (h : N.IsPerturbation N') (h' : N.IsPerturbation N'') : N'.IsPerturbation N'' := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  exact ⟨q', hq', rfl⟩

theorem target_eq (h : N.IsPerturbation N') : N'.map.target = N.map.target := by
  obtain ⟨q, hq, rfl⟩ := h
  rfl

theorem symm_fst (h : N.IsPerturbation N') (x : M) : (N'.map.symm x).1 = (N.map.symm x).1 := by
  obtain ⟨q, hq, rfl⟩ := h
  rfl

theorem mem_support_iff (h : N.IsPerturbation Q.toNeck) {x : M} :
    x ∈ Q.support ↔ x ∈ N.map.target ∧ (N.map.symm x).1 ∈ tsupport Q.weight := by
  rw [← h.symm_fst, ← h.target_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h1 : p ∈ Q.map.source := Q.source_map.superset ⟨Q.tsupport_weight_subset hp.1, hp.2⟩
    exact ⟨Q.map.map_source h1, by rw [Q.map.left_inv h1]; exact hp.1⟩
  · exact fun h1 => ⟨_, ⟨h1.2, mem_univ _⟩, Q.map.right_inv h1.1⟩

theorem slice_eq_slice (h : N.IsPerturbation N') {v : M → PairSpace} {s t : ℝ}
    (h' : N.slice v s = N.slice v t) : N'.slice v s = N'.slice v t := by
  obtain ⟨q, hq, rfl⟩ := h
  exact h'

end Neck.IsPerturbation

namespace Cobordism.IsCylinder

variable {ι : Type} {N : ι → SliceDatum} {W : S.Cobordism N N}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M} (h : W.IsCylinder c) {Λ Λ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {w : ℝ → ℝ}

/-- The equations for the metric of the cylinders with the perturbations of the data with the weight
`w`. -/
@[simps metric core form Index neckTerm coefficient]
def family [Fintype ι] (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (hw : ContDiff ℝ ∞ w) : S.Family Λ where
  metric _ := 1
  isSmoothFamily_metric := MetricFrame.isSmoothFamily_const 1
  core := ∅
  isCompact_core := isCompact_empty
  metric_eq_one _ _ _ := rfl
  form _ := 0
  contMDiffOn_form k := contMDiffOn_const.congr fun z _ => map_zero (S.targets.turn k z.2)
  isForm _ _ := ⟨rfl, rfl⟩
  form_eq_zero _ _ _ := rfl
  Index := ι
  neckTerm i := h.term i hw
  coefficient _ _ := 1
  contDiff_coefficient _ := contDiff_const
  support_subset _ := .inr fun _ _ => rfl
  isSeparated _ _ := .inl (.of_forall fun _ => rfl)

/-- The metrics of the family `P` are those of the cylinders, its perturbations are perturbations of
their slices, and far out they are those of the data. -/
structure IsOn (P : S.Family Λ) : Prop where
  metric_eq_one (l : Λ) : P.metric l = 1
  exists_isPerturbation (m : P.Index) : ∃ i, (h.neck i).IsPerturbation (P.neckTerm m).toNeck
  exists_weight_eq (m : P.Index) : ∃ R, ∀ s t, (R < s ∧ R < t ∨ s < -R ∧ t < -R) →
    (P.neckTerm m).weight s = (P.neckTerm m).weight t
  isAdapted : P.IsAdapted (SpincBundle.Ends.toEnd W)

include h in
/-- Each part of the manifold has an end. -/
theorem exists_lt_time (t : ℝ) {U : Set M} (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ x ∈ U, t < W.time x := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h.iUnion_target.ge (mem_univ x))
  obtain ⟨r, hr⟩ := h.exists_shift
  obtain ⟨y⟩ : Nonempty (N i).Slice := inferInstance
  have h1 : IsPreconnected (c i).target := by
    rw [← (c i).image_source_eq_target]
    exact (h.source_eq i ▸ isPreconnected_univ).image _ (c i).continuousOn
  have h2 : (max t 0 + 1, y) ∈ (W.map (.inr i)).source :=
    (W.mem_source_map (.inr i) (max t 0 + 1, y)).2 (by simp; positivity)
  refine ⟨W.map (.inr i) (max t 0 + 1, y), h1.subset_isClopen hU ⟨x, hi, hx⟩ ?_, ?_⟩
  · exact mem_of_eq_of_mem ((hr i (max t 0 + 1, y)).2 (by positivity))
      ((c i).map_source (h.source_eq i ▸ mem_univ _))
  · refine lt_of_lt_of_eq ?_ (W.isEndSystem.apply_map (.inr i) (max t 0 + 1, y) h2).symm
    exact (le_max_left t 0).trans_lt ((lt_add_one _).trans_eq (one_mul _).symm)

/-- Slices of the ends are slices of the cylinders. -/
theorem exists_slice_eq : ∃ r, (∀ i p, (p.1 < 0 → W.map (.inl i) p = c i (p.1 - r, p.2)) ∧
      (0 < p.1 → W.map (.inr i) p = c i (p.1 + r, p.2))) ∧ ∀ i (v : M → PairSpace) t,
    (t < 0 → (W.toEnd (.inl i)).time v t = (h.neck i).time v (t - r) ∧
      (W.toEnd (.inl i)).slice v t = (h.neck i).slice v (t - r)) ∧
    (0 < t → (W.toEnd (.inr i)).time v t = (h.neck i).time v (t + r) ∧
      (W.toEnd (.inr i)).slice v t = (h.neck i).slice v (t + r)) := by
  obtain ⟨r, hr⟩ := h.exists_shift
  refine ⟨r, hr, fun i v t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · exact (W.toEnd (.inl i)).time_slice_eq (c := fun _ => (h.neck i).time v (t - r))
      (z := fun _ => (h.neck i).slice v (t - r)) fun y => (congrArg v ((hr i (t, y)).1 ht)).trans
        ((h.neck i).toPath_time_slice v (t - r, y)).symm
  · exact (W.toEnd (.inr i)).time_slice_eq (c := fun _ => (h.neck i).time v (t + r))
      (z := fun _ => (h.neck i).slice v (t + r)) fun y => (congrArg v ((hr i (t, y)).2 ht)).trans
        ((h.neck i).toPath_time_slice v (t + r, y)).symm

namespace IsOn

variable {h} {P : S.Family Λ} (hP : h.IsOn P)

/-- The family for parameters which depend on others. -/
theorem comp (hP : h.IsOn P) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) : h.IsOn (P.comp hf) where
  metric_eq_one l := hP.metric_eq_one (f l)
  exists_isPerturbation := hP.exists_isPerturbation
  exists_weight_eq := hP.exists_weight_eq
  isAdapted := hP.isAdapted.imp fun _ hR k l => hR k (f l)

include hP

/-- Fields which are constant far out on the ends are constant far out on the cylinders. -/
theorem isConstantFarOut {v : M → PairSpace} {R : ℝ}
    (hv : ∀ k, ∃ x, ∀ t, R < (W.toEnd k).sign * t → (W.toEnd k).slice v t = x) (m : P.Index) :
    (P.neckTerm m).IsConstantFarOut v := by
  obtain ⟨i, hi⟩ := hP.exists_isPerturbation m
  obtain ⟨R', hR'⟩ := hP.exists_weight_eq m
  obtain ⟨r, -, hr⟩ := h.exists_slice_eq
  obtain ⟨x, hx⟩ := hv (.inr i)
  obtain ⟨y, hy⟩ := hv (.inl i)
  have h1 {t : ℝ} (ht : max R 0 + |r| < t) : (h.neck i).slice v t = x := by
    have h2 : max R 0 < t - r := by linarith [le_abs_self r]
    have h3 := ((hr i v (t - r)).2 ((le_max_right _ _).trans_lt h2)).2
    rw [sub_add_cancel] at h3
    exact h3.symm.trans (hx _ (((le_max_left _ _).trans_lt h2).trans_eq (one_mul _).symm))
  have h2 {t : ℝ} (ht : t < -(max R 0 + |r|)) : (h.neck i).slice v t = y := by
    have h2 : t + r < -max R 0 := by linarith [le_abs_self r]
    have h3 := ((hr i v (t + r)).1 (h2.trans_le (neg_nonpos.2 (le_max_right _ _)))).2
    rw [add_sub_cancel_right] at h3
    refine h3.symm.trans (hy _ ?_)
    show R < -1 * (t + r)
    linarith [le_max_left R 0]
  refine ⟨max R' (max R 0 + |r|), fun s _ t _ hst => ?_⟩
  have h3 := le_max_left R' (max R 0 + |r|)
  have h4 := le_max_right R' (max R 0 + |r|)
  rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact ⟨hR' s t (.inl ⟨by linarith, by linarith⟩),
      hi.slice_eq_slice ((h1 (by linarith)).trans (h1 (by linarith)).symm)⟩
  · exact ⟨hR' s t (.inr ⟨by linarith, by linarith⟩),
      hi.slice_eq_slice ((h2 (by linarith)).trans (h2 (by linarith)).symm)⟩

/-- **The families have cylindrical ends.** -/
theorem isCylindrical : P.IsCylindrical W where
  posDef l x := by
    rw [hP.metric_eq_one]
    exact Matrix.PosDef.one
  hasEnds := ⟨hP.isAdapted, fun hv => hP.isConstantFarOut fun k =>
    (hv k).imp fun _ hx t ht => (hx.2 t ht).2⟩
  isPerturbation_or_disjoint m m' := by
    obtain ⟨i, hi⟩ := hP.exists_isPerturbation m
    obtain ⟨j, hj⟩ := hP.exists_isPerturbation m'
    obtain rfl | hij := eq_or_ne i j
    · exact .inl (hi.of_left hj)
    · exact .inr ((h.disjoint hij).mono (fun x hx => (hi.mem_support_iff.1 hx).1)
        fun x hx => (hj.mem_support_iff.1 hx).1)

/-- **The perturbations of the ends are regular**, if the data are. -/
theorem hasRegularSlices [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    (hN : ∀ i, (N i).IsRegular) {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {C : Λ → (M → PairSpace) → Φ} (hC : S.theory.IsCondition C) : P.HasRegularSlices W C where
  toIsCylindrical := hP.isCylindrical
  isRegular := Sum.rec hN hN
  exists_lt_time t _ := h.exists_lt_time t
  isCondition := hC

/-- **The cylinders are the necks** where the perturbations act. -/
theorem isNeckSystem (l : Λ) :
    P.IsNeckSystem l {x | ∀ m, P.coefficient m l = 0 ∨ x ∉ (P.neckTerm m).support}
      (fun i x => ((c i).symm x).1) (fun i => (c i).target) fun _ => univ := by
  choose j hj using hP.exists_isPerturbation
  have h0 (i : ι) : c i '' univ ×ˢ univ = (c i).target := by
    rw [univ_prod_univ, ← h.source_eq i]
    exact (c i).image_source_eq_target
  have h1 (i : ι) {x : M} (hx : x ∈ (c i).target) (m : P.Index) :
      x ∈ (P.neckTerm m).support ↔ j m = i ∧ ((c i).symm x).1 ∈ tsupport (P.neckTerm m).weight := by
    refine (hj m).mem_support_iff.trans ⟨fun h2 => ?_, ?_⟩
    · obtain rfl := h.disjoint.eq (not_disjoint_iff.2 ⟨x, h2.1, hx⟩)
      exact ⟨rfl, h2.2⟩
    · rintro ⟨rfl, h2⟩
      exact ⟨hx, h2⟩
  refine ⟨⟨?_, fun i => ?_, fun x => .inr (mem_iUnion.1 (h.iUnion_target.ge (mem_univ x))),
    fun i i' x hx hx' => h.disjoint.eq (not_disjoint_iff.2 ⟨x, hx, hx'⟩), fun i =>
      ⟨⋂ m, {t | P.coefficient m l = 0 ∨ ¬(j m = i ∧ t ∈ tsupport (P.neckTerm m).weight)}, ?_, ?_⟩,
    fun i O _ hO hOJ => ?_⟩, fun i x _ => ?_, fun m => ?_⟩
  · rw [ofPred_forall]
    refine isOpen_iInter_of_finite fun m => ?_
    by_cases hm : P.coefficient m l = 0
    · simp [hm]
    · simp only [hm, false_or]
      exact (P.neckTerm m).isClosed_image.isOpen_compl
  · rw [← h0]
    exact (h.neck i).isProduct (subset_univ _) isOpen_univ ordConnected_univ
  · refine isOpen_iInter_of_finite fun m => ?_
    by_cases hm : P.coefficient m l = 0 ∨ j m ≠ i
    · rcases hm with hm | hm <;> simp [hm]
    · simp only [not_or, not_not] at hm
      simp only [hm, false_or, true_and]
      exact (isClosed_tsupport _).isOpen_compl
  · ext x
    refine and_congr_right fun hx => ?_
    simp only [mem_ofPred_eq, h1 i hx, mem_preimage, mem_iInter]
  · have h2 : c i '' univ ×ˢ univ ∩ (fun x => ((c i).symm x).1) ⁻¹' O =
        c i '' (univ ∩ O) ×ˢ univ := (h.neck i).image_inter_preimage (subset_univ _) O
    rw [← h0, h2, univ_inter]
    exact (hO.isPreconnected.prod isPreconnected_univ).image _
      ((c i).continuousOn.mono (h.source_eq i ▸ subset_univ _))
  · rw [hP.metric_eq_one]
    rfl
  · exact or_iff_not_imp_left.2 fun hm => ⟨disjoint_left.2 fun x hx => (hx m).resolve_left hm,
      j m, fun x hx => ((hj m).mem_support_iff.1 hx).1, (hj m).target_eq.ge,
        fun x _ => (hj m).symm_fst x⟩

/-- Terms with compact support vanish far out on the ends. -/
private theorem isAdapted_of_eq {P' : S.Family Λ'} {f : Λ' → Λ} {K : Set M} (hK : IsCompact K)
    (h' : ∀ l v, ∀ x ∉ K, P'.term l v x = P.term (f l) v x) : P'.IsAdapted W.toEnd := by
  obtain ⟨R, hR⟩ := hP.isAdapted
  obtain ⟨R', hR'⟩ := (hK.image W.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max (max R R') 0, fun k l v t y ht => (h' l v _ fun hx => ?_).trans (hR k _ v t y
    ((le_max_left _ _).trans (le_max_left _ _) |>.trans_lt ht))⟩
  refine ((le_max_right R R').trans (le_max_left _ _) |>.trans_lt ht).not_ge
    (le_of_eq_of_le (W.isEndSystem.apply_map k (t, y) ?_).symm (hR' ⟨_, hx, rfl⟩))
  exact (W.mem_source_map k (t, y)).2 ((le_max_right _ _).trans_lt ht)

/-- One more self-dual form. -/
theorem addForm {b : Λ → ℝ} (hb : ContDiff ℝ ∞ b) {η : M → PairSpace} (hη : S.IsForm η) :
    h.IsOn (P.addForm hb hη) where
  metric_eq_one := hP.metric_eq_one
  exists_isPerturbation := hP.exists_isPerturbation
  exists_weight_eq := hP.exists_weight_eq
  isAdapted := hP.isAdapted_of_eq (f := id) hη.hasCompactSupport fun l v x hx => by
    rw [P.addForm_term, image_eq_zero_of_notMem_tsupport hx, smul_zero, add_zero, id]

/-- Further perturbations of the slices and forms. -/
theorem addTerms {J : Type} [Fintype J] {R : J → S.NeckTerm}
    (hR : ∀ j, HasCompactSupport (R j).weight)
    (hR' : ∀ j, ∃ i, (h.neck i).IsPerturbation (R j).toNeck) {η : J → M → PairSpace}
    (hη : ∀ j, S.IsForm (η j)) {b : J → Λ → ℝ} (hb : ∀ j, ContDiff ℝ ∞ (b j)) :
    h.IsOn (P.addTerms hP.metric_eq_one hR hη hb) where
  metric_eq_one := hP.metric_eq_one
  exists_isPerturbation := Sum.rec hP.exists_isPerturbation hR'
  exists_weight_eq := by
    rintro (m | j)
    · exact hP.exists_weight_eq m
    obtain ⟨r, hr⟩ := (hR j).isCompact.isBounded.exists_norm_le
    have h1 {t : ℝ} (ht : r < |t|) : (R j).weight t = 0 :=
      image_eq_zero_of_notMem_tsupport fun h1 => (hr t h1).not_gt ht
    refine ⟨r, fun s t hst => ?_⟩
    rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact (h1 (hs.trans_le (le_abs_self s))).trans (h1 (ht.trans_le (le_abs_self t))).symm
    · exact (h1 ((lt_neg_of_lt_neg hs).trans_le (neg_le_abs s))).trans
        (h1 ((lt_neg_of_lt_neg ht).trans_le (neg_le_abs t))).symm
  isAdapted := hP.isAdapted_of_eq (f := id)
    (isCompact_iUnion fun j => (NeckTerm.isCompact_support (hR j)).union
      (hη j).hasCompactSupport) fun l v x hx => by
      rw [P.addTerms_term, id, add_eq_left]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 : x ∉ (R j).support ∪ tsupport (η j) := fun h1 => hx (mem_iUnion.2 ⟨j, h1⟩)
      rw [image_eq_zero_of_notMem_tsupport fun h2 => h1 (.inr h2),
        (R j).term_eq_zero v fun h2 => h1 (.inl h2), add_zero, smul_zero]

end IsOn

/-- The terms of the equations on a cylinder. -/
theorem family_term [Fintype ι] (hw : ContDiff ℝ ∞ w) (l : Λ) (v : M → PairSpace) {i : ι} {x : M}
    (hx : x ∈ (c i).target) : (h.family Λ hw).term l v x = (h.neck i).term w v x := by
  refine (zero_add _).trans ((Finset.sum_eq_single i (fun j _ hj => ?_) fun hi =>
    absurd (Finset.mem_univ i) hi).trans (one_smul ℝ _))
  refine smul_eq_zero_of_right _ (if_neg fun hx' => ?_)
  exact hj (h.disjoint.eq (not_disjoint_iff.2 ⟨x, hx', hx⟩))

/-- **The equations whose weight is one far out.** -/
theorem isOn_family [Fintype ι] (hw : ContDiff ℝ ∞ w) {R : ℝ} (hR : ∀ t, R < |t| → w t = 1) :
    h.IsOn (h.family Λ hw) where
  metric_eq_one _ := rfl
  exists_isPerturbation i := ⟨i, Neck.isPerturbation_refl _⟩
  exists_weight_eq i := ⟨R, fun s t hst => by
    rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact (hR s (hs.trans_le (le_abs_self s))).trans (hR t (ht.trans_le (le_abs_self t))).symm
    · exact (hR s ((lt_neg_of_lt_neg hs).trans_le (neg_le_abs s))).trans
        (hR t ((lt_neg_of_lt_neg ht).trans_le (neg_le_abs t))).symm⟩
  isAdapted := by
    obtain ⟨r, hr, hr'⟩ := h.exists_slice_eq
    have h1 (i : ι) {t : ℝ} (ht : R < |t|) (v : M → PairSpace) (l : Λ) (y : (N i).Slice) :
        (h.family Λ hw).term l v (c i (t, y)) =
          (N i).pathEquiv (0, fun _ => (N i).perturbation ((h.neck i).slice v t)) (0, y) := by
      have hs : (t, y) ∈ (c i).source := h.source_eq i ▸ mem_univ _
      rw [h.family_term hw l v ((c i).map_source hs)]
      refine (if_pos ((c i).map_source hs)).trans ?_
      rw [show (h.neck i).map.symm (c i (t, y)) = (t, y) from (c i).left_inv hs, hR t ht, one_smul]
      rfl
    refine ⟨max R 0 + |r|, ?_⟩
    have h2 := le_max_left R 0
    have h3 := le_max_right R 0
    have h4 := neg_abs_le r
    have h5 := le_abs_self r
    rintro (i | i) l v t y ht
    · have ht : max R 0 + |r| < -1 * t := ht
      have h6 : t < 0 := by linarith
      refine Eq.trans ?_ ((W.toEnd (.inl i)).term_one_map v
        (((W.toEnd (.inl i)).mem_times t).2 (neg_one_mul t ▸ neg_pos.2 h6)) y).symm
      refine (congrArg _ ((hr i (t, y)).1 h6)).trans ((h1 i ?_ v l y).trans ?_)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs (t - r))
      · exact congrArg (fun x => (N i).pathEquiv (0, fun _ => (N i).perturbation x) (0, y))
          ((hr' i v t).1 h6).2.symm
    · have ht : max R 0 + |r| < 1 * t := ht
      have h6 : 0 < t := by linarith
      refine Eq.trans ?_ ((W.toEnd (.inr i)).term_one_map v
        (((W.toEnd (.inr i)).mem_times t).2 ((one_mul t).symm ▸ h6)) y).symm
      refine (congrArg _ ((hr i (t, y)).2 h6)).trans ((h1 i ?_ v l y).trans ?_)
      · exact lt_of_lt_of_le (by linarith) (le_abs_self (t + r))
      · exact congrArg (fun x => (N i).pathEquiv (0, fun _ => (N i).perturbation x) (0, y))
          ((hr' i v t).2 h6).2.symm

end Cobordism.IsCylinder

end FurtherProofs.MonopoleKnot.SpincBundle
