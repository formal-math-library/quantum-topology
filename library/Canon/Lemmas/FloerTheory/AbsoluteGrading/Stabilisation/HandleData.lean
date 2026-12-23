/-
Data of a push and a section on a surface and on its sum with a handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CarriedPush
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.ConjugatePush
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.IndexSplit
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Section
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Triple
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.SectionShift
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TransverseTriple

/-!
# Data on the sum

A triple with a handle has data on the old surface and on the sum that agree through the old
piece along the old circles.  A field of the sum transverse to all the circles is read on the old
surface, a section of the old surface is continued over the handle, and one small time keeps all
that is asked.

## Main results

* `FloerTheory.AbsoluteGrading.eventually_push_mem`,
  `FloerTheory.AbsoluteGrading.eventually_pushApart_of_disjoint`: compact sets at small times.
* `FloerTheory.AbsoluteGrading.IsHandleSetting.exists_handleData`: the data.
-/

open Set Filter Metric Manifold3 FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Stab HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerTheory.AbsoluteGrading

section SmallTimes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {Φ : ℝ → S → S} {V : S → ℂ}

/-- A compact set is kept in an open one at small times. -/
theorem eventually_push_mem (hΦ : IsPush Φ V) {K O : Set S} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t, |t| ≤ |s| → ∀ p ∈ K, Φ t p ∈ O := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ K, Φ t p ∈ O :=
    hK.eventually_forall_of_forall_eventually fun p hp =>
      (hΦ.continuous.continuousAt (x := ((0 : ℝ), p))).eventually_mem
        (hO.mem_nhds (by simpa [hΦ.apply_zero] using hKO hp))
  obtain ⟨ε, hε, hεK⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs t ht p hp
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  exact hεK (by rw [Real.dist_eq, sub_zero]; exact ht.trans_lt hs) p hp

/-- Disjoint compact sets are pushed apart at small times. -/
theorem eventually_pushApart_of_disjoint [T2Space S] (hΦ : IsPush Φ V) {A B : Set S}
    (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) :
    ∀ᶠ s in 𝓝 (0 : ℝ), PushApart Φ A B s := by
  have h : ∀ᶠ x : ℝ × ℝ in 𝓝 0, ∀ y ∈ A ×ˢ B, Φ x.1 y.1 ≠ Φ x.2 y.2 := by
    refine (hA.prod hB).eventually_forall_of_forall_eventually fun y hy => ?_
    have h₁ : Continuous fun w : (ℝ × ℝ) × S × S => Φ w.1.1 w.2.1 :=
      hΦ.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))
    have h₂ : Continuous fun w : (ℝ × ℝ) × S × S => Φ w.1.2 w.2.2 :=
      hΦ.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))
    exact (isOpen_ne_fun h₁ h₂).mem_nhds (x := ((0 : ℝ × ℝ), y))
      (by simpa [hΦ.apply_zero] using hAB.ne_of_mem hy.1 hy.2)
  obtain ⟨ε, hε, hεx⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs t t' ht ht' _ _ p hp q hq
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  exact hεx (y := (t, t')) (by simpa [Prod.dist_eq] using max_lt (ht.trans_lt hs) (ht'.trans_lt hs))
    (p, q) ⟨hp, hq⟩

end SmallTimes

variable {D : PointedDiagram} {C : BoundaryCoordinates D.Surface 1} {z : D.Surface}
  {a b c : Fin D.d → Circle → D.Surface} {δ : Fin 3 → Circle → AngleTorus}

/-- **Data on the two surfaces exist** for a triple with a handle. -/
theorem IsHandleSetting.exists_handleData (h : IsHandleSetting C z a b c δ) :
    ∃ I W I' W', IsHandleData C z a b c δ I W I' W' := by
  classical
  have hS := h.isPointedTriple
  obtain ⟨hSo, hA', hB', hC', hab', hac', hbc', ht'⟩ := hS
  obtain ⟨ho, ha, hb, hc, hab, hac, hbc, -⟩ := h.triple
  have : CompactSpace D.Surface := ho.compactSpace
  have : ConnectedSpace D.Surface := ho.connectedSpace
  have : CompactSpace (ModelSurface C) := hSo.compactSpace
  have hzs : z ∈ (oldMap C).source := mem_oldMap_source h.basepoint_notMem
  -- the three families and the points
  set G : Fin 3 → Fin D.d → Circle → D.Surface := ![a, b, c] with hG
  have hGmem : ∀ {g}, g = a ∨ g = b ∨ g = c → ∃ j, G j = g := fun {g} hg => by
    rcases hg with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hattach : ∀ j, IsAttachingFamily (G j) z := fun j => by
    fin_cases j; exacts [ha, hb, hc]
  have hGns : ∀ j k t, G j k t ∉ (C.coord 0).source := fun j k t => by
    fin_cases j
    exacts [(h.notMem_source k t).1, (h.notMem_source k t).2.1, (h.notMem_source k t).2.2]
  have hGs : ∀ j k t, G j k t ∈ (oldMap C).source := fun j k t => mem_oldMap_source (hGns j k t)
  have hattach' : ∀ j i, IsAttachingFamily (modelCircles D C (G j) (δ i)) (oldMap C z) :=
    fun j i => isAttachingFamily_modelCircles h.target (hattach j) (hGns j) h.basepoint_notMem
      h.handle i
  set U : Set D.Surface := circleSet a ∪ circleSet b ∪ circleSet c with hU
  have hinU : ∀ j k t, G j k t ∈ U := fun j k t => by
    fin_cases j
    exacts [Or.inl (Or.inl (mem_iUnion.2 ⟨k, t, rfl⟩)), Or.inl (Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩)),
      Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩)]
  have hUcases : ∀ p ∈ U, ∃ j k t, G j k t = p := fun p hp => by
    rcases hp with (hp | hp) | hp <;> obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
    exacts [⟨0, k, t, rfl⟩, ⟨1, k, t, rfl⟩, ⟨2, k, t, rfl⟩]
  have hUns : ∀ p ∈ U, p ∉ (C.coord 0).source := fun p hp => by
    obtain ⟨j, k, t, rfl⟩ := hUcases p hp; exact hGns j k t
  have hUs : U ⊆ (oldMap C).source := fun p hp => mem_oldMap_source (hUns p hp)
  have hUc : IsCompact U := by
    refine (IsCompact.union (IsCompact.union ?_ ?_) ?_) <;> refine isCompact_iUnion fun k => ?_
    exacts [isCompact_range (ha.isCurveFamily.continuous k),
      isCompact_range (hb.isCurveFamily.continuous k),
      isCompact_range (hc.isCurveFamily.continuous k)]
  -- the handle
  set N : Set (ModelSurface C) := newMap C '' ⋃ i, range (δ i) with hN
  have hδc : ∀ i, Continuous (δ i) := fun i =>
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2
      (h.handle.contMDiff i).continuous
  have hδs : (⋃ i, range (δ i)) ⊆ (newMap C).source := by
    simp only [iUnion_subset_iff, range_subset_iff]
    exact fun i t => mem_newMap_source h.target (h.handle.notMem i t)
  have hNc : IsCompact N :=
    (isCompact_iUnion fun i => isCompact_range (hδc i)).image_of_continuousOn
      ((newMap C).continuousOn.mono hδs)
  have hNt : N ⊆ (newMap C).target := image_subset_iff.2 fun y hy => (newMap C).map_source (hδs hy)
  have hUN : Disjoint (oldMap C '' U) N := by
    refine disjoint_left.2 (forall_mem_image.2 fun p hp => ?_)
    refine oldMap_notMem_newMap_image C (hUs hp) (disjoint_right.2 ?_) h.target
    simp only [mem_iUnion, mem_range, forall_exists_index]
    rintro _ i t rfl
    exact h.handle.notMem i t
  -- the field and the push of the sum
  have htriple : ∀ i j k r s t, modelCircles D C a (δ 0) i r = modelCircles D C b (δ 1) j s →
      modelCircles D C b (δ 1) j s ≠ modelCircles D C c (δ 2) k t := fun i j k r s t e e' =>
    (Set.ext_iff.1 ht' (modelCircles D C b (δ 1) j s)).1 ⟨⟨mem_iUnion.2 ⟨i, r, e⟩,
      mem_iUnion.2 ⟨j, s, rfl⟩⟩, mem_iUnion.2 ⟨k, t, e'.symm⟩⟩
  obtain ⟨V', hV', hPa, hPb, hPc⟩ := exists_transverse_triple hA'.isCurveFamily hB'.isCurveFamily
    hC'.isCurveFamily hab'.crosses hbc'.crosses hac'.crosses htriple (sa := fun _ => 1)
    (sb := fun _ => 1) (sc := fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_ne_zero)
    fun _ => one_ne_zero
  obtain ⟨Φ', hΦ'⟩ := exists_push hV'
  have hold : ∀ j k t,
      0 < (1 : ℝ) * (conj (velocity (oldMap C ∘ G j k) t) * V' (oldMap C (G j k t))).im := by
    intro j k t
    fin_cases j
    · simpa [hG, modelCircles] using hPa (Fin.castSucc k) t
    · simpa [hG, modelCircles] using hPb (Fin.castSucc k) t
    · simpa [hG, modelCircles] using hPc (Fin.castSucc k) t
  have hnew : ∀ i t,
      0 < (1 : ℝ) * (conj (velocity (newMap C ∘ δ i) t) * V' (newMap C (δ i t))).im := by
    intro i t
    fin_cases i
    · simpa [modelCircles] using hPa (Fin.last _) t
    · simpa [modelCircles] using hPb (Fin.last _) t
    · simpa [modelCircles] using hPc (Fin.last _) t
  have hP' : ∀ j i, PointsTo (modelCircles D C (G j) (δ i)) (fun _ => 1) V' := fun j i k t => by
    induction k using Fin.lastCases with
    | last => simpa [modelCircles] using hnew i t
    | cast k => simpa [modelCircles] using hold j k t
  -- they are read on the old surface
  obtain ⟨Φ, V, hΦ, ⟨ε, hε, hagree⟩, hV⟩ := exists_carriedPush (oldMap C).symm
    (contMDiffOn_oldMap_real C).2 hΦ' (hUc.image_of_continuousOn ((oldMap C).continuousOn.mono hUs))
    (image_subset_iff.2 fun p hp => (oldMap C).map_source (hUs hp))
  have hVU : ∀ p ∈ U, V p = V' (oldMap C p) := fun p hp => by
    have e := hV _ ⟨p, hp, rfl⟩
    rw [(oldMap C).left_inv (hUs hp), mfderiv_oldMap_symm C (hUs hp)] at e
    exact e
  have hP : ∀ j, PointsTo (G j) (fun _ => 1) V := fun j k t => by
    rw [hVU _ (hinU j k t), ← velocity_oldMap_comp C (hGs j k) t]
    exact hold j k t
  -- the sections
  have hd : Dense Uᶜ := by
    have hda := dense_compl_iUnion_range ha.isCurveFamily
    have hdb := dense_compl_iUnion_range hb.isCurveFamily
    have hdc := dense_compl_iUnion_range hc.isCurveFamily
    simp only [hU, circleSet, compl_union]
    exact (hda.inter_of_isOpen_left hdb (isOpen_offFamily ha.isCurveFamily)).inter_of_isOpen_left
      hdc ((isOpen_offFamily ha.isCurveFamily).inter (isOpen_offFamily hb.isCurveFamily))
  obtain ⟨σ, Z, sgn, hσ, hzero, hsgn, hZU, hsum⟩ := exists_quarticSection_off hd
  have hdis : Disjoint (C.coord 0).source U := disjoint_right.2 fun p hp => hUns p hp
  obtain ⟨σ', Z', sgn', hσ', hzero', hsgn', hσo, hσn, hsum'⟩ := exists_handleSection h.target
    hdis hσ hzero hsgn fun p hp h0 => hZU p ((hzero p).1 h0) hp
  have hσU : ∀ p ∈ U, σ' (oldMap C p) = σ p := fun p hp => hσo p (hUns p hp)
  -- the points
  set W : Set D.Surface :=
    circleSet a ∩ circleSet b ∪ circleSet b ∩ circleSet c ∪ circleSet a ∩ circleSet c ∪ {z}
  have hWf : W.Finite :=
    (((finite_curves_inter ha.isCurveFamily hb.isCurveFamily hab.crosses).union
      (finite_curves_inter hb.isCurveFamily hc.isCurveFamily hbc.crosses)).union
      (finite_curves_inter ha.isCurveFamily hc.isCurveFamily hac.crosses)).union
      (finite_singleton z)
  set W' : Set (ModelSurface C) := oldMap C '' W ∪
    ⋃ ij : {ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2},
      newMap C '' (range (δ ij.1.1) ∩ range (δ ij.1.2))
  have hWf' : W'.Finite := (hWf.image _).union <| finite_iUnion fun ij => by
    obtain ⟨p, hp⟩ := h.handle.meet_once ij.1.1 ij.1.2 ij.2
    rw [hp]
    exact (finite_singleton p).image _
  -- the time
  have h₁ : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j : Fin 3,
      PushApart Φ (⋃ k, range (G j k)) (⋃ k, range (G j k)) s ∧
      ∀ p ∈ W, PushApart Φ {p} (⋃ k, range (G j k)) s :=
    eventually_all.2 fun j => (eventually_pushApart_self hΦ (hattach j).isCurveFamily (hP j)).and
      ((eventually_all_finite hWf).2 fun p _ =>
        eventually_pushApart_point hΦ (hattach j).isCurveFamily (hP j) p)
  have h₂ : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ (j i : Fin 3),
      PushApart Φ' (⋃ k, range (modelCircles D C (G j) (δ i) k))
        (⋃ k, range (modelCircles D C (G j) (δ i) k)) s ∧
      ∀ p ∈ W', PushApart Φ' {p} (⋃ k, range (modelCircles D C (G j) (δ i) k)) s :=
    eventually_all.2 fun j => eventually_all.2 fun i =>
      (eventually_pushApart_self hΦ' (hattach' j i).isCurveFamily (hP' j i)).and
      ((eventually_all_finite hWf').2 fun p _ =>
        eventually_pushApart_point hΦ' (hattach' j i).isCurveFamily (hP' j i) p)
  have h₃ := eventually_pushApart_of_disjoint hΦ'
    (hUc.image_of_continuousOn ((oldMap C).continuousOn.mono hUs)) hNc hUN
  have h₄ := eventually_push_mem hΦ' hNc (newMap C).open_target hNt
  have h₅ : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < ε :=
    (continuous_abs.tendsto' 0 0 abs_zero).eventually_lt_const hε
  obtain ⟨s, ⟨⟨e₁, e₂⟩, e₃, e₄, e₅⟩, hs⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds (s := ({0} : Set ℝ)ᶜ)
      ((h₁.and h₂).and (h₃.and (h₄.and h₅)))).and self_mem_nhdsWithin).exists
  refine ⟨⟨Φ, s, V, σ, Z, sgn⟩, W, ⟨Φ', s, V', σ', Z', sgn'⟩, W', ?_⟩
  refine
    { old := ⟨hΦ, isContinuousField_of_isPush hΦ, hs, hσ, hzero, hsgn, Or.inr rfl⟩
      new := ⟨hΦ', hV', hs, hσ', hzero', hsgn', Or.inl ⟨z, Or.inr rfl, rfl⟩⟩
      time := rfl
      oldSystem := fun g hg => ?_
      newSystem := fun g hg i => ?_
      push := fun p hp t hts => ?_
      pushNew := fun i u t hts => e₄ t hts _ ⟨_, mem_iUnion.2 ⟨i, u, rfl⟩, rfl⟩
      field := fun p hp => (hVU p hp).symm
      sect := hσU
      mixed := e₃
      crossings := subset_union_left
      image_subset := subset_union_left
      crossingsNew := fun i j hij q hq => Or.inr (mem_iUnion.2 ⟨⟨(i, j), hij⟩, hq⟩)
      sum_zeros := fun f η hf hη => hsum' f (handleDomain C f η) (fun x hx => hf x hx)
        fun x hx _ => handleDomain_oldMap hf hη hx
      sum_sign := ?_ }
  · obtain ⟨j, rfl⟩ := hGmem hg
    exact ⟨(hattach j).isCurveFamily, hP j, fun k t h0 => hZU _ ((hzero _).1 h0) (hinU j k t),
      (hattach j).2.2.2, (e₁ j).1,
      fun t t' ht ht' htt h0 p hp => (e₁ j).2 p hp t t' ht ht' htt h0 p rfl⟩
  · obtain ⟨j, rfl⟩ := hGmem hg
    refine ⟨(hattach' j i).isCurveFamily, hP' j i, fun k t => ?_, (hattach' j i).2.2.2, (e₂ j i).1,
      fun t t' ht ht' htt h0 p hp => (e₂ j i).2 p hp t t' ht ht' htt h0 p rfl⟩
    induction k using Fin.lastCases with
    | last =>
      simp only [modelCircles, Fin.snoc_last, Function.comp_apply]
      rw [hσn _ (h.handle.notMem i t)]
      norm_num
    | cast k =>
      simp only [modelCircles, Fin.snoc_castSucc, Function.comp_apply]
      rw [hσU _ (hinU j k t)]
      exact fun h0 => hZU _ ((hzero _).1 h0) (hinU j k t)
  · obtain ⟨hm, he⟩ := hagree t (hts.trans e₅.le) _ ⟨p, hp, rfl⟩
    rw [(oldMap C).left_inv (hUs hp)] at he
    dsimp only
    rw [he]
    exact ⟨(oldMap C).map_target hm, ((oldMap C).right_inv hm).symm⟩
  · rw [hsum, ho.eulerCharacteristic_eq_of_punctured]
    simp

end FloerTheory.AbsoluteGrading

end
