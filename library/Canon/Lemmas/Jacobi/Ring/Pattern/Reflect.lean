/-
Patterns of clusters whose integral vanishes.
-/
import Canon.Lemmas.Jacobi.Invariance.EdgeExchange
import Canon.Lemmas.Jacobi.Ring.Pattern.Vanish

/-!
# Patterns whose integral vanishes

A trivalent vertex with exactly two edges inside its cluster can be reflected in the middle of the
other ends of these edges, which changes the sign of the form.  With the patterns whose form
vanishes this leaves the admissible ones: every cluster of several vertices is connected by edges,
sends no edge outside and has a leg on another lap than its anchor.

## Main definitions

* `Jacobi.ThinRing.Pattern.Admissible`

## Main results

* `Jacobi.ThinRing.Pattern.measurableSet_limitDomain`
* `Jacobi.ThinRing.Pattern.setIntegral_eq_zero_of_twoEdges`
* `Jacobi.ThinRing.Pattern.setIntegral_eq_zero_of_not_admissible`
* `Jacobi.ThinRing.Pattern.setIntegral_sorted_eq_zero_of_not_admissible`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace Jacobi.ThinRing.Pattern

open Convergence (Config configBasis pair_involutive mem_iff_pair_notMem)
open Invariance (slotMap)

variable {R : RingData} {t s : ℕ} {P : Pattern t s R.laps}

theorem edgeValue_pair (P : Pattern t s R.laps) (D : Diagram (Fin t) (Fin s)) (ε : ℝ)
    (y : Config t s) (h : HalfEdge (Fin t) (Fin s)) :
    P.edgeValue D ε y (D.pair h) = -P.edgeValue D ε y h := by
  unfold edgeValue
  rw [D.pair_pair]
  by_cases e : P.anchor (Diagram.vertexOf (D.pair h)) = P.anchor (Diagram.vertexOf h)
  · rw [if_pos e, if_pos e.symm, neg_sub]
  · rw [if_neg e, if_neg fun e' => e e'.symm, neg_sub]

theorem measurable_param_zero (P : Pattern t s R.laps) (l : Fin s) :
    Measurable fun y : Config t s => P.param 0 y l := by
  unfold param
  split_ifs
  · exact (measurable_pi_apply l).comp measurable_fst
  · exact ((((contDiff_anchorParam P l).continuous.comp
      ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).measurable.add_const _).add
        (((measurable_pi_apply l).comp measurable_fst).const_mul 0))

theorem measurable_offset (P : Pattern t s R.laps) (l : Fin s) :
    Measurable fun y : Config t s => P.offset y l := by
  unfold offset
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply l).comp measurable_fst

/-- The coordinates with the parameters of the legs in a given order form a measurable set. -/
theorem measurableSet_pairwise_limitBefore (P : Pattern t s R.laps) (r : List (Fin s)) :
    MeasurableSet {y : Config t s | r.Pairwise (P.LimitBefore y)} := by
  have hb : ∀ a b, MeasurableSet {y : Config t s | P.LimitBefore y a b} := fun a b =>
    (measurableSet_lt (measurable_param_zero P a) (measurable_param_zero P b)).union
      ((measurableSet_eq_fun (measurable_param_zero P a) (measurable_param_zero P b)).inter
        (measurableSet_lt (measurable_offset P a) (measurable_offset P b)))
  simp only [List.pairwise_iff_getElem, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
    fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => hb _ _

/-- The coordinates allowed at distance zero form a measurable set. -/
theorem measurableSet_limitDomain (P : Pattern t s R.laps) : MeasurableSet P.limitDomain := by
  have h1 : MeasurableSet {y : Config t s | ∀ l, P.param 0 y l ∈ Ioo 0 (2 * Real.pi)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun l => measurable_param_zero P l measurableSet_Ioo
  have h2 : MeasurableSet {y : Config t s | ∃ r : List (Fin s),
      r.IsRotated (List.finRange s) ∧ r.Pairwise (P.LimitBefore y)} := by
    simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun r => ?_
    by_cases hr : r.IsRotated (List.finRange s)
    · simpa [hr] using measurableSet_pairwise_limitBefore P r
    · simp [hr]
  have h3 : MeasurableSet {y : Config t s | ∀ v w, v ≠ w →
      if P.anchor v = P.anchor w then P.shape 0 y v ≠ P.shape 0 y w
      else basePoint R 0 y (P.anchor v) ≠ basePoint R 0 y (P.anchor w)} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun w => MeasurableSet.iInter
      fun _ => ?_
    by_cases e : P.anchor v = P.anchor w
    · simp only [if_pos e]
      exact (measurableSet_eq_fun (continuous_shape P 0 v).measurable
        (continuous_shape P 0 w).measurable).compl
    · simp only [if_neg e]
      exact (measurableSet_eq_fun (continuous_basePoint 0 _).measurable
        (continuous_basePoint 0 _).measurable).compl
  exact h1.inter (h2.inter h3)

theorem anchorParam_add_slot (P : Pattern t s R.laps) (y : Config t s) (i : Fin t) (X : Space)
    (l : Fin s) : P.anchorParam (y + slotMap i X) l = P.anchorParam y l := by
  simp [anchorParam, Invariance.slotMap_apply]

theorem shape_add_slot (P : Pattern t s R.laps) (ε : ℝ) (y : Config t s) {i : Fin t} (X : Space)
    {v : Fin t ⊕ Fin s} (hv : v ≠ Sum.inl i) :
    P.shape ε (y + slotMap i X) v = P.shape ε y v := by
  by_cases h : P.IsAnchor v
  · simp [shape_anchor ε _ h]
  rcases v with k | l
  · simp [shape, h, Invariance.slotMap_apply, show k ≠ i from fun e => hv (e ▸ rfl)]
  · simp only [shape, if_neg h, Sum.elim_inr, anchorParam_add_slot]
    simp [Invariance.slotMap_apply]

theorem basePoint_add_slot (ε : ℝ) (y : Config t s) {i : Fin t} (X : Space)
    {v : Fin t ⊕ Fin s} (hv : v ≠ Sum.inl i) :
    basePoint R ε (y + slotMap i X) v = basePoint R ε y v := by
  rcases v with k | l
  · simp [basePoint, Invariance.slotMap_apply, show k ≠ i from fun e => hv (e ▸ rfl)]
  · simp [basePoint, Invariance.slotMap_apply]

/-- **The reflection.**  The integral vanishes if a trivalent vertex that is no anchor meets exactly
two edges inside its cluster, over any measurable set of parameters of the legs. -/
theorem setIntegral_eq_zero_of_twoEdges (hP : P.Valid) (D : Diagram (Fin t) (Fin s))
    (hD : D.IsLoopFree) {i : Fin t} (hi : ¬P.IsAnchor (Sum.inl i)) {j₀ j₁ j₂ : Fin 3}
    (hj : ∀ j, j = j₀ ∨ j = j₁ ∨ j = j₂) (hj12 : j₁ ≠ j₂)
    (h0 : P.anchor (Diagram.vertexOf (D.pair (Sum.inl (i, j₀)))) ≠ P.anchor (Sum.inl i))
    (h1 : P.anchor (Diagram.vertexOf (D.pair (Sum.inl (i, j₁)))) = P.anchor (Sum.inl i))
    (h2 : P.anchor (Diagram.vertexOf (D.pair (Sum.inl (i, j₂)))) = P.anchor (Sum.inl i))
    {U : Set (Config t s)} (hUm : MeasurableSet U) (hU : ∀ y y', y.1 = y'.1 → y ∈ U → y' ∈ U) :
    ∫ y in P.limitDomain ∩ U, P.density D 0 y = 0 := by
  classical
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  set hb : HalfEdge (Fin t) (Fin s) := Sum.inl (i, j₁) with hbdef
  set hk : HalfEdge (Fin t) (Fin s) := Sum.inl (i, j₂) with hkdef
  set p := Diagram.vertexOf (D.pair hb) with hp'
  set q := Diagram.vertexOf (D.pair hk) with hq'
  have hp : p ≠ Sum.inl i := hD hb
  have hq : q ≠ Sum.inl i := hD hk
  set Pr : Config t s →L[ℝ] Space := (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ (Fin s → ℝ) (Fin t → Space))
  set g : Config t s → Space := fun y => P.shape 0 y p + P.shape 0 y q with hgdef
  set σ : Config t s → Config t s :=
    fun y => y + slotMap i (g y - (2 : ℝ) • Pr y) with hσdef
  have hsi : ∀ y : Config t s, P.shape 0 y (Sum.inl i) = y.2 i := fun y => shape_vertex 0 y hi
  have hσi : ∀ y, P.shape 0 (σ y) (Sum.inl i) = g y - P.shape 0 y (Sum.inl i) := fun y => by
    rw [hsi, hsi]
    simp [hσdef, Invariance.slotMap_apply, Pr]
    module
  have hσv : ∀ y v, v ≠ Sum.inl i → P.shape 0 (σ y) v = P.shape 0 y v :=
    fun y v hv => shape_add_slot P 0 y _ hv
  have hσb : ∀ y v, basePoint R 0 (σ y) (P.anchor v) = basePoint R 0 y (P.anchor v) :=
    fun y v => basePoint_add_slot 0 y _ fun e => hi (e ▸ hP.idem v)
  have hσ1 : ∀ y : Config t s, (σ y).1 = y.1 := fun y => by
    simp [hσdef, Invariance.slotMap_apply]
  have hinvol : ∀ y, σ (σ y) = y := fun y => by
    have hg : g (σ y) = g y := by simp only [hgdef, hσv y p hp, hσv y q hq]
    have hPr : Pr (σ y) = g y - Pr y := by
      have := hσi y
      rw [hsi, hsi] at this
      simpa [Pr] using this
    show σ y + slotMap i (g (σ y) - (2 : ℝ) • Pr (σ y)) = y
    rw [hg, hPr, hσdef]
    rw [add_assoc, ← map_add, add_eq_left]
    exact (congrArg _ (by module)).trans (map_zero _)
  have hgd : Differentiable ℝ g := fun y =>
    (((contDiff_shape P p).differentiable one_ne_zero _).comp y
      (hasFDerivAt_prodMk_right (0 : ℝ) y).differentiableAt).add
    (((contDiff_shape P q).differentiable one_ne_zero _).comp y
      (hasFDerivAt_prodMk_right (0 : ℝ) y).differentiableAt)
  have hσd : ∀ y, HasFDerivAt σ (ContinuousLinearMap.id ℝ _ +
      (slotMap i).comp (fderiv ℝ g y - (2 : ℝ) • Pr)) y := fun y =>
    (hasFDerivAt_id y).add ((slotMap i).hasFDerivAt.comp y
      ((hgd y).hasFDerivAt.sub (Pr.hasFDerivAt.const_smul (2 : ℝ))))
  have hdet : ∀ y, (fderiv ℝ σ y).det = -1 := fun y => by
    have hΛ : ∀ X, fderiv ℝ g y (slotMap i X) = 0 := fun X => by
      have h1 : HasDerivAt (fun r : ℝ => y + r • slotMap i X) (slotMap i X) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (slotMap (s := s) i X)).const_add y
      have h2 := (hgd y).hasFDerivAt.comp_hasDerivAt_of_eq
        (f := fun r : ℝ => y + r • slotMap i X) (0 : ℝ) h1 (by simp)
      refine h2.unique ((hasDerivAt_const (0 : ℝ) (g y)).congr_of_eventuallyEq
        (Eventually.of_forall fun r => ?_))
      simp only [Function.comp_apply, hgdef, ← map_smul, shape_add_slot P 0 y _ hp,
        shape_add_slot P 0 y _ hq]
    rw [(hσd y).fderiv]
    exact Invariance.det_reflection i (fderiv ℝ g y : Config t s →ₗ[ℝ] Space) hΛ
  have hrest : ∀ h, h ≠ hb → h ≠ hk → h ≠ D.pair hb → h ≠ D.pair hk → ∀ y,
      P.edgeValue D 0 (σ y) h = P.edgeValue D 0 y h := fun h n1 n2 n3 n4 y => by
    simp only [edgeValue_zero]
    by_cases e : P.anchor (Diagram.vertexOf (D.pair h)) = P.anchor (Diagram.vertexOf h)
    · have only : ∀ h', Diagram.vertexOf h' = Sum.inl i →
          P.anchor (Diagram.vertexOf (D.pair h')) = P.anchor (Diagram.vertexOf h') →
            h' = hb ∨ h' = hk := by
        rintro (⟨k, j⟩ | l) hh he
        · obtain rfl : k = i := by simpa [Diagram.vertexOf] using hh
          rcases hj j with rfl | rfl | rfl
          exacts [absurd he h0, Or.inl rfl, Or.inr rfl]
        · simp [Diagram.vertexOf] at hh
      have m1 : Diagram.vertexOf h ≠ Sum.inl i := fun hv => (only h hv e).elim n1 n2
      have m2 : Diagram.vertexOf (D.pair h) ≠ Sum.inl i := fun hv =>
        (only (D.pair h) hv (by rw [D.pair_pair]; exact e.symm)).elim
          (fun e' => n3 (by rw [← e', D.pair_pair])) fun e' => n4 (by rw [← e', D.pair_pair])
      simp only [if_pos e, hσv y _ m1, hσv y _ m2]
    · simp only [if_neg e, hσb]
  have hfour : ∀ y, P.edgeValue D 0 (σ y) hb = -P.edgeValue D 0 y hk ∧
      P.edgeValue D 0 (σ y) hk = -P.edgeValue D 0 y hb := fun y => by
    have vb : Diagram.vertexOf hb = Sum.inl i := rfl
    have vk : Diagram.vertexOf hk = Sum.inl i := rfl
    simp only [edgeValue_zero, vb, vk, ← hp', ← hq', if_pos h1, if_pos h2, hσi, hσv y p hp,
      hσv y q hq, hgdef]
    exact ⟨by module, by module⟩
  have hdens : ∀ y, P.density D 0 (σ y) = -P.density D 0 y := fun y => by
    have hpI := pair_involutive D
    have hT := mem_iff_pair_notMem (Invariance.isEdgeDirection_edgeTails D)
    have hcomp : ∀ h, (fderiv ℝ (fun z => P.edgeValue D 0 z h) (σ y) :
        Config t s →ₗ[ℝ] Space).comp (fderiv ℝ σ y : Config t s →ₗ[ℝ] Config t s) =
          (fderiv ℝ (fun z => P.edgeValue D 0 (σ z) h) y : Config t s →ₗ[ℝ] Space) := fun h => by
      rw [show (fun z => P.edgeValue D 0 (σ z) h) = (fun z => P.edgeValue D 0 z h) ∘ σ from rfl,
        fderiv_comp y (differentiable_edgeValue P D 0 h _) (hσd y).differentiableAt]
      rfl
    have h := Convergence.pairForm_comp hpI hT (fun h => P.edgeValue D 0 (σ y) h)
      (fun h => (fderiv ℝ (fun z => P.edgeValue D 0 z h) (σ y) : Config t s →ₗ[ℝ] Space))
      configBasis (fderiv ℝ σ y : Config t s →ₗ[ℝ] Config t s)
    simp only [hcomp] at h
    rw [show LinearMap.det (fderiv ℝ σ y : Config t s →ₗ[ℝ] Config t s) = -1 from hdet y,
      neg_one_mul, Convergence.pairForm_fderiv_exchange hpI hT (hb := hb) (hk := hk)
        (by simp [hbdef, hkdef, hj12]) (fun e => hq (by rw [hq', ← e]; rfl))
        (g := fun h z => P.edgeValue D 0 z h) (g' := fun h z => P.edgeValue D 0 (σ z) h)
        (fun h z => edgeValue_pair P D 0 z h) (fun h z => edgeValue_pair P D 0 (σ z) h)
        (fun z => (hfour z).1) (fun z => (hfour z).2) hrest] at h
    simp only [density]
    rw [h, mul_neg, neg_neg]
  set W := P.limitDomain ∩ U
  set W' := W ∩ σ ⁻¹' W
  have hσc : Continuous σ :=
    continuous_iff_continuousAt.2 fun y => (hσd y).continuousAt
  have hWm : MeasurableSet W := (measurableSet_limitDomain P).inter hUm
  have hW'm : MeasurableSet W' := hWm.inter (hσc.measurable hWm)
  have hnull : volume (W \ W') = 0 := by
    refine measure_mono_null (t := ⋃ x ∈ Finset.univ.erase (Sum.inl i : Fin t ⊕ Fin s),
      {y : Config t s | y.2 i = g y - P.shape 0 y x})
      (fun y hy => ?_) ((measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun x hx =>
        Invariance.volume_slot_eq_zero i (fun y => (hgd y).sub
          (((contDiff_shape P x).differentiable one_ne_zero _).comp y
            (hasFDerivAt_prodMk_right (0 : ℝ) y).differentiableAt)) fun y X => by
            simp only [hgdef, shape_add_slot P 0 y X hp, shape_add_slot P 0 y X hq,
              shape_add_slot P 0 y X (Finset.mem_erase.1 hx).1])
    obtain ⟨⟨hyW, hyU⟩, hyn⟩ := hy
    by_contra hnot
    simp only [mem_iUnion, not_exists, Finset.mem_erase, Finset.mem_univ, and_true] at hnot
    refine hyn ⟨⟨hyW, hyU⟩, ⟨?_, ?_, fun v w hvw => ?_⟩, hU y (σ y) (hσ1 y).symm hyU⟩
    · intro l
      simpa [param, anchorParam, hσ1] using hyW.1 l
    · have e : P.LimitBefore (σ y) = P.LimitBefore y := by
        funext a b
        simp [LimitBefore, param, offset, anchorParam, hσ1]
      rw [e]
      exact hyW.2.1
    · have h := hyW.2.2 v w hvw
      split_ifs with e
      · rw [if_pos e] at h
        rcases eq_or_ne v (Sum.inl i) with rfl | nv
        · rw [hσi, hσv y w hvw.symm, hsi]
          exact fun e' => hnot w hvw.symm (show y.2 i = _ by rw [← e']; abel)
        rcases eq_or_ne w (Sum.inl i) with rfl | nw
        · rw [hσi, hσv y v nv, hsi]
          exact fun e' => hnot v nv (show y.2 i = _ by rw [e']; abel)
        · rwa [hσv y v nv, hσv y w nw]
      · rw [if_neg e] at h
        rwa [hσb, hσb]
  have hWW' : W =ᵐ[volume] W' :=
    ae_eq_set.2 ⟨hnull, by simp [W', Set.sdiff_eq_empty.2 (inter_subset_left (s := W))]⟩
  rw [setIntegral_congr_set hWW']
  have himage : σ '' W' = W' := by
    ext y
    refine ⟨?_, fun hy => ⟨σ y, ⟨hy.2, ?_⟩, hinvol y⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.2, by simpa [hinvol] using hy.1⟩
    · simpa [hinvol] using hy.1
  have hsub := integral_image_eq_integral_abs_det_fderiv_smul volume hW'm (f' := fderiv ℝ σ)
    (fun y _ => (hσd y).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (Function.Involutive.injective hinvol).injOn (P.density D 0)
  rw [himage] at hsub
  have hneg : ∫ y in W', |(fderiv ℝ σ y).det| • P.density D 0 (σ y) =
      -∫ y in W', P.density D 0 y := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hW'm fun y _ => ?_
    rw [hdet, abs_neg, abs_one, one_smul, hdens]
  linarith

/-- A cluster of several vertices is connected by edges, sends no edge outside and has a leg on
another lap than its anchor. -/
structure Admissible (P : Pattern t s R.laps) (D : Diagram (Fin t) (Fin s)) : Prop where
  exists_lap : ∀ v, ¬P.IsAnchor v →
    ∃ l, P.anchor (Sum.inr l) = P.anchor v ∧ ¬(R.laps : ℤ) ∣ P.winding l
  closed : ∀ h v, ¬P.IsAnchor v → P.anchor (Diagram.vertexOf h) = P.anchor v →
    P.anchor (Diagram.vertexOf (D.pair h)) = P.anchor v
  linked : ∀ v, Relation.ReflTransGen (fun a b => P.anchor a = P.anchor b ∧
    ∃ h, Diagram.vertexOf h = a ∧ Diagram.vertexOf (D.pair h) = b) v (P.anchor v)

/-- **Only admissible patterns contribute**, over any measurable set of parameters of the
legs. -/
theorem setIntegral_eq_zero_of_not_admissible (hP : P.Valid) (D : Diagram (Fin t) (Fin s))
    (hD : D.IsLoopFree) (hA : ¬P.Admissible D) {U : Set (Config t s)} (hUm : MeasurableSet U)
    (hU : ∀ y y', y.1 = y'.1 → y ∈ U → y' ∈ U) :
    ∫ y in P.limitDomain ∩ U, P.density D 0 y = 0 := by
  classical
  by_contra hne
  have hzero : ¬∀ y ∈ P.limitDomain, P.density D 0 y = 0 := fun h =>
    hne (setIntegral_eq_zero_of_forall_eq_zero fun y hy => h y hy.1)
  have hlap : ∀ v, ¬P.IsAnchor v →
      ∃ l, P.anchor (Sum.inr l) = P.anchor v ∧ ¬(R.laps : ℤ) ∣ P.winding l := fun v hv => by
    by_contra h
    push Not at h
    exact hzero fun y hy => density_eq_zero_of_sameLap hP D (v₀ := v) rfl (fun e => hv e.symm) h hy
  have hleg : ∀ v, ¬P.IsAnchor v → ∃ a, P.anchor v = Sum.inr a := fun v hv => by
    obtain ⟨l, hl, -⟩ := hlap v hv
    exact hl ▸ exists_anchor_leg hP l
  set step : Fin t ⊕ Fin s → Fin t ⊕ Fin s → Prop := fun a b => P.anchor a = P.anchor b ∧
    ∃ h, Diagram.vertexOf h = a ∧ Diagram.vertexOf (D.pair h) = b with hstep
  have hlink : ∀ v, Relation.ReflTransGen step v (P.anchor v) := fun v => by
    by_contra hv
    have hna : ¬P.IsAnchor v := fun h => hv (by rw [show P.anchor v = v from h])
    obtain ⟨a, ha⟩ := hleg v hna
    refine hzero fun y _ => density_eq_zero_of_part hP D (a := a) (v₀ := v)
      (C := fun w => P.anchor w = Sum.inr a ∧ ¬Relation.ReflTransGen step w (Sum.inr a))
      ⟨ha, fun h => hv (by rwa [ha])⟩ (fun w hw => ⟨hw.1, fun e => hw.2 (by rw [e])⟩) ?_ y
    intro h hh he
    exact ⟨he, fun hr => hh.2 (Relation.ReflTransGen.head ⟨hh.1.trans he.symm, h, rfl, rfl⟩ hr)⟩
  have hin : ∀ v, ¬P.IsAnchor v → ∀ w, P.anchor w = P.anchor v →
      ∃ h, Diagram.vertexOf h = w ∧
        P.anchor (Diagram.vertexOf (D.pair h)) = P.anchor (Diagram.vertexOf h) := by
    intro v hv w hw
    by_cases hwa : P.IsAnchor w
    · rcases Relation.ReflTransGen.cases_tail (hlink v) with e | ⟨b, -, hb⟩
      · exact absurd e hv
      · obtain ⟨hab, h, h1, h2⟩ := hb
        exact ⟨D.pair h, h2.trans (hw.symm.trans hwa), by rw [D.pair_pair, h1, h2]; exact hab⟩
    · rcases Relation.ReflTransGen.cases_head (hlink w) with e | ⟨b, hb, -⟩
      · exact absurd e.symm hwa
      · obtain ⟨hab, h, h1, h2⟩ := hb
        exact ⟨h, h1, by rw [h1, h2]; exact hab.symm⟩
  refine hA ⟨hlap, fun h v hv hh => ?_, hlink⟩
  obtain ⟨g, hg, hgin⟩ := hin v hv _ hh
  by_contra hout
  have hout' : P.anchor (Diagram.vertexOf (D.pair h)) ≠ P.anchor (Diagram.vertexOf h) :=
    fun e => hout (e.trans hh)
  rcases h with ⟨i, j₀⟩ | l
  · have hv0 : Diagram.vertexOf (Sum.inl (i, j₀) : HalfEdge (Fin t) (Fin s)) = Sum.inl i := rfl
    rw [hv0] at hh hout' hg
    have hi : ¬P.IsAnchor (Sum.inl i) := fun hi => by
      obtain ⟨a, ha⟩ := hleg v hv
      rw [show P.anchor (Sum.inl i) = Sum.inl i from hi, ha] at hh
      simp at hh
    rcases g with ⟨k, j₁⟩ | l
    · obtain rfl : k = i := by simpa [Diagram.vertexOf] using hg
      have hne' : j₁ ≠ j₀ := fun e => hout' (e ▸ hgin)
      have hex : ∀ a b : Fin 3, b ≠ a → ∃ c, (∀ j, j = a ∨ j = b ∨ j = c) ∧ b ≠ c ∧ c ≠ a := by
        decide
      obtain ⟨j₂, hj, hj12, hj20⟩ := hex j₀ j₁ hne'
      by_cases h2 : P.anchor (Diagram.vertexOf (D.pair (Sum.inl (k, j₂)))) =
          P.anchor (Sum.inl k)
      · exact hne (setIntegral_eq_zero_of_twoEdges hP D hD hi hj hj12 hout' hgin h2 hUm hU)
      · refine hzero fun y hy => density_eq_zero_of_oneEdge hP D hD hi hgin (fun j hj' => ?_) hy
        rcases hj j with rfl | rfl | rfl
        exacts [hout', absurd rfl hj', h2]
    · simp [Diagram.vertexOf] at hg
  · rcases g with ⟨k, j⟩ | l'
    · simp [Diagram.vertexOf] at hg
    · obtain rfl : l' = l := by simpa [Diagram.vertexOf] using hg
      exact hout' hgin

/-- Only admissible patterns contribute to the integrals over increasing parameters. -/
theorem setIntegral_sorted_eq_zero_of_not_admissible (hP : P.Valid) (D : Diagram (Fin t) (Fin s))
    (hD : D.IsLoopFree) (hA : ¬P.Admissible D) :
    ∫ y in P.limitDomain ∩ {y | (List.finRange s).Pairwise (P.LimitBefore y)},
      P.density D 0 y = 0 := by
  refine setIntegral_eq_zero_of_not_admissible hP D hD hA
    (measurableSet_pairwise_limitBefore P _) fun y y' hy h => ?_
  have e : P.LimitBefore y' = P.LimitBefore y := by
    funext a b
    simp [LimitBefore, param, offset, anchorParam, hy]
  simpa [e] using h

end Jacobi.ThinRing.Pattern

end
