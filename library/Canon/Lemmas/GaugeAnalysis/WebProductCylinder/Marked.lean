/-
A marked connection of a three-dimensional bifold, pulled back to its product with the line.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas

/-!
# Connections constant in time

A bifold bundle, a connection on it and a marking of a three-dimensional bifold pull back to the
product with the line.  The lift to `SU(2)` keeps its monodromy: a lift across the product of `w`
with the line would restrict at a time to a lift across `w`.

## Main definitions

* `GaugeAnalysis.WebProductCylinder.marked`: the marked connection constant in time.

## Main results

* `GaugeAnalysis.WebProductCylinder.curvature_form`: its curvature is that of the connection of space.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

noncomputable section

namespace GaugeAnalysis.WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- The product is a product end over each of its windows. -/
def productEnd (g : BifoldMetric A) (o : Option Bool) : ProductEnd (metric g) g (window o) where
  index i := (o, i)
  axes_index _ := rfl
  domain_index _ := rfl
  chart_index i t _ x _ := Prod.ext rfl (congrArg (A.chart i) (spaceProj_joinTime t x))
  gram_index i t _ x _ :=
    congrArg (fun y => blockOne (g.gram i y)) (spaceProj_joinTime t x)

/-- The regular points of the product are those over regular points. -/
theorem isRegularPoint_snd {p : (atlas A).Index} {z : Coord 4}
    (h : (atlas A).IsRegularPoint p z) : A.IsRegularPoint p.2 (spaceProj z) :=
  ⟨h.1.2, isFree_map.1 h.2⟩

/-- Over a window the regular points of the product lie over each regular point. -/
theorem isRegularPoint_join {p : (atlas A).Index} {t : ℝ} {x : Coord 3} (ht : t ∈ window p.1)
    (hx : A.IsRegularPoint p.2 x) : (atlas A).IsRegularPoint p (joinTime t x) :=
  ⟨⟨ht, (spaceProj_joinTime t x).symm ▸ hx.1⟩,
    isFree_map.2 ((spaceProj_joinTime t x).symm ▸ hx.2)⟩

/-- The changes of frames along a change of product charts come from one map on the slice. -/
theorem eventually_frames (P : BifoldBundle A) {p q : (atlas A).Index} {V : Set (Coord 4)}
    {ψ : Coord 4 → Coord 4} (hl : (atlas A).IsLift p q V ψ) {r : Coord 4} (hr : r ∈ V)
    {G : Coord 3 → Coord 3} (hG : G = fun y => spaceProj (ψ (joinTime (r 0) y))) :
    (fun z => P.transition p.2 q.2 (spaceProj z) (spaceProj (ψ z))) =ᶠ[𝓝 r]
      fun z => P.transition p.2 q.2 (spaceProj z) (G (spaceProj z)) := by
  subst hG
  obtain ⟨J, W, hJ, hW, hrJ, hrW, hbox⟩ := exists_box hl hr
  filter_upwards [(hJ.preimage (PiLp.continuous_apply 2 _ (0 : Fin 4))).mem_nhds hrJ,
    (hW.preimage spaceProj.continuous).mem_nhds hrW] with z hz hz'
  have h := (hbox _ hz _ hz').2
  rw [joinTime_spaceProj] at h
  have h' := congrArg spaceProj h
  rw [spaceProj_joinTime] at h'
  exact congrArg _ h'

/-- The bundle pulled back to the product. -/
def bundle (P : BifoldBundle A) : BifoldBundle (atlas A) where
  transition p q z z' := P.transition p.2 q.2 (spaceProj z) (spaceProj z')
  isRotation p q z z' hz hz' h :=
    P.isRotation _ _ _ _ (isRegularPoint_snd hz) (isRegularPoint_snd hz') (congrArg Prod.snd h)
  transition_self p z hz := P.transition_self _ _ (isRegularPoint_snd hz)
  transition_comp p q l x y z hx hy hz h h' :=
    P.transition_comp _ _ _ _ _ _ (isRegularPoint_snd hx) (isRegularPoint_snd hy)
      (isRegularPoint_snd hz) (congrArg Prod.snd h) (congrArg Prod.snd h')
  exists_extension p q V ψ hl := by
    choose K hK hKe using fun t : ℝ => P.exists_extension p.2 q.2 _ _ (isLift_slice hl t)
    refine ⟨fun z => K (z 0) (spaceProj z), fun r hr => ?_, fun r hr hf => ?_⟩
    · obtain ⟨J, W, hJ, hW, hrJ, hrW, hbox⟩ := exists_box hl hr
      have e : (fun z => K (z 0) (spaceProj z)) =ᶠ[𝓝 r] fun z => K (r 0) (spaceProj z) := by
        filter_upwards [(hJ.preimage (PiLp.continuous_apply 2 _ (0 : Fin 4))).mem_nhds hrJ,
          (hW.preimage spaceProj.continuous).mem_nhds hrW] with z hz hz'
        refine Set.EqOn.of_subset_closure (s := W ∩ {y | IsFree (A.axes p.2) y})
          (fun y hy => ?_) ((hK (z 0)).continuousOn.mono fun y hy => (hbox _ hz _ hy).1)
          ((hK (r 0)).continuousOn.mono fun y hy => (hbox _ hrJ _ hy).1) inter_subset_left
          ((BifoldConnection.dense_setOf_isFree (A.axes p.2)).open_subset_closure_inter hW) hz'
        rw [hKe (z 0) y (hbox _ hz _ hy.1).1 hy.2, hKe (r 0) y (hbox _ hrJ _ hy.1).1 hy.2,
          (hbox _ hz _ hy.1).2, spaceProj_joinTime]
      have hc : ContDiffAt ℝ ∞ (K (r 0)) (spaceProj r) :=
        (hK (r 0)).contDiffAt ((isLift_slice hl (r 0)).1.mem_nhds
          ((joinTime_spaceProj r).symm ▸ hr : joinTime (r 0) (spaceProj r) ∈ V))
      exact ((hc.comp r spaceProj.contDiff.contDiffAt).congr_of_eventuallyEq e).contDiffWithinAt
    · change K (r 0) (spaceProj r) = _
      rw [hKe (r 0) _ ((joinTime_spaceProj r).symm ▸ hr : joinTime (r 0) (spaceProj r) ∈ V)
        (isFree_map.1 hf), joinTime_spaceProj]
  nontrivial_action p x hx s hs h1 hfix hst V h hV hxV hc hr := by
    obtain ⟨h0, hs'⟩ := mem_signGroup_map.1 hs
    have hj : Continuous fun y : Coord 3 => joinTime (x 0) y :=
      (contDiff_joinTime.comp (contDiff_const.prodMk contDiff_id)).continuous
    have hxV' : joinTime (x 0) (spaceProj x) ∈ V := (joinTime_spaceProj x).symm ▸ hxV
    refine fun hone => P.nontrivial_action p.2 _ hx.2 _ hs' (fun e => h1 ?_)
      ((signAct_eq_iff h0).1 hfix.symm).2.symm (fun σ hσ hσx => ?_)
      {y | joinTime (x 0) y ∈ V} (fun y => h (joinTime (x 0) y)) (hV.preimage hj) hxV'
      (hc.comp hj.continuousOn fun _ hy => hy) (fun y hy hy' => ?_)
      ((congrArg h (joinTime_spaceProj x)).trans hone)
    · funext k
      cases k using Fin.cases with
      | zero => exact h0
      | succ k => exact congrFun e k
    · rcases hst (Fin.cons 1 σ) (mem_signGroup_map.2 ⟨rfl, by simpa using hσ⟩)
        ((signAct_eq_iff (s := (Fin.cons 1 σ : Fin 4 → ℤˣ)) rfl).2
          ⟨rfl, by simpa using hσx.symm⟩).symm with e | e
      · exact Or.inl (funext fun k => by simpa using congrFun e k.succ)
      · exact Or.inr (funext fun k => by simpa using congrFun e k.succ)
    · rw [hr _ hy (isRegularPoint_join hx.1 hy')]
      simp [spaceProj_signAct]

open Classical in
/-- The form constant in time, without time component. -/
def form (B : FrameOneForm A) : FrameOneForm (atlas A) :=
  fun p z μ => if z 0 ∈ window p.1 then Fin.cases 0 (B p.2 (spaceProj z)) μ else 0

/-- The form on a chart. -/
theorem form_apply (B : FrameOneForm A) {p : (atlas A).Index} {z : Coord 4}
    (hz : z 0 ∈ window p.1) : form B p z 0 = 0 ∧ ∀ k : Fin 3,
      form B p z k.succ = B p.2 (spaceProj z) k := by
  simp [form, hz]

/-- The derivative along time of a function of space is zero, along space that in space. -/
theorem pderiv_spaceProj {F : Coord 3 → End3} {z : Coord 4}
    (h : DifferentiableAt ℝ F (spaceProj z)) :
    pderiv (0 : Fin 4) (fun y => F (spaceProj y)) z = 0 ∧
      ∀ k : Fin 3, pderiv k.succ (fun y => F (spaceProj y)) z = pderiv k F (spaceProj z) := by
  have hd : HasFDerivAt (fun y => F (spaceProj y))
      ((fderiv ℝ F (spaceProj z)).comp spaceProj) z := h.hasFDerivAt.comp z spaceProj.hasFDerivAt
  refine ⟨?_, fun k => ?_⟩
  · rw [pderiv, hd.fderiv, ContinuousLinearMap.comp_apply,
      show spaceProj (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 from coord_ext fun l => by
        simp [spaceProj_apply], map_zero]
  · rw [pderiv, hd.fderiv, ContinuousLinearMap.comp_apply, pderiv,
      show spaceProj (EuclideanSpace.single k.succ (1 : ℝ)) = EuclideanSpace.single k 1 from
        coord_ext fun l => by simp [spaceProj_apply, Fin.succ_inj]]

/-- The form constant in time is a connection on the bundle constant in time. -/
theorem isConnection_form {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B) :
    (bundle P).IsConnection (form B) := by
  refine ⟨fun p μ => ?_, fun p z hz => funext fun μ => ?_, fun p z μ => ?_,
    fun p q V ψ hl r hr hf μ => ?_⟩
  · cases μ using Fin.cases with
    | zero => exact contDiffOn_const.congr fun z hz => (form_apply B hz.1).1
    | succ k =>
      exact ((hB.1 p.2 k).comp spaceProj.contDiff.contDiffOn fun z hz => hz.2).congr
        fun z hz => (form_apply B hz.1).2 k
  · change form B p z μ = 0
    by_cases h : z 0 ∈ window p.1
    · cases μ using Fin.cases with
      | zero => exact (form_apply B h).1
      | succ k =>
        refine ((form_apply B h).2 k).trans ?_
        exact congrFun (hB.2.1 p.2 _ fun hd => hz ⟨h, hd⟩) k
    · simp [form, h]
  · by_cases h : z 0 ∈ window p.1
    · cases μ using Fin.cases with
      | zero => rw [(form_apply B h).1, star_zero_end, neg_zero]
      | succ k => rw [(form_apply B h).2 k]; exact hB.2.2.1 _ _ k
    · simp [form, h, star_zero_end]
  · set φ := fun y => spaceProj (ψ (joinTime (r 0) y)) with hφ
    have hls := isLift_slice hl (r 0)
    have hr' : joinTime (r 0) (spaceProj r) ∈ V := (joinTime_spaceProj r).symm ▸ hr
    have hf' : IsFree (A.axes p.2) (spaceProj r) := isFree_map.1 hf
    obtain ⟨K, hK, hKe⟩ := P.exists_extension _ _ _ _ hls
    have hd : DifferentiableAt ℝ (fun y => P.transition p.2 q.2 y (φ y)) (spaceProj r) := by
      refine ((hK.contDiffAt (hls.1.mem_nhds hr')).differentiableAt
        (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [hls.1.mem_nhds hr',
        (GaugeAnalysis.isOpen_setOf_isFree _).mem_nhds hf'] with y hy hy'
        using (hKe y hy hy').symm
    obtain ⟨hd0, hds⟩ := pderiv_spaceProj hd
    have e := eventually_frames P hl hr hφ
    obtain ⟨b0, bs⟩ := form_apply B (p := p) (hl.2.1 hr).1
    obtain ⟨c0, cs⟩ := form_apply B (p := q) (hl.2.2.1 hr).1
    change (∑ ν, jacobian ψ r ν μ • form B q (ψ r) ν) *
        P.transition p.2 q.2 (spaceProj r) (spaceProj (ψ r)) =
      P.transition p.2 q.2 (spaceProj r) (spaceProj (ψ r)) * form B p r μ -
        pderiv μ (fun z => P.transition p.2 q.2 (spaceProj z) (spaceProj (ψ z))) r
    rw [show pderiv μ (fun z => P.transition p.2 q.2 (spaceProj z) (spaceProj (ψ z))) r =
        pderiv μ (fun z => P.transition p.2 q.2 (spaceProj z) (φ (spaceProj z))) r from by
      rw [pderiv, pderiv, e.fderiv_eq], jacobian_lift hl hr, Fin.sum_univ_succ]
    cases μ using Fin.cases with
    | zero => simp [b0, c0, hd0, blockOne, zero_smul_end]
    | succ k =>
      have key := hB.2.2.2 _ _ _ _ hls _ hr' hf' k
      rw [joinTime_spaceProj] at key
      simp only [c0, cs, bs, hds k, blockOne, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
        smul_zero_end, zero_add]
      exact key

/-- The piece of the product over a piece of space and a window. -/
def piece (o : Option Bool) (p : A.Index × Set (Coord 3)) :
    (atlas A).Index × Set (Coord 4) :=
  ((o, p.1), {z | z 0 ∈ window o ∧ spaceProj z ∈ p.2})

/-- The piece of space under a piece of the product. -/
def under (P : (atlas A).Index × Set (Coord 4)) : A.Index × Set (Coord 3) :=
  (P.1.2, spaceProj '' P.2)

/-- Each window has a time. -/
theorem nonempty_window : ∀ o, (window o).Nonempty
  | none => univ_nonempty
  | some false => nonempty_Iio
  | some true => nonempty_Ioi

/-- A piece lies over the piece it comes from. -/
@[simp] theorem under_piece (o : Option Bool) (p : A.Index × Set (Coord 3)) :
    under (piece o p) = p := by
  obtain ⟨t, ht⟩ := nonempty_window o
  refine Prod.ext rfl (Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz.2) fun y hy => ?_)
  exact ⟨joinTime t y, ⟨ht, by simpa using hy⟩, spaceProj_joinTime t y⟩

/-- The lift to `SU(2)` pulled back to the product. -/
def spin {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) :
    SpinLift (bundle P) ((univ ×ˢ U) \ (univ ×ˢ S ∪ univ ×ˢ w) : Set (ℝ × M)) where
  pieces := {Q | ∃ o, ∃ p ∈ L.pieces, piece o p = Q}
  isOpen_piece := by
    rintro _ ⟨o, p, hp, rfl⟩
    obtain ⟨ho, h⟩ := L.isOpen_piece p hp
    refine ⟨((isOpen_window o).preimage (PiLp.continuous_apply 2 _ 0)).inter
      (ho.preimage spaceProj.continuous), fun z hz => ?_⟩
    obtain ⟨hreg, hR⟩ := h _ hz.2
    refine ⟨⟨⟨hz.1, hreg.1⟩, isFree_map.2 hreg.2⟩, ⟨trivial, hR.1⟩, ?_⟩
    rintro (hm | hm)
    exacts [hR.2 (Or.inl hm.2), hR.2 (Or.inr hm.2)]
  exists_piece m hm := by
    obtain ⟨p, hp, x, hx, e⟩ := L.exists_piece m.2 ⟨hm.1.2, fun h => hm.2 <| by
      rcases h with h | h
      exacts [Or.inl ⟨trivial, h⟩, Or.inr ⟨trivial, h⟩]⟩
    exact ⟨_, ⟨none, p, hp, rfl⟩, joinTime m.1 x, ⟨trivial, by simpa using hx⟩,
      Prod.ext rfl (by simpa [atlas, chartMap, piece] using e)⟩
  lift P Q z z' := L.lift (under P) (under Q) (spaceProj z) (spaceProj z')
  liftsRotation := by
    rintro _ ⟨o, p, hp, rfl⟩ _ ⟨o', q, hq, rfl⟩ z hz z' hz' h
    rw [under_piece, under_piece]
    exact L.liftsRotation p hp q hq _ hz.2 _ hz'.2 (congrArg Prod.snd h)
  lift_comp := by
    rintro _ ⟨o, p, hp, rfl⟩ _ ⟨o', q, hq, rfl⟩ _ ⟨o'', l, hl, rfl⟩ x hx y hy z hz h h'
    simp only [under_piece]
    exact L.lift_comp p hp q hq l hl _ hx.2 _ hy.2 _ hz.2 (congrArg Prod.snd h)
      (congrArg Prod.snd h')
  continuousOn_lift := by
    rintro _ ⟨o, p, hp, rfl⟩ _ ⟨o', q, hq, rfl⟩ V ψ hl r hr
    obtain ⟨⟨hrV, hrp⟩, hrq⟩ := hr
    obtain ⟨J, W, hJ, hW, hrJ, hrW, hbox⟩ := exists_box hl hrV
    have hls := isLift_slice hl (r 0)
    set φ := fun y => spaceProj (ψ (joinTime (r 0) y)) with hφ
    have e : (fun z => L.lift p q (spaceProj z) (spaceProj (ψ z))) =ᶠ[𝓝 r]
        fun z => L.lift p q (spaceProj z) (φ (spaceProj z)) := by
      filter_upwards [(hJ.preimage (PiLp.continuous_apply 2 _ (0 : Fin 4))).mem_nhds hrJ,
        (hW.preimage spaceProj.continuous).mem_nhds hrW] with z hz hz'
      have h := (hbox _ hz _ hz').2
      rw [joinTime_spaceProj] at h
      have h' := congrArg spaceProj h
      rw [spaceProj_joinTime] at h'
      exact congrArg _ h'
    have ho : IsOpen {y | y ∈ {y | joinTime (r 0) y ∈ V} ∩ p.2 ∧ φ y ∈ q.2} :=
      (hls.2.2.2.1.continuousOn.mono inter_subset_left).isOpen_inter_preimage
        (hls.1.inter (L.isOpen_piece p hp).1) (L.isOpen_piece q hq).1
    have hmem : spaceProj r ∈ {y | y ∈ {y | joinTime (r 0) y ∈ V} ∩ p.2 ∧ φ y ∈ q.2} := by
      simp only [mem_ofPred_eq, mem_inter_iff, hφ, joinTime_spaceProj]
      exact ⟨⟨hrV, hrp.2⟩, hrq.2⟩
    have hc : ContinuousAt (fun y => L.lift p q y (φ y)) (spaceProj r) :=
      (L.continuousOn_lift p hp q hq _ φ hls).continuousAt (ho.mem_nhds hmem)
    simp only [under_piece]
    exact ((hc.comp spaceProj.continuous.continuousAt).congr e.symm).continuousWithinAt

/-- The monodromy around `w` is kept. -/
theorem isMarking_spin {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))}
    (h : L.IsMarking U w) : (spin L).IsMarking (univ ×ˢ U) (univ ×ˢ w) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨t, m⟩ ⟨⟨⟨-, hw⟩, -, hU⟩, hS⟩
  obtain ⟨hc, h⟩ := h.2 m ⟨⟨hw, hU⟩, fun hs => hS ⟨trivial, hs⟩⟩
  refine ⟨Marking.isCodimTwoAt_prod hc hw t ?_, ?_⟩
  · exact fun p hp => ⟨⟨trivial, hp.2.1⟩, fun h => hp.2.2 h.2⟩
  rintro N hN hm hNU L' ⟨u, hu, hu', hu''⟩
  have hj : ContDiff ℝ ∞ fun y : Coord 3 => joinTime t y :=
    contDiff_joinTime.comp (contDiff_const.prodMk contDiff_id)
  have : Nonempty ((atlas A).Index × Set (Coord 4)) := ⟨(L'.exists_piece _ hm).choose⟩
  let down : (atlas A).Index × Set (Coord 4) → A.Index × Set (Coord 3) :=
    fun Q => (Q.1.2, {y | joinTime t y ∈ Q.2})
  let up : A.Index × Set (Coord 3) → (atlas A).Index × Set (Coord 4) :=
    Function.invFunOn down L'.pieces
  have hup : ∀ b ∈ down '' L'.pieces, up b ∈ L'.pieces ∧ down (up b) = b := fun b hb =>
    ⟨Function.invFunOn_mem hb, Function.invFunOn_eq hb⟩
  have hfst : ∀ b ∈ down '' L'.pieces, (up b).1.2 = b.1 ∧ ∀ y ∈ b.2, joinTime t y ∈ (up b).2 :=
    fun b hb => ⟨congrArg Prod.fst (hup b hb).2, fun y hy => by
      rw [← (hup b hb).2] at hy; exact hy⟩
  have hchart : ∀ {Q : (atlas A).Index} {i : A.Index}, Q.2 = i → ∀ y,
      (atlas A).chart Q (joinTime t y) = (t, A.chart i y) := fun e y => by
    subst e; simp [atlas, chartMap]
  have hlift : ∀ {Q Q' : (atlas A).Index} {V : Set (Coord 3)} {φ : Coord 3 → Coord 3},
      A.IsLift Q.2 Q'.2 V φ → t ∈ window Q.1 → t ∈ window Q'.1 →
      (atlas A).IsLift Q Q'
        {z | z 0 ∈ window Q.1 ∧ z 0 ∈ window Q'.1 ∧ spaceProj z ∈ V}
        fun z => joinTime (z 0) (φ (spaceProj z)) := fun {Q Q' V φ} hl _ _ =>
    ⟨((isOpen_window _).preimage (PiLp.continuous_apply 2 _ 0)).inter
      (((isOpen_window _).preimage (PiLp.continuous_apply 2 _ 0)).inter
        (hl.1.preimage spaceProj.continuous)),
      fun z hz => ⟨hz.1, hl.2.1 hz.2.2⟩,
      fun z hz => ⟨hz.2.1, (spaceProj_joinTime _ _).symm ▸ hl.2.2.1 hz.2.2⟩,
      contDiff_joinTime.comp_contDiffOn ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
        (E := fun _ : Fin 4 => ℝ)).contDiffOn.prodMk
          (hl.2.2.2.1.comp spaceProj.contDiff.contDiffOn fun z hz => hz.2.2)),
      fun z hz => Prod.ext rfl ((congrArg (A.chart _) (spaceProj_joinTime _ _)).trans
        (hl.2.2.2.2 _ hz.2.2))⟩
  have hwin : ∀ {Q : (atlas A).Index × Set (Coord 4)} {y : Coord 3}, Q ∈ L'.pieces →
      joinTime t y ∈ Q.2 → t ∈ window Q.1.1 := fun hQ hy =>
    ((L'.isOpen_piece _ hQ).2 _ hy).1.1.1
  let L'' : SpinLift P {y | (t, y) ∈ N} :=
  { pieces := down '' L'.pieces
    isOpen_piece := fun b hb => by
      obtain ⟨hQ, e⟩ := hup b hb
      obtain ⟨ho, hp⟩ := L'.isOpen_piece _ hQ
      refine ⟨e ▸ ho.preimage hj.continuous, fun y hy => ?_⟩
      obtain ⟨e1, e2⟩ := hfst b hb
      obtain ⟨hreg, hNy⟩ := hp _ (e2 y hy)
      rw [hchart e1] at hNy
      have := isRegularPoint_snd hreg
      rw [spaceProj_joinTime, e1] at this
      exact ⟨this, hNy⟩
    exists_piece := fun y hy => by
      obtain ⟨Q, hQ, z, hz, e⟩ := L'.exists_piece (t, y) hy
      obtain rfl : z 0 = t := congrArg Prod.fst e
      exact ⟨down Q, mem_image_of_mem _ hQ, spaceProj z,
        show joinTime (z 0) (spaceProj z) ∈ Q.2 from (joinTime_spaceProj z).symm ▸ hz,
        congrArg Prod.snd e⟩
    lift := fun b b' y y' => L'.lift (up b) (up b') (joinTime t y) (joinTime t y')
    liftsRotation := fun b hb b' hb' y hy y' hy' e => by
      obtain ⟨e1, e2⟩ := hfst b hb
      obtain ⟨f1, f2⟩ := hfst b' hb'
      have := L'.liftsRotation _ (hup b hb).1 _ (hup b' hb').1 _ (e2 y hy) _ (f2 y' hy')
        (by rw [hchart e1, hchart f1, e])
      simpa [bundle, e1, f1] using this
    lift_comp := fun b hb b' hb' d hd x hx y hy z hz e e' => by
      obtain ⟨e1, e2⟩ := hfst b hb
      obtain ⟨f1, f2⟩ := hfst b' hb'
      obtain ⟨g1, g2⟩ := hfst d hd
      exact L'.lift_comp _ (hup b hb).1 _ (hup b' hb').1 _ (hup d hd).1 _ (e2 x hx) _ (f2 y hy) _
        (g2 z hz) (by rw [hchart e1, hchart f1, e]) (by rw [hchart f1, hchart g1, e'])
    continuousOn_lift := fun b hb b' hb' V φ hl r hr => by
      obtain ⟨e1, e2⟩ := hfst b hb
      obtain ⟨f1, f2⟩ := hfst b' hb'
      obtain ⟨⟨hrV, hrb⟩, hrb'⟩ := hr
      have hl' := hlift (Q := (up b).1) (Q' := (up b').1) (by rw [e1, f1]; exact hl)
        (hwin (hup b hb).1 (e2 r hrb)) (hwin (hup b' hb').1 (f2 _ hrb'))
      refine ((L'.continuousOn_lift _ (hup b hb).1 _ (hup b' hb').1 _ _ hl' (joinTime t r) ?_).comp
        hj.continuous.continuousWithinAt fun y hy => ?_).congr (fun y _ => by simp) (by simp)
      · exact ⟨⟨⟨hwin (hup b hb).1 (e2 r hrb), hwin (hup b' hb').1 (f2 _ hrb'),
          by simpa using hrV⟩, e2 r hrb⟩, by simpa using f2 _ hrb'⟩
      · exact ⟨⟨⟨hwin (hup b hb).1 (e2 y hy.1.2), hwin (hup b' hb').1 (f2 _ hy.2),
          by simpa using hy.1.1⟩, e2 y hy.1.2⟩, by simpa using f2 _ hy.2⟩ }
  refine h {y | (t, y) ∈ N}
    (hN.preimage (continuous_const.prodMk continuous_id)) hm
    (fun y hy => ⟨(hNU hy).1.2, fun hs => (hNU hy).2 ⟨trivial, hs⟩⟩) L''
    ⟨fun p b y y' => u (piece none p) (up b) (joinTime t y) (joinTime t y'), ?_, ?_, ?_⟩
  · intro p hp b hb y hy y' hy' e hT
    obtain ⟨e1, e2⟩ := hfst b hb
    have := hu _ ⟨none, p, hp, rfl⟩ _ (hup b hb).1 (joinTime t y)
      ⟨trivial, by simpa using hy⟩ _ (e2 y' hy')
      (by rw [hchart e1, hchart (Q := (piece none p).1) (i := p.1) rfl, e])
      (by rw [hchart (Q := (piece none p).1) (i := p.1) rfl]; exact ⟨hT.1, fun hwy => hT.2 hwy.2⟩)
    simpa [bundle, piece, e1] using this
  · intro p hp p' hp' b hb b' hb' x hx x' hx' y hy y' hy' e e' e'' hT
    obtain ⟨e1, e2⟩ := hfst b hb
    obtain ⟨f1, f2⟩ := hfst b' hb'
    have := hu' _ ⟨none, p, hp, rfl⟩ _ ⟨none, p', hp', rfl⟩ _ (hup b hb).1 _ (hup b' hb').1
      (joinTime t x) ⟨trivial, by simpa using hx⟩ (joinTime t x') ⟨trivial, by simpa using hx'⟩
      _ (e2 y hy) _ (f2 y' hy')
      (by rw [hchart (Q := (piece none p).1) (i := p.1) rfl,
        hchart (Q := (piece none p').1) (i := p'.1) rfl, e])
      (by rw [hchart (Q := (piece none p).1) (i := p.1) rfl, hchart e1, e'])
      (by rw [hchart (Q := (piece none p).1) (i := p.1) rfl, hchart f1, e''])
      (by rw [hchart (Q := (piece none p).1) (i := p.1) rfl]; exact ⟨hT.1, fun hwy => hT.2 hwy.2⟩)
    simpa [spin] using this
  · intro p hp b hb V φ hl r hr
    obtain ⟨e1, e2⟩ := hfst b hb
    obtain ⟨⟨hrV, hrp⟩, hrb, hrT⟩ := hr
    have hl' := hlift (Q := (piece none p).1) (Q' := (up b).1) (by rw [e1]; exact hl) trivial
      (hwin (hup b hb).1 (e2 _ hrb))
    have hset : ∀ y ∈ {y | y ∈ V ∩ p.2 ∧ φ y ∈ b.2 ∧ A.chart p.1 y ∈ {y | (t, y) ∈ N} \ w},
        joinTime t y ∈ {z | z ∈ {z | z 0 ∈ window (piece none p).1.1 ∧ z 0 ∈ window (up b).1.1 ∧
          spaceProj z ∈ V} ∩ (piece none p).2 ∧ joinTime (z 0) (φ (spaceProj z)) ∈ (up b).2 ∧
          (atlas A).chart (piece none p).1 z ∈ N \ univ ×ˢ w} := fun y hy => by
      refine ⟨⟨⟨trivial, hwin (hup b hb).1 (e2 _ hy.2.1), by simpa using hy.1.1⟩, trivial,
        by simpa using hy.1.2⟩, by simpa using e2 _ hy.2.1, ?_⟩
      rw [hchart (Q := (piece none p).1) (i := p.1) rfl]
      exact ⟨hy.2.2.1, fun h => hy.2.2.2 h.2⟩
    exact ((hu'' _ ⟨none, p, hp, rfl⟩ _ (hup b hb).1 _ _ hl' (joinTime t r)
      (hset r ⟨⟨hrV, hrp⟩, hrb, hrT⟩)).comp hj.continuous.continuousWithinAt hset).congr
        (fun y _ => by simp) (by simp)

/-- The marked connection constant in time. -/
def marked (c : MarkedConnection A U w) :
    MarkedConnection (atlas A) (univ ×ˢ U) (univ ×ˢ w) where
  bundle := bundle c.bundle
  form := form c.form
  isConnection := isConnection_form c.isConnection
  spin := spin c.spin
  isMarking := isMarking_spin c.isMarking

/-- The curvature of a connection constant in time: none along time, and that of space. -/
theorem curvature_form {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    {p : (atlas A).Index} {z : Coord 4} (hz : z ∈ (atlas A).domain p) :
    (∀ ν, curvature (form B) p z 0 ν = 0 ∧ curvature (form B) p z ν 0 = 0) ∧
      ∀ k l : Fin 3,
        curvature (form B) p z k.succ l.succ = curvature B p.2 (spaceProj z) k l := by
  have hd : ∀ k, DifferentiableAt ℝ (fun y => B p.2 y k) (spaceProj z) := fun k =>
    ((hB.1 p.2 k).contDiffAt ((A.isOpen_domain p.2).mem_nhds hz.2)).differentiableAt (by simp)
  have hw : ∀ᶠ y in 𝓝 z, y 0 ∈ window p.1 :=
    ((isOpen_window p.1).preimage (PiLp.continuous_apply 2 _ (0 : Fin 4))).mem_nhds hz.1
  have e0 : (fun y => form B p y 0) =ᶠ[𝓝 z] fun _ => (0 : End3) :=
    hw.mono fun y hy => (form_apply B hy).1
  have es : ∀ k : Fin 3,
      (fun y => form B p y k.succ) =ᶠ[𝓝 z] fun y => B p.2 (spaceProj y) k := fun k =>
    hw.mono fun y hy => (form_apply B hy).2 k
  have d0 : ∀ ν, pderiv ν (fun y => form B p y 0) z = 0 := fun ν => by
    rw [pderiv, e0.fderiv_eq]
    simp
  have ds : ∀ (ν : Fin 4) (k : Fin 3), pderiv ν (fun y => form B p y k.succ) z =
      pderiv ν (fun y => B p.2 (spaceProj y) k) z := fun ν k => by
    rw [pderiv, pderiv, (es k).fderiv_eq]
  obtain ⟨b0, bs⟩ := form_apply B hz.1
  refine ⟨fun ν => ?_, fun k l => ?_⟩
  · cases ν using Fin.cases with
    | zero => simp [curvature, d0, b0]
    | succ k => simp [curvature, d0, ds, b0, (pderiv_spaceProj (hd k)).1]
  · simp [curvature, ds, bs, (pderiv_spaceProj (hd k)).2, (pderiv_spaceProj (hd l)).2]

end GaugeAnalysis.WebProductCylinder

end
