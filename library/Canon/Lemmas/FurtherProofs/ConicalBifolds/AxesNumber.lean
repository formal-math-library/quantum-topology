/-
The number of the axes which vanish at a singular point of a bifold.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Seams
import Canon.Lemmas.StatementNotions.ConicalBifold.SmoothChart
import Canon.Lemmas.Topology.SpineModels.PlanarPoint

/-!
# The number of the axes which vanish at a singular point

At a point of a chart of a bifold the singular set is a surface if two of the axes vanish there.  If
three axes vanish, the points at which it is not a surface form a curve.  If four axes vanish, four
such curves begin there.  So the singular set sees the number of the axes.

## Main definitions

* `FoamBifolds.InjectsAt Y S p`: near the point `p` the set `S` injects into `Y`.
* `FoamBifolds.spine S`: the points at which `S` is not a surface.

## Main results

* `FoamBifolds.card_eq_card`: the number of the axes which vanish is kept by homeomorphisms.
-/

open scoped ContDiff Topology Manifold
open Set Filter Function InstantonWeb SpineWitness StatementNotions.ConicalBifold GaugeAnalysis.WebAtlas

noncomputable section

namespace FoamBifolds

section Injects

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {Y : Type*} [TopologicalSpace Y]
  {S : Set X} {S' : Set X'} {p : X}

/-- Near the point `p` the set `S` injects continuously into the space `Y`. -/
def InjectsAt (Y : Type*) [TopologicalSpace Y] (S : Set X) (p : X) : Prop :=
  ∃ U ∈ 𝓝 p, ∃ f : X → Y, ContinuousOn f (U ∩ S) ∧ InjOn f (U ∩ S)

/-- The points near which the set `S` does not inject into the plane. -/
def spine (S : Set X) : Set X := {p ∈ S | ¬ InjectsAt (ℝ × ℝ) S p}

theorem InjectsAt.isPlanarAt {p : S} (h : InjectsAt (ℝ × ℝ) S p) : IsPlanarAt p := by
  obtain ⟨U, hU, f, hf, hi⟩ := h
  exact ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt hU, f ∘ Subtype.val,
    hf.comp continuous_subtype_val.continuousOn fun q hq => ⟨hq, q.2⟩,
    fun q hq q' hq' h => Subtype.ext (hi ⟨hq, q.2⟩ ⟨hq', q'.2⟩ h)⟩

theorem InjectsAt.map {Z : Type*} [TopologicalSpace Z] (h : InjectsAt Y S p) {g : Y → Z}
    (hg : Continuous g) (hg' : Injective g) : InjectsAt Z S p := by
  obtain ⟨U, hU, f, hf, hi⟩ := h
  exact ⟨U, hU, g ∘ f, hg.comp_continuousOn hf, hg'.injOn.comp hi (mapsTo_univ _ _)⟩

theorem InjectsAt.eventually (h : InjectsAt Y S p) : ∀ᶠ q in 𝓝 p, InjectsAt Y S q := by
  obtain ⟨U, hU, h⟩ := h
  filter_upwards [eventually_mem_nhds_iff.2 hU] with q hq using ⟨U, hq, h⟩

variable {e : OpenPartialHomeomorph X X'}

private theorem InjectsAt.comp (he : ∀ q ∈ e.source, q ∈ S ↔ e q ∈ S') (hp : p ∈ e.source)
    (h : InjectsAt Y S' (e p)) : InjectsAt Y S p := by
  obtain ⟨U, hU, f, hf, hi⟩ := h
  have h1 : MapsTo e (e.source ∩ e ⁻¹' U ∩ S) (U ∩ S') := fun q hq =>
    ⟨hq.1.2, (he q hq.1.1).1 hq.2⟩
  exact ⟨e.source ∩ e ⁻¹' U, inter_mem (e.open_source.mem_nhds hp)
    ((e.continuousAt hp).preimage_mem_nhds hU), f ∘ e,
    hf.comp (e.continuousOn.mono fun q hq => hq.1.1) h1,
    fun q hq q' hq' h => e.injOn hq.1.1 hq'.1.1 (hi (h1 hq) (h1 hq') h)⟩

theorem injectsAt_iff (he : ∀ q ∈ e.source, q ∈ S ↔ e q ∈ S') (hp : p ∈ e.source) :
    InjectsAt Y S p ↔ InjectsAt Y S' (e p) :=
  ⟨fun h => .comp (e := e.symm) (fun q hq => by
    rw [he _ (e.map_target hq), e.right_inv hq]) (e.map_source hp) (by rwa [e.left_inv hp]),
    .comp he hp⟩

theorem mem_spine_iff (he : ∀ q ∈ e.source, q ∈ S ↔ e q ∈ S') (hp : p ∈ e.source) :
    p ∈ spine S ↔ e p ∈ spine S' :=
  and_congr (he p hp) (not_congr (injectsAt_iff he hp))

end Injects

/-- Points of two half-lines. -/
theorem eq_zero_of_smul_eq {d : Fin 3 → Space} (hd : ∀ i, d i ≠ 0)
    (hd' : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) {i j : Fin 3} (hij : i ≠ j) {t t' : ℝ}
    (ht : 0 ≤ t) (ht' : 0 ≤ t') (h : t • d i = t' • d j) : t = 0 := by
  by_contra h1
  obtain rfl | h2 := ht'.eq_or_lt
  · simp [h1, hd i] at h
  · exact hd' i j hij (.inr (.inr ⟨t, t', lt_of_le_of_ne ht (Ne.symm h1), h2, h⟩))

/-- Three half-planes along a line do not inject into the plane. -/
theorem not_isPlanarAt_of_rays {X : Type*} [TopologicalSpace X] {S : Set X} {y : S}
    {Φ : SpaceTime → X} {d : Fin 3 → Space} (hd : ∀ i, d i ≠ 0)
    (hd' : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) {N : Set SpaceTime} (hN : N ∈ 𝓝 0)
    (hc : ContinuousOn Φ N) (hi : InjOn Φ {q ∈ N | q.2 ∈ rays d})
    (hS : ∀ q ∈ N, q.2 ∈ rays d → Φ q ∈ S) (h0 : Φ 0 = y) : ¬ IsPlanarAt y := by
  classical
  set r : X → S := fun x => if h : x ∈ S then ⟨x, h⟩ else y
  have hr {x} (hx : x ∈ S) : (r x : X) = x := by simp [r, hx]
  set a : ℝ × ℝ → SpaceTime := fun p => (p.1, max p.2 0 • d 0 + max (-p.2) 0 • d 1)
  have ha : Continuous a := by fun_prop
  have ha0 : a 0 = 0 := by simp [a]
  set b : ℝ → SpaceTime := fun s => (0, max s 0 • d 2)
  have hb : Continuous b := by fun_prop
  have hb0 : b 0 = 0 := by simp [b]
  have har p : (a p).2 ∈ rays d := by
    obtain h1 | h1 := le_total 0 p.2
    · exact ⟨0, p.2, h1, by simp [a, h1]⟩
    · exact ⟨1, -p.2, neg_nonneg.2 h1, by simp [a, h1]⟩
  have hbr s : (b s).2 ∈ rays d := ⟨2, max s 0, le_max_right _ _, rfl⟩
  have hNa : a ⁻¹' N ∈ 𝓝 0 := ha.continuousAt.preimage_mem_nhds (ha0 ▸ hN)
  have hNb : b ⁻¹' N ∈ 𝓝 0 := hb.continuousAt.preimage_mem_nhds (hb0 ▸ hN)
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 hNb
  refine not_isPlanarAt (r ∘ Φ ∘ a) (r ∘ Φ ∘ b) hNa ?_ ?_ ?_ ?_ ?_ hδ ?_
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact (hc.comp ha.continuousOn fun p hp => hp).congr fun p hp => hr (hS _ hp (har p))
  · intro p hp p' hp' he
    have h2 := congrArg Subtype.val he
    simp only [comp_apply, hr (hS _ hp (har p)), hr (hS _ hp' (har p'))] at h2
    have h3 := hi ⟨hp, har p⟩ ⟨hp', har p'⟩ h2
    refine Prod.ext (congrArg (fun q : SpaceTime => q.1) h3) ?_
    have h4 := congrArg Prod.snd h3
    obtain h5 | h5 := le_total 0 p.2 <;> obtain h6 | h6 := le_total 0 p'.2 <;>
      simp only [a, h5, h6, max_eq_left, max_eq_right, neg_nonneg.2, neg_nonpos.2, zero_smul,
        add_zero, zero_add] at h4
    · exact smul_left_injective ℝ (hd 0) h4
    · linarith [eq_zero_of_smul_eq hd hd' (by decide) h5 (neg_nonneg.2 h6) h4,
        eq_zero_of_smul_eq hd hd' (by decide) (neg_nonneg.2 h6) h5 h4.symm]
    · linarith [eq_zero_of_smul_eq hd hd' (by decide) (neg_nonneg.2 h5) h6 h4,
        eq_zero_of_smul_eq hd hd' (by decide) h6 (neg_nonneg.2 h5) h4.symm]
    · exact neg_injective (smul_left_injective ℝ (hd 1) h4)
  · exact Subtype.ext (by simp [ha0, h0, hr])
  · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    refine ((hc.continuousAt (hb0 ▸ hN : N ∈ 𝓝 (b 0))).comp hb.continuousAt).congr ?_
    filter_upwards [hNb] with s hs
    exact (hr (hS _ hs (hbr s))).symm
  · exact Subtype.ext (by simp [hb0, h0, hr])
  · intro s hs hsδ p hp he
    have hs' : s ∈ b ⁻¹' N := h1 (by simpa [abs_of_pos hs])
    have h2 := congrArg Subtype.val he
    simp only [comp_apply, hr (hS _ hp (har p)), hr (hS _ hs' (hbr s))] at h2
    have h4 := congrArg Prod.snd (hi ⟨hp, har p⟩ ⟨hs', hbr s⟩ h2)
    simp only [b, hs.le, max_eq_left] at h4
    refine hs.ne' ?_
    obtain h5 | h5 := le_total 0 p.2 <;>
      simp only [a, h5, max_eq_left, max_eq_right, neg_nonneg.2, neg_nonpos.2, zero_smul,
        add_zero, zero_add] at h4
    · exact eq_zero_of_smul_eq hd hd' (by decide) hs.le h5 h4.symm
    · exact eq_zero_of_smul_eq hd hd' (by decide) hs.le (neg_nonneg.2 h5) h4.symm

/-- Near a point only the sign changes which fix it return. -/
theorem eventually_signAct_eq {n : ℕ} (x : Coord n) :
    ∀ᶠ q in 𝓝 (x, x), ∀ s, signAct s q.1 = q.2 → signAct s x = x := eventually_all.2 fun s => by
  by_cases hs : signAct s x = x
  · exact .of_forall fun _ _ => hs
  · exact ((((GaugeAnalysis.continuous_signAct s).comp continuous_fst).continuousAt.ne_iff_eventually_ne
      (x := (x, x)) continuousAt_snd).1 hs).mono fun q hq e => (hq e).elim

/-- Coordinates which do not vanish at a point do not vanish near by. -/
theorem eventually_eq_zero {n : ℕ} (x : Coord n) : ∀ᶠ y in 𝓝 x, ∀ k, y k = 0 → x k = 0 :=
  eventually_all.2 fun k => by
    by_cases hk : x k = 0
    · exact .of_forall fun y _ => hk
    · filter_upwards [(isOpen_ne_fun (f := fun y : Coord n => y k) (g := fun _ => 0) (by fun_prop)
        continuous_const).mem_nhds hk] with y hy hy'
      exact (hy hy').elim

private theorem not_isFree {n : ℕ} {T : Finset (Fin n)} {x : Coord n} {a b : Fin n} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≠ b) (hxa : x a = 0) (hxb : x b = 0) : ¬ IsFree T x := fun h => by
  have h1 : Pi.mulSingle a (-1) * Pi.mulSingle b (-1) ∈ signGroup T := by
    refine ⟨fun k hk => ?_, by simp [Finset.prod_mul_distrib]⟩
    have h1 : k ≠ a := fun e => hk (e ▸ ha)
    have h2 : k ≠ b := fun e => hk (e ▸ hb)
    simp [h1, h2]
  have h2 := congrFun (h _ h1 (by
    ext k
    obtain rfl | h1 := eq_or_ne k a
    · simp [signAct, hxa]
    · obtain rfl | h2 := eq_or_ne k b
      · simp [signAct, hxb]
      · simp [signAct, h1, h2])) a
  simp [hab] at h2

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 4 I M S} {i : A.Index} {x : Coord 4}

/-- Near a point of a chart the other coordinates single out the points at which as many axes
vanish. -/
private theorem injectsAt_coordinates (hx : x ∈ A.domain i) {P : Set M}
    (hP : ∀ y ∈ A.domain i, A.chart i y ∈ P →
      {k ∈ A.axes i | x k = 0}.card ≤ {k ∈ A.axes i | y k = 0}.card) :
    InjectsAt ({k // k ∉ {k ∈ A.axes i | x k = 0}} → ℝ) P (A.chart i x) := by
  set J := {k ∈ A.axes i | x k = 0} with hJ
  have h1 := eventually_signAct_eq x
  rw [nhds_prod_eq] at h1
  obtain ⟨O₁, hO₁, h2⟩ := (eventually_prod_self_iff
    (r := fun y y' => ∀ s, signAct s y = y' → signAct s x = x)).1 h1
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (inter_mem hO₁ (inter_mem
    ((A.isOpen_domain i).mem_nhds hx) (eventually_eq_zero x)))
  have h5 {y y'} (hy : y ∈ O) (hy' : y' ∈ O) (he : A.chart i y = A.chart i y') {k} (hk : k ∉ J) :
      y k = y' k := by
    obtain ⟨s, hs, rfl⟩ := (A.chart_eq_iff i y (hO hy).2.1 y' (hO hy').2.1).1 he
    have h6 := congrArg (fun z : Coord 4 => z k) (h2 y (hO hy).1 _ (hO hy').1 s rfl)
    obtain h7 | h7 := Int.units_eq_one_or (s k)
    · simp [signAct, h7]
    · refine (hk ?_).elim
      have h8 : k ∈ A.axes i := by_contra fun h8 => by simp [hs.1 k h8] at h7
      simp only [signAct, h7, hJ, Finset.mem_filter, h8, true_and] at h6 ⊢
      norm_num at h6
      linarith
  have h6 {y} (hy : y ∈ O) {k} (hk : k ∉ J) : invFunOn (A.chart i) O (A.chart i y) k = y k :=
    h5 (invFunOn_mem ⟨y, hy, rfl⟩) hy (invFunOn_eq ⟨y, hy, rfl⟩) hk
  have h8 {y} (hy : y ∈ O) (hp : A.chart i y ∈ P) {k} (hk : k ∈ J) : y k = 0 := by
    rw [hJ, ← Finset.eq_of_subset_of_card_le (Finset.monotone_filter_right _ fun k _ =>
      (hO hy).2.2 k) (hP y (hO hy).2.1 hp)] at hk
    exact (Finset.mem_filter.1 hk).2
  refine ⟨A.chart i '' O, (A.isOpen_image i O hOo fun y hy => (hO hy).2.1).mem_nhds ⟨x, hxO, rfl⟩,
    fun p k => invFunOn (A.chart i) O p k, ?_, ?_⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, -⟩
    refine (continuousAt_pi.2 fun k => ?_).continuousWithinAt
    refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) (A.nhds_le_map (hO hy).2.1)
    beta_reduce
    rw [h6 hy k.2]
    refine (Continuous.tendsto (by fun_prop : Continuous fun y : Coord 4 => y k) y).congr' ?_
    filter_upwards [hOo.mem_nhds hy] with y' hy'
    exact (h6 hy' k.2).symm
  · rintro _ ⟨⟨y, hy, rfl⟩, hp⟩ _ ⟨⟨y', hy', rfl⟩, hp'⟩ he
    refine congrArg (A.chart i) (PiLp.ext fun k => ?_)
    by_cases hk : k ∈ J
    · rw [h8 hy hp hk, h8 hy' hp' hk]
    · rw [← h6 hy hk, ← h6 hy' hk]
      exact congrFun he ⟨k, hk⟩

private theorem finrank_eq {J : Finset (Fin 4)} :
    Module.finrank ℝ ({k // k ∉ J} → ℝ) = 4 - J.card := by
  rw [Module.finrank_pi, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

/-- Where two axes vanish the singular set is a surface. -/
private theorem injectsAt_of_card_eq_two (hx : x ∈ A.domain i)
    (h : {k ∈ A.axes i | x k = 0}.card = 2) : InjectsAt (ℝ × ℝ) S (A.chart i x) := by
  let e : ({k // k ∉ {k ∈ A.axes i | x k = 0}} → ℝ) ≃L[ℝ] ℝ × ℝ :=
    .ofFinrankEq (by rw [finrank_eq, h]; simp)
  exact (injectsAt_coordinates hx fun y hy hp => h.trans_le
    (two_le_card_of_not_isFree ((A.chart_mem_iff i y hy).1 hp))).map e.continuous e.injective

/-- Where three axes vanish the singular set is not a surface. -/
private theorem mem_spine_of_card_eq_three (hx : x ∈ A.domain i)
    (h : {k ∈ A.axes i | x k = 0}.card = 3) : A.chart i x ∈ spine S := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 (show {k ∈ A.axes i | x k = 0}ᶜ.card = 1 by
    rw [Finset.card_compl, h]; rfl)
  have hkj (j : Fin 3) : k.succAbove j ∈ A.axes i ∧ x (k.succAbove j) = 0 := by
    simpa using Finset.ext_iff.1 hk (k.succAbove j)
  set y : SpaceTime → Coord 4 := fun q => WithLp.toLp 2 (k.insertNth (x k + q.1) q.2)
  have hyk q : y q k = x k + q.1 := by simp [y]
  have hyj q j : y q (k.succAbove j) = q.2 j := by simp [y]
  have hy : Continuous y := (PiLp.continuous_toLp 2 _).comp
    (Continuous.finInsertNth k (by fun_prop) (by fun_prop))
  have hy0 : y 0 = x := by
    ext l
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove k l
    · simp [hyk]
    · simp [hyj, (hkj j).2]
  have hN : y ⁻¹' A.domain i ∩ {q | k ∈ A.axes i → 0 < x k * (x k + q.1)} ∈ 𝓝 0 := by
    refine inter_mem (hy.continuousAt.preimage_mem_nhds ((A.isOpen_domain i).mem_nhds (hy0 ▸ hx)))
      (eventually_imp_distrib_left.2 fun hkA => ?_)
    have hk0 : x k ≠ 0 := by simpa [hkA] using Finset.ext_iff.1 hk k
    exact (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simpa using hk0)
  have hS {q : SpaceTime} (hq : y q ∈ A.domain i)
      (hr : q.2 ∈ rays fun j => EuclideanSpace.single j 1) : A.chart i (y q) ∈ S := by
    obtain ⟨j, s, hs, h⟩ := hr
    refine (A.chart_mem_iff i _ hq).2
      (not_isFree (hkj (j + 1)).1 (hkj (j + 2)).1 (by simp) ?_ ?_) <;> simp [hyj, h]
  have h0 {q : SpaceTime} (hr : q.2 ∈ rays fun j => EuclideanSpace.single j 1) (j : Fin 3) :
      0 ≤ q.2 j := by
    obtain ⟨m, s, hs, h⟩ := hr
    rw [h]
    obtain rfl | h1 := eq_or_ne j m <;> simp [*]
  have hxS : A.chart i x ∈ S := by
    have h1 := hS (q := 0) (hy0 ▸ hx) ⟨0, 0, le_rfl, by simp⟩
    rwa [hy0] at h1
  refine ⟨hxS, fun h' => not_isPlanarAt_of_rays (y := ⟨_, hxS⟩) (Φ := A.chart i ∘ y)
    (d := fun j => EuclideanSpace.single j 1) ?_ ?_ hN ?_ ?_ ?_ ?_ h'.isPlanarAt⟩
  · simp
  · rintro j l hjl (h | h | ⟨a, b, ha, -, h⟩)
    · simp at h
    · simp at h
    · simpa [hjl, ha.ne'] using congrArg (fun v : Space => v j) h
  · exact ((A.continuousOn_chart i).comp hy.continuousOn (mapsTo_preimage _ _)).mono
      inter_subset_left
  · rintro q ⟨⟨hq, hq0⟩, hqr⟩ q' ⟨⟨hq', hq0'⟩, hqr'⟩ he
    obtain ⟨s, hsA, hs⟩ := (A.chart_eq_iff i _ hq _ hq').1 he
    have h1 l : y q' l = s l * y q l := congrArg (fun v : Coord 4 => v l) hs
    refine Prod.ext ?_ (PiLp.ext fun j => ?_)
    · have h2 := h1 k
      rw [hyk, hyk] at h2
      obtain h3 | h3 := Int.units_eq_one_or (s k)
      · simp only [h3, Units.val_one, Int.cast_one, one_mul, add_right_inj] at h2
        exact h2.symm
      · have hkA : k ∈ A.axes i := by_contra fun h4 => by simp [hsA.1 k h4] at h3
        have h4 := hq0' hkA
        rw [h2, h3] at h4
        norm_num at h4
        linarith [hq0 hkA]
    · have h2 := h1 (k.succAbove j)
      rw [hyj, hyj] at h2
      obtain h3 | h3 := Int.units_eq_one_or (s (k.succAbove j))
      · simpa [h3] using h2.symm
      · rw [h3] at h2
        norm_num at h2
        linarith [h0 hqr j, h0 hqr' j]
  · exact fun q hq hr => hS hq.1 hr
  · simp [hy0]

/-- Where three axes vanish the spine is a curve. -/
private theorem injectsAt_spine (hx : x ∈ A.domain i) (h : {k ∈ A.axes i | x k = 0}.card = 3) :
    InjectsAt ℝ (spine S) (A.chart i x) := by
  let e : ({k // k ∉ {k ∈ A.axes i | x k = 0}} → ℝ) ≃L[ℝ] ℝ :=
    .ofFinrankEq (by rw [finrank_eq, h]; simp)
  refine (injectsAt_coordinates hx fun y hy hp => ?_).map e.continuous e.injective
  have h1 := two_le_card_of_not_isFree ((A.chart_mem_iff i y hy).1 hp.1)
  have h2 : {k ∈ A.axes i | y k = 0}.card ≠ 2 := fun h => hp.2 (injectsAt_of_card_eq_two hy h)
  omega

/-- Of three real numbers there is one between another one and the number `c`. -/
private theorem exists_mem_uIcc (a : Fin 3 → ℝ) (c : ℝ) : ∃ k l, k ≠ l ∧ a k ∈ uIcc c (a l) := by
  by_contra! h
  have h1 := h 0 1 (by decide)
  have h2 := h 1 0 (by decide)
  have h3 := h 0 2 (by decide)
  have h4 := h 2 0 (by decide)
  have h5 := h 1 2 (by decide)
  have h6 := h 2 1 (by decide)
  simp only [mem_uIcc, not_or, not_and, not_le] at h1 h2 h3 h4 h5 h6
  grind

/-- Where four axes vanish, four curves of the spine begin. -/
private theorem not_injectsAt_of_card_eq_four (hx : x ∈ A.domain i)
    (h : {k ∈ A.axes i | x k = 0}.card = 4) :
    ¬ InjectsAt (ℝ × ℝ) S (A.chart i x) ∧ ¬ InjectsAt ℝ (spine S) (A.chart i x) := by
  have h1 k : k ∈ A.axes i ∧ x k = 0 := by
    simpa using Finset.ext_iff.1 ((Finset.card_eq_iff_eq_univ _).1 h) k
  obtain rfl : x = 0 := PiLp.ext fun k => (h1 k).2
  have hs k : Continuous fun t : ℝ => (EuclideanSpace.single k t : Coord 4) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_single (A := fun _ => ℝ) k)
  have hs0 k : (EuclideanSpace.single k 0 : Coord 4) = 0 := by simp
  -- the axes
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k : Fin 4, EuclideanSpace.single k t ∈ A.domain i :=
    eventually_all.2 fun k => (hs k).continuousAt.preimage_mem_nhds
      ((A.isOpen_domain i).mem_nhds (hs0 k ▸ hx))
  have h3 {t : ℝ} {k : Fin 4} (ht : t ≠ 0) (h : EuclideanSpace.single k t ∈ A.domain i) :
      A.chart i (EuclideanSpace.single k t) ∈ spine S := by
    refine mem_spine_of_card_eq_three h ?_
    have h4 : {l ∈ A.axes i | (EuclideanSpace.single k t : Coord 4) l = 0} = {k}ᶜ := by
      ext l
      simp [(h1 l).1, ht]
    rw [h4, Finset.card_compl]
    rfl
  have h4 (k : Fin 4) : Tendsto (fun t : ℝ => A.chart i (EuclideanSpace.single k t)) (𝓝 0)
      (𝓝 (A.chart i 0)) := by
    have h5 := (hs k).tendsto 0
    rw [hs0] at h5
    exact ((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)).tendsto.comp h5
  have h5 : ¬ InjectsAt (ℝ × ℝ) S (A.chart i 0) := fun h => by
    obtain ⟨t, ⟨h6, h7⟩, h8⟩ := ((((h4 0).eventually h.eventually).and h2).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    exact (h3 h8 (h7 0)).2 h6
  refine ⟨h5, ?_⟩
  rintro ⟨U, hU, f, hf, hi⟩
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff.1
    (h2.and (eventually_all.2 fun k => (h4 k).eventually hU))
  have h7 {t : ℝ} (ht : t ∈ Icc 0 (δ / 2)) := h6 (show dist t 0 < δ by
    rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2])
  have h8 {t : ℝ} (ht : t ∈ Icc 0 (δ / 2)) k :
      A.chart i (EuclideanSpace.single k t) ∈ U ∩ spine S := by
    refine ⟨(h7 ht).2 k, ?_⟩
    obtain rfl | h9 := eq_or_ne t 0
    · rw [hs0]
      exact ⟨(A.chart_mem_iff i _ hx).2 (not_isFree (h1 0).1 (h1 1).1 (by decide) rfl rfl), h5⟩
    · exact h3 h9 ((h7 ht).1 k)
  set g : Fin 4 → ℝ → ℝ := fun k t => f (A.chart i (EuclideanSpace.single k t))
  have h9 k : ContinuousOn (g k) (Icc 0 (δ / 2)) :=
    hf.comp ((A.continuousOn_chart i).comp (hs k).continuousOn fun t ht => (h7 ht).1 k)
      fun t ht => h8 ht k
  have h10 : Icc 0 (δ / 2) = uIcc 0 (δ / 2) := (uIcc_of_le (by positivity)).symm
  obtain ⟨k, l, hkl, h11⟩ := exists_mem_uIcc (fun j => g j.castSucc (δ / 2)) (f (A.chart i 0))
  rw [← hs0 l.castSucc, show f (A.chart i (EuclideanSpace.single l.castSucc 0)) = g l.castSucc 0
    from rfl] at h11
  obtain ⟨t, ht, h12⟩ := intermediate_value_uIcc (h10 ▸ h9 l.castSucc) h11
  rw [← h10] at ht
  have h13 : δ / 2 ∈ Icc 0 (δ / 2) := right_mem_Icc.2 (by positivity)
  obtain ⟨s, -, hs⟩ := (A.chart_eq_iff i _ ((h7 ht).1 _) _ ((h7 h13).1 _)).1
    (hi (h8 ht l.castSucc) (h8 h13 k.castSucc) h12)
  simpa [signAct, hkl, hδ.ne'] using congrArg (fun v : Coord 4 => v k.castSucc) hs

open Classical in
/-- **The number of the axes which vanish** at a singular point. -/
theorem card_axes_eq (hx : x ∈ A.domain i) (hxS : A.chart i x ∈ S) : {k ∈ A.axes i | x k = 0}.card =
    if InjectsAt (ℝ × ℝ) S (A.chart i x) then 2 else
      if InjectsAt ℝ (spine S) (A.chart i x) then 3 else 4 := by
  have h1 := two_le_card_of_not_isFree ((A.chart_mem_iff i x hx).1 hxS)
  have h2 := (Finset.card_le_univ {k ∈ A.axes i | x k = 0}).trans_eq (Fintype.card_fin 4)
  obtain h | h | h : {k ∈ A.axes i | x k = 0}.card = 2 ∨ {k ∈ A.axes i | x k = 0}.card = 3 ∨
    {k ∈ A.axes i | x k = 0}.card = 4 := by omega
  · rw [h, if_pos (injectsAt_of_card_eq_two hx h)]
  · rw [h, if_neg (mem_spine_of_card_eq_three hx h).2, if_pos (injectsAt_spine hx h)]
  · obtain ⟨h3, h4⟩ := not_injectsAt_of_card_eq_four hx h
    rw [h, if_neg h3, if_neg h4]

/-- **The number of the axes which vanish** at a singular point depends only on the topology of the
singular set near the point. -/
theorem card_eq_card {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] {S' : Set M'} {A' : BifoldAtlas 4 I' M' S'}
    {e : OpenPartialHomeomorph M M'} (he : ∀ q ∈ e.source, q ∈ S ↔ e q ∈ S') {i : A.Index}
    {x : Coord 4} (hx : x ∈ A.domain i) (hxe : A.chart i x ∈ e.source) (hxS : A.chart i x ∈ S)
    {i' : A'.Index} {x' : Coord 4} (hx' : x' ∈ A'.domain i')
    (hxx' : A'.chart i' x' = e (A.chart i x)) :
    {k ∈ A.axes i | x k = 0}.card = {k ∈ A'.axes i' | x' k = 0}.card := by
  rw [card_axes_eq hx hxS, card_axes_eq hx' (hxx' ▸ (he _ hxe).1 hxS), hxx', injectsAt_iff he hxe,
    injectsAt_iff (fun q => mem_spine_iff he) hxe]

end Charts

end FoamBifolds
