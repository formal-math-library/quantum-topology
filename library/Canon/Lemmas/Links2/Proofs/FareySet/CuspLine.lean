import Canon.Lemmas.FareySet.LiftedArc
import Canon.Lemmas.FareySet.Unicorn.Placement
import Canon.Lemmas.Teichmuller.Penner.IsotopySurface
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Lines of the universal cover between two cusps

An arc of a punctured surface lifts to lines of the universal cover that run from cusp to cusp.
Two such lines meet if their pairs of cusps cross.

* `Published2.Links.FareySet.IsLine`: a line from the first cusp of a pair to the second.
* `Published2.Links.FareySet.IsLine.exists_eq_of_cr`: lines between crossing pairs meet.
* `Published2.Links.FareySet.exists_isLine`: every arc has such a lift.
-/

namespace Published2.Links.FareySet

open Filter Topology Set _root_.FareySet

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {α β : ℝ → E} {s t : C × C}

/-- The curve `α` is a line of the universal cover from the first cusp of `s` to the second. -/
structure IsLine (cusp : C → Filter E) (α : ℝ → E) (s : C × C) : Prop where
  /-- The curve is continuous. -/
  continuous : Continuous α
  /-- It comes from the first cusp. -/
  tendsto_atBot : Tendsto α atBot (cusp s.1)
  /-- It runs to the second cusp. -/
  tendsto_atTop : Tendsto α atTop (cusp s.2)

omit [CircularOrder C] [SimplyConnectedSpace E] in
/-- A line run backwards goes from the second cusp to the first. -/
theorem IsLine.reversed (h : IsLine cusp α s) : IsLine cusp (fun r => α (-r)) s.swap :=
  ⟨h.continuous.comp continuous_neg, h.tendsto_atTop.comp tendsto_neg_atBot_atTop,
    h.tendsto_atBot.comp tendsto_neg_atTop_atBot⟩

/-- A deck transformation carries a line to the line between the translated cusps. -/
theorem IsLine.smul (T : IdealTriangulation G p cusp ι) (h : IsLine cusp α s) (g : G) :
    IsLine cusp (fun r => g • α r) (g • s) := by
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  exact ⟨h.continuous.const_smul g, T.tendsto_smul_cusp g h.tendsto_atBot,
    T.tendsto_smul_cusp g h.tendsto_atTop⟩

open Classical in
/-- The broken line that follows `α` up to the time `x` and then runs back along `β` from the time
`y` on. -/
noncomputable def broken (α β : ℝ → E) (x y r : ℝ) : E :=
  if r ≤ x then α r else β (x + y - r)

omit [TopologicalSpace E] [SimplyConnectedSpace E] in
/-- The points of a broken line. -/
theorem range_broken {x y : ℝ} (h : α x = β y) :
    range (broken α β x y) = α '' Iic x ∪ β '' Iic y := by
  ext e
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr : r ≤ x
    · exact Or.inl ⟨r, hr, (if_pos hr).symm⟩
    · exact Or.inr ⟨x + y - r, by simp only [mem_Iic]; linarith, (if_neg hr).symm⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨r, if_pos hr⟩
    · rcases (mem_Iic.1 hr).eq_or_lt with rfl | hr
      · exact ⟨x, (if_pos le_rfl).trans h⟩
      · exact ⟨x + y - r, (if_neg (by linarith)).trans (congrArg β (by ring))⟩

omit [CircularOrder C] [SimplyConnectedSpace E] in
/-- A broken line goes from the first cusp of one line to the first cusp of the other. -/
theorem IsLine.broken (hα : IsLine cusp α s) (hβ : IsLine cusp β t) {x y : ℝ} (h : α x = β y) :
    IsLine cusp (broken α β x y) (s.1, t.1) := by
  refine ⟨Continuous.if_le hα.continuous (hβ.continuous.comp (by fun_prop)) continuous_id
    continuous_const fun r hr => ?_, ?_, ?_⟩
  · rw [hr, h]
    exact congrArg β (by ring)
  · exact hα.tendsto_atBot.congr' ((eventually_le_atBot x).mono fun r hr => (if_pos hr).symm)
  · refine (hβ.tendsto_atBot.comp (g := β) (f := fun r => x + y - r)
      (tendsto_atBot_add_const_left atTop (x + y) tendsto_neg_atTop_atBot)).congr'
      ((eventually_gt_atTop x).mono fun r hr => (if_neg hr.not_ge).symm)

/-- The open unit interval as the real line. -/
theorem exists_homeomorph_Ioo : ∃ e : Ioo (0 : ℝ) 1 ≃ₜ ℝ, (∀ r, Real.sigmoid (e r) = r) ∧
    Tendsto e (comap Subtype.val (𝓝 0)) atBot ∧ Tendsto e (comap Subtype.val (𝓝 1)) atTop := by
  have hemb : IsEmbedding Real.sigmoid :=
    Real.sigmoid_strictMono.isEmbedding_of_ordConnected (by
      rw [Real.range_sigmoid]; exact ordConnected_Ioo)
  let e : ℝ ≃ₜ Ioo (0 : ℝ) 1 :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr Real.range_sigmoid)
  have he : ∀ r, Real.sigmoid (e.symm r) = r := fun r =>
    congrArg Subtype.val (e.apply_symm_apply r)
  refine ⟨e.symm, he, tendsto_atBot.2 fun b => ?_, tendsto_atTop.2 fun b => ?_⟩
  · refine mem_comap.2 ⟨Iio (Real.sigmoid b), Iio_mem_nhds (Real.sigmoid_pos b), fun r hr => ?_⟩
    exact (Real.sigmoid_lt_iff.1 ((he r).trans_lt hr)).le
  · refine mem_comap.2 ⟨Ioi (Real.sigmoid b), Ioi_mem_nhds (Real.sigmoid_lt_one b), fun r hr => ?_⟩
    exact (Real.sigmoid_lt_iff.1 (lt_of_lt_of_eq hr (he r).symm)).le

/-- **Lines between crossing pairs of cusps meet.** -/
theorem IsLine.exists_eq_of_cr (T : IdealTriangulation G p cusp ι) (hα : IsLine cusp α s)
    (hβ : IsLine cusp β t) (h : Cr s t) : ∃ x y, α x = β y := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨e, -, h0, h1⟩ := exists_homeomorph_Ioo
  let σ : S ≃ₜ {x : S // x ∉ (∅ : Set S)} :=
    (Homeomorph.Set.univ S).symm.trans (Homeomorph.setCongr (t := {x | x ∉ (∅ : Set S)})
      (Set.ext fun x => ⟨fun _ h => h, fun _ => trivial⟩))
  have key : ∀ {α : ℝ → E} {s : C × C}, IsLine cusp α s →
      IsLiftedArc (fun x => σ (p x)) cusp (fun r => if hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1
        then p (α (e ⟨r, hr⟩)) else p (α 0)) (α ∘ e) s.1 s.2 := fun hα =>
    ⟨hα.continuous.comp e.continuous, fun r => by
      rw [dif_pos (show (toUnitInterval r : ℝ) ∈ Ioo (0 : ℝ) 1 from r.2)]
      rfl, hα.tendsto_atBot.comp h0, hα.tendsto_atTop.comp h1⟩
  exact (T.congrSurface σ).not_crosses_of_isLiftedArc (key hα) (key hβ) (fun r r' => hne _ _) h

/-- A line that is injective in the surface, between different cusps, has a simple pair of cusps. -/
theorem IsLine.isSimplePair (T : IdealTriangulation G p cusp ι) (hα : IsLine cusp α s)
    (hinj : Function.Injective fun r => p (α r)) (hne : s.1 ≠ s.2) :
    IsSimplePair G s(s.1, s.2) := by
  have hp := T.isQuotientCoveringMap
  have := hp.isCancelSMul
  refine ⟨by simpa using hne, fun g hg => ?_⟩
  obtain ⟨x, y, h⟩ := hα.exists_eq_of_cr T (hα.smul T g) hg
  obtain rfl : x = y := hinj ((congrArg p h).trans (hp.map_smul g))
  obtain rfl : g = 1 := IsCancelSMul.right_cancel _ _ (α x) (by rw [← h, one_smul])
  simp [not_crosses_self] at hg

/-- **Lifts.** A closed arc of the surface has a lift that is a line between two cusps. -/
theorem exists_isLine (T : IdealTriangulation G p cusp ι) {a : ℝ → S} (ha : IsClosedEmbedding a) :
    ∃ (α : ℝ → E) (s : C × C), (∀ r, p (α r) = a r) ∧ IsLine cusp α s := by
  have hp := T.isQuotientCoveringMap
  obtain ⟨e, he⟩ := hp.surjective (a 0)
  obtain ⟨α, ⟨-, hα⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨a, ha.continuous⟩ 0 e he
  have hα : ∀ r, p (α r) = a r := congrFun hα
  have hco := ha.tendsto_cocompact
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hco
  obtain ⟨c, hc, -⟩ := T.existsUnique_tendsto_cusp (l := atBot) (fun u hu => by
    obtain ⟨b, hb⟩ := mem_atBot_sets.1 hu
    exact ⟨Iic b, Iic_mem_atBot b, hb, isPreconnected_Iic⟩) α.continuous
    (hco.1.congr fun r => (hα r).symm)
  obtain ⟨d, hd, -⟩ := T.existsUnique_tendsto_cusp (l := atTop) (fun u hu => by
    obtain ⟨b, hb⟩ := mem_atTop_sets.1 hu
    exact ⟨Ici b, Ici_mem_atTop b, hb, isPreconnected_Ici⟩) α.continuous
    (hco.2.congr fun r => (hα r).symm)
  exact ⟨α, (c, d), hα, α.continuous, hc, hd⟩

end Published2.Links.FareySet
