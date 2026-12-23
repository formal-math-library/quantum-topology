/-
Stacks of drawings.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Levels

/-!
# Stacks of drawings

Drawings are put on top of each other and beside vertical lines, and single slices are drawn.

## Main definitions

* `FurtherNotions.PlanarIsotopy.stack`: one set below a height and another set above it.
* `FurtherNotions.PlanarIsotopy.lines`: vertical lines.

## Main results

* `FurtherNotions.PlanarIsotopy.IsDrawing.stack`: drawings on top of each other.
* `FurtherNotions.PlanarIsotopy.IsDrawing.union_lines`: vertical lines beside a drawing.
* `FurtherNotions.PlanarIsotopy.exists_isDrawing_nil`: strands without events.
* `FurtherNotions.PlanarIsotopy.exists_isDrawing_slice`: a single slice.
-/

open Set Filter Topology ShadedPlanar RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Stacking drawings

Two drawings with the same ends at one height are put on top of each other; the result reads the
two lists of slices one after the other. Vertical lines beside a drawing move its slices to the
right. -/

section Stack

variable {ι : Type} {X : ι → Colour} {v v' : ι → ℂ} {S S' : Set ℂ} {z : ℂ} {g : Slice ι}

/-! #### Sets which agree near a point -/

/-- Whether a set is regular at a point depends only on the set near this point. -/
theorem IsRegularAt.congr (h : IsRegularAt S z) (hS : ∀ᶠ w in 𝓝 z, w ∈ S' ↔ w ∈ S) :
    IsRegularAt S' z := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, by filter_upwards [h, hS] with w h₁ h₂ using h₂.trans h₁⟩

/-- Events are seen in any set which agrees with the given one near the point, when its points to
the left are counted. -/
theorem IsEvent.congr {g' : Slice ι} (h : IsEvent X v S g z) (hS : ∀ᶠ w in 𝓝 z, w ∈ S' ↔ w ∈ S)
    (hg : g' = g.setPos (leftCount S' z)) (hv : ∀ i ∈ g.name?, v' i = v i) :
    IsEvent X v' S' g' z := by
  obtain ⟨hz, -, h⟩ := h
  subst hg
  refine ⟨hS.self_of_nhds.2 hz, by cases g <;> rfl, ?_⟩
  cases g with
  | min p =>
    obtain ⟨f, hf, h₁, h₂, h⟩ := h
    exact ⟨f, hf, h₁, h₂, by filter_upwards [h, hS] with w h₁ h₂ using h₂.trans h₁⟩
  | max p =>
    obtain ⟨f, hf, h₁, h₂, h⟩ := h
    exact ⟨f, hf, h₁, h₂, by filter_upwards [h, hS] with w h₁ h₂ using h₂.trans h₁⟩
  | disc p i =>
    refine ⟨(hv i rfl).trans h.1, ?_⟩
    filter_upwards [h.2, hS] with w h₁ h₂ using h₂.trans h₁

/-! #### The heights of the events -/

/-- A point moving along the vertical line through `z` tends to `z` when its height does. -/
theorem tendsto_mk_im (z : ℂ) : Tendsto (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) (𝓝 z.im) (𝓝 z) :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk continuous_id)).tendsto' _ _ rfl

/-- Right below an event there is no point of the set. -/
theorem IsEvent.eventually_notMem (h : IsEvent X v S g z) :
    ∀ᶠ y in 𝓝[<] z.im, (⟨z.re, y⟩ : ℂ) ∉ S := by
  obtain ⟨hz, -, h⟩ := h
  have hc := (tendsto_mk_im z).mono_left (nhdsWithin_le_nhds (s := Iio z.im))
  cases g with
  | min p =>
    obtain ⟨f, -, -, -, h⟩ := h
    filter_upwards [hc.eventually h, self_mem_nhdsWithin] with y hy hlt hyS
    exact hlt.ne ((hy.1 hyS).trans (h.self_of_nhds.1 hz).symm)
  | max p =>
    obtain ⟨f, -, -, -, h⟩ := h
    filter_upwards [hc.eventually h, self_mem_nhdsWithin] with y hy hlt hyS
    exact hlt.ne ((hy.1 hyS).trans (h.self_of_nhds.1 hz).symm)
  | disc p i =>
    filter_upwards [hc.eventually h.2, self_mem_nhdsWithin] with y hy hlt hyS
    rcases hy.1 hyS with h0 | ⟨j, hj, a, ha, h0⟩
    · exact hlt.ne (congrArg Complex.im (sub_eq_zero.1 h0))
    · have h1 := congrArg Complex.im h0
      rw [Complex.sub_im, Complex.im_ofReal_mul] at h1
      have h2 := mul_nonneg ha (markDir_im_pos hj).le
      simp only at h1
      linarith [mem_Iio.1 hlt]

/-- The first one of at least two directions points to the left. -/
theorem markDir_zero_re_neg {n : ℕ} (h : 2 ≤ n) : (markDir n 0).re < 0 := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h
  have h1 : ((0 : ℕ) + 1 : ℝ) / (n + 1) < 1 / 2 := by
    rw [Nat.cast_zero, zero_add]
    exact one_div_lt_one_div_of_lt two_pos (by linarith)
  have h2 : 0 < ((0 : ℕ) + 1 : ℝ) / (n + 1) := by positivity
  have hpi := Real.pi_pos
  rw [markDir, Complex.exp_ofReal_mul_I_re]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)

/-- An event does not lie where the set consists of vertical half lines. -/
theorem IsEvent.im_lt {t : ℝ} {B : Set ℝ} (h : IsEvent X v S g z)
    (hB : ∀ w : ℂ, t ≤ w.im → (w ∈ S ↔ w.re ∈ B)) : z.im < t := by
  by_contra! hlt
  have hzB : z.re ∈ B := (hB z hlt).1 h.1
  have hc := (tendsto_mk_im z).mono_left (nhdsWithin_le_nhds (s := Ioi z.im))
  have hup : ∀ᶠ y in 𝓝[>] z.im, (⟨z.re, y⟩ : ℂ) ∈ S := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hB ⟨z.re, y⟩ (hlt.trans (le_of_lt hy))).2 hzB
  have hiso := h.isolated
  obtain ⟨hz, -, h⟩ := h
  cases g with
  | min p =>
    obtain ⟨f, -, -, -, h⟩ := h
    obtain ⟨y, hy, hyS, hgt⟩ := ((hc.eventually h).and (hup.and self_mem_nhdsWithin)).exists
    exact hgt.ne ((h.self_of_nhds.1 hz).trans (hy.1 hyS).symm)
  | max p =>
    obtain ⟨f, -, -, -, h⟩ := h
    obtain ⟨y, hy, hyS, hgt⟩ := ((hc.eventually h).and (hup.and self_mem_nhdsWithin)).exists
    exact hgt.ne ((h.self_of_nhds.1 hz).trans (hy.1 hyS).symm)
  | disc p i =>
    by_cases hn : (X i).2 = 0
    · obtain ⟨y, hy, hyS, hgt⟩ := ((hc.eventually h.2).and (hup.and self_mem_nhdsWithin)).exists
      rw [hn] at hy
      rcases hy.1 hyS with h0 | ⟨j, hj, -⟩
      · exact hgt.ne (congrArg Complex.im (sub_eq_zero.1 h0)).symm
      · exact absurd hj (by simp)
    · set d := markDir (2 * (X i).2) 0 with hd
      have hd₁ : d.re < 0 := markDir_zero_re_neg (by omega)
      have hd₂ : 0 < d.im := markDir_im_pos (by omega)
      have h₁ : Tendsto (fun a : ℝ => z + a * d) (𝓝[>] 0) (𝓝 z) :=
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto' _ _
          (by simp)).mono_left nhdsWithin_le_nhds
      have h₂ : Tendsto (fun a : ℝ => z.re + a * d.re) (𝓝[>] 0) (𝓝 z.re) :=
        ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' _ _
          (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨a, ha, hiso, ha0⟩ := ((h₁.eventually h.2).and ((h₂.eventually hiso).and
        self_mem_nhdsWithin)).exists
      have ha0' : 0 < a := ha0
      have h₃ : z + a * d ∈ S :=
        ha.2 (Or.inr ⟨0, by omega, a, ha0'.le, by rw [add_sub_cancel_left]⟩)
      have h₄ : z.re + a * d.re ∈ B := by
        have h₅ := (hB (z + a * d) (by
          rw [Complex.add_im, Complex.im_ofReal_mul]
          linarith [mul_pos ha0' hd₂])).1 h₃
        rwa [Complex.add_re, Complex.re_ofReal_mul] at h₅
      have h₅ := hiso ((hB ⟨z.re + a * d.re, z.im⟩ hlt).2 h₄)
      exact absurd h₅ (by linarith [mul_neg_of_pos_of_neg ha0' hd₁])

/-- An event does not lie where the set consists of vertical half lines. -/
theorem IsEvent.lt_im {s : ℝ} {A : Set ℝ} (h : IsEvent X v S g z)
    (hA : ∀ w : ℂ, w.im ≤ s → (w ∈ S ↔ w.re ∈ A)) : s < z.im := by
  by_contra! hle
  obtain ⟨y, hy, hlt⟩ := (h.eventually_notMem.and self_mem_nhdsWithin).exists
  exact hy ((hA ⟨z.re, y⟩ ((le_of_lt hlt).trans hle)).2 ((hA z hle).1 h.1))

/-! #### Stacks -/

/-- The set `S` up to the height `t` and the set `S'` from the height `t` on. -/
def stack (t : ℝ) (S S' : Set ℂ) : Set ℂ :=
  {z | z.im ≤ t ∧ z ∈ S ∨ t ≤ z.im ∧ z ∈ S'}

/-- Below the height `t` a stack is its lower set. -/
theorem mem_stack_of_lt {t : ℝ} (h : z.im < t) : z ∈ stack t S S' ↔ z ∈ S := by
  simp [stack, h.le, h.not_ge]

/-- Above the height `t` a stack is its upper set. -/
theorem mem_stack_of_gt {t : ℝ} (h : t < z.im) : z ∈ stack t S S' ↔ z ∈ S' := by
  simp [stack, h.le, h.not_ge]

/-- A stack of two closed sets is closed. -/
theorem isClosed_stack {t : ℝ} (hS : IsClosed S) (hS' : IsClosed S') : IsClosed (stack t S S') :=
  ((isClosed_le Complex.continuous_im continuous_const).inter hS).union
    ((isClosed_le continuous_const Complex.continuous_im).inter hS')

section Glue

variable {t : ℝ} {B : Set ℝ} (h : ∀ z : ℂ, t ≤ z.im → (z ∈ S ↔ z.re ∈ B))
  (h' : ∀ z : ℂ, z.im ≤ t → (z ∈ S' ↔ z.re ∈ B))
include h h'

/-- A stack of two sets with the same vertical lines at the height `t` is its lower set up to this
height. -/
theorem mem_stack_of_le (hz : z.im ≤ t) : z ∈ stack t S S' ↔ z ∈ S := by
  refine ⟨fun hz' => hz'.elim And.right fun hz' => ?_, fun hz' => Or.inl ⟨hz, hz'⟩⟩
  exact (h z hz'.1).2 ((h' z hz).1 hz'.2)

/-- A stack of two sets with the same vertical lines at the height `t` is its upper set from this
height on. -/
theorem mem_stack_of_ge (hz : t ≤ z.im) : z ∈ stack t S S' ↔ z ∈ S' := by
  refine ⟨fun hz' => hz'.elim (fun hz' => ?_) And.right, fun hz' => Or.inr ⟨hz, hz'⟩⟩
  exact (h' z hz'.1).2 ((h z hz).1 hz'.2)

/-- A stack is regular where its two parts meet. -/
theorem isRegularAt_stack (hz : z.im = t) (hzS : z ∈ S) (hS : IsRegularAt S z)
    (hS' : IsRegularAt S' z) : IsRegularAt (stack t S S') z := by
  obtain ⟨f, hf, hfS⟩ := hS
  obtain ⟨f', hf', hfS'⟩ := hS'
  have hzB := (h z hz.ge).1 hzS
  refine ⟨fun y => f y + f' y - z.re, (hf.add hf').sub contDiff_const, ?_⟩
  have h₁ := (tendsto_mk_im z).eventually hfS
  have h₁' := (tendsto_mk_im z).eventually hfS'
  filter_upwards [hfS, hfS', (Complex.continuous_im.tendsto z).eventually h₁,
    (Complex.continuous_im.tendsto z).eventually h₁'] with w h₂ h₂' h₃ h₃'
  rcases le_total w.im t with hwt | hwt
  · rw [mem_stack_of_le h h' hwt, h₂, ← h₃'.1 ((h' ⟨z.re, w.im⟩ hwt).2 hzB), add_sub_cancel_right]
  · rw [mem_stack_of_ge h h' hwt, h₂', ← h₃.1 ((h ⟨z.re, w.im⟩ hwt).2 hzB), add_sub_cancel_left]

end Glue

/-- Two sets which agree at all heights near the height of `z` have the same events at `z`. -/
theorem IsEvent.congr_im (h : IsEvent X v S g z)
    (hS : ∀ᶠ y in 𝓝 z.im, ∀ w : ℂ, w.im = y → (w ∈ S' ↔ w ∈ S)) (hv : ∀ i ∈ g.name?, v' i = v i) :
    IsEvent X v' S' g z := by
  refine h.congr (((Complex.continuous_im.tendsto z).eventually hS).mono fun w hw => hw w rfl) ?_ hv
  have h₁ : leftCount S' z = leftCount S z := by
    unfold leftCount
    congr 1
    ext w
    exact and_congr_left fun hw => hS.self_of_nhds w hw.1
  rw [h₁, h.2.1]
  cases g <;> rfl

namespace IsDrawing

variable {s t u r : ℝ} {A B C : Set ℝ} {w w' : List (Slice ι)}

/-- The events of a drawing lie between its two heights. -/
theorem exists_events (h : IsDrawing X v s t r A w B S) :
    ∃ e : List ℂ, e.Pairwise (fun a b => a.im < b.im) ∧ List.Forall₂ (IsEvent X v S) w e ∧
      (∀ z ∈ S, z ∈ e ∨ IsRegularAt S z) ∧ ∀ z ∈ e, s < z.im ∧ z.im < t := by
  obtain ⟨e, h₁, h₂, h₃⟩ := h.events
  refine ⟨e, h₁, h₂, h₃, fun z hz => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  have h₄ := (List.forall₂_iff_get.1 h₂).2 k ((List.forall₂_iff_get.1 h₂).1 ▸ hk) hk
  exact ⟨h₄.lt_im h.below, h₄.im_lt h.above⟩

/-- **Two drawings with the same ends at one height, one on top of the other.** -/
theorem stack (h : IsDrawing X v s t r A w B S) (h' : IsDrawing X v t u r B w' C S')
    (hst : s ≤ t) (htu : t ≤ u) : IsDrawing X v s u r A (w ++ w') C (stack t S S') := by
  have hle (z : ℂ) (hz : z.im ≤ t) : z ∈ PlanarIsotopy.stack t S S' ↔ z ∈ S :=
    mem_stack_of_le h.above h'.below hz
  have hge (z : ℂ) (hz : t ≤ z.im) : z ∈ PlanarIsotopy.stack t S S' ↔ z ∈ S' :=
    mem_stack_of_ge h.above h'.below hz
  have hlt {z : ℂ} (hz : z.im < t) :
      ∀ᶠ y in 𝓝 z.im, ∀ w : ℂ, w.im = y → (w ∈ PlanarIsotopy.stack t S S' ↔ w ∈ S) := by
    filter_upwards [eventually_lt_nhds hz] with y hy w hw using hle w (hw.trans_lt hy).le
  have hgt {z : ℂ} (hz : t < z.im) :
      ∀ᶠ y in 𝓝 z.im, ∀ w : ℂ, w.im = y → (w ∈ PlanarIsotopy.stack t S S' ↔ w ∈ S') := by
    filter_upwards [eventually_gt_nhds hz] with y hy w hw using hge w (hy.trans_eq hw.symm).le
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := h.exists_events
  obtain ⟨e', h₁', h₂', h₃', h₄'⟩ := h'.exists_events
  refine ⟨isClosed_stack h.isClosed h'.isClosed, ?_, ?_, ?_, e ++ e', ?_, ?_, ?_⟩
  · rintro z (hz | hz)
    exacts [h.abs_re_lt z hz.2, h'.abs_re_lt z hz.2]
  · exact fun z hz => (hle z (hz.trans hst)).trans (h.below z hz)
  · exact fun z hz => (hge z (htu.trans hz)).trans (h'.above z hz)
  · exact List.pairwise_append.2 ⟨h₁, h₁', fun a ha b hb => (h₄ a ha).2.trans (h₄' b hb).1⟩
  · refine List.rel_append ?_ ?_
    · refine List.forall₂_iff_get.2 ⟨h₂.length_eq, fun k hk hk' => ?_⟩
      exact ((List.forall₂_iff_get.1 h₂).2 k hk hk').congr_im
        (hlt (h₄ _ (List.get_mem _ _)).2) fun _ _ => rfl
    · refine List.forall₂_iff_get.2 ⟨h₂'.length_eq, fun k hk hk' => ?_⟩
      exact ((List.forall₂_iff_get.1 h₂').2 k hk hk').congr_im
        (hgt (h₄' _ (List.get_mem _ _)).1) fun _ _ => rfl
  · intro z hz
    rw [List.mem_append]
    rcases lt_trichotomy z.im t with hzt | hzt | hzt
    · refine (h₃ z ((hle z hzt.le).1 hz)).imp Or.inl fun h => h.congr ?_
      exact ((Complex.continuous_im.tendsto z).eventually (hlt hzt)).mono fun w hw => hw w rfl
    · have hzS := (hle z hzt.le).1 hz
      have hzS' := (hge z hzt.ge).1 hz
      exact Or.inr (isRegularAt_stack h.above h'.below hzt hzS
        ((h₃ z hzS).resolve_left fun h => hzt.not_lt (h₄ z h).2)
        ((h₃' z hzS').resolve_left fun h => hzt.not_gt (h₄' z h).1))
    · refine (h₃' z ((hge z hzt.le).1 hz)).imp Or.inr fun h => h.congr ?_
      exact ((Complex.continuous_im.tendsto z).eventually (hgt hzt)).mono fun w hw => hw w rfl

end IsDrawing

/-! #### Vertical lines -/

/-- The vertical lines over the points of `V`. -/
def lines (V : Set ℝ) : Set ℂ :=
  {z | z.re ∈ V}

/-- The set `S` has no point on the lines over `V`, and `p` of these lines are on the left of every
point of `S`. -/
def IsBeside (p : ℕ) (V : Set ℝ) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, z.re ∉ V ∧ {x ∈ V | x < z.re}.ncard = p

section Beside

variable {V : Set ℝ} {p : ℕ}

/-- Near its points a set does not change when vertical lines are added beside it. -/
theorem IsBeside.eventually_mem_iff (hSV : IsBeside p V S) (hV : V.Finite) (hz : z ∈ S) :
    ∀ᶠ w in 𝓝 z, w ∈ S ∪ lines V ↔ w ∈ S := by
  have hVc : IsClosed (lines V) := hV.isClosed.preimage Complex.continuous_re
  filter_upwards [hVc.isOpen_compl.mem_nhds (hSV z hz).1] with w hw
  exact ⟨fun h => h.resolve_right hw, Or.inl⟩

/-- The number of points on the left, when vertical lines are added beside a set. -/
theorem IsBeside.leftCount_union (hSV : IsBeside p V S) (hV : V.Finite) (hz : z ∈ S)
    (hS : {a : ℝ | (⟨a, z.im⟩ : ℂ) ∈ S}.Finite) :
    leftCount (S ∪ lines V) z = p + leftCount S z := by
  rw [leftCount_mk _ z.re z.im, leftCount_mk _ z.re z.im, ← (hSV z hz).2,
    ← ncard_union_eq _ (hV.subset (sep_subset _ _)) (hS.subset fun x hx => hx.1)]
  · congr 1
    ext x
    simp only [mem_union, lines, mem_ofPred_eq]
    tauto
  · exact Set.disjoint_left.2 fun x hx hx' => (hSV _ hx'.1).1 hx.1

/-- The points of the added lines are regular. -/
theorem IsBeside.isRegularAt_union (hSV : IsBeside p V S) (hV : V.Finite) (hS : IsClosed S)
    (hz : z.re ∈ V) : IsRegularAt (S ∪ lines V) z := by
  refine ⟨fun _ => z.re, contDiff_const, ?_⟩
  have h₄ : IsClosed (lines (V \ {z.re})) :=
    (hV.subset sdiff_subset).isClosed.preimage Complex.continuous_re
  filter_upwards [hS.isOpen_compl.mem_nhds fun h => (hSV z h).1 hz,
    h₄.isOpen_compl.mem_nhds fun h => h.2 rfl] with w hw hw'
  refine ⟨fun h => ?_, fun h => Or.inr (h ▸ hz : w.re ∈ V)⟩
  by_contra hne
  exact hw' ⟨h.resolve_left hw, hne⟩

/-- **Vertical lines beside a drawing.** -/
theorem IsDrawing.union_lines {s t r r' : ℝ} {A B : Set ℝ} {w : List (Slice ι)}
    (h : IsDrawing X v s t r A w B S) (hV : V.Finite) (hr : r ≤ r') (hVr : ∀ x ∈ V, |x| < r')
    (hSV : IsBeside p V S) :
    IsDrawing X v s t r' (A ∪ V) (w.map (Slice.shift p)) (B ∪ V) (S ∪ lines V) := by
  obtain ⟨e, h₁, h₂, h₃⟩ := h.events
  refine ⟨h.isClosed.union (hV.isClosed.preimage Complex.continuous_re), ?_,
    fun z hz => or_congr (h.below z hz) Iff.rfl, fun z hz => or_congr (h.above z hz) Iff.rfl, e, h₁,
    ?_, ?_⟩
  · rintro z (hz | hz)
    exacts [(h.abs_re_lt z hz).trans_le hr, hVr _ hz]
  · refine List.forall₂_map_left_iff.2 (h₂.imp fun g z hg => ?_)
    refine hg.congr (hSV.eventually_mem_iff hV hg.1) ?_ fun _ _ => rfl
    rw [Slice.shift, hSV.leftCount_union hV hg.1 (h.finite_level z.im), hg.2.1]
  · rintro z (hz | hz)
    · exact (h₃ z hz).imp id fun h => h.congr (hSV.eventually_mem_iff hV hz)
    · exact Or.inr (hSV.isRegularAt_union hV h.isClosed hz)

end Beside

end Stack

/-! ### Drawings of single slices

Every slice without further strands has a drawing in a square, and two finite sets of reals with
the same number of elements are joined by strands without events. -/

section Pieces

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {S : Set ℂ} {z : ℂ}

/-- Where a set consists of finitely many graphs over the height, each of them is regular where
it does not meet the others. -/
theorem isRegularAt_of_graphs {κ : Type*} {J : Set κ} (hJ : J.Finite) {f : κ → ℝ → ℝ}
    (hf : ∀ j ∈ J, ContDiff ℝ ∞ (f j)) (hS : ∀ᶠ w in 𝓝 z, w ∈ S ↔ ∃ j ∈ J, w.re = f j w.im)
    {j : κ} (hj : j ∈ J) (hz : z.re = f j z.im)
    (hinj : ∀ i ∈ J, f i z.im = f j z.im → i = j) : IsRegularAt S z := by
  refine ⟨f j, hf j hj, ?_⟩
  have h : ∀ᶠ w : ℂ in 𝓝 z, ∀ i ∈ J, i ≠ j → w.re ≠ f i w.im := by
    refine (eventually_all_finite hJ).2 fun i hi => ?_
    by_cases hij : i = j
    · exact .of_forall fun w h => absurd hij h
    · have hc : ContinuousAt (fun w : ℂ => f i w.im) z :=
        ((hf i hi).continuous.comp Complex.continuous_im).continuousAt
      exact ((Complex.continuous_re.continuousAt.ne_iff_eventually_ne hc).1 fun h =>
        hij (hinj i hi (h.symm.trans hz))).mono fun w hw _ => hw
  filter_upwards [hS, h] with w h₁ h₂
  rw [h₁]
  refine ⟨?_, fun h => ⟨j, hj, h⟩⟩
  rintro ⟨i, hi, hw⟩
  by_cases hij : i = j
  · rwa [← hij]
  · exact absurd hw (h₂ i hi hij)

/-- Finitely many graphs over the height form a closed set. -/
theorem isClosed_graphs {κ : Type*} {J : Set κ} (hJ : J.Finite) {f : κ → ℝ → ℝ}
    (hf : ∀ j ∈ J, Continuous (f j)) : IsClosed {w : ℂ | ∃ j ∈ J, w.re = f j w.im} := by
  have h : {w : ℂ | ∃ j ∈ J, w.re = f j w.im} = ⋃ j ∈ J, {w : ℂ | w.re = f j w.im} := by
    ext w
    simp
  rw [h]
  exact hJ.isClosed_biUnion fun j hj =>
    isClosed_eq Complex.continuous_re ((hf j hj).comp Complex.continuous_im)

/-- **Two finite sets with the same number of elements are joined by strands without events.** A
strand between two ends with the same abscissa is a vertical line. -/
theorem exists_isDrawing_nil_lines (X : ι → Colour) (v : ι → ℂ) {s t r : ℝ} (hst : s < t)
    {A B : Set ℝ} (hA : A.Finite) (hB : B.Finite) (hAB : A.ncard = B.ncard)
    (hAr : ∀ x ∈ A, |x| < r) (hBr : ∀ x ∈ B, |x| < r) :
    ∃ S, IsDrawing X v s t r A [] B S ∧
      lines {x ∈ A ∩ B | (A ∩ Iio x).ncard = (B ∩ Iio x).ncard} ⊆ S := by
  obtain ⟨A, rfl⟩ := hA.exists_finset_coe
  obtain ⟨B, rfl⟩ := hB.exists_finset_coe
  rw [ncard_coe_finset, ncard_coe_finset] at hAB
  obtain ⟨m, hm, hmB⟩ := exists_strictMonoOn_image_eq hAB
  set f : ℝ → ℝ → ℝ := fun a y => (1 - smoothStep s t y) * a + smoothStep s t y * m a with hf
  have hσ := contDiff_smoothStep s t
  have h₀ := smoothStep_nonneg s t
  have h₁ := smoothStep_le_one s t
  have hfs (a : ℝ) : ContDiff ℝ ∞ (f a) :=
    ((contDiff_const.sub hσ).mul contDiff_const).add (hσ.mul contDiff_const)
  have hmono (y : ℝ) : StrictMonoOn (fun a => f a y) A := by
    intro a ha b hb hab
    have h₂ := hm ha hb hab
    simp only [hf]
    rcases (h₀ y).eq_or_lt with h | h
    · rw [← h]
      linarith
    · have := mul_lt_mul_of_pos_left h₂ h
      have := mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 (h₁ y))
      linarith
  refine ⟨{w | ∃ a ∈ (A : Set ℝ), w.re = f a w.im},
    ⟨isClosed_graphs A.finite_toSet fun a _ => (hfs a).continuous, ?_, ?_, ?_, [], .nil, .nil, ?_⟩,
    ?_⟩
  · rintro z ⟨a, ha, hz⟩
    have h₂ := abs_lt.1 (hAr a ha)
    have h₃ := abs_lt.1 (hBr (m a) (hmB ▸ mem_image_of_mem m ha))
    rw [hz, abs_lt]
    exact convex_Ioo (-r) r h₂ h₃ (sub_nonneg.2 (h₁ z.im)) (h₀ z.im) (sub_add_cancel _ _)
  · intro z hz
    simp only [mem_ofPred_eq, hf, smoothStep_of_le hst hz]
    refine ⟨?_, fun h => ⟨z.re, h, by ring⟩⟩
    rintro ⟨a, ha, h⟩
    rwa [h, sub_zero, one_mul, zero_mul, add_zero]
  · intro z hz
    simp only [mem_ofPred_eq, hf, smoothStep_of_ge hst hz, ← hmB]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, h⟩
      exact ⟨a, ha, by rw [h]; ring⟩
    · rintro ⟨a, ha, h⟩
      exact ⟨a, ha, by rw [← h]; ring⟩
  · rintro z ⟨a, ha, hz⟩
    exact Or.inr (isRegularAt_of_graphs A.finite_toSet (fun a _ => hfs a)
      (.of_forall fun w => Iff.rfl) ha hz fun b hb h => (hmono z.im).injOn hb ha h)
  · rintro z ⟨⟨hzA, hzB⟩, hz⟩
    have h₂ : m '' ((A : Set ℝ) ∩ Iio z.re) = (B : Set ℝ) ∩ Iio (m z.re) := by
      rw [← hmB]
      ext x
      constructor
      · rintro ⟨a, ⟨ha, haz⟩, rfl⟩
        exact ⟨mem_image_of_mem m ha, hm ha hzA haz⟩
      · rintro ⟨⟨a, ha, rfl⟩, haz⟩
        exact ⟨a, ⟨ha, (hm.lt_iff_lt ha hzA).1 haz⟩, rfl⟩
    rw [← (hm.injOn.mono inter_subset_left).ncard_image, h₂] at hz
    have h₃ {x y : ℝ} (hx : x ∈ (B : Set ℝ)) (hxy : x < y) :
        ((B : Set ℝ) ∩ Iio x).ncard < ((B : Set ℝ) ∩ Iio y).ncard :=
      ncard_lt_ncard ((ssubset_iff_of_subset (inter_subset_inter_right _ (Iio_subset_Iio hxy.le))).2
        ⟨x, ⟨hx, hxy⟩, fun h => lt_irrefl x h.2⟩) (B.finite_toSet.subset inter_subset_left)
    have h₄ : m z.re = z.re := le_antisymm
      (not_lt.1 fun h => (h₃ hzB h).ne' hz)
      (not_lt.1 fun h => (h₃ (hmB ▸ mem_image_of_mem m hzA) h).ne hz)
    refine ⟨z.re, hzA, ?_⟩
    simp only [hf, h₄]
    ring

/-- Two finite sets with the same number of elements are joined by strands without events. -/
theorem exists_isDrawing_nil (X : ι → Colour) (v : ι → ℂ) {s t r : ℝ} (hst : s < t) {A B : Set ℝ}
    (hA : A.Finite) (hB : B.Finite) (hAB : A.ncard = B.ncard) (hAr : ∀ x ∈ A, |x| < r)
    (hBr : ∀ x ∈ B, |x| < r) : ∃ S, IsDrawing X v s t r A [] B S :=
  (exists_isDrawing_nil_lines X v hst hA hB hAB hAr hBr).imp fun _ => And.left

/-! #### The pictures of single slices -/

/-- A smooth function with the sign of its argument, which is the identity up to `1 / 4` and
constant from `1 / 2` on. -/
def profile (y : ℝ) : ℝ :=
  (1 - smoothStep (1 / 4) (1 / 2) y) * y + smoothStep (1 / 4) (1 / 2) y * (1 / 4)

/-- The function `profile` is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  ((contDiff_const.sub (contDiff_smoothStep _ _)).mul contDiff_id).add
    ((contDiff_smoothStep _ _).mul contDiff_const)

/-- Up to `1 / 4` the function `profile` is the identity. -/
theorem profile_of_le {y : ℝ} (h : y ≤ 1 / 4) : profile y = y := by
  rw [profile, smoothStep_of_le (by norm_num) h]
  ring

/-- From `1 / 2` on the function `profile` has the value `1 / 4`. -/
theorem profile_of_ge {y : ℝ} (h : 1 / 2 ≤ y) : profile y = 1 / 4 := by
  rw [profile, smoothStep_of_ge (by norm_num) h]
  ring

/-- The function `profile` is positive at positive numbers. -/
theorem profile_pos {y : ℝ} (h : 0 < y) : 0 < profile y := by
  rcases le_or_gt y (1 / 4) with h₁ | h₁
  · rwa [profile_of_le h₁]
  · exact convex_Ioi (0 : ℝ) (mem_Ioi.2 h) (mem_Ioi.2 (by norm_num : (0 : ℝ) < 1 / 4))
      (sub_nonneg.2 (smoothStep_le_one _ _ y)) (smoothStep_nonneg _ _ y) (sub_add_cancel _ _)

/-- All values of the function `profile` are less than one. -/
theorem profile_lt (y : ℝ) : profile y < 1 := by
  rcases le_or_gt y (1 / 4) with h₁ | h₁
  · rw [profile_of_le h₁]
    linarith
  · rcases le_or_gt (1 / 2) y with h₂ | h₂
    · rw [profile_of_ge h₂]
      norm_num
    · exact convex_Iio (1 : ℝ) (mem_Iio.2 (by linarith)) (mem_Iio.2 (by norm_num : 1 / 4 < (1 : ℝ)))
        (sub_nonneg.2 (smoothStep_le_one _ _ y)) (smoothStep_nonneg _ _ y) (sub_add_cancel _ _)

/-- The function `profile` vanishes only at zero. -/
theorem profile_eq_zero {y : ℝ} (h : profile y = 0) : y = 0 := by
  rcases lt_or_ge 0 y with h₁ | h₁
  · exact absurd h (profile_pos h₁).ne'
  · rwa [profile_of_le (by linarith)] at h

/-- The picture of a minimum for `a = 1` and of a maximum for `a = -1`. -/
def arch (a : ℝ) : Set ℂ :=
  {w | w.re ^ 2 = profile (a * w.im)}

/-- An arch is regular at all its points except the origin. -/
theorem isRegularAt_arch {a : ℝ} (ha : a ≠ 0) (hz : z ∈ arch a) (h0 : z ≠ 0) :
    IsRegularAt (arch a) z := by
  have hz : z.re ^ 2 = profile (a * z.im) := hz
  have hre : z.re ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hz
    exact h0 (Complex.ext h ((mul_eq_zero.1 (profile_eq_zero hz.symm)).resolve_left ha))
  have hpos : 0 < profile (a * z.im) := hz ▸ by positivity
  have hs : ContDiff ℝ ∞ fun y => profile (a * y) :=
    contDiff_profile.comp (contDiff_const.mul contDiff_id)
  have h₁ : ∀ᶠ y in 𝓝 z.im, 0 < profile (a * y) :=
    hs.continuous.continuousAt.eventually (lt_mem_nhds hpos)
  obtain ⟨b, hb, hbz⟩ : ∃ b : ℝ, b * b = 1 ∧ 0 < b * z.re := by
    rcases hre.lt_or_gt with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  obtain ⟨f, hf, hfe⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (g := fun y => b * √(profile (a * y))) (p := z.im)
    (h₁.mono fun y hy => contDiffAt_const.mul (hs.contDiffAt.sqrt hy.ne'))
  have h₂ : ∀ᶠ w : ℂ in 𝓝 z, 0 < b * w.re :=
    (continuous_const.mul Complex.continuous_re).continuousAt.eventually (lt_mem_nhds hbz)
  refine ⟨f, hf, ?_⟩
  filter_upwards [h₂, (Complex.continuous_im.tendsto z).eventually h₁,
    (Complex.continuous_im.tendsto z).eventually hfe] with w h₃ h₄ h₅
  rw [h₅]
  change w.re ^ 2 = profile (a * w.im) ↔ _
  constructor
  · intro h
    rw [← h, ← one_mul (w.re ^ 2), ← hb, show b * b * w.re ^ 2 = (b * w.re) ^ 2 by ring,
      Real.sqrt_sq h₃.le, ← mul_assoc, hb, one_mul]
  · intro h
    rw [h, mul_pow, Real.sq_sqrt h₄.le, pow_two, hb, one_mul]

/-- Both ends of the legs of an arch. -/
theorem sq_eq_quarter {x : ℝ} : x ^ 2 = 1 / 4 ↔ x ∈ ({-1 / 2, 1 / 2} : Set ℝ) := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg, mem_insert_iff,
    mem_singleton_iff, or_comm, neg_div]

/-- An arch is a closed set. -/
theorem isClosed_arch (a : ℝ) : IsClosed (arch a) :=
  isClosed_eq (Complex.continuous_re.pow 2)
    (contDiff_profile.continuous.comp (continuous_const.mul Complex.continuous_im))

/-- All points of an arch have a real part between `-1` and `1`. -/
theorem abs_re_lt_of_mem_arch {a : ℝ} (h : z ∈ arch a) : |z.re| < 1 :=
  (sq_lt_one_iff_abs_lt_one _).1 ((show z.re ^ 2 = _ from h).trans_lt (profile_lt _))

/-- An arch has no point on the left of the origin at the same height. -/
theorem leftCount_arch (a : ℝ) : leftCount (arch a) 0 = 0 := by
  have h : {w ∈ arch a | w.im = (0 : ℂ).im ∧ w.re < (0 : ℂ).re} = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro w ⟨hw, h₁, h₂⟩
    have h₃ : w.re ^ 2 = profile (a * w.im) := hw
    rw [h₁, Complex.zero_im, mul_zero, profile_of_le (by norm_num)] at h₃
    exact h₂.ne (pow_eq_zero_iff two_ne_zero |>.1 h₃)
  rw [leftCount, h, ncard_empty]

/-- An arch passes through the origin. -/
theorem zero_mem_arch (a : ℝ) : 0 ∈ arch a := by
  simp [arch, profile_of_le]

/-- Near the origin an arch is a parabola. -/
theorem eventually_mem_arch {a : ℝ} (ha : a * a = 1) :
    ∀ᶠ w in 𝓝 0, w ∈ arch a ↔ w.im = a * w.re ^ 2 := by
  have hc : Continuous fun w : ℂ => a * w.im := continuous_const.mul Complex.continuous_im
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (show a * (0 : ℂ).im < 1 / 4 by norm_num))] with w hw
  change w.re ^ 2 = profile (a * w.im) ↔ _
  rw [profile_of_le hw.le]
  constructor <;> intro h <;> rw [h, ← mul_assoc, ha, one_mul]

/-- The derivative of the function `a * x ^ 2`. -/
theorem deriv_mul_sq (a : ℝ) : deriv (fun x : ℝ => a * x ^ 2) = fun x => 2 * a * x := by
  funext x
  simp
  ring

/-- The second derivative of the function `a * x ^ 2` is constant. -/
theorem deriv_deriv_mul_sq (a x : ℝ) : deriv (deriv fun x : ℝ => a * x ^ 2) x = 2 * a := by
  rw [deriv_mul_sq, deriv_const_mul_field, deriv_id'', mul_one]

/-- The arch which opens upwards is a drawing of a minimum. -/
theorem isDrawing_min (X : ι → Colour) (v : ι → ℂ) :
    IsDrawing X v (-1) 1 1 ∅ [Slice.min 0] {-1 / 2, 1 / 2} (arch 1) := by
  refine ⟨isClosed_arch 1, fun z => abs_re_lt_of_mem_arch, fun z hz => ?_, fun z hz => ?_, [0],
    by simp, .cons ⟨zero_mem_arch 1, leftCount_arch 1, fun x => 1 * x ^ 2, by fun_prop, ?_, ?_,
      eventually_mem_arch (by norm_num)⟩ .nil, fun z hz => ?_⟩
  · refine iff_of_false (fun h => ?_) id
    have h₁ : z.re ^ 2 = profile (1 * z.im) := h
    rw [profile_of_le (by linarith)] at h₁
    linarith [sq_nonneg z.re]
  · rw [← sq_eq_quarter, ← profile_of_ge (y := 1 * z.im) (by linarith)]
    rfl
  · rw [deriv_mul_sq]
    exact mul_zero _
  · rw [deriv_deriv_mul_sq]
    norm_num
  · by_cases h : z = 0
    · exact Or.inl (List.mem_singleton.2 h)
    · exact Or.inr (isRegularAt_arch one_ne_zero hz h)

/-- The arch which opens downwards is a drawing of a maximum. -/
theorem isDrawing_max (X : ι → Colour) (v : ι → ℂ) :
    IsDrawing X v (-1) 1 1 {-1 / 2, 1 / 2} [Slice.max 0] ∅ (arch (-1)) := by
  refine ⟨isClosed_arch (-1), fun z => abs_re_lt_of_mem_arch, fun z hz => ?_, fun z hz => ?_, [0],
    by simp, .cons ⟨zero_mem_arch (-1), leftCount_arch (-1), fun x => -1 * x ^ 2, by fun_prop, ?_,
      ?_, eventually_mem_arch (by norm_num)⟩ .nil, fun z hz => ?_⟩
  · rw [← sq_eq_quarter, ← profile_of_ge (y := -1 * z.im) (by linarith)]
    rfl
  · refine iff_of_false (fun h => ?_) id
    have h₁ : z.re ^ 2 = profile (-1 * z.im) := h
    rw [profile_of_le (by linarith)] at h₁
    linarith [sq_nonneg z.re]
  · rw [deriv_mul_sq]
    exact mul_zero _
  · rw [deriv_deriv_mul_sq]
    norm_num
  · by_cases h : z = 0
    · exact Or.inl (List.mem_singleton.2 h)
    · exact Or.inr (isRegularAt_arch (by norm_num) hz h)

/-- The slope, over the height, of the ray to a marked point. -/
def slope (n j : ℕ) : ℝ :=
  (markDir n j).re / (markDir n j).im

/-- The rays to different marked points have different slopes. -/
theorem slope_injOn (n : ℕ) : InjOn (slope n) (Iio n) := by
  intro i hi j hj h
  have hn : (0 : ℝ) < n + 1 := by positivity
  have him := markDir_im_pos hi
  have hjm := markDir_im_pos hj
  rw [slope, slope, div_eq_div_iff him.ne' hjm.ne'] at h
  set a : ℝ := 3 * Real.pi / 4 - (i + 1) / (n + 1) * (Real.pi / 2) with ha
  set b : ℝ := 3 * Real.pi / 4 - (j + 1) / (n + 1) * (Real.pi / 2) with hb
  have h₁ : Real.sin (b - a) = 0 := by
    rw [markDir, markDir, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, ← ha, ← hb] at h
    rw [Real.sin_sub]
    linarith
  have hpi := Real.pi_pos
  have hi' : ((i : ℝ) + 1) / (n + 1) ∈ Ioo 0 1 :=
    ⟨by positivity, (div_lt_one hn).2 (by have : (i : ℝ) < n := by exact_mod_cast hi
                                          linarith)⟩
  have hj' : ((j : ℝ) + 1) / (n + 1) ∈ Ioo 0 1 :=
    ⟨by positivity, (div_lt_one hn).2 (by have : (j : ℝ) < n := by exact_mod_cast hj
                                          linarith)⟩
  have h₂ := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [hi'.1, hi'.2, hj'.1, hj'.2])
    (by nlinarith [hi'.1, hi'.2, hj'.1, hj'.2])).1 h₁
  have h₃ : ((i : ℝ) + 1) / (n + 1) = (j + 1) / (n + 1) := by
    have h₄ : (((i : ℝ) + 1) / (n + 1) - (j + 1) / (n + 1)) * (Real.pi / 2) = 0 := by linarith
    have h₅ := (mul_eq_zero.1 h₄).resolve_right (by positivity)
    linarith
  rw [div_left_inj' hn.ne', add_left_inj] at h₃
  exact_mod_cast h₃

/-- The picture of a disc with `n` marked points: the rays from the vertex bend upwards. -/
def fan (n : ℕ) : Set ℂ :=
  {0} ∪ {w | 0 ≤ w.im} ∩ {w | ∃ j ∈ Iio n, w.re = slope n j * profile w.im}

/-- The points of a fan other than the origin lie above the real line. -/
theorem im_pos_of_mem_fan {n : ℕ} (h : z ∈ fan n) (h0 : z ≠ 0) : 0 < z.im := by
  obtain ⟨h₁, j, -, h₂⟩ := h.resolve_left h0
  refine (show 0 ≤ z.im from h₁).lt_of_ne fun h₃ => h0 (Complex.ext ?_ h₃.symm)
  rw [h₂, ← h₃, profile_of_le (by norm_num), mul_zero, Complex.zero_re]

/-- Up to the height `1 / 4` a fan consists of the rays to the marked points. -/
theorem mem_fan_iff_mem_cone {n : ℕ} (h : z.im ≤ 1 / 4) : z ∈ fan n ↔ z ∈ cone n := by
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨h₁, j, hj, h₂⟩
    have hd := markDir_im_pos hj
    refine ⟨j, hj, z.im / (markDir n j).im, div_nonneg h₁ hd.le, Complex.ext ?_ ?_⟩
    · rw [h₂, profile_of_le h, Complex.re_ofReal_mul, slope]
      ring
    · rw [Complex.im_ofReal_mul, div_mul_cancel₀ _ hd.ne']
  · rintro ⟨j, hj, a, ha, h₁⟩
    have hd := markDir_im_pos hj
    have h₂ : z.im = a * (markDir n j).im := by rw [h₁, Complex.im_ofReal_mul]
    refine ⟨?_, j, hj, ?_⟩
    · change 0 ≤ z.im
      rw [h₂]
      positivity
    · rw [profile_of_le h, h₂, h₁, Complex.re_ofReal_mul, slope]
      field_simp

/-- The fan of a disc with vertex at the origin is a drawing of this disc. -/
theorem exists_isDrawing_disc (X : ι → Colour) {v : ι → ℂ} {i : ι} (hv : v i = 0) :
    ∃ r > 0, IsDrawing X v (-1) 1 r ∅ [Slice.disc 0 i]
      ((fun j => slope (2 * (X i).2) j * (1 / 4)) '' Iio (2 * (X i).2)) (fan (2 * (X i).2)) := by
  set n := 2 * (X i).2 with hn
  have hs (j : ℕ) : ContDiff ℝ ∞ fun y => slope n j * profile y :=
    contDiff_const.mul contDiff_profile
  obtain ⟨M, hM⟩ := ((finite_Iio n).image fun j => |slope n j|).bddAbove
  refine ⟨max M 0 + 1, by positivity, ?_, ?_, fun z hz => ?_, fun z hz => ?_, [0], by simp,
    .cons ⟨Or.inl rfl, ?_, hv, ?_⟩ .nil, fun z hz => ?_⟩
  · exact isClosed_singleton.union ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_graphs (finite_Iio n) fun j _ => (hs j).continuous))
  · intro z hz
    by_cases h0 : z = 0
    · rw [h0, Complex.zero_re, abs_zero]
      positivity
    · have h₁ := profile_pos (im_pos_of_mem_fan hz h0)
      obtain ⟨-, j, hj, h₂⟩ := hz.resolve_left h0
      have h₃ : |slope n j| ≤ M := hM (mem_image_of_mem _ hj)
      rw [h₂, abs_mul, abs_of_pos h₁]
      have h₄ := mul_le_mul_of_nonneg_left (profile_lt z.im).le (abs_nonneg (slope n j))
      linarith [le_max_left M 0]
  · refine iff_of_false (fun h => ?_) id
    have h0 : z ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_im] at hz
      linarith
    linarith [im_pos_of_mem_fan h h0]
  · have h0 : z ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_im] at hz
      linarith
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨-, j, hj, h₂⟩ := h.resolve_left h0
      rw [profile_of_ge (by linarith)] at h₂
      exact ⟨j, hj, h₂.symm⟩
    · rintro ⟨j, hj, h₂⟩
      refine Or.inr ⟨show 0 ≤ z.im by linarith, j, hj, ?_⟩
      rw [profile_of_ge (by linarith)]
      exact h₂.symm
  · have h : {w ∈ fan n | w.im = (0 : ℂ).im ∧ w.re < (0 : ℂ).re} = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro w ⟨hw, h₁, h₂⟩
      exact (im_pos_of_mem_fan hw fun h => h₂.ne (by rw [h])).ne' h₁
    rw [leftCount, h, ncard_empty]
    rfl
  · filter_upwards [Complex.continuous_im.continuousAt.eventually
      (gt_mem_nhds (show (0 : ℂ).im < 1 / 4 by norm_num))] with w hw
    rw [sub_zero, mem_fan_iff_mem_cone hw.le]
  · by_cases h0 : z = 0
    · exact Or.inl (List.mem_singleton.2 h0)
    · have h₁ := im_pos_of_mem_fan hz h0
      obtain ⟨-, j, hj, h₂⟩ := hz.resolve_left h0
      refine Or.inr (isRegularAt_of_graphs (finite_Iio n) (fun j _ => hs j) ?_ hj h₂ ?_)
      · filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h₁)] with w hw
        refine ⟨fun h => (h.resolve_left fun h => hw.ne' (by rw [h]; rfl)).2,
          fun h => Or.inr ⟨hw.le, h⟩⟩
      · exact fun k hk h => slope_injOn n hk hj (mul_right_cancel₀ (profile_pos h₁).ne' h)

/-- **Every slice without further strands has a drawing with its event at the origin.** -/
theorem exists_isDrawing_slice (X : ι → Colour) (g : Slice ι) :
    ∃ r > 0, ∃ A B S, A.Finite ∧ A.ncard = g.inp ∧ B.Finite ∧ B.ncard = g.out X ∧
      IsDrawing X 0 (-1) 1 r A [g.setPos 0] B S := by
  have h₂ : ({-1 / 2, 1 / 2} : Set ℝ).ncard = 2 := ncard_pair (by norm_num)
  cases g with
  | min p => exact ⟨1, one_pos, _, _, _, finite_empty, ncard_empty _, toFinite _, h₂,
      isDrawing_min X 0⟩
  | max p => exact ⟨1, one_pos, _, _, _, toFinite _, h₂, finite_empty, ncard_empty _,
      isDrawing_max X 0⟩
  | disc p i =>
    obtain ⟨r, hr, h⟩ := exists_isDrawing_disc X (v := 0) (i := i) rfl
    refine ⟨r, hr, _, _, _, finite_empty, ncard_empty _, (finite_Iio _).image _, ?_, h⟩
    rw [InjOn.ncard_image, ← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]
    · rfl
    · exact fun j hj k hk h => slope_injOn _ hj hk (mul_right_cancel₀ (by norm_num) h)

end Pieces

end FurtherNotions.PlanarIsotopy
