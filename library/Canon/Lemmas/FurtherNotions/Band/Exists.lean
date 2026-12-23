/-
Every simple loop with an annular neighbourhood has bands of all orders.
-/
import Canon.Lemmas.MarkedSurface.Bracelet.Diagram
import Canon.Lemmas.MarkedSurface.DiskTangle.Basic
import Canon.Lemmas.MarkedSurface.Moves.Swap
import Canon.Lemmas.MarkedSurface.Moves.TransverseFamily
import Canon.Lemmas.MarkedSurface.TorusDoubleLoop
import Canon.MarkedSurface.LoopBand

/-!
# Existence of bands

Let `φ` parametrise an annular neighbourhood of a loop, let `t 0 < … < t (k - 1)` be heights
between `-1` and `1`, and let `σ` be a permutation of `k` letters.  The strand `j` has to be joined
over the gap to the strand `σ j` so that two joining arcs cross at most once and no three of them
meet.  The arcs drawn here are graphs over the gap.  They move one after the other, the last one
first, from the height `t j` to a height `u (σ j)` above all the heights `t`, where `u` is
increasing; an arc that moves crosses those arcs above it which have already moved and whose new
height is smaller.  At the end all arcs move down together from the heights `u` to the heights `t`,
without crossings.

## Main statements

* `FurtherNotions.BandExists.exists_isBandDiagram`: for every gap, all heights and every permutation
  there is a band diagram.
* `FurtherNotions.BandExists.exists_isBand`: a simple loop with an annular neighbourhood has a `k`-th
  band for every `k`.
-/

open Set Topology MarkedSurface
open scoped Real

namespace FurtherNotions.BandExists

/-! ### The joining arcs as graphs -/

/-- The function that grows from `0` to `1` over the interval from `c` to `c + 1` and is constant
outside. -/
noncomputable def ramp (c x : ℝ) : ℝ := max 0 (min 1 (x - c))

/-- The function `ramp c` is continuous. -/
theorem continuous_ramp (c : ℝ) : Continuous (ramp c) := by
  unfold ramp
  fun_prop

/-- Before `c` the function `ramp c` vanishes. -/
theorem ramp_of_le {c x : ℝ} (h : x ≤ c) : ramp c x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- After `c + 1` the function `ramp c` is `1`. -/
theorem ramp_of_ge {c x : ℝ} (h : c + 1 ≤ x) : ramp c x = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Between `c` and `c + 1` the function `ramp c` has slope `1`. -/
theorem ramp_of_mem {c x : ℝ} (h : x ∈ Icc c (c + 1)) : ramp c x = x - c := by
  rw [ramp, min_eq_right (by linarith [h.2]), max_eq_right (by linarith [h.1])]

/-- The values of `ramp c` lie between `0` and `1`. -/
theorem ramp_mem (c x : ℝ) : ramp c x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- **Graphs that join the heights `t j` to the heights `t (σ j)`.**  Any two of them meet at most
once, there with different slopes, and no three of them meet. -/
theorem exists_graphs {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t) (ht1 : ∀ j, t j ∈ Ioo (-1 : ℝ) 1)
    (σ : Equiv.Perm (Fin k)) :
    ∃ f : Fin k → ℝ → ℝ, (∀ j, Continuous (f j)) ∧ (∀ j x, f j x ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ j x, x ≤ 0 → f j x = t j) ∧ (∀ j x, (k : ℝ) + 1 ≤ x → f j x = t (σ j)) ∧
      (∀ i j x y, i < j → f i x = f j x → f i y = f j y → x = y) ∧
      ∀ i j x, i < j → f i x = f j x → (∀ l, f l x = f i x → l = i ∨ l = j) ∧
        ∃ m ≠ 0, ∀ᶠ y in 𝓝 x, f i y = f j y + m * (y - x) := by
  -- the new heights, above the given ones
  obtain ⟨u, hu, hu1, htu⟩ : ∃ u : Fin k → ℝ, StrictMono u ∧ (∀ j, u j ∈ Ioo (-1 : ℝ) 1) ∧
      ∀ i j, t i < u j := by
    obtain ⟨b, hb1, hb⟩ : ∃ b < (1 : ℝ), ∀ j, t j ≤ b ∧ -1 < b := by
      rcases isEmpty_or_nonempty (Fin k) with h | h
      · exact ⟨0, one_pos, fun j => h.elim j⟩
      · obtain ⟨j, hj⟩ := Finite.exists_max t
        exact ⟨t j, (ht1 j).2, fun i => ⟨hj i, (ht1 j).1⟩⟩
    have h1 : ∀ j : Fin k, 0 < ((j : ℕ) + 1 : ℝ) / (k + 1) ∧ ((j : ℕ) + 1 : ℝ) / (k + 1) < 1 :=
      fun j => by
        have h2 : ((j : ℕ) : ℝ) < k := by exact_mod_cast j.2
        exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
    have h3 : ∀ j : Fin k, b < b + (1 - b) * (((j : ℕ) + 1 : ℝ) / (k + 1)) := fun j => by
      have := mul_pos (by linarith : 0 < 1 - b) (h1 j).1
      linarith
    refine ⟨fun j => b + (1 - b) * (((j : ℕ) + 1 : ℝ) / (k + 1)), fun i j hij => ?_,
      fun j => ⟨(hb j).2.trans (h3 j), ?_⟩, fun i j => (hb i).1.trans_lt (h3 j)⟩
    · have h4 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
      have h5 : ((i : ℕ) + 1 : ℝ) / (k + 1) < ((j : ℕ) + 1 : ℝ) / (k + 1) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      have := mul_lt_mul_of_pos_left h5 (by linarith : 0 < 1 - b)
      change b + _ < b + _
      linarith
    · have := mul_lt_mul_of_pos_left (h1 j).2 (by linarith : 0 < 1 - b)
      linarith
  -- the time at which the arc `j` begins to move
  set c : Fin k → ℝ := fun j => k - 1 - (j : ℕ)
  have hc0 : ∀ j, 0 ≤ c j := fun j => by
    have : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.2
    change 0 ≤ (k : ℝ) - 1 - (j : ℕ)
    linarith
  have hck : ∀ j, c j + 1 ≤ k := fun j => by
    change (k : ℝ) - 1 - (j : ℕ) + 1 ≤ k
    linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))]
  have hcc : ∀ i j, i < j → c j + 1 ≤ c i := fun i j hij => by
    have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    change (k : ℝ) - 1 - (j : ℕ) + 1 ≤ k - 1 - (i : ℕ)
    linarith
  let f : Fin k → ℝ → ℝ := fun j x =>
    t j + (u (σ j) - t j) * ramp (c j) x + (t (σ j) - u (σ j)) * ramp k x
  have hlow : ∀ (j : Fin k) (x : ℝ), x ≤ k → f j x = t j + (u (σ j) - t j) * ramp (c j) x :=
    fun j x hx => by
      change t j + (u (σ j) - t j) * ramp (c j) x + (t (σ j) - u (σ j)) * ramp k x = _
      rw [ramp_of_le hx, mul_zero, add_zero]
  have hhigh : ∀ j x, (k : ℝ) ≤ x → f j x = u (σ j) + (t (σ j) - u (σ j)) * ramp k x :=
    fun j x hx => by
      change t j + (u (σ j) - t j) * ramp (c j) x + (t (σ j) - u (σ j)) * ramp k x = _
      rw [ramp_of_ge ((hck j).trans hx)]
      ring
  have hmoved : ∀ j x, c j + 1 ≤ x → x ≤ k → f j x = u (σ j) := fun j x h1 h2 => by
    rw [hlow j x h2, ramp_of_ge h1]
    ring
  have hstill : ∀ j x, x ≤ c j → f j x = t j := fun j x h1 => by
    rw [hlow j x (by linarith [hck j]), ramp_of_le h1, mul_zero, add_zero]
  have hmove : ∀ j x, x ∈ Icc (c j) (c j + 1) → f j x = t j + (u (σ j) - t j) * (x - c j) :=
    fun j x h1 => by rw [hlow j x (h1.2.trans (hck j)), ramp_of_mem h1]
  -- two arcs meet while the first one moves and the second one has moved
  have hmeet : ∀ i j x, i < j → f i x = f j x →
      x ∈ Ioo (c i) (c i + 1) ∧ t i + (u (σ i) - t i) * (x - c i) = u (σ j) := by
    intro i j x hij h
    have hσ : σ i ≠ σ j := σ.injective.ne hij.ne
    rcases le_or_gt (k : ℝ) x with hx | hx
    · exfalso
      rw [hhigh i x hx, hhigh j x hx] at h
      obtain ⟨hμ0, hμ1⟩ := ramp_mem k x
      have hpos : ∀ a b : ℝ, 0 < a → 0 < b → 0 < a + (b - a) * ramp k x := fun a b ha hb => by
        have h1 := (convex_Ioi (0 : ℝ)) ha hb (sub_nonneg.2 hμ1) hμ0 (by ring)
        simp only [smul_eq_mul, mem_Ioi] at h1
        linarith
      rcases lt_or_gt_of_ne hσ with h1 | h1
      · linarith [hpos _ _ (sub_pos.2 (hu h1)) (sub_pos.2 (ht h1))]
      · linarith [hpos _ _ (sub_pos.2 (hu h1)) (sub_pos.2 (ht h1))]
    · have h1 : c i < x := by
        by_contra hcon
        rw [hstill i x (not_lt.1 hcon), hlow j x hx.le] at h
        have := mul_nonneg (sub_nonneg.2 (htu j (σ j)).le) (ramp_mem (c j) x).1
        linarith [ht hij]
      have h2 : f j x = u (σ j) := hmoved j x (by linarith [hcc i j hij]) hx.le
      have h3 : x < c i + 1 := by
        by_contra hcon
        rw [hmoved i x (not_lt.1 hcon) hx.le, h2] at h
        exact hσ (hu.injective h)
      exact ⟨⟨h1, h3⟩, by rw [← hmove i x ⟨h1.le, h3.le⟩, h, h2]⟩
  refine ⟨f, fun j => ?_, fun j x => ?_, fun j x hx => hstill j x (hx.trans (hc0 j)),
    fun j x hx => ?_, fun i j x y hij hx hy => ?_, fun i j x hij hx => ⟨fun l hl => ?_, ?_⟩⟩
  · exact (continuous_const.add (continuous_const.mul (continuous_ramp _))).add
      (continuous_const.mul (continuous_ramp _))
  · have hconv : ∀ a b s : ℝ, a ∈ Ioo (-1 : ℝ) 1 → b ∈ Ioo (-1 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
        a + (b - a) * s ∈ Ioo (-1 : ℝ) 1 := by
      intro a b s ha hb hs
      have h1 := (convex_Ioo (-1 : ℝ) 1) ha hb (sub_nonneg.2 hs.2) hs.1 (by ring)
      simp only [smul_eq_mul] at h1
      rwa [show a + (b - a) * s = (1 - s) * a + s * b by ring]
    rcases le_total x k with hx | hx
    · rw [hlow j x hx]
      exact hconv _ _ _ (ht1 j) (hu1 _) (ramp_mem _ _)
    · rw [hhigh j x hx]
      exact hconv _ _ _ (hu1 _) (ht1 _) (ramp_mem _ _)
  · rw [hhigh j x (by linarith), ramp_of_ge hx]
    ring
  · have h1 := (hmeet i j x hij hx).2
    have h2 := (hmeet i j y hij hy).2
    have h3 : (u (σ i) - t i) * (x - c i) = (u (σ i) - t i) * (y - c i) := by linarith
    have h4 := mul_left_cancel₀ (sub_ne_zero.2 (htu i (σ i)).ne') h3
    linarith
  · obtain ⟨h1, h2⟩ := hmeet i j x hij hx
    have hxk : x ≤ k := h1.2.le.trans (hck i)
    rw [hmove i x (Ioo_subset_Icc_self h1), h2] at hl
    rcases lt_trichotomy l i with h3 | h3 | h3
    · rw [hstill l x (by linarith [hcc l i h3, h1.2])] at hl
      exact absurd hl (htu l (σ j)).ne
    · exact Or.inl h3
    · rw [hmoved l x (by linarith [hcc i l h3, h1.1]) hxk] at hl
      exact Or.inr (σ.injective (hu.injective hl))
  · obtain ⟨h1, h2⟩ := hmeet i j x hij hx
    refine ⟨u (σ i) - t i, sub_ne_zero.2 (htu i (σ i)).ne', ?_⟩
    filter_upwards [Ioo_mem_nhds h1.1 h1.2] with y hy
    rw [hmove i y (Ioo_subset_Icc_self hy),
      hmoved j y (by linarith [hcc i j hij, hy.1]) (hy.2.le.trans (hck i)), ← h2]
    ring

/-- The same graphs over the gap of half-width `θ`. -/
theorem exists_graphs_gap {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    (ht1 : ∀ j, t j ∈ Ioo (-1 : ℝ) 1) (σ : Equiv.Perm (Fin k)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ f : Fin k → ℝ → ℝ, (∀ j, Continuous (f j)) ∧ (∀ j x, f j x ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ j x, x ≤ -θ → f j x = t j) ∧ (∀ j x, θ ≤ x → f j x = t (σ j)) ∧
      (∀ i j x y, i < j → f i x = f j x → f i y = f j y → x = y) ∧
      ∀ i j x, i < j → f i x = f j x → (∀ l, f l x = f i x → l = i ∨ l = j) ∧
        ∃ m ≠ 0, ∀ᶠ y in 𝓝 x, f i y = f j y + m * (y - x) := by
  obtain ⟨f, hf, hf1, hf0, hfk, huniq, hcross⟩ := exists_graphs ht ht1 σ
  -- the affine map of the gap onto the interval from `0` to `k + 1`
  have hk : (0 : ℝ) < (k + 1) / (2 * θ) := by positivity
  have hc : Continuous fun x : ℝ => (k + 1) / (2 * θ) * (x + θ) := by fun_prop
  refine ⟨fun j x => f j ((k + 1) / (2 * θ) * (x + θ)), fun j => (hf j).comp hc,
    fun j x => hf1 j _, fun j x hx => hf0 j _ ?_, fun j x hx => hfk j _ ?_,
    fun i j x y hij hx hy => ?_, fun i j x hij hx => ⟨(hcross i j _ hij hx).1, ?_⟩⟩
  · exact mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith)
  · calc (k : ℝ) + 1 = (k + 1) / (2 * θ) * (2 * θ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hk.le
  · have h1 := mul_left_cancel₀ hk.ne' (huniq i j _ _ hij hx hy)
    linarith
  · obtain ⟨m, hm, h1⟩ := (hcross i j _ hij hx).2
    refine ⟨m * ((k + 1) / (2 * θ)), mul_ne_zero hm hk.ne', ?_⟩
    filter_upwards [hc.continuousAt.eventually h1] with y hy
    rw [hy]
    ring

/-! ### Graphs in the plane -/

/-- A map to the plane with continuous coordinates is continuous. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => (⟨a x, b x⟩ : ℂ) := by
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The graph of a continuous function is a line in a planar chart. -/
theorem planarAt_graph {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    PlanarAt {w : ℂ | w.im = g w.re} ⟨x, g x⟩ {z | z.im = 0} := by
  let e : ℂ ≃ₜ ℂ :=
    { toFun := fun w => ⟨w.re - x, w.im - g w.re⟩
      invFun := fun z => ⟨z.re + x, z.im + g (z.re + x)⟩
      left_inv := fun w => by simp
      right_inv := fun z => by simp
      continuous_toFun := continuous_mk (Complex.continuous_re.sub continuous_const)
        (Complex.continuous_im.sub (hg.comp Complex.continuous_re))
      continuous_invFun := continuous_mk (Complex.continuous_re.add_const x)
        (Complex.continuous_im.add (hg.comp (Complex.continuous_re.add_const x))) }
  refine ⟨e.toOpenPartialHomeomorph, mem_univ _, ?_, ?_⟩
  · exact Complex.ext (sub_self x) (sub_self (g x))
  · rw [image_inter_source_eq_iff]
    exact fun w _ => sub_eq_zero.symm

/-- Two graphs which meet with different slopes cross in a planar chart. -/
theorem crossesAt_graphs {f g : ℝ → ℝ} (hg : Continuous g) {x m : ℝ} (hm : m ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, f y = g y + m * (y - x)) :
    CrossesAt {w : ℂ | w.im = f w.re} {w : ℂ | w.im = g w.re} ⟨x, g x⟩ := by
  have h1 : Continuous fun w : ℂ => w.im - g w.re :=
    Complex.continuous_im.sub (hg.comp Complex.continuous_re)
  have h2 : Continuous fun z : ℂ => x + (z.re - z.im) / m := by fun_prop
  let e : ℂ ≃ₜ ℂ :=
    { toFun := fun w => ⟨w.im - g w.re, w.im - g w.re - m * (w.re - x)⟩
      invFun := fun z => ⟨x + (z.re - z.im) / m, z.re + g (x + (z.re - z.im) / m)⟩
      left_inv := fun w => by
        have h3 : x + (w.im - g w.re - (w.im - g w.re - m * (w.re - x))) / m = w.re := by
          field_simp
          ring
        simp only [h3, sub_add_cancel]
      right_inv := fun z => by
        refine Complex.ext (add_sub_cancel_right _ _) ?_
        change z.re + g (x + (z.re - z.im) / m) - g (x + (z.re - z.im) / m) -
          m * (x + (z.re - z.im) / m - x) = z.im
        field_simp
        ring
      continuous_toFun := continuous_mk h1 (h1.sub (by fun_prop))
      continuous_invFun := continuous_mk h2 (Complex.continuous_re.add (hg.comp h2)) }
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h
  obtain ⟨e', he', he0, hf', hg'⟩ := exists_chart_of_forall_of_isOpen
    (OpenPartialHomeomorph.refl ℂ) (mem_univ _) (hUo.preimage Complex.continuous_re)
    (p := ⟨x, g x⟩) hxU e (K₁ := {w : ℂ | w.im = f w.re}) (K₂ := {w : ℂ | w.im = g w.re})
    (A₁ := {z | z.im = 0}) (A₂ := {z | z.re = 0}) (fun w _ hw => by
      change w.im = f w.re ↔ w.im - g w.re - m * (w.re - x) = 0
      rw [hU _ hw]
      constructor <;> intro h3 <;> linarith) (fun w _ _ => sub_eq_zero.symm)
  exact ⟨e', he', he0.trans (Complex.ext (sub_self _) (by
    change g x - g x - m * (x - x) = 0
    ring)), hf', hg'⟩

/-- Near a point of the union of finitely many graphs, only those graphs are seen that pass through
the point. -/
theorem eventually_mem_graphs {k : ℕ} {g : Fin k → ℝ → ℝ} (hg : ∀ j, Continuous (g j)) (w₀ : ℂ) :
    ∀ᶠ w in 𝓝 w₀, ∀ j, w.im = g j w.re → w₀.im = g j w₀.re := by
  refine Filter.eventually_all.2 fun j => ?_
  by_cases h : w₀.im = g j w₀.re
  · exact Filter.Eventually.of_forall fun w _ => h
  · have h1 : IsOpen {w : ℂ | w.im ≠ g j w.re} :=
      isOpen_ne_fun Complex.continuous_im ((hg j).comp Complex.continuous_re)
    filter_upwards [h1.mem_nhds h] with w hw hw'
    exact absurd hw' hw

/-- **The union of graphs of which any two cross and no three meet** is a line or a cross near each
of its points. -/
theorem planarAt_graphs {k : ℕ} {g : Fin k → ℝ → ℝ} (hg : ∀ j, Continuous (g j)) {w₀ : ℂ}
    (hw₀ : ∃ j, w₀.im = g j w₀.re)
    (h : ∀ i j, i < j → g i w₀.re = g j w₀.re → (∀ l, g l w₀.re = g i w₀.re → l = i ∨ l = j) ∧
      ∃ m ≠ 0, ∀ᶠ y in 𝓝 w₀.re, g i y = g j y + m * (y - w₀.re)) :
    PlanarAt {w : ℂ | ∃ j, w.im = g j w.re} w₀ {z | z.im = 0} ∨
      PlanarAt {w : ℂ | ∃ j, w.im = g j w.re} w₀ cross := by
  obtain ⟨j, hj⟩ := hw₀
  by_cases h1 : ∀ i, g i w₀.re = g j w₀.re → i = j
  · left
    have h2 := planarAt_graph (hg j) w₀.re
    rw [← hj] at h2
    refine h2.congr_of_eventually ?_
    filter_upwards [eventually_mem_graphs hg w₀] with w hw
    refine ⟨fun h3 => ⟨j, h3⟩, ?_⟩
    rintro ⟨i, hi⟩
    rwa [h1 i ((hw i hi).symm.trans hj)] at hi
  · right
    push Not at h1
    obtain ⟨i, hi, hij⟩ := h1
    -- order the two graphs
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a < b ∧ w₀.im = g a w₀.re ∧ w₀.im = g b w₀.re := by
      rcases lt_or_gt_of_ne hij with h2 | h2
      · exact ⟨i, j, h2, hj.trans hi.symm, hj⟩
      · exact ⟨j, i, h2, hj, hj.trans hi.symm⟩
    obtain ⟨hthird, m, hm, hev⟩ := h a b hab (ha.symm.trans hb)
    have h2 := (crossesAt_graphs (hg b) hm hev).planarAt_union
    rw [← hb] at h2
    refine h2.congr_of_eventually ?_
    filter_upwards [eventually_mem_graphs hg w₀] with w hw
    constructor
    · rintro (h3 | h3)
      exacts [⟨a, h3⟩, ⟨b, h3⟩]
    · rintro ⟨l, hl⟩
      rcases hthird l ((hw l hl).symm.trans ha) with rfl | rfl
      exacts [Or.inl hl, Or.inr hl]

/-! ### Graphs over the gap of an annulus -/

variable {S : Type*} [TopologicalSpace S] {M L : Set S} {φ : Circle × ℝ → S} {θ : ℝ}

/-- The graph of `f` over the gap of half-width `θ`, as a path in the annulus. -/
noncomputable def gapArc (φ : Circle × ℝ → S) (θ : ℝ) (f : ℝ → ℝ) (s : unitInterval) : S :=
  φ (Circle.exp (θ * (2 * s - 1)), f (θ * (2 * s - 1)))

/-- The angles over the gap. -/
theorem abs_mul_le (hθ : 0 < θ) (s : unitInterval) : |θ * (2 * (s : ℝ) - 1)| ≤ θ := by
  rw [abs_mul, abs_of_pos hθ]
  have h1 : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  exact mul_le_of_le_one_right hθ.le h1

/-- The angle of a point over the gap. -/
theorem arg_exp_mul (hθ : 0 < θ) (hθπ : θ < π) (s : unitInterval) :
    (Circle.exp (θ * (2 * (s : ℝ) - 1)) : ℂ).arg = θ * (2 * s - 1) := by
  have h1 := abs_le.1 (abs_mul_le hθ s)
  exact Circle.arg_exp (by linarith [h1.1]) (by linarith [h1.2])

/-- A point of the annulus lies on the graph of `f` over the gap if its height is the value of `f`
at its angle. -/
theorem mem_range_gapArc_iff (hφ : IsAnnularNeighbourhood M L φ) (hθ : 0 < θ) (hθπ : θ < π)
    {f : ℝ → ℝ} (hf : ∀ x, f x ∈ Ioo (-1 : ℝ) 1) {q : Circle × ℝ} (hq : q.2 ∈ Icc (-1 : ℝ) 1) :
    φ q ∈ range (gapArc φ θ f) ↔ |(q.1 : ℂ).arg| ≤ θ ∧ q.2 = f (q.1 : ℂ).arg := by
  constructor
  · rintro ⟨s, hs⟩
    have h1 := injOn_annulus hφ.1 (show (_, _) ∈ univ ×ˢ Icc (-1 : ℝ) 1 from
      ⟨mem_univ _, Ioo_subset_Icc_self (hf _)⟩) (show q ∈ univ ×ˢ Icc (-1 : ℝ) 1 from
      ⟨mem_univ _, hq⟩) hs
    rw [← h1]
    change |(Circle.exp (θ * (2 * (s : ℝ) - 1)) : ℂ).arg| ≤ θ ∧
      f (θ * (2 * s - 1)) = f (Circle.exp (θ * (2 * (s : ℝ) - 1)) : ℂ).arg
    rw [arg_exp_mul hθ hθπ]
    exact ⟨abs_mul_le hθ s, rfl⟩
  · rintro ⟨h1, h2⟩
    have h3 := abs_le.1 h1
    have h4 : (q.1 : ℂ).arg / θ ∈ Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ hθ).2 (by linarith [h3.1]), (div_le_iff₀ hθ).2 (by linarith [h3.2])⟩
    refine ⟨⟨((q.1 : ℂ).arg / θ + 1) / 2, by linarith [h4.1], by linarith [h4.2]⟩, ?_⟩
    have h5 : θ * (2 * (((q.1 : ℂ).arg / θ + 1) / 2) - 1) = (q.1 : ℂ).arg := by
      field_simp
      ring
    change φ (Circle.exp (θ * (2 * (((q.1 : ℂ).arg / θ + 1) / 2) - 1)),
      f (θ * (2 * (((q.1 : ℂ).arg / θ + 1) / 2) - 1))) = φ q
    rw [h5, Circle.exp_arg, ← h2]

/-- The graph of a continuous function over the gap is a path. -/
theorem continuous_gapArc (hφ : IsAnnularNeighbourhood M L φ) (θ : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hf1 : ∀ x, f x ∈ Ioo (-1 : ℝ) 1) : Continuous (gapArc φ θ f) := by
  have h1 : Continuous fun s : unitInterval => θ * (2 * (s : ℝ) - 1) := by fun_prop
  exact (continuousOn_annulus hφ.1).comp_continuous
    ((Circle.exp.continuous.comp h1).prodMk (hf.comp h1))
    fun s => ⟨mem_univ _, Ioo_subset_Icc_self (hf1 _)⟩

/-- **Band diagrams exist.**  In every annular neighbourhood of a loop, for every gap, all heights
and every permutation, the strands can be joined over the gap by arcs that do not cross themselves
and cross one another at most once. -/
theorem exists_isBandDiagram (hφ : IsAnnularNeighbourhood M L φ) (hθ : 0 < θ) (hθπ : θ < π)
    {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t) (ht1 : ∀ j, t j ∈ Ioo (-1 : ℝ) 1)
    (σ : Equiv.Perm (Fin k)) : ∃ D, IsBandDiagram M L φ θ t σ D := by
  obtain ⟨f, hf, hf1, hf0, hfθ, huniq, hcross⟩ := exists_graphs_gap ht ht1 σ hθ
  have hinj := injOn_annulus hφ.1
  have hann : ∀ {q : Circle × ℝ}, q.2 ∈ Icc (-1 : ℝ) 1 →
      q ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 := fun h => ⟨mem_univ _, h⟩
  -- outside the gap the graphs are the strands
  have hstrand : ∀ x, θ ≤ |x| → ∀ y, y ∈ range t ↔ ∃ j, y = f j x := by
    intro x hx y
    rcases le_abs.1 hx with h | h
    · constructor
      · rintro ⟨i, rfl⟩
        exact ⟨σ.symm i, by rw [hfθ _ _ h, Equiv.apply_symm_apply]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨σ j, (hfθ _ _ h).symm⟩
    · constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, (hf0 _ _ (by linarith)).symm⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j, (hf0 _ _ (by linarith)).symm⟩
  let D : Set S := φ '' {q | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} ∪ ⋃ j, range (gapArc φ θ (f j))
  have hmem : ∀ q : Circle × ℝ, q.2 ∈ Icc (-1 : ℝ) 1 →
      (φ q ∈ D ↔ ∃ j, q.2 = f j (q.1 : ℂ).arg) := by
    intro q hq
    have h1 : φ q ∈ φ '' {q | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} ↔
        θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t := by
      refine ⟨?_, fun h2 => ⟨q, h2, rfl⟩⟩
      rintro ⟨q', ⟨h2, i, hi⟩, h3⟩
      rw [← hinj (hann (hi ▸ Ioo_subset_Icc_self (ht1 i))) (hann hq) h3]
      exact ⟨h2, i, hi⟩
    rw [mem_union, h1, mem_iUnion]
    simp only [mem_range_gapArc_iff hφ hθ hθπ (hf1 _) hq]
    constructor
    · rintro (⟨h2, h3⟩ | ⟨j, -, h3⟩)
      exacts [(hstrand _ h2 _).1 h3, ⟨j, h3⟩]
    · rintro ⟨j, h2⟩
      rcases le_total θ |(q.1 : ℂ).arg| with h3 | h3
      exacts [Or.inl ⟨h3, (hstrand _ h3 _).2 ⟨j, h2⟩⟩, Or.inr ⟨j, h3, h2⟩]
  have hsub : D ⊆ φ '' univ ×ˢ Ioo (-1 : ℝ) 1 := by
    refine union_subset (image_mono ?_) (iUnion_subset fun j => ?_)
    · rintro q ⟨-, i, hi⟩
      exact ⟨mem_univ _, hi ▸ ht1 i⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨_, ⟨mem_univ _, hf1 j _⟩, rfl⟩
  have hDM : D ∩ M = ∅ :=
    (hφ.2.2.1.mono_left (hsub.trans (image_mono (prod_mono_right Ioo_subset_Icc_self)))).inter_eq
  -- the diagram in the strip that covers the annulus
  have hcover : ∀ w : ℂ, w.im ∈ Ioo (-1 : ℝ) 1 → (annulusCover φ w ∈ D ↔
      w ∈ {w : ℂ | ∃ j, w.im = f j (Circle.exp (2 * π * w.re) : ℂ).arg}) := fun w hw =>
    hmem (Circle.exp (2 * π * w.re), w.im) (Ioo_subset_Icc_self hw)
  have hdiag : IsCurveDiagram M D := by
    refine ⟨?_, fun p hp _ => ?_, fun p hp hpM => ?_, by rw [hDM]; exact finite_empty⟩
    · have h1 : IsClosed {q : Circle × ℝ | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} :=
        (isClosed_le continuous_const (continuous_abs_arg.comp continuous_fst)).inter
          ((finite_range t).isClosed.preimage continuous_snd)
      have h2 : {q : Circle × ℝ | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} ⊆
          univ ×ˢ Icc (-1 : ℝ) 1 := by
        rintro q ⟨-, i, hi⟩
        exact hann (hi ▸ Ioo_subset_Icc_self (ht1 i))
      exact (((isCompact_univ.prod isCompact_Icc).of_isClosed_subset h1 h2).image_of_continuousOn
        ((continuousOn_annulus hφ.1).mono h2)).union
          (isCompact_iUnion fun j => isCompact_range (continuous_gapArc hφ θ (hf j) (hf1 j)))
    · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hsub hp
      obtain ⟨j, hj⟩ := (hmem q (Ioo_subset_Icc_self hq)).1 hp
      set w₀ : ℂ := ⟨(q.1 : ℂ).arg / (2 * π), q.2⟩ with hw₀
      have hw₀q : annulusCover φ w₀ = φ q := by
        change φ (Circle.exp (2 * π * ((q.1 : ℂ).arg / (2 * π))), q.2) = φ q
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
      rw [← hw₀q]
      suffices h : PlanarAt {w : ℂ | ∃ j, w.im = f j (Circle.exp (2 * π * w.re) : ℂ).arg} w₀
          {z | z.im = 0} ∨
          PlanarAt {w : ℂ | ∃ j, w.im = f j (Circle.exp (2 * π * w.re) : ℂ).arg} w₀ cross from
        h.imp (planarAt_annulusCover hφ.1 hφ.2.1 hcover hq)
          (planarAt_annulusCover hφ.1 hφ.2.1 hcover hq)
      have hre : 2 * π * w₀.re = (q.1 : ℂ).arg := mul_div_cancel₀ _ Real.two_pi_pos.ne'
      rcases (Complex.arg_le_pi (q.1 : ℂ)).lt_or_eq with hlt | heq
      · -- near a point whose angle is not `π` the diagram is the union of the graphs
        have h1 : ∀ᶠ w in 𝓝 w₀, (Circle.exp (2 * π * w.re) : ℂ).arg = 2 * π * w.re := by
          have h2 : IsOpen {w : ℂ | 2 * π * w.re ∈ Ioo (-π) π} :=
            isOpen_Ioo.preimage (by fun_prop : Continuous fun w : ℂ => 2 * π * w.re)
          filter_upwards [h2.mem_nhds (show 2 * π * w₀.re ∈ Ioo (-π) π from
            hre ▸ ⟨Complex.neg_pi_lt_arg _, hlt⟩)] with w hw
          exact Circle.arg_exp hw.1 hw.2.le
        have h3 := planarAt_graphs (g := fun j x => f j (2 * π * x)) (w₀ := w₀)
          (fun j => (hf j).comp (by fun_prop)) ⟨j, by rw [hre]; exact hj⟩ fun i j hij hx => by
            obtain ⟨h4, m, hm, h5⟩ := hcross i j _ hij hx
            refine ⟨h4, m * (2 * π), mul_ne_zero hm Real.two_pi_pos.ne', ?_⟩
            have h6 : Continuous fun x : ℝ => 2 * π * x := by fun_prop
            filter_upwards [h6.continuousAt.eventually h5] with y hy
            rw [hy]
            ring
        refine h3.imp (fun h => h.congr_of_eventually ?_) fun h => h.congr_of_eventually ?_
        all_goals
          filter_upwards [h1] with w hw
          exact exists_congr fun i => by rw [hw]
      · -- near a point whose angle is `π` the diagram is the union of the strands
        have h1 : ∀ᶠ w in 𝓝 w₀, θ < |(Circle.exp (2 * π * w.re) : ℂ).arg| := by
          have h2 : Continuous fun w : ℂ => |(Circle.exp (2 * π * w.re) : ℂ).arg| :=
            continuous_abs_arg.comp (Circle.exp.continuous.comp (by fun_prop))
          refine h2.continuousAt.eventually_const_lt ?_
          change θ < |(Circle.exp (2 * π * w₀.re) : ℂ).arg|
          rw [hre, Circle.exp_arg, heq, abs_of_pos Real.pi_pos]
          exact hθπ
        have h3 := planarAt_graphs (g := fun j _ => t j) (w₀ := w₀) (fun j => continuous_const)
          (by
            obtain ⟨i, hi⟩ := (hstrand _ (by rw [heq, abs_of_pos Real.pi_pos]; exact hθπ.le) _).2
              ⟨j, hj⟩
            exact ⟨i, hi.symm⟩) fun i j hij hx => absurd hx (ht hij).ne
        refine h3.imp (fun h => h.congr_of_eventually ?_) fun h => h.congr_of_eventually ?_
        all_goals
          filter_upwards [h1] with w hw
          exact (exists_congr fun i => eq_comm).trans (hstrand _ hw.le _)
    · exact absurd (show p ∈ D ∩ M from ⟨hp, hpM⟩) (by rw [hDM]; exact notMem_empty p)
  -- two different graphs meet at most once, inside the gap
  have hmeet : ∀ i j, i ≠ j → ∀ x y, f i x = f j x → f i y = f j y → x = y := by
    intro i j hij x y hx hy
    rcases lt_or_gt_of_ne hij with h | h
    exacts [huniq i j x y h hx hy, huniq j i x y h hx.symm hy.symm]
  have hgap : ∀ i j, i ≠ j → ∀ x, f i x = f j x → |x| < θ := by
    intro i j hij x hx
    by_contra hcon
    rcases le_abs.1 (not_lt.1 hcon) with h | h
    · rw [hfθ i x h, hfθ j x h] at hx
      exact hij (σ.injective (ht.injective hx))
    · rw [hf0 i x (by linarith), hf0 j x (by linarith)] at hx
      exact hij (ht.injective hx)
  have hslope : ∀ i j, i ≠ j → ∀ x, f i x = f j x →
      ∃ m ≠ 0, ∀ᶠ y in 𝓝 x, f i y = f j y + m * (y - x) := by
    intro i j hij x hx
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hcross i j x h hx).2
    · obtain ⟨m, hm, h1⟩ := (hcross j i x h hx.symm).2
      refine ⟨-m, neg_ne_zero.2 hm, ?_⟩
      filter_upwards [h1] with y hy
      rw [hy]
      ring
  have hcommon : ∀ i j p, p ∈ range (gapArc φ θ (f i)) → p ∈ range (gapArc φ θ (f j)) →
      ∃ x, |x| ≤ θ ∧ f i x = f j x ∧ p = φ (Circle.exp x, f i x) := by
    rintro i j _ ⟨s, rfl⟩ hs
    have h1 := ((mem_range_gapArc_iff hφ hθ hθπ (hf1 j) (q := (_, _))
      (Ioo_subset_Icc_self (hf1 i _))).1 hs).2
    change f i (θ * (2 * s - 1)) = f j (Circle.exp (θ * (2 * (s : ℝ) - 1)) : ℂ).arg at h1
    rw [arg_exp_mul hθ hθπ] at h1
    exact ⟨_, abs_mul_le hθ s, h1, rfl⟩
  refine ⟨D, hφ, hθ, hθπ, ht, ht1, hdiag, fun j => gapArc φ θ (f j), fun j => ⟨?_, ?_, ?_, ?_, ?_,
    ?_⟩, fun i j hij => ⟨?_, fun p hp _ => ?_, fun p hp hpM => ?_⟩, rfl⟩
  · exact continuous_gapArc hφ θ (hf j) (hf1 j)
  · intro s s' h
    have h1 := congrArg (fun q : Circle × ℝ => (q.1 : ℂ).arg)
      (hinj (hann (Ioo_subset_Icc_self (hf1 j _))) (hann (Ioo_subset_Icc_self (hf1 j _))) h)
    simp only [arg_exp_mul hθ hθπ] at h1
    have h2 := mul_left_cancel₀ hθ.ne' h1
    exact Subtype.ext (by linarith)
  · change φ (Circle.exp (θ * (2 * ((0 : unitInterval) : ℝ) - 1)),
      f j (θ * (2 * ((0 : unitInterval) : ℝ) - 1))) = _
    rw [show θ * (2 * ((0 : unitInterval) : ℝ) - 1) = -θ by simp, hf0 j _ le_rfl]
  · change φ (Circle.exp (θ * (2 * ((1 : unitInterval) : ℝ) - 1)),
      f j (θ * (2 * ((1 : unitInterval) : ℝ) - 1))) = _
    rw [show θ * (2 * ((1 : unitInterval) : ℝ) - 1) = θ by norm_num, hfθ j _ le_rfl]
  · intro s
    refine ⟨_, ⟨?_, Ioo_subset_Icc_self (hf1 j _)⟩, rfl⟩
    change |(Circle.exp (θ * (2 * (s : ℝ) - 1)) : ℂ).arg| ≤ θ
    rw [arg_exp_mul hθ hθπ]
    exact abs_mul_le hθ s
  · rintro s ⟨q, ⟨h1, i, hi⟩, h2⟩
    have h3 := hinj (hann (hi ▸ Ioo_subset_Icc_self (ht1 i)))
      (hann (Ioo_subset_Icc_self (hf1 j _))) h2
    rw [h3] at h1
    change θ ≤ |(Circle.exp (θ * (2 * (s : ℝ) - 1)) : ℂ).arg| at h1
    rw [arg_exp_mul hθ hθπ] at h1
    rcases le_abs.1 h1 with h4 | h4
    · exact Or.inr (Subtype.ext (le_antisymm s.2.2 (by
        change (1 : ℝ) ≤ s
        by_contra h5
        nlinarith [not_le.1 h5])))
    · exact Or.inl (Subtype.ext (le_antisymm (by
        change (s : ℝ) ≤ 0
        by_contra h5
        nlinarith [not_le.1 h5]) s.2.1))
  · rintro p ⟨hp1, hp2⟩ p' ⟨hp1', hp2'⟩
    obtain ⟨x, -, hx, rfl⟩ := hcommon i j p hp1 hp2
    obtain ⟨y, -, hy, rfl⟩ := hcommon i j p' hp1' hp2'
    rw [hmeet i j hij x y hx hy]
  · obtain ⟨x, -, hx, rfl⟩ := hcommon i j p hp.1 hp.2
    have hxθ := hgap i j hij x hx
    obtain ⟨m, hm, hev⟩ := hslope i j hij x hx
    -- the two graphs in the strip
    have hx' : 2 * π * (x / (2 * π)) = x := mul_div_cancel₀ _ Real.two_pi_pos.ne'
    have h1 : CrossesAt {w : ℂ | w.im = f i (2 * π * w.re)} {w : ℂ | w.im = f j (2 * π * w.re)}
        ⟨x / (2 * π), f j (2 * π * (x / (2 * π)))⟩ := by
      refine crossesAt_graphs (f := fun y => f i (2 * π * y)) (g := fun y => f j (2 * π * y))
        (m := m * (2 * π)) ((hf j).comp (by fun_prop)) (mul_ne_zero hm Real.two_pi_pos.ne') ?_
      have h2 : ContinuousAt (fun y : ℝ => 2 * π * y) (x / (2 * π)) := by fun_prop
      rw [← hx'] at hev
      filter_upwards [h2.eventually hev] with y hy
      rw [hy]
      ring
    rw [hx', ← hx] at h1
    obtain ⟨F, hF0, hF⟩ := exists_chart_annulusCover hφ.1 hφ.2.1
      (w₀ := ⟨x / (2 * π), f i x⟩) (hf1 i x)
    have hFx : F ⟨x / (2 * π), f i x⟩ = φ (Circle.exp x, f i x) := by
      rw [(hF _ hF0).2]
      change φ (Circle.exp (2 * π * (x / (2 * π))), f i x) = _
      rw [hx']
    have hread : ∀ l, ∀ y ∈ F.symm.source,
        y ∈ F.symm.source ∩ F.symm ⁻¹' {w : ℂ | |2 * π * w.re| < θ} →
        (y ∈ range (gapArc φ θ (f l)) ↔ F.symm y ∈ {w : ℂ | w.im = f l (2 * π * w.re)}) := by
      rintro l y hy ⟨-, hyθ⟩
      change |2 * π * (F.symm y).re| < θ at hyθ
      obtain ⟨h3, h4⟩ := hF _ (F.map_target hy)
      have h5 : (Circle.exp (2 * π * (F.symm y).re) : ℂ).arg = 2 * π * (F.symm y).re := by
        have h6 := abs_lt.1 hyθ
        exact Circle.arg_exp (by linarith [h6.1]) (by linarith [h6.2])
      rw [F.right_inv hy] at h4
      have h7 := mem_range_gapArc_iff hφ hθ hθπ (hf1 l)
        (q := (Circle.exp (2 * π * (F.symm y).re), (F.symm y).im)) (Ioo_subset_Icc_self h3)
      change annulusCover φ (F.symm y) ∈ _ ↔ |(Circle.exp (2 * π * (F.symm y).re) : ℂ).arg| ≤ θ ∧
        (F.symm y).im = f l (Circle.exp (2 * π * (F.symm y).re) : ℂ).arg at h7
      rw [← h4, h5] at h7
      exact h7.trans (and_iff_right hyθ.le)
    have h8 : F.symm (φ (Circle.exp x, f i x)) = ⟨x / (2 * π), f i x⟩ := by
      rw [← hFx, F.left_inv hF0]
    have h9 : φ (Circle.exp x, f i x) ∈ F.symm.source := hFx ▸ F.map_source hF0
    refine CrossesAt.of_openPartialHomeomorph F.symm (F.symm.isOpen_inter_preimage ?_) (hread i)
      (hread j) h9 ⟨h9, ?_⟩ (by rw [h8]; exact h1)
    · exact isOpen_lt (by fun_prop) continuous_const
    · rw [mem_preimage, h8]
      change |2 * π * (x / (2 * π))| < θ
      rwa [hx']
  · obtain ⟨s, rfl⟩ := hp.1
    exact absurd (show _ ∈ D ∩ M from ⟨Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩), hpM⟩)
      (by rw [hDM]; exact notMem_empty _)

/-- **Bands exist.**  A simple loop of a marked surface which has an annular neighbourhood without
marked points has a `k`-th band for every `k`. -/
theorem exists_isBand (hL : IsSimpleLoop M L) (hφ : IsAnnularNeighbourhood M L φ) (k : ℕ) :
    ∃ x, IsBand M L k x := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 : ∀ j : Fin k, ((j : ℕ) : ℝ) / (k + 1) ∈ Ioo (-1 : ℝ) 1 := fun j =>
    ⟨by linarith [show (0 : ℝ) ≤ ((j : ℕ) : ℝ) / (k + 1) by positivity], (div_lt_one hk).2 (by
      have : ((j : ℕ) : ℝ) < k := by exact_mod_cast j.2
      linarith)⟩
  choose D hD using exists_isBandDiagram hφ one_pos (by linarith [Real.pi_gt_three])
    (t := fun j : Fin k => ((j : ℕ) : ℝ) / (k + 1))
    (fun i j hij => div_lt_div_of_pos_right (by exact_mod_cast hij) hk) h1
  exact ⟨_, hL, φ, 1, _, D, hD, rfl⟩

end FurtherNotions.BandExists
