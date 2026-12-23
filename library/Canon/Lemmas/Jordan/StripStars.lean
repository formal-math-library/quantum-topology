/-
Stars in the columns of a strip.
-/
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.StarExchange

/-!
# Stars in the columns of a strip

The graphs of continuous functions divide a horizontal strip into columns. Each column holds a star,
with legs from its centre to points on the two sides of the strip. Two such pictures with the same
feet are carried onto each other by a homeomorphism of the plane that moves only points inside the
strip.

## Main definitions

* `Jordan.IsStripStars`: stars in the columns of a strip.

## Main results

* `Jordan.IsStripStars.exists_homeomorph`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter

namespace Jordan

/-- The increasing function that is linear between the first `K` natural numbers, where it has the
values `v`, and moves the points beside them by the same distances as the ends. -/
noncomputable def stretch (K : ℕ) (v : ℕ → ℝ) (x : ℝ) : ℝ :=
  v 0 + min x 0 + ∑ k ∈ Finset.range K, (v (k + 1) - v k) * max 0 (min 1 (x - k)) + max (x - K) 0

variable {K : ℕ} {v : ℕ → ℝ}

theorem stretch_natCast {k : ℕ} (hk : k ≤ K) : stretch K v k = v k := by
  have h : ∀ i : ℕ, (v (i + 1) - v i) * max 0 (min 1 ((k : ℝ) - i)) =
      if i < k then v (i + 1) - v i else 0 := fun i => by
    split_ifs with hi
    · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    · have : (k : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
  have h' : Finset.filter (· < k) (Finset.range K) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [stretch, Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_filter, h',
    Finset.sum_range_sub, min_eq_right (Nat.cast_nonneg k),
    max_eq_right (sub_nonpos.2 (by exact_mod_cast hk))]
  ring

theorem stretch_congr {v' : ℕ → ℝ} (h : ∀ k ≤ K, v k = v' k) : stretch K v = stretch K v' := by
  funext x
  rw [stretch, stretch, h 0 K.zero_le, Finset.sum_congr rfl fun k hk => by
    rw [h k (Finset.mem_range.1 hk).le, h (k + 1) (Finset.mem_range.1 hk)]]

theorem sum_clamp (K : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range K, max 0 (min 1 (x - k)) = x - min x 0 - max (x - K) 0 := by
  induction K with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_zero, sub_sub, min_add_max]
    ring
  | succ K ih =>
    have h : max 0 (min 1 (x - K)) = max (x - K) 0 - max (x - (K + 1)) 0 := by
      rcases le_total x K with h | h
      · rw [max_eq_left ((min_le_right _ _).trans (by linarith)), max_eq_right (by linarith),
          max_eq_right (by linarith), sub_self]
      rcases le_total x (K + 1) with h' | h'
      · rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
          max_eq_right (by linarith), sub_zero]
      · rw [min_eq_left (by linarith), max_eq_right zero_le_one, max_eq_left (by linarith),
          max_eq_left (by linarith)]
        ring
    rw [Finset.sum_range_succ, ih, h, Nat.cast_succ]
    ring

theorem strictMono_stretch (hv : ∀ k < K, v k < v (k + 1)) : StrictMono (stretch K v) := by
  intro x y hxy
  have h₁ : ∀ k ∈ Finset.range K, (v (k + 1) - v k) * max 0 (min 1 (x - k)) ≤
      (v (k + 1) - v k) * max 0 (min 1 (y - k)) := fun k hk => by
    gcongr
    exact sub_nonneg.2 (hv k (Finset.mem_range.1 hk)).le
  have h₂ := Finset.sum_le_sum h₁
  have h₃ : min x 0 ≤ min y 0 := min_le_min_right _ hxy.le
  have h₄ : max (x - K) 0 ≤ max (y - K) 0 := max_le_max_right _ (by linarith)
  by_contra h
  rw [stretch, stretch, not_lt] at h
  have h₅ := (Finset.sum_eq_sum_iff_of_le h₁).1 (by linarith)
  have h₆ : ∑ k ∈ Finset.range K, max 0 (min 1 (x - k)) =
      ∑ k ∈ Finset.range K, max 0 (min 1 (y - k)) := Finset.sum_congr rfl fun k hk =>
    mul_left_cancel₀ (sub_pos.2 (hv k (Finset.mem_range.1 hk))).ne' (h₅ k hk)
  rw [sum_clamp, sum_clamp] at h₆
  linarith

theorem continuous_stretch {X : Type*} [TopologicalSpace X] {w : ℕ → X → ℝ}
    (hw : ∀ k, Continuous (w k)) {f : X → ℝ} (hf : Continuous f) :
    Continuous fun x => stretch K (fun k => w k x) (f x) := by
  unfold stretch
  fun_prop

theorem surjective_stretch (hv : ∀ k < K, v k < v (k + 1)) : Function.Surjective (stretch K v) := by
  have hc : Continuous (stretch K v) := continuous_stretch (fun _ => continuous_const) continuous_id
  refine hc.surjective (tendsto_atTop_mono (fun x => ?_)
    (tendsto_atTop_add_const_right _ (v 0 - K) tendsto_id))
    ((tendsto_atBot_add_const_right _ (v 0) tendsto_id).congr' ?_)
  · have h₁ : 0 ≤ ∑ k ∈ Finset.range K, (v (k + 1) - v k) * max 0 (min 1 (x - k)) :=
      Finset.sum_nonneg fun k hk =>
        mul_nonneg (sub_nonneg.2 (hv k (Finset.mem_range.1 hk)).le) (le_max_left _ _)
    have h₂ : x - K ≤ min x 0 + max (x - K) 0 := by
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      rcases le_total x 0 with h | h
      · rw [min_eq_left h]
        linarith [le_max_right (x - K) 0]
      · rw [min_eq_right h]
        linarith [le_max_left (x - K) 0]
    rw [stretch, id]
    linarith
  · filter_upwards [eventually_le_atBot 0] with x hx
    have h : ∀ k : ℕ, x - k ≤ 0 := fun k => by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [stretch, min_eq_left hx, max_eq_right (h K), Finset.sum_eq_zero fun k _ => by
      rw [max_eq_left ((min_le_right _ _).trans (h k)), mul_zero]]
    simp only [id]
    ring

/-- The interior of a rectangle is the inside of its boundary. -/
theorem inside_frontier_rectangle {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsJordanCurve (frontier (Icc a b ×ℂ Icc c d)) ∧
      inside (frontier (Icc a b ×ℂ Icc c d)) = Ioo a b ×ℂ Ioo c d := by
  have hc : Convex ℝ (Icc a b ×ℂ Icc c d) :=
    ((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)
  have hK : IsCompact (Icc a b ×ℂ Icc c d) := isCompact_Icc.reProdIm isCompact_Icc
  have hi : interior (Icc a b ×ℂ Icc c d) = Ioo a b ×ℂ Ioo c d := by
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hn : (interior (Icc a b ×ℂ Icc c d)).Nonempty := by
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
    obtain ⟨y, hy⟩ := nonempty_Ioo.2 hcd
    exact hi ▸ ⟨⟨x, y⟩, hx, hy⟩
  exact ⟨isJordanCurve_frontier_of_convex hc hK hn, hi ▸ inside_frontier_of_convex hc hK hn⟩

/-- Stars in the columns of the strip between the heights `-h` and `0`. The columns are the regions
between the graphs of `w k` and `w (k + 1)` for `k < K`. The star of the column `k` has the centre
`c k` and the legs `a i` with `κ i = k`, which end at the feet `q i`. -/
structure IsStripStars {ι : Type*} (h : ℝ) (K : ℕ) (w : ℕ → ℝ → ℝ) (κ : ι → ℕ) (c : ℕ → ℂ)
    (q : ι → ℂ) (a : ι → Set ℂ) : Prop where
  /-- Each leg belongs to a column. -/
  column : ∀ i, κ i < K
  /-- The centres lie inside the columns. -/
  center : ∀ k < K, (c k).im ∈ Ioo (-h) 0 ∧ (c k).re ∈ Ioo (w k (c k).im) (w (k + 1) (c k).im)
  /-- The legs are arcs from the centres to the feet. -/
  isArc : ∀ i, IsArc (a i) (c (κ i)) (q i)
  /-- The feet lie on the sides of the strip. -/
  foot : ∀ i, (q i).im = 0 ∨ (q i).im = -h
  /-- The legs run inside the columns. -/
  mem : ∀ i, ∀ z ∈ a i, z.re ∈ Ioo (w (κ i) z.im) (w (κ i + 1) z.im) ∧
    (z = q i ∨ z.im ∈ Ioo (-h) 0)
  /-- Different legs of a star meet in the centre only. -/
  inter : ∀ i j, i ≠ j → κ i = κ j → a i ∩ a j = {c (κ i)}

variable {ι : Type*} {h : ℝ} {w w' : ℕ → ℝ → ℝ} {κ : ι → ℕ} {c c' : ℕ → ℂ} {q : ι → ℂ}
  {a a' : ι → Set ℂ}

/-- Stars in rectangles of width one. -/
theorem IsStripStars.exists_homeomorph_of_rectangles [Finite ι] (hh : 0 < h)
    (H : IsStripStars h K (fun k _ => k) κ c q a) (H' : IsStripStars h K (fun k _ => k) κ c' q a') :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z : ℂ, (∀ k < K, z ∉ Ioo (k : ℝ) (k + 1) ×ℂ Ioo (-h) 0) → φ z = z) ∧
      (∀ k < K, φ (c k) = c' k) ∧ ∀ i, φ '' a i = a' i := by
  suffices key : ∀ n ≤ K, ∃ φ : ℂ ≃ₜ ℂ,
      (∀ z : ℂ, (∀ k < n, z ∉ Ioo (k : ℝ) (k + 1) ×ℂ Ioo (-h) 0) → φ z = z) ∧
        (∀ k < n, φ (c k) = c' k) ∧ ∀ i, κ i < n → φ '' a i = a' i by
    obtain ⟨φ, h₁, h₂, h₃⟩ := key K le_rfl
    exact ⟨φ, h₁, h₂, fun i => h₃ i (H.column i)⟩
  intro n hn
  induction n with
  | zero => exact ⟨.refl ℂ, fun _ _ => rfl, nofun, nofun⟩
  | succ n ih =>
    obtain ⟨φ, h₁, h₂, h₃⟩ := ih (by omega)
    obtain ⟨hJ, hin⟩ := inside_frontier_rectangle (lt_add_one (n : ℝ)) (neg_lt_zero.2 hh)
    have hbox : ∀ {k m : ℕ} {x : ℝ}, x ∈ Ioo (k : ℝ) (k + 1) → x ∈ Ioo (m : ℝ) (m + 1) → k = m :=
      fun {k m x} h h' => by
        have h₁ : (k : ℝ) < m + 1 := h.1.trans h'.2
        have h₂ : (m : ℝ) < k + 1 := h'.1.trans h.2
        norm_cast at h₁ h₂
        omega
    -- the star of the new column
    have star : ∀ {c : ℕ → ℂ} {a : ι → Set ℂ}, IsStripStars h K (fun k _ => k) κ c q a →
        (∀ i : {i // κ i = n}, q i ∈ frontier (Icc (n : ℝ) (n + 1) ×ℂ Icc (-h) 0)) ∧
        (Function.Injective fun i : {i // κ i = n} => q i) ∧
        c n ∈ inside (frontier (Icc (n : ℝ) (n + 1) ×ℂ Icc (-h) 0)) ∧
        (∀ i : {i // κ i = n}, IsArc (a i) (c n) (q i)) ∧
        (∀ i : {i // κ i = n},
          a i ⊆ inside (frontier (Icc (n : ℝ) (n + 1) ×ℂ Icc (-h) 0)) ∪ {q i}) ∧
        ∀ i j : {i // κ i = n}, i ≠ j → a i ∩ a j = {c n} := fun {c a} H => by
      have hm : ∀ i : {i // κ i = n}, ∀ z ∈ a i, z.re ∈ Ioo (n : ℝ) (n + 1) ∧
          (z = q i ∨ z.im ∈ Ioo (-h) 0) := fun i z hz => by
        simpa [i.2] using H.mem i z hz
      have hc := H.center n (by omega)
      have ha : ∀ i : {i // κ i = n}, IsArc (a i) (c n) (q i) := fun i => by
        have := H.isArc i
        rwa [i.2] at this
      have hd : ∀ i j : {i // κ i = n}, i ≠ j → a i ∩ a j = {c n} := fun i j hij => by
        have := H.inter i j (fun e => hij (Subtype.ext e)) (i.2.trans j.2.symm)
        rwa [i.2] at this
      rw [hin, (isClosed_Icc.reProdIm isClosed_Icc).frontier_eq, Complex.interior_reProdIm,
        interior_Icc, interior_Icc]
      refine ⟨fun i => ⟨⟨Ioo_subset_Icc_self (hm i _ (ha i).right_mem).1, ?_⟩, fun h' => ?_⟩,
        fun i j hij => ?_, ⟨by simpa using hc.2, hc.1⟩, ha, fun i z hz => ?_, hd⟩
      · rcases H.foot i with h' | h' <;> rw [mem_preimage, h'] <;> constructor <;> linarith
      · rcases H.foot i with h'' | h''
        · exact h'.2.2.ne h''
        · exact h'.2.1.ne' h''
      · by_contra h'
        have : q i ∈ a i ∩ a j := ⟨(ha i).right_mem, (show q i = q j from hij) ▸ (ha j).right_mem⟩
        rw [hd i j h'] at this
        exact (ha i).ne this.symm
      · obtain ⟨h₁, rfl | h₂⟩ := hm i z hz
        · exact .inr rfl
        · exact .inl ⟨h₁, h₂⟩
    obtain ⟨hq, hinj, hc, ha, hsub, hd⟩ := star H
    obtain ⟨-, -, hc', ha', hsub', hd'⟩ := star H'
    obtain ⟨ψ, k₁, k₂, k₃⟩ := hJ.exists_homeomorph_star hq hinj hc ha hsub hd hc' ha' hsub' hd'
    rw [hin] at k₁
    refine ⟨φ.trans ψ, fun z hz => ?_, fun k hk => ?_, fun i hi => ?_⟩
    · rw [Homeomorph.trans_apply, h₁ z fun k hk => hz k (by omega), k₁ z (hz n (by omega))]
    · rw [Homeomorph.trans_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · rw [h₂ k hk, k₁ _ fun h => hk.ne (hbox ?_ h.1)]
        have := (H'.center k (by omega)).2
        push_cast at this
        exact this
      · rw [h₁, k₂]
        rintro m hm ⟨h, -⟩
        have := (H.center k (by omega)).2
        push_cast at this
        exact hm.ne (hbox h this)
    · rw [show ⇑(φ.trans ψ) = ψ ∘ φ from rfl, image_comp]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · rw [h₃ i hi]
        refine (image_congr fun z hz => k₁ z fun h => hi.ne (hbox ?_ h.1)).trans (image_id' _)
        have := (H'.mem i z hz).1
        push_cast at this
        exact this
      · rw [← k₃ ⟨i, hi⟩]
        refine congrArg _ ((image_congr fun z hz => h₁ z ?_).trans (image_id' _))
        rintro m hm ⟨h, -⟩
        have := (H.mem i z hz).1
        rw [hi] at this
        push_cast at this
        exact hm.ne (hbox h this)

/-- The columns made straight. -/
theorem exists_homeomorph_columns (hh : 0 < h) (hw : ∀ k, Continuous (w k))
    (hlt : ∀ k < K, ∀ y ∈ Icc (-h) 0, w k y < w (k + 1) y) :
    ∃ G : ℂ ≃ₜ ℂ, ∀ z, G z = ⟨stretch K (fun k => w k (max (-h) (min 0 z.im))) z.re, z.im⟩ := by
  have hc : ∀ y : ℝ, max (-h) (min 0 y) ∈ Icc (-h) 0 := fun y =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine exists_homeomorph_of_bijective ?_ ⟨fun z z' e => ?_, fun z => ?_⟩
  · have := continuous_stretch (K := K) (w := fun k (z : ℂ) => w k (max (-h) (min 0 z.im)))
      (fun k => (hw k).comp (by fun_prop)) Complex.continuous_re
    exact Complex.equivRealProdCLM.symm.continuous.comp (this.prodMk Complex.continuous_im)
  · obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 e
    simp only at e₁ e₂
    rw [e₂] at e₁
    exact Complex.ext ((strictMono_stretch fun k hk => hlt k hk _ (hc _)).injective e₁) e₂
  · obtain ⟨x, hx⟩ := surjective_stretch (fun k hk => hlt k hk _ (hc z.im)) z.re
    exact ⟨⟨x, z.im⟩, Complex.ext hx rfl⟩

/-- **Stars in the columns of a strip.** Two pictures with the same feet, whose columns begin and
end at the same points, are carried onto each other by a homeomorphism of the plane that moves only
points inside the strip, and carries the walls between the columns onto each other. -/
theorem IsStripStars.exists_homeomorph [Finite ι] (H : IsStripStars h K w κ c q a)
    (H' : IsStripStars h K w' κ c' q a') (hh : 0 < h) (hw : ∀ k, Continuous (w k))
    (hw' : ∀ k, Continuous (w' k)) (hlt : ∀ k < K, ∀ y ∈ Icc (-h) 0, w k y < w (k + 1) y)
    (hlt' : ∀ k < K, ∀ y ∈ Icc (-h) 0, w' k y < w' (k + 1) y) (h₀ : ∀ k ≤ K, w k 0 = w' k 0)
    (h₁ : ∀ k ≤ K, w k (-h) = w' k (-h)) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z, z.im ∉ Ioo (-h) 0 → φ z = z) ∧
      (∀ k ≤ K, ∀ y ∈ Icc (-h) 0, φ ⟨w k y, y⟩ = ⟨w' k y, y⟩) ∧ (∀ k < K, φ (c k) = c' k) ∧
        ∀ i, φ '' a i = a' i := by
  obtain ⟨G, hG⟩ := exists_homeomorph_columns hh hw hlt
  obtain ⟨G', hG'⟩ := exists_homeomorph_columns hh hw' hlt'
  have him : ∀ {w : ℕ → ℝ → ℝ} {G : ℂ ≃ₜ ℂ},
      (∀ z, G z = ⟨stretch K (fun k => w k (max (-h) (min 0 z.im))) z.re, z.im⟩) →
      ∀ z, (G.symm z).im = z.im := fun {w G} hG z => by
    have := congrArg Complex.im (hG (G.symm z))
    rw [G.apply_symm_apply] at this
    exact this.symm
  -- off the inside of the strip the two maps agree
  have e : ∀ z : ℂ, z.im ∉ Ioo (-h) 0 → G' (G.symm z) = z := fun z hz => by
    have : G' (G.symm z) = G (G.symm z) := by
      rw [hG, hG', him hG, stretch_congr fun k hk => ?_]
      rcases not_and_or.1 hz with h | h
      · rw [max_eq_left ((min_le_right _ _).trans (not_lt.1 h)), h₁ k hk]
      · rw [min_eq_left (not_lt.1 h), max_eq_right (by linarith), h₀ k hk]
    rw [this, G.apply_symm_apply]
  have key : ∀ {w : ℕ → ℝ → ℝ} {c : ℕ → ℂ} {a : ι → Set ℂ} {G : ℂ ≃ₜ ℂ},
      IsStripStars h K w κ c q a → (∀ k < K, ∀ y ∈ Icc (-h) 0, w k y < w (k + 1) y) →
      (∀ z, G z = ⟨stretch K (fun k => w k (max (-h) (min 0 z.im))) z.re, z.im⟩) →
      IsStripStars h K (fun k _ => k) κ (fun k => G.symm (c k)) (fun i => G.symm (q i))
        fun i => G.symm '' a i := fun {w c a G} H hlt hG => by
    -- a point of a column goes to a rectangle
    have hcol : ∀ k < K, ∀ z : ℂ, z.im ∈ Icc (-h) 0 → z.re ∈ Ioo (w k z.im) (w (k + 1) z.im) →
        (G.symm z).re ∈ Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun k hk z hz hz' => by
      have hm := strictMono_stretch fun k hk => hlt k hk _ hz
      have hre := congrArg Complex.re (hG (G.symm z))
      rw [G.apply_symm_apply, him hG, min_eq_right hz.2, max_eq_right hz.1] at hre
      simp only at hre
      rw [hre] at hz'
      rwa [← stretch_natCast (v := fun k => w k z.im) hk.le,
        ← stretch_natCast (v := fun k => w k z.im) hk, mem_Ioo, hm.lt_iff_lt, hm.lt_iff_lt] at hz'
    refine ⟨H.column, fun k hk => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij hκ => ?_⟩
    · have := H.center k hk
      exact ⟨by rw [him hG]; exact this.1, hcol k hk _ (Ioo_subset_Icc_self this.1) this.2⟩
    · exact (H.isArc i).image G.symm.continuous.continuousOn G.symm.injective.injOn
    · rw [him hG]
      exact H.foot i
    · rintro - ⟨z, hz, rfl⟩
      have := H.mem i z hz
      refine ⟨hcol _ (H.column i) z ?_ this.1, ?_⟩
      · rcases this.2 with rfl | h
        · rcases H.foot i with h | h <;> rw [h] <;> constructor <;> linarith
        · exact Ioo_subset_Icc_self h
      · rw [him hG]
        exact this.2.imp_left (congrArg _)
    · rw [← image_inter G.symm.injective, H.inter i j hij hκ, image_singleton]
  have H₁ := key H hlt hG
  have H₂ := key H' hlt' hG'
  have hq : (fun i => G'.symm (q i)) = fun i => G.symm (q i) := funext fun i => by
    rw [G'.symm_apply_eq, e]
    rcases H.foot i with h | h <;> rw [h] <;> simp
  rw [hq] at H₂
  obtain ⟨φ, k₁, k₂, k₃⟩ := H₁.exists_homeomorph_of_rectangles hh H₂
  have hwall : ∀ {w : ℕ → ℝ → ℝ} {G : ℂ ≃ₜ ℂ},
      (∀ z, G z = ⟨stretch K (fun k => w k (max (-h) (min 0 z.im))) z.re, z.im⟩) →
      ∀ k ≤ K, ∀ y ∈ Icc (-h) 0, G ⟨k, y⟩ = ⟨w k y, y⟩ := fun {w G} hG k hk y hy => by
    rw [hG, stretch_natCast hk, min_eq_right hy.2, max_eq_right hy.1]
  refine ⟨(G.symm.trans φ).trans G', fun z hz => ?_, fun k hk y hy => ?_, fun k hk => ?_,
    fun i => ?_⟩
  · simp only [Homeomorph.trans_apply]
    rw [k₁ _ fun k _ hk => hz (him hG z ▸ hk.2), e z hz]
  · simp only [Homeomorph.trans_apply]
    rw [← hwall hG k hk y hy, G.symm_apply_apply, k₁, hwall hG' k hk y hy]
    rintro m - ⟨⟨h₁, h₂⟩, -⟩
    simp only at h₁ h₂
    norm_cast at h₁ h₂
    omega
  · simp only [Homeomorph.trans_apply]
    rw [k₂ k hk, G'.apply_symm_apply]
  · rw [show ⇑((G.symm.trans φ).trans G') = G' ∘ φ ∘ G.symm from rfl, image_comp, image_comp, k₃]
    exact G'.toEquiv.image_symm_image _

/-- One star in a column of the strip, with arbitrary centres in the other columns. -/
theorem isStripStars_of_star {ι : Type*} {h : ℝ} {K l : ℕ} (hh : 0 < h) (hl : l < K)
    {w : ℕ → ℝ → ℝ} (hw : ∀ k y, y ∈ Icc (-h) 0 → w k y < w (k + 1) y) {c : ℂ} {q : ι → ℂ}
    {a : ι → Set ℂ} (hc : c.im ∈ Ioo (-h) 0 ∧ c.re ∈ Ioo (w l c.im) (w (l + 1) c.im))
    (ha : ∀ i, IsArc (a i) c (q i)) (hq : ∀ i, (q i).im = 0 ∨ (q i).im = -h)
    (hm : ∀ i, ∀ z ∈ a i, z.re ∈ Ioo (w l z.im) (w (l + 1) z.im) ∧ (z = q i ∨ z.im ∈ Ioo (-h) 0))
    (hd : ∀ i j, i ≠ j → a i ∩ a j = {c}) :
    IsStripStars h K w (fun _ => l)
      (Function.update (fun k => ⟨(w k (-h / 2) + w (k + 1) (-h / 2)) / 2, -h / 2⟩) l c) q a := by
  refine ⟨fun _ => hl, fun k _ => ?_, fun i => ?_, hq, hm, fun i j hij _ => ?_⟩
  · rcases eq_or_ne k l with rfl | hk
    · rwa [Function.update_self]
    · have := hw k (-h / 2) ⟨by linarith, by linarith⟩
      rw [Function.update_of_ne hk]
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
        by simp only; linarith⟩
  · rw [Function.update_self]
    exact ha i
  · rw [Function.update_self]
    exact hd i j hij

end Jordan
