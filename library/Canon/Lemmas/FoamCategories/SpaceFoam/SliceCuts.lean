/-
The cuts which are open beside the slices of a foam.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Slices

/-!
# The cuts which are open beside a slice

Every seam opens or closes its cut.  So the word of a slice tells which cuts are open on its left,
when those on its right are known, and the dots of a reading sit on facets.

## Main results

* `FoamCat.SpaceFoam.IsSlice.mem_openAt_iff`: the open cuts on the left of a slice.
* `FoamCat.SpaceFoam.IsLeftDirected.mem_openRight_iff`: the open cuts on the right of a foam.
* `FoamCat.SpaceFoam.Reads.fit`: the readings of left-directed foams fit.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N m : ℕ} {a b t : ℝ} {v : List ℕ}
  {O : Finset ℕ}

/-- A function without zeros on a connected set has the same sign at all points. -/
theorem pos_iff_of_isPreconnected {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ} {p q : X}
    (hS : IsPreconnected S) (hf : ContinuousOn f S) (h : ∀ x ∈ S, f x ≠ 0) (hp : p ∈ S)
    (hq : q ∈ S) : 0 < f p ↔ 0 < f q := by
  have key : ∀ {p q}, p ∈ S → q ∈ S → 0 < f p → 0 < f q := fun hp hq h₀ => by
    by_contra h₁
    obtain ⟨x, hx, hx₀⟩ := hS.intermediate_value hq hp hf ⟨not_lt.1 h₁, h₀.le⟩
    exact h x hx hx₀
  exact ⟨key hp hq, key hq hp⟩

/-- A function changes its sign at a simple zero. -/
theorem pos_iff_not_pos {f : ℝ → ℝ} {f' x c : ℝ} (hf : Continuous f) (hax : a < x) (hxc : x < c)
    (hd : HasDerivAt f f' x) (hd' : f' ≠ 0) (h₀ : f x = 0) (h : ∀ y ∈ Icc a c, y ≠ x → f y ≠ 0) :
    0 < f a ↔ ¬0 < f c := by
  wlog hf' : 0 < f' generalizing f f'
  · have h₁ := this hf.neg hd.neg (neg_ne_zero.2 hd') (by simp [h₀]) (fun y hy hyx => by
      simpa using h y hy hyx) (neg_pos.2 ((not_lt.1 hf').lt_of_ne hd'))
    have h₂ := h a ⟨le_rfl, (hax.trans hxc).le⟩ hax.ne
    have h₃ := h c ⟨(hax.trans hxc).le, le_rfl⟩ hxc.ne'
    simp only [Pi.neg_apply, Left.neg_pos_iff, not_lt] at h₁
    rw [← not_iff_not, not_lt, not_not, h₂.le_iff_lt, h₁]
    exact h₃.symm.le_iff_lt
  have h₁ := eventually_nhdsWithin_sign_eq_of_deriv_pos (by rwa [hd.deriv]) h₀
  obtain ⟨y, hy, hy'⟩ := ((h₁.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hax)).exists
  obtain ⟨z, hz, hz'⟩ := ((h₁.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hxc)).exists
  rw [sign_neg (sub_neg.2 hy'.2), sign_eq_neg_one_iff] at hy
  rw [sign_pos (sub_pos.2 hz'.1), sign_eq_one_iff] at hz
  have h₂ := pos_iff_of_isPreconnected (isPreconnected_Ico (a := a) (b := x)) hf.continuousOn
    (fun w hw => h w ⟨hw.1, hw.2.le.trans hxc.le⟩ hw.2.ne) ⟨le_rfl, hax⟩ ⟨hy'.1.le, hy'.2⟩
  have h₃ := pos_iff_of_isPreconnected (isPreconnected_Ioc (a := x) (b := c)) hf.continuousOn
    (fun w hw => h w ⟨hax.le.trans hw.1.le, hw.2⟩ hw.1.ne') ⟨hxc, le_rfl⟩ ⟨hz'.1, hz'.2.le⟩
  rw [h₂, h₃]
  exact iff_of_false hy.not_gt (not_not.2 hz)

/-- The cuts which are open on the left of a slice. -/
theorem IsSlice.mem_openAt_iff {I : Set ℝ} (h : F.IsSlice I t v)
    (hF : ∀ k, ContDiff ℝ ∞ (F.gap k)) (hab : a ≤ b)
    (hI : ∀ x k, F.gap k ⟨x, t⟩ = 0 → (x ∈ I ↔ x ∈ Icc a b)) (ha : ∀ k, F.gap k ⟨a, t⟩ ≠ 0)
    (hb : ∀ k, F.gap k ⟨b, t⟩ ≠ 0) (hO : m ∈ O ↔ 0 < F.gap m ⟨b, t⟩) :
    m ∈ openAt O v ↔ 0 < F.gap m ⟨a, t⟩ := by
  rw [isSlice_iff] at h
  obtain ⟨⟨L, rfl, h₁, h₂⟩, h₃, -⟩ := h
  replace h₂ : ∀ x k, x ∈ Icc a b ∧ F.gap k ⟨x, t⟩ = 0 ↔ (x, k) ∈ L := fun x k =>
    (and_congr_left fun h => (hI x k h).symm).trans (h₂ x k)
  replace h₃ : ∀ x ∈ Icc a b, ∀ k, F.gap k ⟨x, t⟩ = 0 → dx (F.gap k) ⟨x, t⟩ ≠ 0 :=
    fun x hx k hk => h₃ x ((hI x k hk).2 hx) k hk
  clear hI
  have hd : ∀ k (x : ℝ), HasDerivAt (fun x : ℝ => F.gap k ⟨x, t⟩) (dx (F.gap k) ⟨x, t⟩) x :=
    fun k x => hasDerivAt_dx (z := ⟨x, t⟩) ((hF k).differentiable (by simp) _)
  have hc : ∀ k, Continuous fun x : ℝ => F.gap k ⟨x, t⟩ := fun k =>
    continuous_iff_continuousAt.2 fun x => (hd k x).continuousAt
  induction L generalizing a with
  | nil =>
    refine hO.trans (pos_iff_of_isPreconnected (f := fun x : ℝ => F.gap m ⟨x, t⟩)
      isPreconnected_Icc (hc m).continuousOn
      (fun x hx h₀ => ?_) (right_mem_Icc.2 hab) (left_mem_Icc.2 hab))
    simpa using (h₂ x m).1 ⟨hx, h₀⟩
  | cons p L ih =>
    obtain ⟨x, k⟩ := p
    obtain ⟨hx, hk⟩ := (h₂ x k).2 (by simp)
    rw [List.map_cons, List.pairwise_cons, List.forall_mem_map] at h₁
    have hax : a < x := hx.1.lt_of_ne fun h => ha k (h ▸ hk)
    have hxb : x < b := hx.2.lt_of_ne fun h => hb k (h ▸ hk)
    obtain ⟨c, hcL, hxc, hcb⟩ := (((List.finite_toSet L).eventually_all.2 fun p hp =>
      nhdsWithin_le_nhds (Iio_mem_nhds (h₁.1 p hp))).and (Ioo_mem_nhdsGT hxb)).exists
    have hL : ∀ y ∈ Icc a c, ∀ l, F.gap l ⟨y, t⟩ = 0 → y = x ∧ l = k := fun y hy l hl => by
      have h₅ := (h₂ y l).1 ⟨⟨hy.1, hy.2.trans hcb.le⟩, hl⟩
      rw [List.mem_cons, Prod.mk.injEq] at h₅
      exact h₅.resolve_right fun h => (hcL _ h).not_ge hy.2
    have hac := hax.trans hxc
    have h₅ : m ∈ openAt O (L.map Prod.snd) ↔ 0 < F.gap m ⟨c, t⟩ := by
      refine ih hcb.le (fun l hl => hxc.ne' (hL c ⟨hac.le, le_rfl⟩ l hl).1) h₁.2 (fun y l => ?_)
        fun y hy => h₃ y ⟨hac.le.trans hy.1, hy.2⟩
      have h₆ := h₂ y l
      rw [List.mem_cons, Prod.mk.injEq] at h₆
      constructor
      · rintro ⟨hy, hl⟩
        exact (h₆.1 ⟨⟨hac.le.trans hy.1, hy.2⟩, hl⟩).resolve_left fun h => (h.1 ▸ hxc).not_ge hy.1
      · intro hy
        have := h₆.2 (.inr hy)
        exact ⟨⟨(hcL _ hy).le, this.1.2⟩, this.2⟩
    rw [List.map_cons, openAt_cons, Finset.mem_symmDiff, Finset.mem_singleton, h₅]
    by_cases hmk : m = k
    · subst hmk
      simpa using (pos_iff_not_pos (hc m) hax hxc (hd m x) (h₃ x hx m hk) hk fun y hy hyx h =>
        hyx (hL y hy m h).1).symm
    · simpa [hmk] using (pos_iff_of_isPreconnected (f := fun x : ℝ => F.gap m ⟨x, t⟩)
        isPreconnected_Icc (hc m).continuousOn (fun y hy h => hmk (hL y hy m h).2)
        (left_mem_Icc.2 hac.le) (right_mem_Icc.2 hac.le)).symm

/-- The cuts which are open on the right side of a foam. -/
theorem IsLeftDirected.mem_openRight_iff (hF : F.IsLeftDirected κ N) (hm : 0 < m ∧ m < N)
    (t : ℝ) : m ∈ F.openRight N ↔ 0 < F.gap m ⟨1, t⟩ := by
  have h₁ := pos_iff_of_isPreconnected (f := fun t : ℝ => F.gap m ⟨1, t⟩) isPreconnected_univ
    (continuous_slice (hF.smooth m).continuous 1).continuousOn
    (fun t _ => hF.side m ⟨1, t⟩ (by simp)) (mem_univ 0) (mem_univ t)
  rw [← h₁, openRight, Finset.mem_filter, Finset.mem_Ioo, and_iff_right hm]
  rfl

/-! ### Readings fit -/

/-- The colours of the seams are cuts between the sheets. -/
theorem IsLeftDirected.of_gap_eq_zero (hF : F.IsLeftDirected κ N) {k : ℕ} {z : ℂ}
    (hk : F.gap k z = 0) : 0 < k ∧ k < N := by
  by_contra h
  exact one_ne_zero ((hF.outer k (by omega) z).symm.trans hk)

theorem IsSlice.exists_gap_eq_zero {I : Set ℝ} {k : ℕ} (h : F.IsSlice I t v) (hk : k ∈ v) :
    ∃ x ∈ I, F.gap k ⟨x, t⟩ = 0 := by
  obtain ⟨⟨L, rfl, -, hL⟩, -⟩ := isSlice_iff.1 h
  obtain ⟨⟨x, l⟩, hx, rfl⟩ := List.mem_map.1 hk
  exact ⟨x, (hL x l).2 hx⟩

/-- The letters of a slice are cuts between the sheets. -/
theorem IsSlice.colour {I : Set ℝ} {k : ℕ} (h : F.IsSlice I t v) (hF : F.IsLeftDirected κ N)
    (hk : k ∈ v) : 0 < k ∧ k < N :=
  let ⟨_, _, h⟩ := h.exists_gap_eq_zero hk
  hF.of_gap_eq_zero h

/-- The nodes of a left-directed foam fit between the strands beside them. -/
theorem IsNodeAt.fits {g : Node} {x : ℝ} (h : F.IsNodeAt κ ⟨x, t⟩ g) (hF : F.IsLeftDirected κ N)
    (hv : F.IsSlice (Ioi x) t v) : g.Fits N (openAt (F.openRight N) v) := by
  cases g with
  | cup k => exact hF.of_gap_eq_zero h.1
  | cap k => exact hF.of_gap_eq_zero h.1
  | cross k l => exact ⟨hF.of_gap_eq_zero h.1, hF.of_gap_eq_zero h.2.1, fun hkl => by
      subst hkl
      exact h.2.2.2.2.1.false⟩
  | dot b a j =>
    obtain ⟨h₀, i, hi, hκ, -⟩ := h
    obtain ⟨hja, hN, h₁, -, hb, hba, hk⟩ := hF.dot i b a j hκ
    rw [hi] at h₁ hb hba hk
    have key : ∀ m, 0 < m → m < N →
        (m ∈ openAt (F.openRight N) v ↔ 0 < F.gap m ⟨x, t⟩) := fun m hm hm' =>
      hv.mem_openAt_iff hF.smooth (abs_lt.1 h₁).2.le (fun y k hk => ?_) h₀
        (fun k => hF.side k ⟨1, t⟩ (by simp)) (hF.mem_openRight_iff ⟨hm, hm'⟩ t)
    · refine ⟨hja, hN, ?_, ?_, fun k hk₁ hk₂ hk₃ => ?_⟩
      · exact b.eq_zero_or_pos.imp_right fun h => (key b h (by omega)).2 hb
      · exact hN.eq_or_lt.imp_right fun h => (key _ (by omega) h).2 hba
      · exact (hk k hk₁ hk₂).not_gt ((key k (by omega) (by omega)).1 hk₃)
    · exact ⟨fun h => ⟨h.le, not_lt.1 fun h => hF.side k ⟨y, t⟩ (h.le.trans (le_abs_self y)) hk⟩,
        fun h => h.1.lt_of_ne fun h => h₀ k (h ▸ hk)⟩

/-- **The readings of left-directed foams fit.** -/
theorem Reads.fit {t₀ t₁ : ℝ} {x y : List ℕ} {D : List Layer} (h : F.Reads κ t₀ x D t₁ y)
    (hF : F.IsLeftDirected κ N) : Fit N (F.openRight N) D := by
  induction h with
  | nil h slice => simp [Fit]
  | cons h₀ h₁ below node above rest ih =>
    obtain ⟨x, hz, hu, hv⟩ := node
    exact List.forall_mem_cons.2 ⟨⟨fun k hk => (List.mem_append.1 hk).elim (hu.colour hF)
      (hv.colour hF), hz.fits hF hv⟩, ih⟩

end FoamCat.SpaceFoam
