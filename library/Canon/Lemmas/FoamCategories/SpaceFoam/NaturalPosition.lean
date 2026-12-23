/-
Foams in natural position.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.LocalMove
import Canon.Lemmas.FoamCategories.SpaceFoam.Rows
import Canon.Lemmas.FoamCategories.SpaceFoam.Slices
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Foams in natural position

A foam in general position in the plane is in natural position when its seams have nondegenerate
extrema, are not horizontal where they cross, and all extrema, crossings and dots have different
heights.  Then it has nodes at finitely many heights, and its other slices are webs.

## Main definitions

* `FoamCat.SpaceFoam.IsEvent`: the points where something happens.
* `FoamCat.SpaceFoam.IsNatural`: the foams in natural position.

## Main results

* `FoamCat.SpaceFoam.IsEvent.exists_isNodeAt`: the events of a foam in natural position are nodes.
* `FoamCat.SpaceFoam.IsNatural.finite_isEvent`: there are finitely many of them.
* `FoamCat.SpaceFoam.IsNatural.exists_isSlice`: between them the slices are webs.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {f g : ℂ → ℝ} {z : ℂ}

/-- Common zeros of two functions are isolated where their derivatives are independent. -/
theorem eventually_not_common_zero (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f z = 0 → g z = 0 → dx f z * dt g z ≠ dt f z * dx g z) :
    ∀ᶠ w in 𝓝[≠] z, ¬(f w = 0 ∧ g w = 0) := by
  by_cases h₀ : f z = 0
  · by_cases h₁ : g z = 0
    · have hd := (hf.differentiable (by simp) z).hasFDerivAt.prodMk
        (hg.differentiable (by simp) z).hasFDerivAt
      have hi : Function.Injective ((fderiv ℝ f z).prod (fderiv ℝ g z)) := by
        refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
        have hw' : w = w.re • (1 : ℂ) + w.im • Complex.I := by
          apply Complex.ext <;> simp
        obtain ⟨h₂, h₃⟩ := Prod.mk.inj hw
        rw [hw', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h₂ h₃
        change w.re * dx f z + w.im * dt f z = 0 at h₂
        change w.re * dx g z + w.im * dt g z = 0 at h₃
        have h₄ := sub_ne_zero.2 (h h₀ h₁)
        have h₅ : w.re = 0 := by
          refine (mul_eq_zero_iff_right h₄).1 ?_
          linear_combination dt g z * h₂ - dt f z * h₃
        have h₆ : w.im = 0 := by
          refine (mul_eq_zero_iff_right h₄).1 ?_
          linear_combination dx f z * h₃ - dx g z * h₂
        exact Complex.ext h₅ h₆
      obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith
        ((fderiv ℝ f z).prod (fderiv ℝ g z)).toLinearMap (LinearMap.ker_eq_bot.2 hi)
      filter_upwards [hd.eventually_ne (c := (0, 0)) ⟨C, hC⟩] with w hw hw'
      exact hw (Prod.ext hw'.1 hw'.2)
    · filter_upwards [nhdsWithin_le_nhds (hg.continuous.continuousAt.eventually_ne h₁)]
        with w hw hw' using hw hw'.2
  · filter_upwards [nhdsWithin_le_nhds (hf.continuous.continuousAt.eventually_ne h₀)]
      with w hw hw' using hw hw'.1

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N : ℕ}

/-- At `z` a seam of the foam is horizontal, or two seams cross, or there is a dot. -/
def IsEvent (F : SpaceFoam ι) (z : ℂ) : Prop :=
  (∃ k, F.gap k z = 0 ∧ dx (F.gap k) z = 0) ∨ (∃ k l, k < l ∧ F.gap k z = 0 ∧ F.gap l z = 0) ∨
    ∃ i, F.dot i = z

/-- The extrema of the seams are nondegenerate, no seam is horizontal where it crosses another one,
and all extrema, crossings and dots have different heights. -/
structure IsNatural (F : SpaceFoam ι) : Prop where
  extremum : ∀ k z, F.gap k z = 0 → dx (F.gap k) z = 0 → dx (dx (F.gap k)) z ≠ 0
  crossing : ∀ k l z, k ≠ l → F.gap k z = 0 → F.gap l z = 0 → dx (F.gap k) z ≠ 0
  height : ∀ z w, F.IsEvent z → F.IsEvent w → z.im = w.im → z = w

theorem IsNodeAt.isEvent {z : ℂ} {g : Node} (h : F.IsNodeAt κ z g) : F.IsEvent z := by
  cases g with
  | cup k => exact .inl ⟨k, h.1, h.2.1⟩
  | cap k => exact .inl ⟨k, h.1, h.2.1⟩
  | cross k l =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄, -⟩ := h
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · exact .inr (.inl ⟨k, l, hkl, h₀, h₁⟩)
    · exact h₄.false.elim
    · exact .inr (.inl ⟨l, k, hkl, h₁, h₀⟩)
  | dot b a j =>
    obtain ⟨-, i, h, -⟩ := h
    exact .inr (.inr ⟨i, h⟩)

theorem IsEvent.exists_isNodeAt {z : ℂ} (h : F.IsEvent z) (hF : F.IsLeftDirected κ N)
    (hg : F.IsGeneric) (hn : F.IsNatural) : ∃ g, F.IsNodeAt κ z g := by
  have hd : ∀ {k}, F.gap k z = 0 → ∀ i, F.dot i ≠ z := fun hk i hi => hg.gap_dot i _ (hi ▸ hk)
  obtain ⟨k, h₀, h₁⟩ | ⟨k, l, hkl, h₀, h₁⟩ | ⟨i, rfl⟩ := h
  · have h₂ : dt (F.gap k) z ≠ 0 := fun h₂ => hF.seam k z h₀ (fderiv_eq_zero_iff.2 ⟨h₁, h₂⟩)
    have h₃ : ∀ l, l ≠ k → F.gap l z ≠ 0 := fun l hl h₃ => hn.crossing k l z hl.symm h₀ h₃ h₁
    rcases (mul_ne_zero (hn.extremum k z h₀ h₁) h₂).lt_or_gt with h | h
    · exact ⟨.cup k, h₀, h₁, h, h₃, hd h₀⟩
    · exact ⟨.cap k, h₀, h₁, h, h₃, hd h₀⟩
  · have h₂ := hn.crossing k l z hkl.ne h₀ h₁
    have h₃ := hn.crossing l k z hkl.ne' h₁ h₀
    have h₄ : ∀ m, m ≠ k → m ≠ l → F.gap m z ≠ 0 := fun m hk hl h₄ => by
      rcases hk.lt_or_gt with hk | hk
      · exact hg.corner m k l z hk hkl h₄ h₀ h₁
      · rcases hl.lt_or_gt with hl | hl
        · exact hg.corner k m l z hk hl h₀ h₄ h₁
        · exact hg.corner k l m z hkl hl h₀ h₁ h₄
    have h₅ : dt (F.gap k) z / dx (F.gap k) z ≠ dt (F.gap l) z / dx (F.gap l) z := fun h₅ => by
      rw [div_eq_div_iff h₂ h₃] at h₅
      exact hg.vertex k l z hkl h₀ h₁ (by linarith)
    rcases h₅.lt_or_gt with h | h
    · exact ⟨.cross k l, h₀, h₁, h₂, h₃, h, h₄, hd h₀⟩
    · exact ⟨.cross l k, h₁, h₀, h₃, h₂, h, fun m hl hk => h₄ m hk hl, hd h₀⟩
  · exact ⟨.dot _ _ _, hg.gap_dot i, i, rfl, rfl, fun i' hi' => hg.dot_injective hi'⟩

/-- The events of a foam in natural position are isolated. -/
theorem IsNatural.eventually_not_isEvent [Finite ι] (hn : F.IsNatural) (hF : F.IsLeftDirected κ N)
    (hg : F.IsGeneric) (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, ¬F.IsEvent w := by
  have h₁ : ∀ᶠ w in 𝓝[≠] z, ∀ k ∈ Finset.range N, ¬(F.gap k w = 0 ∧ dx (F.gap k) w = 0) := by
    refine (Finset.eventually_all _).2 fun k _ =>
      eventually_not_common_zero (hF.smooth k) (contDiff_dx (hF.smooth k)) fun h₀ h₁ => ?_
    have h₂ : dt (F.gap k) z ≠ 0 := fun h₂ => hF.seam k z h₀ (fderiv_eq_zero_iff.2 ⟨h₁, h₂⟩)
    rw [h₁, zero_mul]
    exact (mul_ne_zero h₂ (hn.extremum k z h₀ h₁)).symm
  have h₂ : ∀ᶠ w in 𝓝[≠] z, ∀ k ∈ Finset.range N, ∀ l ∈ Finset.range N, k < l →
      ¬(F.gap k w = 0 ∧ F.gap l w = 0) := by
    refine (Finset.eventually_all _).2 fun k _ => (Finset.eventually_all _).2 fun l _ => ?_
    by_cases hkl : k < l
    · filter_upwards [eventually_not_common_zero (hF.smooth k) (hF.smooth l) (hg.vertex k l z hkl)]
        with w hw _ using hw
    · exact .of_forall fun w h => (hkl h).elim
  have hN : ∀ {k w}, F.gap k w = 0 → k ∈ Finset.range N := fun {k w} h => by
    rw [Finset.mem_range]
    by_contra hk
    rw [hF.outer k (.inr (not_lt.1 hk))] at h
    exact one_ne_zero h
  filter_upwards [h₁, h₂, nhdsWithin_le_nhds (F.eventually_dot z), self_mem_nhdsWithin]
    with w h₁ h₂ h₃ h₄
  rintro (⟨k, h₅⟩ | ⟨k, l, hkl, h₅⟩ | ⟨i, h₅⟩)
  · exact h₁ k (hN h₅.1) h₅
  · exact h₂ k (hN h₅.1) l (hN h₅.2) hkl h₅
  · exact h₄ (h₃ i h₅)

/-- A set in a compact set is finite when all its points are isolated. -/
theorem finite_of_eventually {X : Type*} [TopologicalSpace X] {K S : Set X} (hK : IsCompact K)
    (hS : S ⊆ K) (h : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S) : S.Finite := by
  by_contra hi
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hK hS
  exact (accPt_iff_frequently_nhdsNE.1 hx) (h x)

theorem IsSlice.not_isEvent {I : Set ℝ} {t x : ℝ} {w : List ℕ} (h : F.IsSlice I t w) (hx : x ∈ I) :
    ¬F.IsEvent ⟨x, t⟩ := by
  rintro (⟨k, h₀, h₁⟩ | ⟨k, l, hkl, h₀, h₁⟩ | ⟨i, h₀⟩)
  · exact h.dx_ne_zero x hx k h₀ h₁
  · exact hkl.ne (h.eq_of_gap_eq_zero hx h₀ h₁)
  · exact h.dot_notMem i (by rw [h₀]) (by rwa [h₀])

theorem IsLeftDirected.abs_lt_one_of_isEvent (hF : F.IsLeftDirected κ N) (h : F.IsEvent z) :
    |z.re| < 1 ∧ |z.im| < 1 := by
  refine ⟨not_le.1 fun hz => ?_, not_le.1 fun hz => ?_⟩
  · obtain ⟨k, h₀, -⟩ | ⟨k, l, -, h₀, -⟩ | ⟨i, rfl⟩ := h
    · exact hF.side k z hz h₀
    · exact hF.side k z hz h₀
    · exact hz.not_gt (hF.dot i _ _ _ rfl).2.2.1
  · obtain ⟨w, hw⟩ := hF.ends z.im hz
    exact hw.not_isEvent (mem_univ z.re) h

/-- There are finitely many events. -/
theorem IsNatural.finite_isEvent [Finite ι] (hn : F.IsNatural) (hF : F.IsLeftDirected κ N)
    (hg : F.IsGeneric) : {z | F.IsEvent z}.Finite := by
  refine finite_of_eventually (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1)) (fun z hz => ?_)
    (hn.eventually_not_isEvent hF hg)
  obtain ⟨h₁, h₂⟩ := hF.abs_lt_one_of_isEvent hz
  exact ⟨abs_le.1 h₁.le, abs_le.1 h₂.le⟩

/-- The seams of a foam in natural position meet a line in isolated points. -/
theorem IsNatural.eventually_gap_ne_zero (hn : F.IsNatural) (hF : F.IsLeftDirected κ N) (k : ℕ)
    (x t : ℝ) : ∀ᶠ y in 𝓝[≠] x, F.gap k ⟨y, t⟩ ≠ 0 := by
  have hf := hF.smooth k
  have hd := hasDerivAt_dx (z := ⟨x, t⟩) (hf.differentiable (by simp) _)
  by_cases h₀ : F.gap k ⟨x, t⟩ = 0
  · by_cases h₁ : dx (F.gap k) ⟨x, t⟩ = 0
    · set σ := dx (dx (F.gap k)) ⟨x, t⟩ with hσ
      have h₂ : ∀ᶠ w in 𝓝 (⟨x, t⟩ : ℂ), 0 < σ * dx (dx (F.gap k)) w :=
        (continuous_const.mul
          (contDiff_dx (contDiff_dx hf)).continuous).continuousAt.eventually_const_lt
            (mul_self_pos.2 (hn.extremum k _ h₀ h₁))
      obtain ⟨δ, h₃, hδ⟩ := ((eventually_box h₂).and self_mem_nhdsWithin).exists
      have h₄ : Icc (x - δ) (x + δ) ∈ 𝓝 x :=
        Icc_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)
      filter_upwards [nhdsWithin_le_nhds h₄, self_mem_nhdsWithin] with y hy hyx
      exact right_ne_zero_of_mul (pos_of_fold (z := ⟨x, t⟩) hf (fun x hx =>
        h₃.self_of_nhds x hx t left_mem_uIcc) h₀ h₁ hy hyx).ne'
    · exact hd.eventually_ne h₁
  · exact nhdsWithin_le_nhds (hd.continuousAt.eventually_ne h₀)

/-- Between the nodes the slices are webs. -/
theorem IsNatural.exists_isSlice (hn : F.IsNatural) (hF : F.IsLeftDirected κ N) {I : Set ℝ} {t : ℝ}
    (h : ∀ x ∈ I, ¬F.IsEvent ⟨x, t⟩) : ∃ w, F.IsSlice I t w := by
  have hN : ∀ {k w}, F.gap k w = 0 → k ∈ Finset.range N := fun {k w} h => by
    rw [Finset.mem_range]
    by_contra hk
    rw [hF.outer k (.inr (not_lt.1 hk))] at h
    exact one_ne_zero h
  have hZ : {x ∈ I | ∃ k, F.gap k ⟨x, t⟩ = 0}.Finite := by
    refine finite_of_eventually (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (fun x hx => ?_)
      fun x => ?_
    · obtain ⟨-, k, hk⟩ := hx
      exact abs_le.1 (not_le.1 fun hx => hF.side k ⟨x, t⟩ hx hk).le
    · filter_upwards [(Finset.eventually_all (Finset.range N)).2 fun k _ =>
        hn.eventually_gap_ne_zero hF k x t] with y hy hy'
      obtain ⟨-, k, hk⟩ := hy'
      exact hy k (hN hk) hk
  choose! c hc using fun x (hx : x ∈ {x ∈ I | ∃ k, F.gap k ⟨x, t⟩ = 0}) => hx.2
  have hmem : ∀ x, x ∈ hZ.toFinset.sort ↔ x ∈ I ∧ ∃ k, F.gap k ⟨x, t⟩ = 0 := fun x => by
    rw [Finset.mem_sort, Finite.mem_toFinset]
    rfl
  refine ⟨_, isSlice_iff.2 ⟨⟨hZ.toFinset.sort.map fun x => (x, c x), rfl, ?_, fun x k => ?_⟩,
    fun x hx k h₀ h₁ => h x hx (.inl ⟨k, h₀, h₁⟩), fun i hi hx => h _ hx (.inr (.inr ⟨i, ?_⟩))⟩⟩
  · simpa [Function.comp_def] using hZ.toFinset.sortedLT_sort.pairwise
  · rw [List.mem_map]
    constructor
    · rintro ⟨hx, hk⟩
      refine ⟨x, (hmem x).2 ⟨hx, k, hk⟩, Prod.ext rfl ?_⟩
      have h₁ := hc x ⟨hx, k, hk⟩
      by_contra hne
      rcases Ne.lt_or_gt hne with hlt | hlt
      · exact h x hx (.inr (.inl ⟨_, _, hlt, h₁, hk⟩))
      · exact h x hx (.inr (.inl ⟨_, _, hlt, hk, h₁⟩))
    · rintro ⟨y, hy, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have := (hmem _).1 hy
      exact ⟨this.1, hc _ this⟩
  · exact Complex.ext rfl hi

end FoamCat.SpaceFoam
