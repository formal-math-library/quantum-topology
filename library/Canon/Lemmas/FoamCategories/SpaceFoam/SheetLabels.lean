/-
Left-directed foams whose labels are bounded.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.PictureCell
import Canon.Lemmas.FoamCategories.SpaceFoam.SliceCuts
import Canon.Lemmas.FoamCategories.SpaceFoam.Transport

/-!
# Left-directed foams whose labels are bounded

The label of a facet is the number of sheets that lie on each other there.  All labels of a foam are
at most `n` exactly when those of its picture are.

* `FoamCat.SpaceFoam.HasLabelsLE`: no more than `n` sheets lie on each other.

## Main result

* `FoamCat.SpaceFoam.Reads.hasLabelsLE_iff`
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N n : ℕ} {t : ℝ} {w : List ℕ}

/-- Over the point `z` at most `n` of the `N` sheets lie on each other: there is an open cut among
any `n` cuts in a row. -/
def IsThinAt (N n : ℕ) (F : SpaceFoam ι) (z : ℂ) : Prop :=
  ∀ b, b + n < N → ∃ m, b < m ∧ m ≤ b + n ∧ 0 < F.gap m z

/-- All labels of a foam with `N` sheets are at most `n`: away from the seams no more than `n` sheets
lie on each other. -/
def HasLabelsLE (N n : ℕ) (F : SpaceFoam ι) : Prop :=
  ∀ z : ℂ, |z.im| ≤ 1 → (∀ k, F.gap k z ≠ 0) → IsThinAt N n F z

/-- The labels over a point are given by its open cuts. -/
theorem isThin_iff {S : Finset ℕ} {z : ℂ} (h : ∀ m, 0 < m → m < N → (m ∈ S ↔ 0 < F.gap m z)) :
    IsThin N n S ↔ IsThinAt N n F z :=
  forall₂_congr fun b hb => exists_congr fun m => by
    constructor
    · rintro ⟨hm, h₁, h₂⟩
      exact ⟨h₁, h₂, (h m (by omega) (by omega)).1 hm⟩
    · rintro ⟨h₁, h₂, hm⟩
      exact ⟨(h m (by omega) (by omega)).2 hm, h₁, h₂⟩

/-- A gap has one sign along a segment of a slice without seams. -/
theorem IsLeftDirected.pos_iff (hF : F.IsLeftDirected κ N) {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, F.gap m ⟨x, t⟩ ≠ 0) : 0 < F.gap m ⟨a, t⟩ ↔ 0 < F.gap m ⟨b, t⟩ :=
  pos_iff_of_isPreconnected (f := fun x : ℝ => F.gap m ⟨x, t⟩) isPreconnected_Icc
    ((hF.smooth m).continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (.prodMk continuous_id continuous_const))).continuousOn h (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab)

/-- The labels are constant along a segment of a slice without seams. -/
theorem IsLeftDirected.isThinAt_iff (hF : F.IsLeftDirected κ N) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∀ k, F.gap k ⟨x, t⟩ ≠ 0) :
    IsThinAt N n F ⟨a, t⟩ ↔ IsThinAt N n F ⟨b, t⟩ :=
  forall₂_congr fun _ _ => exists_congr fun m => and_congr_right fun _ => and_congr_right fun _ =>
    hF.pos_iff hab fun x hx => h x hx m

/-- The labels of a slice. -/
theorem IsSlice.isLevel_iff (h : F.IsSlice univ t w) (hF : F.IsLeftDirected κ N) :
    IsLevel N n (F.openRight N) w ↔ ∀ x : ℝ, (∀ k, F.gap k ⟨x, t⟩ ≠ 0) → IsThinAt N n F ⟨x, t⟩ := by
  rw [isSlice_iff] at h
  obtain ⟨⟨L, rfl, h₁, h₂⟩, h₃, h₄⟩ := h
  have hside : ∀ {x k}, F.gap k ⟨x, t⟩ = 0 → |x| < 1 := fun {x k} hk =>
    not_le.1 fun h => hF.side k ⟨x, t⟩ h hk
  -- the labels at a point on the left of the seams in `L`
  have hthin : ∀ {L : List (ℝ × ℕ)} {a : ℝ}, (L.map Prod.fst).Pairwise (· < ·) →
      (∀ k, F.gap k ⟨a, t⟩ ≠ 0) → (∀ x k, a ≤ x ∧ F.gap k ⟨x, t⟩ = 0 ↔ (x, k) ∈ L) →
      (IsThin N n (openAt (F.openRight N) (L.map Prod.snd)) ↔ IsThinAt N n F ⟨a, t⟩) :=
    fun {L a} h₁ ha h₂ => by
      have hs : F.IsSlice (Ici a) t (L.map Prod.snd) := isSlice_iff.2
        ⟨⟨L, rfl, h₁, h₂⟩, fun x _ => h₃ x trivial, fun i hi _ => h₄ i hi trivial⟩
      refine isThin_iff fun m hm hm' => hs.mem_openAt_iff hF.smooth (le_max_left a 1)
        (fun x k hk => ⟨fun h => ⟨h, (abs_lt.1 (hside hk)).2.le.trans (le_max_right _ _)⟩,
          fun h => h.1⟩) ha (fun k => hF.side k ⟨_, t⟩ ((le_max_right a 1).trans (le_abs_self _)))
        ((hF.mem_openRight_iff ⟨hm, hm'⟩ t).trans (hF.pos_iff (le_max_right a 1) fun x hx =>
          hF.side m ⟨x, t⟩ (hx.1.trans (le_abs_self _))))
  have key : ∀ {L : List (ℝ × ℕ)} {a : ℝ}, (L.map Prod.fst).Pairwise (· < ·) →
      (∀ k, F.gap k ⟨a, t⟩ ≠ 0) → (∀ x k, a ≤ x ∧ F.gap k ⟨x, t⟩ = 0 ↔ (x, k) ∈ L) →
      (IsLevel N n (F.openRight N) (L.map Prod.snd) ↔
        ∀ x, a ≤ x → (∀ k, F.gap k ⟨x, t⟩ ≠ 0) → IsThinAt N n F ⟨x, t⟩) := by
    intro L
    induction L with
    | nil =>
      intro a h₁ ha h₂
      refine (hthin h₁ ha h₂).trans ⟨fun h x hx _ => ?_, fun h => h a le_rfl ha⟩
      exact (hF.isThinAt_iff hx fun y hy k hk => by simpa using (h₂ y k).1 ⟨hy.1, hk⟩).1 h
    | cons p L ih =>
      obtain ⟨x, k⟩ := p
      intro a h₁ ha h₂
      obtain ⟨hax, hk⟩ := (h₂ x k).2 (by simp)
      have hthin := hthin h₁ ha h₂
      rw [List.map_cons, List.pairwise_cons, List.forall_mem_map] at h₁
      obtain ⟨c, hcL, hxc⟩ := (((List.finite_toSet L).eventually_all.2 fun p hp =>
        nhdsWithin_le_nhds (Iio_mem_nhds (h₁.1 p hp))).and (self_mem_nhdsWithin (s := Ioi x))).exists
      replace hxc : x < c := hxc
      have hL : ∀ y, a ≤ y → y ≤ c → y ≠ x → ∀ l, F.gap l ⟨y, t⟩ ≠ 0 := fun y hay hyc hyx l hl => by
        have := (h₂ y l).1 ⟨hay, hl⟩
        rw [List.mem_cons, Prod.mk.injEq] at this
        exact this.elim (fun h => hyx h.1) fun h => (hcL _ h).not_ge hyc
      have hac := hax.trans hxc.le
      have hc := hL c hac le_rfl hxc.ne'
      rw [List.map_cons, IsLevel, ih h₁.2 hc fun y l => ⟨fun h => ?_, fun h => ?_⟩]
      · constructor
        · rintro ⟨-, h₅, h₆⟩ y hy hy₀
          rcases lt_trichotomy y x with hyx | rfl | hyx
          · exact (hF.isThinAt_iff hy fun z hz => hL z hz.1 ((hz.2.trans hyx.le).trans hxc.le)
              (hz.2.trans_lt hyx).ne).1 (hthin.1 h₅)
          · exact absurd hk (hy₀ k)
          · rcases le_total y c with hyc | hyc
            · exact (hF.isThinAt_iff hyc fun z hz => hL z (hy.trans hz.1) hz.2
                (hyx.trans_le hz.1).ne').2 (h₆ c le_rfl hc)
            · exact h₆ y hyc hy₀
        · exact fun h => ⟨hF.of_gap_eq_zero hk, hthin.2 (h a le_rfl ha),
            fun y hy => h y (hac.trans hy)⟩
      · have := (h₂ y l).1 ⟨hac.trans h.1, h.2⟩
        rw [List.mem_cons, Prod.mk.injEq] at this
        exact this.resolve_left fun h' => (h'.1 ▸ hxc).not_ge h.1
      · exact ⟨(hcL _ h).le, ((h₂ y l).2 (.tail _ h)).2⟩
  have h₀ : ∀ x : ℝ, x ≤ -1 → ∀ k, F.gap k ⟨x, t⟩ ≠ 0 := fun x hx k hk =>
    hx.not_gt (abs_lt.1 (hside hk)).1
  rw [key h₁ (h₀ _ le_rfl) fun x k => ?_]
  · refine ⟨fun h x hx => ?_, fun h x _ => h x⟩
    rcases le_total (-1) x with hx' | hx'
    · exact h x hx' hx
    · exact (hF.isThinAt_iff hx' fun y hy => h₀ y hy.2).2 (h _ le_rfl (h₀ _ le_rfl))
  · rw [← h₂]
    exact and_congr_left fun hk => iff_of_true (abs_lt.1 (hside hk)).1.le trivial

/-- The labels over a point are among those over the points just below it. -/
theorem IsThinAt.of_lt (hF : F.IsLeftDirected κ N) {z : ℂ} {t₀ : ℝ} (ht : t₀ < z.im)
    (hz : ∀ k, F.gap k z ≠ 0) (h : ∀ s ∈ Ico t₀ z.im, (∀ k, F.gap k ⟨z.re, s⟩ ≠ 0) →
      IsThinAt N n F ⟨z.re, s⟩) : IsThinAt N n F z := by
  have h₁ : ∀ᶠ w in 𝓝 z, ∀ m ∈ Finset.range N, 0 < F.gap m w → 0 < F.gap m z := by
    refine (Finset.eventually_all _).2 fun m _ => ?_
    rcases (hz m).lt_or_gt with hm | hm
    · filter_upwards [(hF.smooth m).continuous.continuousAt.eventually_lt_const hm] with w hw hw'
      exact (hw.not_gt hw').elim
    · exact .of_forall fun _ _ => hm
  have h₂ : Tendsto (fun s : ℝ => (⟨z.re, s⟩ : ℂ)) (𝓝[<] z.im) (𝓝 z) :=
    ((Complex.equivRealProdCLM.symm.continuous.comp
      (.prodMk continuous_const continuous_id)).tendsto' z.im z rfl).mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨hs, hs'⟩, hs₀⟩ := ((h₂.eventually (h₁.and (hF.eventually_ne (S := ∅)
    fun k _ => hz k))).and (Ico_mem_nhdsLT ht)).exists
  intro b hb
  obtain ⟨m, h₃, h₄, hm⟩ := h s hs₀ (fun k => hs' k (notMem_empty k)) b hb
  exact ⟨m, h₃, h₄, hs m (Finset.mem_range.2 (by omega)) hm⟩

/-- The labels of a part of a foam are those of its picture. -/
theorem Reads.forall_isThinAt_iff {x y : List ℕ} {D : List Layer} {t₀ t₁ : ℝ}
    (h : F.Reads κ t₀ x D t₁ y) (hF : F.IsLeftDirected κ N) :
    (∀ z : ℂ, z.im ∈ Icc t₀ t₁ → (∀ k, F.gap k z ≠ 0) → IsThinAt N n F z) ↔
      IsLevel N n (F.openRight N) x ∧ ∀ l ∈ D, IsLayer N n (F.openRight N) l := by
  induction h with
  | @nil t₀ t₁ x h slice =>
    refine ⟨fun H => ⟨((slice t₀ ⟨le_rfl, h⟩).isLevel_iff hF).2 fun a => H ⟨a, t₀⟩ ⟨le_rfl, h⟩,
      by simp⟩, fun H z hz => ((slice z.im hz).isLevel_iff hF).1 H.1 z.re⟩
  | @cons t₀ t t' t₁ u v y g D h₀ h₁ below node above rest ih =>
    have ht := rest.le
    have hdom := fun s hs => (below s hs).isLevel_iff (n := n) hF
    have hcod := fun s hs => (above s hs).isLevel_iff (n := n) hF
    obtain ⟨a, hz, -, hv⟩ := node
    constructor
    · intro H
      have h₂ := (hdom t₀ ⟨le_rfl, h₀⟩).2 fun a => H ⟨a, t₀⟩ ⟨le_rfl, (h₀.trans h₁).le.trans ht⟩
      have h₃ := ih.1 fun z hz => H z ⟨(h₀.trans h₁).le.trans hz.1, hz.2⟩
      exact ⟨h₂, List.forall_mem_cons.2 ⟨⟨h₂, h₃.1, hz.fits hF hv⟩, h₃.2⟩⟩
    · rintro ⟨hx, hl⟩ z hz₁ hz₀
      obtain ⟨⟨-, hy, -⟩, hl⟩ := List.forall_mem_cons.1 hl
      rcases lt_trichotomy z.im t with hzt | rfl | hzt
      · exact (hdom z.im ⟨hz₁.1, hzt⟩).1 hx z.re hz₀
      · exact .of_lt hF h₀ hz₀ fun s hs => (hdom s hs).1 hx z.re
      · rcases le_total z.im t' with h | h
        · exact (hcod z.im ⟨hzt, h⟩).1 hy z.re hz₀
        · exact ih.2 ⟨hy, hl⟩ z ⟨h, hz₁.2⟩ hz₀

/-- **All labels of a left-directed foam are at most `n` exactly when those of its picture are.** -/
theorem Reads.hasLabelsLE_iff {x y : List ℕ} {D : List Layer} (h : F.Reads κ (-1) x D 1 y)
    (hF : F.IsLeftDirected κ N) : HasLabelsLE N n F ↔
      IsLevel N n (F.openRight N) x ∧ ∀ l ∈ D, IsLayer N n (F.openRight N) l := by
  rw [← h.forall_isThinAt_iff hF]
  exact forall_congr' fun z => by rw [abs_le, mem_Icc]

end FoamCat.SpaceFoam
