/-
Dual loops from the legs of a disc.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.GraphCut
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.ArcStar
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.DualLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.StraightLeg

/-!
# Dual loops from the legs of a disc

The page off the bands of strips is a closed disc.  A leg runs in it from its centre to each of the
two long sides of each band, and from there to the middle of the strip.  The two legs of a strip
make a loop.

## Main definitions

* `FurtherProofs.ContactClass.IsPageLegs π L F G a h`: the curves `h` are the legs of the disc
  `G`.

## Main results

* `FurtherProofs.ContactClass.IsPageLegs.exists_isDualLoops`: the loops.
-/

open Set Function Filter Metric Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {κ : Type*}

/-- A point of the middle of a strip is off the open bands exactly when its height is not small. -/
theorem strip_mem_sdiff_iff {π : M → ℂ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
    {F : κ → ℝ × ℝ → M} {δ : ℝ} (hF : IsStripSystem π T δ F) (i : κ) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    F i p ∈ ((⋃ i, range (L i)) ∪ {q | π q = -1}) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)) ↔ 1 / 2 ≤ |p.2| := by
  have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
  rw [Set.mem_sdiff, and_iff_right (show F i p ∈ (⋃ j, range (L j)) ∪ _ from
    Or.inr (hF.mem_page i p hp).1), ← not_lt, not_iff_not, mem_iUnion]
  refine ⟨?_, fun h => ⟨i, p, ⟨hp'.1, abs_lt.1 h⟩, rfl⟩⟩
  rintro ⟨k, q, hq, he⟩
  obtain ⟨-, rfl⟩ := hF.eq_of_apply_eq (i := k) (j := i)
    ⟨hq.1, le_trans (by norm_num) hq.2.1.le, hq.2.2.le.trans (by norm_num)⟩ hp' he
  exact abs_lt.2 hq.2

/-- The disc `G` is the page of angle `π` off the bands of height `1 / 2` of the strips `F`, and
`h (i, b)` is a curve from its centre, straight at first in the direction `a (i, b)`, to the middle
of the strip `F i`, from below or from above. -/
structure IsPageLegs (π : M → ℂ) (L : Knot.Link (𝓡 3) M n) (F : κ → ℝ × ℝ → M) (G : ℂ → M)
    (a : κ × Bool → ℂ) (h : κ × Bool → ℝ → M) : Prop where
  /-- The disc is continuous. -/
  continuousOn : ContinuousOn G (closedBall 0 1)
  /-- It is embedded. -/
  injOn : InjOn G (closedBall 0 1)
  /-- It is the page off the bands. -/
  image_closedBall : G '' closedBall 0 1 = ((⋃ i, range (L i)) ∪ {q | π q = -1}) \
    ⋃ i, F i '' (Icc 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2))
  /-- Its interior is off the binding and the closed bands. -/
  image_ball : G '' ball 0 1 = ((⋃ i, range (L i)) ∪ {q | π q = -1}) \
    ((⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)))
  /-- The interior is smooth and immersed. -/
  immersed : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ G z ∧
    Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z)
  /-- The directions are unit vectors. -/
  norm_eq : ∀ p, ‖a p‖ = 1
  /-- They are different. -/
  injective : Injective a
  /-- The legs are smooth and immersed. -/
  leg_immersed : ∀ p, ∀ u < 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (h p) u ∧
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (h p) u (1 : ℝ) ≠ 0
  /-- They are straight at first. -/
  leg_start : ∀ p, ∀ u ≤ 1 / 8, h p u = G ((u / √(1 + u ^ 2) : ℝ) • a p)
  /-- The first leg reaches the middle of the strip from below. -/
  leg_false : ∀ i u, 1 / 4 ≤ u → h (i, false) u = F i (1 / 2, 2 * u - 1)
  /-- The second leg reaches it from above. -/
  leg_true : ∀ i u, 1 / 4 ≤ u → h (i, true) u = F i (1 / 2, 1 - 2 * u)
  /-- The legs are embedded in the disc. -/
  leg_injOn : ∀ p, InjOn (h p) (Icc 0 (1 / 4))
  /-- They lie in its interior off their ends. -/
  leg_mem : ∀ p, ∀ u ∈ Ico (0 : ℝ) (1 / 4), h p u ∈ G '' ball 0 1
  /-- Different legs meet in the centre alone. -/
  leg_disjoint : ∀ p q, p ≠ q → ∀ u ∈ Icc (0 : ℝ) (1 / 4), ∀ v ∈ Icc (0 : ℝ) (1 / 4),
    h p u = h q v → u = 0 ∧ v = 0

namespace IsPageLegs

variable {π : M → ℂ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {F : κ → ℝ × ℝ → M} {δ : ℝ}
  {G : ℂ → M} {a : κ × Bool → ℂ} {h : κ × Bool → ℝ → M}

/-- The loop made of two legs. -/
def loop (h : κ × Bool → ℝ → M) (i : κ) (u : ℝ) : M :=
  if u ≤ 1 / 2 then h (i, false) u else h (i, true) (1 - u)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A point of a loop is on one of its legs. -/
theorem exists_loop_eq (h : κ × Bool → ℝ → M) (i : κ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ b, ∃ v ∈ Icc (0 : ℝ) (1 / 2), loop h i u = h (i, b) v ∧ u = cond b (1 - v) v := by
  by_cases h1 : u ≤ 1 / 2
  · exact ⟨false, u, ⟨hu.1, h1⟩, if_pos h1, rfl⟩
  · exact ⟨true, 1 - u, ⟨sub_nonneg.2 hu.2, by linarith⟩, if_neg h1, by simp⟩

variable (H : IsPageLegs π L F G a h)

include H

/-- Past the disc a leg is in the middle of its strip. -/
theorem exists_leg_eq (i : κ) (b : Bool) {u : ℝ} (hu : 1 / 4 ≤ u) :
    ∃ v, |v| = |1 - 2 * u| ∧ h (i, b) u = F i (1 / 2, v) := by
  cases b
  · exact ⟨2 * u - 1, abs_sub_comm _ _, H.leg_false i u hu⟩
  · exact ⟨1 - 2 * u, rfl, H.leg_true i u hu⟩

/-- For the first three quarters of the time a loop is its first leg. -/
theorem loop_eq_false (i : κ) {u : ℝ} (hu : u ≤ 3 / 4) : loop h i u = h (i, false) u := by
  rw [loop]
  split_ifs with h1
  · rfl
  · rw [H.leg_false i u (by linarith), H.leg_true i _ (le_sub_comm.1 (hu.trans (by norm_num)))]
    congr 2
    ring

/-- For the last three quarters of the time a loop is its second leg, run backwards. -/
theorem loop_eq_true (i : κ) {u : ℝ} (hu : 1 / 4 ≤ u) : loop h i u = h (i, true) (1 - u) := by
  rw [loop]
  split_ifs with h1
  · rw [H.leg_false i u (by linarith), H.leg_true i _ (le_sub_comm.1 (h1.trans (by norm_num)))]
    congr 2
    ring
  · rfl

variable (hF : IsStripSystem π T δ F)

include hF

/-- A leg lies in the disc until it reaches its strip. -/
theorem leg_mem_iff (p : κ × Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    h p u ∈ G '' closedBall 0 1 ↔ u ≤ 1 / 4 := by
  rcases lt_or_ge u (1 / 4) with h1 | h1
  · exact iff_of_true (image_mono ball_subset_closedBall (H.leg_mem p u ⟨hu.1, h1⟩)) h1.le
  obtain ⟨v, hv, he⟩ := H.exists_leg_eq p.1 p.2 h1
  rw [abs_of_nonneg (show 0 ≤ 1 - 2 * u by linarith [hu.2])] at hv
  rw [show h p u = _ from he, H.image_closedBall, strip_mem_sdiff_iff hF p.1 ⟨by norm_num,
    abs_le.1 (show |v| ≤ 1 by linarith)⟩, hv]
  constructor <;> intro <;> linarith

/-- The legs lie in the page. -/
theorem leg_mem_page (p : κ × Bool) {u : ℝ} (hu : u ≤ 3 / 4) :
    π (h p u) = -1 ∧ h p u ∉ ⋃ j, range (L j) := by
  have h1 : ∀ x ∈ G '' ball 0 1, π x = -1 ∧ x ∉ ⋃ j, range (L j) := fun x hx => by
    rw [H.image_ball] at hx
    have h2 : x ∉ ⋃ j, range (L j) := fun h => hx.2 (Or.inl h)
    exact ⟨hx.1.resolve_left h2, h2⟩
  rcases le_or_gt (1 / 4) u with h2 | h2
  · obtain ⟨v, hv, he⟩ := H.exists_leg_eq p.1 p.2 h2
    rw [show h p u = _ from he]
    refine hF.mem_page p.1 _ ⟨by norm_num, abs_le.1 (hv.trans_le (abs_le.2 ?_))⟩
    constructor <;> linarith
  rcases le_or_gt 0 u with h3 | h3
  · exact h1 _ (H.leg_mem p u ⟨h3, h2⟩)
  · rw [H.leg_start p u (h3.le.trans (by norm_num))]
    refine h1 _ (mem_image_of_mem G (mem_ball_zero_iff.2 ?_))
    have h4 : |u| < √(1 + u ^ 2) := (Real.lt_sqrt (abs_nonneg u)).2 (by simp)
    rw [norm_smul, H.norm_eq, mul_one, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_lt_one ((abs_nonneg u).trans_lt h4)]
    exact h4

/-- Two legs meet in the centre and in the middle of their strip alone. -/
theorem eq_of_leg_eq {i k : κ} {b c : Bool} {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) (1 / 2))
    (hv : v ∈ Icc (0 : ℝ) (1 / 2)) (he : h (i, b) u = h (k, c) v) :
    i = k ∧ u = v ∧ (b = c ∨ u = 1 / 2) := by
  have h1 : u ≤ 1 / 4 ↔ v ≤ 1 / 4 := by
    rw [← H.leg_mem_iff hF (i, b) (Ioc_subset_Icc_self hu), he, H.leg_mem_iff hF (k, c) hv]
  rcases le_or_gt u (1 / 4) with h2 | h2
  · by_cases hp : ((i, b) : κ × Bool) = (k, c)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨rfl, H.leg_injOn _ ⟨hu.1.le, h2⟩ ⟨hv.1, h1.1 h2⟩ he, Or.inl rfl⟩
    · exact absurd (H.leg_disjoint _ _ hp u ⟨hu.1.le, h2⟩ v ⟨hv.1, h1.1 h2⟩ he).1 hu.1.ne'
  · have h3 : 1 / 4 < v := by
      by_contra! h3
      exact h2.not_ge (h1.2 h3)
    have h4 : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, F i (1 / 2, x) = F k (1 / 2, y) →
        i = k ∧ x = y := fun x hx y hy he => by
      obtain ⟨h5, h6⟩ := hF.eq_of_apply_eq (p := (1 / 2, x)) (q := (1 / 2, y))
        ⟨by norm_num, hx⟩ ⟨by norm_num, hy⟩ he
      exact ⟨h5, (Prod.mk.inj h6).2⟩
    obtain ⟨h5, h6⟩ := hu
    obtain ⟨h7, h8⟩ := hv
    cases b <;> cases c <;> simp only [H.leg_false _ _ h2.le, H.leg_false _ _ h3.le,
      H.leg_true _ _ h2.le, H.leg_true _ _ h3.le] at he <;>
      obtain ⟨rfl, h9⟩ := h4 _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ he
    · exact ⟨rfl, by linarith, Or.inl rfl⟩
    · exact ⟨rfl, by linarith, Or.inr (by linarith)⟩
    · exact ⟨rfl, by linarith, Or.inr (by linarith)⟩
    · exact ⟨rfl, by linarith, Or.inl rfl⟩

/-- The loops meet the closed bands in the middle of their strips alone. -/
theorem eq_of_loop_eq_strip {i k : κ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) (he : loop h i u = F k p) :
    k = i ∧ p.1 = 1 / 2 := by
  obtain ⟨b, v, hv, h1, -⟩ := exists_loop_eq h i hu
  rw [h1] at he
  rcases lt_or_ge v (1 / 4) with h2 | h2
  · have h3 := H.leg_mem (i, b) v ⟨hv.1, h2⟩
    rw [H.image_ball, he] at h3
    exact absurd (Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ hp⟩)) h3.2
  · obtain ⟨x, hx, h3⟩ := H.exists_leg_eq i b h2
    rw [abs_of_nonneg (show 0 ≤ 1 - 2 * v by linarith [hv.2])] at hx
    obtain ⟨h4, h5⟩ := hF.eq_of_apply_eq (p := (1 / 2, x)) (q := p)
      ⟨by norm_num, abs_le.1 (show |x| ≤ 1 by linarith)⟩
      ⟨hp.1, le_trans (by norm_num) hp.2.1, by linarith [hp.2.2]⟩ (h3.symm.trans he)
    exact ⟨h4.symm, by rw [← h5]⟩

/-- A point of a closed band off the middle reaches the binding off the loops. -/
theorem exists_slide (i : κ) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
    (h1 : p.1 ≠ 1 / 2) :
    ∃ C : Set M, IsPreconnected C ∧ F i p ∈ C ∧ (C ∩ ⋃ j, range (L j)).Nonempty ∧
      C ⊆ ((⋃ j, range (L j)) ∪ {q | π q = -1}) \ ⋃ i, loop h i '' Icc 0 1 := by
  obtain ⟨I, hI, hpI, hI1, hI2, hI3⟩ : ∃ I : Set ℝ, IsPreconnected I ∧ p.1 ∈ I ∧
      I ⊆ Icc 0 1 ∧ (1 / 2 : ℝ) ∉ I ∧ ((0 : ℝ) ∈ I ∨ (1 : ℝ) ∈ I) := by
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · exact ⟨Icc 0 p.1, isPreconnected_Icc, ⟨hp.1.1, le_rfl⟩, Icc_subset_Icc_right hp.1.2,
        fun h => h2.not_ge h.2, Or.inl ⟨le_rfl, hp.1.1⟩⟩
    · exact ⟨Icc p.1 1, isPreconnected_Icc, ⟨le_rfl, hp.1.2⟩, Icc_subset_Icc_left hp.1.1,
        fun h => h2.not_ge h.1, Or.inr ⟨hp.1.2, le_rfl⟩⟩
  have hbox : ∀ s ∈ I, (s, p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨hI1 hs, le_trans (by norm_num) hp.2.1, hp.2.2.trans (by norm_num)⟩
  refine ⟨(fun s => F i (s, p.2)) '' I, hI.image _ ((hF.continuousOn i).comp (by fun_prop) hbox),
    ⟨p.1, hpI, rfl⟩, ?_, ?_⟩
  · rcases hI3 with h2 | h2
    · exact ⟨_, ⟨0, h2, rfl⟩, (strip_mem_binding_iff hF i (hbox 0 h2)).2 (Or.inl rfl)⟩
    · exact ⟨_, ⟨1, h2, rfl⟩, (strip_mem_binding_iff hF i (hbox 1 h2)).2 (Or.inr rfl)⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, fun h2 => ?_⟩
    · by_cases h2 : s = 0 ∨ s = 1
      · exact Or.inl ((strip_mem_binding_iff hF i (hbox s hs)).2 h2)
      · push Not at h2
        exact Or.inr (hF.mem_page i (s, p.2) ⟨⟨(hI1 hs).1.lt_of_ne' h2.1, (hI1 hs).2.lt_of_ne h2.2⟩,
          (hbox s hs).2⟩).1
    · obtain ⟨k, u, hu, he⟩ := mem_iUnion.1 h2
      have h3 := (H.eq_of_loop_eq_strip hF hu (p := (s, p.2)) ⟨hI1 hs, hp.2⟩ he).2
      exact hI2 (h3 ▸ hs)

omit hF in
/-- The legs are on the loops. -/
theorem leg_mem_loop (p : κ × Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    h p u ∈ ⋃ i, loop h i '' Icc 0 1 := by
  obtain ⟨i, b⟩ := p
  obtain ⟨h1, h2⟩ := hu
  refine mem_iUnion.2 ⟨i, ?_⟩
  cases b
  · exact ⟨u, ⟨h1, by linarith⟩, H.loop_eq_false i (h2.trans (by norm_num))⟩
  · exact ⟨1 - u, ⟨sub_nonneg.2 (h2.trans (by norm_num)), sub_le_self _ h1⟩, by
      rw [H.loop_eq_true i (le_sub_comm.1 (h2.trans (by norm_num))), sub_sub_cancel]⟩

omit hF in
/-- The middle of a closed band is on the loops. -/
theorem strip_mem_loop (i : κ) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
    (h1 : p.1 = 1 / 2) : F i p ∈ ⋃ i, loop h i '' Icc 0 1 := by
  obtain ⟨h2, h3⟩ := hp.2
  refine mem_iUnion.2 ⟨i, (p.2 + 1) / 2, ⟨by linarith, (div_le_one₀ zero_lt_two).2
      (le_sub_iff_add_le.1 (h3.trans (by norm_num)))⟩, ?_⟩
  rw [H.loop_eq_false i (by linarith), H.leg_false i _ (by linarith), mul_div_cancel₀ _ two_ne_zero,
    add_sub_cancel_right, ← h1]

/-- **The page off the loops reaches the binding.** -/
theorem exists_reaching [T2Space M] [Finite κ] {x : M} (hx : π x = -1)
    (hxB : x ∉ ⋃ j, range (L j)) (hxL : x ∉ ⋃ i, loop h i '' Icc 0 1) :
    ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (C ∩ ⋃ j, range (L j)).Nonempty ∧
      C ⊆ ((⋃ j, range (L j)) ∪ {q | π q = -1}) \ ⋃ i, loop h i '' Icc 0 1 := by
  by_cases hx1 : x ∈ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2))
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx1
    exact H.exists_slide hF i hp fun h1 => hxL (H.strip_mem_loop i hp h1)
  obtain ⟨y, hy, rfl⟩ : x ∈ G '' ball 0 1 := by
    rw [H.image_ball]
    exact ⟨Or.inr hx, not_or.2 ⟨hxB, hx1⟩⟩
  -- the legs in the disc
  let γ : κ × Bool → ℝ → ℂ := fun p u => invFunOn G (closedBall 0 1) (h p u)
  have hm : ∀ p, ∀ u ∈ Icc (0 : ℝ) (1 / 4), h p u ∈ G '' closedBall 0 1 := fun p u hu =>
    (H.leg_mem_iff hF p ⟨hu.1, hu.2.trans (by norm_num)⟩).2 hu.2
  have hγ : ∀ p, ∀ u ∈ Icc (0 : ℝ) (1 / 4), G (γ p u) = h p u := fun p u hu =>
    invFunOn_eq (hm p u hu)
  have hγc : ∀ p, ContinuousOn (γ p) (Icc 0 (1 / 4)) := fun p =>
    (Jordan.continuousOn_invFunOn (isCompact_closedBall _ _) H.continuousOn H.injOn).comp
      (fun u hu => (H.leg_immersed p u
          (hu.2.trans_lt (by norm_num))).1.continuousAt.continuousWithinAt)
      (hm p)
  have hγi : ∀ p, InjOn (γ p) (Icc 0 (1 / 4)) := fun p u hu v hv he =>
    H.leg_injOn p hu hv (by rw [← hγ p u hu, ← hγ p v hv, he])
  obtain ⟨C, hC, hyC, ⟨b, hbC, hb⟩, hCs⟩ := exists_isPreconnected_sphere
    (A := fun p => γ p '' Icc 0 (1 / 4)) (x := 0)
    (fun p => Jordan.isLogTrivial_image isCompact_Icc (convex_Icc _ _) (hγc p) (hγi p))
    (fun p => isCompact_Icc.image_of_continuousOn (hγc p)) (fun p q hpq => by
      rintro _ ⟨⟨u, hu, rfl⟩, v, hv, he⟩
      obtain ⟨rfl, -⟩ := H.leg_disjoint p q hpq u hu v hv (by rw [← hγ p u hu, ← hγ q v hv, he])
      refine H.injOn (invFunOn_mem (hm p 0 hu)) (mem_closedBall_self zero_le_one) ?_
      rw [hγ p 0 hu, H.leg_start p 0 (by norm_num), zero_div, zero_smul])
    (fun p => by
      rintro _ ⟨u, hu, rfl⟩
      exact invFunOn_mem (hm p u hu)) (ball_subset_closedBall hy) (fun hyA => by
      obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hyA
      rw [hγ p u hu] at hxL
      exact hxL (H.leg_mem_loop p ⟨hu.1, by linarith [hu.2]⟩))
  have hL : ∀ z ∈ C, G z ∉ ⋃ i, loop h i '' Icc 0 1 := fun z hz hzL => by
    obtain ⟨i, u, hu, he⟩ := mem_iUnion.1 hzL
    obtain ⟨c, v, hv, h1, -⟩ := exists_loop_eq h i hu
    have h2 : v ∈ Icc (0 : ℝ) (1 / 4) := ⟨hv.1, (H.leg_mem_iff hF (i, c) hv).1 (by
      rw [← h1, he]
      exact mem_image_of_mem G (hCs hz).1)⟩
    refine (hCs hz).2 (mem_iUnion.2 ⟨(i, c), v, h2,
      H.injOn (invFunOn_mem (hm (i, c) v h2)) (hCs hz).1 ?_⟩)
    rw [hγ (i, c) v h2, ← h1, he]
  have hGC : G '' C ⊆ ((⋃ j, range (L j)) ∪ {q | π q = -1}) \ ⋃ i, loop h i '' Icc 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(H.image_closedBall.le (mem_image_of_mem G (hCs hz).1)).1, hL z hz⟩
  have hGp : IsPreconnected (G '' C) := hC.image G (H.continuousOn.mono fun z hz => (hCs hz).1)
  -- the end on the circle
  have hGb : G b ∉ G '' ball 0 1 := by
    rintro ⟨z, hz, he⟩
    rw [← H.injOn (ball_subset_closedBall hz) (hCs hbC).1 he] at hb
    exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hb)
  rw [H.image_ball] at hGb
  have h3 : G b ∈ (⋃ j, range (L j)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)) :=
    by_contra fun h3 => hGb ⟨(hGC ⟨b, hbC, rfl⟩).1, h3⟩
  rcases h3 with h3 | h3
  · exact ⟨G '' C, hGp, ⟨y, hyC, rfl⟩, ⟨G b, ⟨b, hbC, rfl⟩, h3⟩, hGC⟩
  · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h3
    obtain ⟨C', hC', h4, h5, h6⟩ := H.exists_slide hF i hp fun h1 =>
      hL b hbC (he ▸ H.strip_mem_loop i hp h1)
    rw [he] at h4
    exact ⟨G '' C ∪ C', IsPreconnected.union (G b) ⟨b, hbC, rfl⟩ h4 hGp hC', Or.inl ⟨y, hyC, rfl⟩,
      h5.mono (inter_subset_inter_left _ subset_union_right), union_subset hGC h6⟩

omit hF in
/-- The loops are smooth and immersed. -/
theorem immersed_loop (i : κ) (u : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (loop h i) u ∧
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (loop h i) u (1 : ℝ) ≠ 0 := by
  rcases lt_or_ge u (1 / 2) with h1 | h1
  · have h2 : loop h i =ᶠ[𝓝 u] h (i, false) :=
      mem_of_superset (Iio_mem_nhds (show u < 3 / 4 by linarith)) fun v hv =>
        H.loop_eq_false i (le_of_lt hv)
    obtain ⟨h3, h4⟩ := H.leg_immersed (i, false) u (by linarith)
    refine ⟨h3.congr_of_eventuallyEq h2, ?_⟩
    rw [h2.mfderiv_eq]
    exact h4
  · have h2 : loop h i =ᶠ[𝓝 u] fun u => h (i, true) (1 - u) :=
      mem_of_superset (Ioi_mem_nhds (show 1 / 4 < u from lt_of_lt_of_le (by norm_num) h1)) fun v hv
          =>
        H.loop_eq_true i (le_of_lt hv)
    obtain ⟨h3, h4⟩ := immersed_reparam (φ := fun u => 1 - u)
      (H.leg_immersed (i, true) (1 - u) (sub_lt_self _ (lt_of_lt_of_le (by norm_num) h1)))
          (by fun_prop)
      ((hasDerivAt_id u).const_sub 1) (by norm_num)
    refine ⟨h3.congr_of_eventuallyEq h2, ?_⟩
    rw [h2.mfderiv_eq]
    exact h4

omit hF in
/-- Near the centre the loops are different rays of a chart of the page. -/
theorem exists_star : ∃ (χ : ℂ → M) (a : κ × Bool → ℂ),
    (∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ χ z) ∧
    Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0) ∧ (∀ᶠ z in 𝓝 0, π (χ z) = -1) ∧ Injective a ∧
    (∀ p, ‖a p‖ = 1) ∧ ∀ i, ∀ᶠ u : ℝ in 𝓝 0,
      loop h i u = χ (u * a (i, false)) ∧ loop h i (1 - u) = χ (u * a (i, true)) := by
  let ν : ℂ → ℂ := OpenPartialHomeomorph.univUnitBall
  have hν : ∀ z, ν z ∈ ball (0 : ℂ) 1 := fun z =>
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)
  have hνs : ContDiff ℝ ∞ ν := OpenPartialHomeomorph.contDiff_univUnitBall
  have hν' : HasFDerivAt ν (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hc : DifferentiableAt ℝ (fun x : ℂ => (√(1 + ‖x‖ ^ 2))⁻¹) 0 :=
      (((contDiff_const.add (contDiff_norm_sq ℝ (n := 1))).differentiable (by simp) 0).sqrt
        (by simp)).inv (by simp)
    exact (hc.hasFDerivAt.fun_smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv (by simp)
  have hray : ∀ p, ∀ u ≤ 1 / 8, h p u = G (ν (u * a p)) := fun p u hu => by
    rw [H.leg_start p u hu]
    show _ = G ((√(1 + ‖(u : ℂ) * a p‖ ^ 2))⁻¹ • ((u : ℂ) * a p))
    rw [norm_mul, H.norm_eq, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ← Complex.real_smul, smul_smul, div_eq_inv_mul]
  refine ⟨fun z => G (ν z), a, Eventually.of_forall fun z =>
    (H.immersed _ (hν z)).1.comp z hνs.contMDiff.contMDiffAt, ?_, Eventually.of_forall fun z => ?_,
    H.injective, H.norm_eq, fun i => ?_⟩
  · have h1 : ν 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
    obtain ⟨h2, h3⟩ := H.immersed (ν 0) (hν 0)
    have h4 := (h2.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hν'.hasMFDerivAt
    rw [show mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z => G (ν z)) 0 = _ from h4.mfderiv]
    exact h3.comp injective_id
  · have h1 := H.image_ball.le (mem_image_of_mem G (hν z))
    exact h1.1.resolve_left fun h2 => h1.2 (Or.inl h2)
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)] with u hu
    have hu' : u ≤ 1 / 8 := le_of_lt hu
    refine ⟨?_, ?_⟩
    · rw [H.loop_eq_false i (hu'.trans (by norm_num)), hray _ u hu']
    · rw [H.loop_eq_true i (by linarith), sub_sub_cancel, hray _ u hu']

/-- **Dual loops from legs.**  The loops made of the legs are dual to the strips. -/
theorem isDualLoops [T2Space M] [IsManifold (𝓡 3) ∞ M] [Finite κ] :
    ContactClass.IsDualLoops π L F (G 0) (loop h) where
  contMDiff i u := (H.immersed_loop i u).1
  mfderiv_ne_zero i u := (H.immersed_loop i u).2
  mem_page i u := by
    rcases le_total u (1 / 2) with h1 | h1
    · rw [H.loop_eq_false i (by linarith)]
      exact H.leg_mem_page hF _ (h1.trans (by norm_num))
    · rw [H.loop_eq_true i (by linarith)]
      exact H.leg_mem_page hF _ (by linarith)
  apply_zero i := by
    rw [H.loop_eq_false i (by norm_num), H.leg_start _ 0 (by norm_num), zero_div, zero_smul]
  apply_one i := by
    rw [H.loop_eq_true i (by norm_num), sub_self, H.leg_start _ 0 (by norm_num), zero_div,
      zero_smul]
  eq_of_eq i k u hu v hv he := by
    obtain ⟨b, u', hu', h1, rfl⟩ := exists_loop_eq h i (Ioo_subset_Icc_self hu)
    obtain ⟨c, v', hv', h2, rfl⟩ := exists_loop_eq h k hv
    have h3 : 0 < u' := hu'.1.lt_of_ne fun h3 => by
      subst h3
      cases b <;> simp at hu
    obtain ⟨rfl, rfl, rfl | h4⟩ := H.eq_of_leg_eq hF ⟨h3, hu'.2⟩ hv' (h1.symm.trans (he.trans h2))
    · exact ⟨rfl, rfl⟩
    · refine ⟨rfl, ?_⟩
      subst h4
      cases b <;> cases c <;> norm_num
  exists_star := H.exists_star
  eq_of_mem_strip i k u hu p hp he := H.eq_of_loop_eq_strip hF hu (by rwa [← neg_div]) he
  exists_crossing i := by
    refine ⟨2, two_pos, ?_⟩
    filter_upwards [Ioo_mem_nhds (show -(1 / 4) < (0 : ℝ) by norm_num)
      (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu
    rw [H.loop_eq_false i (le_sub_iff_add_le'.1 (hu.2.le.trans (by norm_num))), H.leg_false i _
        (sub_le_iff_le_add'.1 (le_trans (by norm_num) hu.1.le)), mul_add,
      mul_one_div_cancel two_ne_zero, add_sub_cancel_left]
  exists_reaching x hx hxB hxL := H.exists_reaching hF hx hxB hxL

end IsPageLegs

end FurtherProofs.ContactClass
