/-
The steps of the upright lines over the ends of the segments that leave a disc.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Upright

/-!
# Steps on upright lines

Over an end of a segment that leaves the disc the steps of the rim follow each other without gap
between the two levels: over the end of an inner segment they are the upright edges of the piece
there, and over other ends there is one step.

## Main definitions

* `FloerLinks.TangleMaps.IsStepChain`: steps that follow each other without gap.

## Main results

* `FloerLinks.TangleMaps.WallFrame.rimSteps_isChain`: the steps of the rim do so.
* `FloerLinks.TangleMaps.WallFrame.upright_cases`: the upright edges of the piece are steps or
  edges of the collars.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

/-- Finitely many steps, no two overlapping, that cover the interval between the two heights. -/
structure IsStepChain (lo hi : ℝ) (S : Set (ℝ × ℝ)) : Prop where
  /-- There are finitely many steps. -/
  finite : S.Finite
  /-- A step rises between the two heights. -/
  mem : ∀ z ∈ S, lo ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ hi
  /-- The steps cover the interval. -/
  cover : ∀ x ∈ Icc lo hi, ∃ z ∈ S, x ∈ Icc z.1 z.2
  /-- Steps do not overlap. -/
  eq_of_overlap : ∀ z ∈ S, ∀ w ∈ S, z.1 < w.2 → w.1 < z.2 → z = w

namespace IsStepChain

variable {lo hi : ℝ} {S : Set (ℝ × ℝ)} (h : IsStepChain lo hi S)
include h

/-- Steps from one height are equal. -/
theorem eq_of_fst {z w : ℝ × ℝ} (hz : z ∈ S) (hw : w ∈ S) (e : z.1 = w.1) : z = w :=
  h.eq_of_overlap z hz w hw (by linarith [(h.mem w hw).2.1]) (by linarith [(h.mem z hz).2.1])

/-- Steps up to one height are equal. -/
theorem eq_of_snd {z w : ℝ × ℝ} (hz : z ∈ S) (hw : w ∈ S) (e : z.2 = w.2) : z = w :=
  h.eq_of_overlap z hz w hw (by linarith [(h.mem z hz).2.1]) (by linarith [(h.mem w hw).2.1])

/-- Just above a height below the top there is a step from that height or below. -/
theorem exists_above {a : ℝ} (ha : lo ≤ a) (ha' : a < hi) : ∃ w ∈ S, w.1 ≤ a ∧ a < w.2 := by
  have hfin : {x : ℝ | a < x ∧ ∃ z ∈ S, x = z.1}.Finite :=
    (h.finite.image Prod.fst).subset fun x ⟨_, z, hz, hx⟩ => ⟨z, hz, hx.symm⟩
  obtain ⟨x, hax, hxhi, hx⟩ : ∃ x, a < x ∧ x ≤ hi ∧ ∀ z ∈ S, a < z.1 → x < z.1 := by
    by_cases hne : {x : ℝ | a < x ∧ ∃ z ∈ S, x = z.1}.Nonempty
    · obtain ⟨m, ⟨ham, z₀, hz₀, em⟩, hmin⟩ := Set.exists_min_image _ id hfin hne
      refine ⟨(a + m) / 2, by linarith, ?_, fun z hz hza => ?_⟩
      · have := h.mem z₀ hz₀; linarith
      · have := hmin z.1 ⟨hza, z, hz, rfl⟩
        simp only [id] at this
        linarith
    · exact ⟨hi, ha', le_rfl, fun z hz hza => absurd ⟨z.1, hza, z, hz, rfl⟩ hne⟩
  obtain ⟨w, hw, hwx⟩ := h.cover x ⟨by linarith, hxhi⟩
  refine ⟨w, hw, ?_, by linarith [hwx.2]⟩
  by_contra hcon
  linarith [hx w hw (not_le.1 hcon), hwx.1]

/-- A step below the top is followed by one. -/
theorem exists_next {z : ℝ × ℝ} (hz : z ∈ S) (hne : z.2 ≠ hi) : ∃ w ∈ S, w.1 = z.2 := by
  obtain ⟨h₁, h₂, h₃⟩ := h.mem z hz
  obtain ⟨w, hw, hw₁, hw₂⟩ := h.exists_above (by linarith) (lt_of_le_of_ne h₃ hne)
  refine ⟨w, hw, le_antisymm hw₁ ?_⟩
  by_contra hlt
  have e := h.eq_of_overlap z hz w hw (by linarith) (not_le.1 hlt)
  rw [← e] at hw₂
  exact lt_irrefl _ hw₂

/-- A first step starts at the bottom. -/
theorem exists_first (hlt : lo < hi) : ∃ w ∈ S, w.1 = lo := by
  obtain ⟨w, hw, hw₁, -⟩ := h.exists_above le_rfl hlt
  exact ⟨w, hw, le_antisymm hw₁ (h.mem w hw).1⟩

/-- A step above the bottom follows one. -/
theorem exists_prev (hlt : lo < hi) {z : ℝ × ℝ} (hz : z ∈ S) (hne : z.1 ≠ lo) :
    ∃ w ∈ S, w.2 = z.1 := by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := h.mem z hz
  obtain ⟨w, ⟨hw, hwz⟩, hmax⟩ := Set.exists_max_image {w ∈ S | w.2 ≤ z.1} Prod.snd
    (h.finite.subset fun _ hw => hw.1) (by
      obtain ⟨w, hw, e⟩ := h.exists_first hlt
      refine ⟨w, hw, le_of_not_gt fun hgt => hne ?_⟩
      rw [h.eq_of_overlap z hz w hw hgt (by rw [e]; linarith), e])
  refine ⟨w, hw, le_antisymm hwz (le_of_not_gt fun hlt' => ?_)⟩
  obtain ⟨u, hu, eu⟩ := h.exists_next hw (by linarith [h₂, h₃] : w.2 ≠ hi)
  obtain ⟨-, hu₂, -⟩ := h.mem u hu
  by_cases huz : u.2 ≤ z.1
  · linarith [hmax u ⟨hu, huz⟩]
  · have := h.eq_of_overlap z hz u hu (not_le.1 huz) (by linarith)
    rw [this] at hlt'
    linarith

/-- A last step reaches the top. -/
theorem exists_last (hlt : lo < hi) : ∃ w ∈ S, w.2 = hi := by
  obtain ⟨w₀, hw₀, -⟩ := h.exists_first hlt
  obtain ⟨w, hw, hmax⟩ := Set.exists_max_image S Prod.snd h.finite ⟨w₀, hw₀⟩
  refine ⟨w, hw, ?_⟩
  by_contra hne
  obtain ⟨u, hu, eu⟩ := h.exists_next hw hne
  linarith [hmax u hu, (h.mem u hu).2.1]

end IsStepChain

namespace WallFrame

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {ε ε' : ℝ}

/-- Upright edges over one point that overlap have the same ends. -/
theorem upright_eq_of_overlap {t u : Fin W.numTriangles} {i j k l : Fin 3} {p : ℝ × ℝ}
    (hi : (W.vertex t i).1 = p) (hj : (W.vertex t j).1 = p) (hij : (W.vertex t i).2 < (W.vertex t j).2)
    (hk : (W.vertex u k).1 = p) (hl : (W.vertex u l).1 = p)
    (hkl : (W.vertex u k).2 < (W.vertex u l).2) (h₁ : (W.vertex t i).2 < (W.vertex u l).2)
    (h₂ : (W.vertex u k).2 < (W.vertex t j).2) :
    W.vertex u k = W.vertex t i ∧ W.vertex u l = W.vertex t j := by
  set x := (max (W.vertex t i).2 (W.vertex u k).2 + min (W.vertex t j).2 (W.vertex u l).2) / 2 with hx
  have hlt : max (W.vertex t i).2 (W.vertex u k).2 < min (W.vertex t j).2 (W.vertex u l).2 :=
    max_lt (lt_min hij h₁) (lt_min h₂ hkl)
  have hx₁ := le_max_left (W.vertex t i).2 (W.vertex u k).2
  have hx₂ := le_max_right (W.vertex t i).2 (W.vertex u k).2
  have hx₃ := min_le_left (W.vertex t j).2 (W.vertex u l).2
  have hx₄ := min_le_right (W.vertex t j).2 (W.vertex u l).2
  have hmem : (p, x) ∈ convexHull ℝ (range (W.vertex u)) := by
    refine segment_subset_convexHull (mem_range_self k) (mem_range_self l) ?_
    rw [show W.vertex u k = (p, (W.vertex u k).2) from Prod.ext hk rfl,
      show W.vertex u l = (p, (W.vertex u l).2) from Prod.ext hl rfl, ← Prod.image_mk_segment_right,
      segment_eq_Icc hkl.le]
    exact ⟨x, ⟨by linarith, by linarith⟩, rfl⟩
  set s := (x - (W.vertex t i).2) / ((W.vertex t j).2 - (W.vertex t i).2) with hs
  have hne : i ≠ j := fun e => lt_irrefl _ (e ▸ hij)
  obtain ⟨⟨a, ha⟩, b, hb⟩ := mem_range_of_mem_side (t := t) (t' := u) hne (s := s)
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩ (by
      convert hmem using 1
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, hi, hj]; module
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hs]
        field_simp [show (W.vertex t j).2 - (W.vertex t i).2 ≠ 0 by linarith]
        ring)
  have hkl' : k ≠ l := fun e => lt_irrefl _ (e ▸ hkl)
  have only : ∀ m, (W.vertex u m).1 = p → m = k ∨ m = l := fun m hm => by
    by_contra hml
    rw [not_or] at hml
    exact third_fst_ne hkl' (Ne.symm hml.1) (Ne.symm hml.2) hk hl hm
  rcases only a (by rw [ha, hi]) with rfl | rfl <;> rcases only b (by rw [hb, hj]) with rfl | rfl
  · rw [← ha, ← hb] at hij; exact absurd hij (lt_irrefl _)
  · exact ⟨ha, hb⟩
  · rw [← ha, ← hb] at hij; linarith
  · rw [← ha, ← hb] at hij; exact absurd hij (lt_irrefl _)

/-- The upright edges of the piece over a point, between the levels, are its steps there. -/
theorem mem_pieceSteps_iff {p : ℝ × ℝ} {z : ℝ × ℝ} :
    z ∈ pieceSteps (localPieces U W) ε ε' p ↔ ε ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1 - ε' ∧
      ∃ t, IsLocal U W t ∧ (p, z.1) ∈ range (W.vertex t) ∧ (p, z.2) ∈ range (W.vertex t) := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨q, ⟨t, r, ht, e, -⟩, h₁, h₂⟩
    have : ∀ x, x ∈ range q.1 → x ∈ range (W.vertex t) := by
      rintro x ⟨k, rfl⟩; exact ⟨k + r, by rw [e]⟩
    exact ⟨t, ht, this _ h₁, this _ h₂⟩
  · rintro ⟨t, ht, h₁, h₂⟩
    exact ⟨(W.vertex t, _), ⟨t, 0, ht, funext fun i => by rw [add_zero], rfl⟩, h₁, h₂⟩

variable (h : WallFrame U W ε ε')
include h

/-- A segment that leaves the set is in the upper web too. -/
theorem exists_top {e : Fin Γ.numEdges} (he : Γ.tail e ∉ U ∨ Γ.head e ∉ U) :
    ∃ e', Γ'.tail e' = Γ.tail e ∧ Γ'.head e' = Γ.head e := by
  have : (Γ.tail e, Γ.head e) ∈ outerSegments U Γ' := h.outer ▸ ⟨e, he, rfl⟩
  obtain ⟨e', -, he'⟩ := this
  exact ⟨e', (Prod.mk.inj he').1.symm, (Prod.mk.inj he').2.symm⟩

/-- Where a segment leaves and one stays below, one stays above. -/
theorem innerTop_nonempty {p : ℝ × ℝ} (hp : p ∈ U) {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty) : (innerAt U Γ' p).Nonempty := by
  classical
  obtain ⟨f, hf⟩ := hin
  have hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    rcases PlaneWeb.mem_segmentsThrough.1 he with h' | h' <;> rw [← h']
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  obtain ⟨-, -, hall⟩ := innerAt_outer h.isArcEnd hp hf hout hpe
  obtain ⟨e', ht, hh⟩ := h.exists_top hout
  have he' : e' ∈ Γ'.segmentsThrough p := by
    rw [PlaneWeb.mem_segmentsThrough, ht, hh]
    exact PlaneWeb.mem_segmentsThrough.1 he
  have hdeg := Γ'.degree p ((PlaneWeb.mem_segmentsThrough.1 he').imp (fun h => ⟨e', h⟩)
    fun h => ⟨e', h⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  obtain ⟨g, hg, hge⟩ := Finset.exists_mem_ne (s := Γ'.segmentsThrough p)
    (by rcases hdeg with h | h <;> exact lt_of_lt_of_eq (by norm_num) h.symm) e'
  refine ⟨g, Finset.mem_filter.2 ⟨hg, ?_⟩⟩
  by_contra hgout
  rw [not_and_or] at hgout
  have hmem : (Γ'.tail g, Γ'.head g) ∈ outerSegments U Γ := h.outer ▸ ⟨g, hgout, rfl⟩
  obtain ⟨g₀, hg₀out, hg₀⟩ := hmem
  obtain ⟨et, eh⟩ := Prod.mk.inj hg₀
  have hg₀p : g₀ ∈ Γ.segmentsThrough p := by
    rw [PlaneWeb.mem_segmentsThrough, ← et, ← eh]
    exact PlaneWeb.mem_segmentsThrough.1 hg
  rw [hall] at hg₀p
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg₀p
  rcases hg₀p with rfl | rfl
  · exact hge (Γ'.eq_of_ends (by rw [et, eh, ht, hh]))
  · obtain ⟨-, hfin⟩ := Finset.mem_filter.1 hf
    exact hg₀out.elim (· hfin.1) (· hfin.2)

/-- Over the end of an inner segment the collars have upright edges in the piece. -/
theorem exists_collar_upright {p : ℝ × ℝ} (hp : p ∈ U) {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty) :
    (∃ t, IsLocal U W t ∧ (p, (0 : ℝ)) ∈ range (W.vertex t) ∧ (p, ε) ∈ range (W.vertex t)) ∧
      ∃ t, IsLocal U W t ∧ (p, 1 - ε') ∈ range (W.vertex t) ∧ (p, (1 : ℝ)) ∈ range (W.vertex t) := by
  classical
  have key : ∀ (a b : ℝ × ℝ), a ∈ U → b ∈ U → ∀ {z z' : ℝ} {t : Fin W.numTriangles} {j : Fin 4}
      {r : Fin 3}, (∀ k, W.vertex t (k + r) = collarFan a b z z' j k) → IsLocal U W t := by
    intro a b ha hb z z' t j r hr i
    rw [← sub_add_cancel i r, hr]
    exact h.walls.1.segment_subset ha hb (collarFan_mem_segment a b z z' j _)
  constructor
  · obtain ⟨f, hf⟩ := hin
    obtain ⟨hfp, hft, hfh⟩ := Finset.mem_filter.1 hf
    obtain ⟨fan, hfan, -⟩ := h.lower
    rcases PlaneWeb.mem_segmentsThrough.1 hfp with hp' | hp'
    · obtain ⟨-, r, hr⟩ := hfan f 1
      exact ⟨_, key _ _ hfh hft hr, ⟨0 + r, (hr 0).trans (by simp [collarFan, hp'])⟩,
        ⟨1 + r, (hr 1).trans (by simp [collarFan, hp'])⟩⟩
    · obtain ⟨-, r, hr⟩ := hfan f 3
      exact ⟨_, key _ _ hfh hft hr, ⟨1 + r, (hr 1).trans (by simp [collarFan, hp'])⟩,
        ⟨0 + r, (hr 0).trans (by simp [collarFan, hp'])⟩⟩
  · obtain ⟨f, hf⟩ := h.innerTop_nonempty hp he hout hin
    obtain ⟨hfp, hft, hfh⟩ := Finset.mem_filter.1 hf
    obtain ⟨fan, hfan, -⟩ := h.upper
    rcases PlaneWeb.mem_segmentsThrough.1 hfp with hp' | hp'
    · obtain ⟨-, r, hr⟩ := hfan f 3
      exact ⟨_, key _ _ hft hfh hr, ⟨0 + r, (hr 0).trans (by simp [collarFan, hp'])⟩,
        ⟨1 + r, (hr 1).trans (by simp [collarFan, hp'])⟩⟩
    · obtain ⟨-, r, hr⟩ := hfan f 1
      exact ⟨_, key _ _ hft hfh hr, ⟨1 + r, (hr 1).trans (by simp [collarFan, hp'])⟩,
        ⟨0 + r, (hr 0).trans (by simp [collarFan, hp'])⟩⟩

/-- An upright edge of the piece over the end of an inner segment is one of a collar or a step. -/
theorem upright_cases {p : ℝ × ℝ} (hp : p ∈ U) {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty) {t : Fin W.numTriangles} (ht : IsLocal U W t) {i j : Fin 3}
    (hi : (W.vertex t i).1 = p) (hj : (W.vertex t j).1 = p)
    (hij : (W.vertex t i).2 < (W.vertex t j).2) :
    ((W.vertex t i).2 = 0 ∧ (W.vertex t j).2 = ε) ∨
      ((W.vertex t i).2 = 1 - ε' ∧ (W.vertex t j).2 = 1) ∨
      ((W.vertex t i).2, (W.vertex t j).2) ∈ pieceSteps (localPieces U W) ε ε' p := by
  obtain ⟨⟨t₀, -, ⟨a, ha⟩, b, hb⟩, t₁, -, ⟨c, hc⟩, d, hd⟩ := h.exists_collar_upright hp he hout hin
  have hslab : ∀ m, (W.vertex t m).2 ∈ Icc (0 : ℝ) 1 := fun m =>
    W.mem_slab _ (Finset.mem_image.2 ⟨(t, m), Finset.mem_univ _, rfl⟩)
  by_cases hlow : (W.vertex t i).2 < ε
  · refine Or.inl ?_
    obtain ⟨e₁, e₂⟩ := upright_eq_of_overlap hi hj hij (u := t₀) (k := a) (l := b)
      (by rw [ha]) (by rw [hb]) (by rw [ha, hb]; exact h.pos) (by rw [hb]; exact hlow)
      (by rw [ha]; exact (hslab i).1.trans_lt hij)
    exact ⟨by rw [← e₁, ha], by rw [← e₂, hb]⟩
  by_cases hhigh : 1 - ε' < (W.vertex t j).2
  · refine Or.inr (Or.inl ?_)
    obtain ⟨e₁, e₂⟩ := upright_eq_of_overlap hi hj hij (u := t₁) (k := c) (l := d)
      (by rw [hc]) (by rw [hd]) (by rw [hc, hd]; linarith [h.posTop])
      (by rw [hd]; exact hij.trans_le (hslab j).2) (by rw [hc]; exact hhigh)
    exact ⟨by rw [← e₁, hc], by rw [← e₂, hd]⟩
  exact Or.inr (Or.inr (mem_pieceSteps_iff.2 ⟨not_lt.1 hlow, hij, not_lt.1 hhigh, t, ht,
    ⟨i, Prod.ext hi rfl⟩, ⟨j, Prod.ext hj rfl⟩⟩))

/-- Over an end that is none of an inner segment the piece has no steps. -/
theorem pieceSteps_eq_empty {p : ℝ × ℝ} {e : Fin Γ.numEdges}
    (hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e)) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hnone : p ∈ U → innerAt U Γ p = ∅) : pieceSteps (localPieces U W) ε ε' p = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
  obtain ⟨-, -, -, t, ht, ⟨i, hi⟩, -⟩ := mem_pieceSteps_iff.1 hz
  have hpU : p ∈ U := by simpa [hi] using ht i
  exact h.fst_ne_of_isLocal hpU (mem_iUnion.2 ⟨e, hpe⟩) (h.isArcEnd.notMem_interior hout hpe)
    (hnone hpU) ht i (by rw [hi])

/-- **The steps of the rim follow each other without gap** over every end of a segment that leaves
the set. -/
theorem rimSteps_isChain {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : e ∈ Γ.segmentsThrough p)
    (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U) :
    IsStepChain ε (1 - ε') (rimSteps (localPieces U W) ε ε' p) := by
  classical
  have hfin : (pieceSteps (localPieces U W) ε ε' p).Finite := by
    refine (Set.finite_range fun x : Fin W.numTriangles × Fin 3 × Fin 3 =>
      ((W.vertex x.1 x.2.1).2, (W.vertex x.1 x.2.2).2)).subset fun z hz => ?_
    obtain ⟨-, -, -, t, -, ⟨i, hi⟩, j, hj⟩ := mem_pieceSteps_iff.1 hz
    exact ⟨(t, i, j), by simp [hi, hj]⟩
  have hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    rcases PlaneWeb.mem_segmentsThrough.1 he with h' | h' <;> rw [← h']
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  by_cases hP : pieceSteps (localPieces U W) ε ε' p = ∅
  · have e' : rimSteps (localPieces U W) ε ε' p = {(ε, 1 - ε')} := by
      simp [rimSteps, hP]
    rw [e']
    refine ⟨Set.finite_singleton _, ?_, fun x hx => ⟨_, rfl, hx⟩, ?_⟩
    · rintro z rfl; exact ⟨le_rfl, h.room, le_rfl⟩
    · rintro z rfl w rfl _ _; rfl
  have e' : rimSteps (localPieces U W) ε ε' p = pieceSteps (localPieces U W) ε ε' p := by
    simp [rimSteps, hP]
  have hin : p ∈ U ∧ (innerAt U Γ p).Nonempty := by
    by_contra hno
    exact hP (h.pieceSteps_eq_empty hpe hout fun hp =>
      Finset.not_nonempty_iff_eq_empty.1 fun hne => hno ⟨hp, hne⟩)
  rw [e']
  refine ⟨hfin, fun z hz => ?_, fun x hx => ?_, fun z hz w hw h₁ h₂ => ?_⟩
  · obtain ⟨a, b, c, -⟩ := mem_pieceSteps_iff.1 hz
    exact ⟨a, b, c⟩
  · have hclosed : IsClosed (⋃ z ∈ pieceSteps (localPieces U W) ε ε' p, Icc z.1 z.2) :=
      hfin.isClosed_biUnion fun _ _ => isClosed_Icc
    have hsub : Ioo ε (1 - ε') ⊆ ⋃ z ∈ pieceSteps (localPieces U W) ε ε' p, Icc z.1 z.2 := by
      intro y hy
      obtain ⟨t, i, j, ht, hi, hj, hij, hy'⟩ := h.exists_local_upright hin.1 he hout hin.2 (z := y)
        ⟨by linarith [h.pos, hy.1], by linarith [h.posTop, hy.2]⟩
      rcases h.upright_cases hin.1 he hout hin.2 ht hi hj hij with ⟨-, e₂⟩ | ⟨e₁, -⟩ | hz
      · linarith [hy.1, hy'.2]
      · linarith [hy.2, hy'.1]
      · exact mem_biUnion hz hy'
    have := closure_minimal hsub hclosed
    rw [closure_Ioo h.room.ne] at this
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (this hx)
    exact ⟨z, hz, hxz⟩
  · obtain ⟨-, hz₂, -, t, -, ⟨i, hi⟩, j, hj⟩ := mem_pieceSteps_iff.1 hz
    obtain ⟨-, hw₂, -, u, -, ⟨k, hk⟩, l, hl⟩ := mem_pieceSteps_iff.1 hw
    obtain ⟨e₁, e₂⟩ := upright_eq_of_overlap (t := t) (i := i) (j := j) (u := u) (k := k) (l := l)
      (by rw [hi]) (by rw [hj]) (by rw [hi, hj]; exact hz₂) (by rw [hk]) (by rw [hl])
      (by rw [hk, hl]; exact hw₂) (by rw [hi, hl]; exact h₁) (by rw [hk, hj]; exact h₂)
    rw [hk, hi] at e₁
    rw [hl, hj] at e₂
    exact Prod.ext (congrArg Prod.snd e₁).symm (congrArg Prod.snd e₂).symm

/-- Over the end of an inner segment every step is an edge of the piece. -/
theorem exists_local_of_step {p : ℝ × ℝ} (hp : p ∈ U) {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty) {z : ℝ × ℝ}
    (hz : z ∈ rimSteps (localPieces U W) ε ε' p) :
    ∃ t, IsLocal U W t ∧ (p, z.1) ∈ range (W.vertex t) ∧ (p, z.2) ∈ range (W.vertex t) := by
  rcases hz with hz | ⟨-, hP⟩
  · exact (mem_pieceSteps_iff.1 hz).2.2.2
  exfalso
  obtain ⟨t, i, j, ht, hi, hj, hij, hy⟩ := h.exists_local_upright hp he hout hin
    (z := (ε + (1 - ε')) / 2) ⟨by linarith [h.pos, h.room], by linarith [h.posTop, h.room]⟩
  rcases h.upright_cases hp he hout hin ht hi hj hij with ⟨-, e₂⟩ | ⟨e₁, -⟩ | hmem
  · linarith [hy.2, h.room]
  · linarith [hy.1, h.room]
  · exact Set.eq_empty_iff_forall_notMem.1 hP _ hmem

end WallFrame

end FloerLinks.TangleMaps

end
