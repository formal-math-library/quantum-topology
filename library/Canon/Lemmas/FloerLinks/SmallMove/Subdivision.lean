/-
Drawn diagrams with plain segments cut into pieces.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeMatch
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Cutting the segments of a drawn diagram

A diagram `D'` is a subdivision of a diagram `D` when each of its segments is a piece of one of
`D`, running the same way, both ends of every segment of `D` being ends of pieces, and the two
segments of every crossing are kept.  The pieces of a segment follow each other from its tail to
its head, so the two diagrams have one code.

## Main definitions

* `FloerLinks.IsSegmentSubdivision`: such a pair of diagrams, the crossings matched.
* `FloerLinks.IsSegmentSubdivision.codeMatch`: they have one code.
-/

open GlFoam Set Relation
open AffineMap (lineMap lineMap_injective lineMap_apply_zero lineMap_apply_one
  lineMap_apply_module')

noncomputable section

namespace FloerLinks

variable {D D' : DrawnDiagram}

/-- Each segment of `D'` is a piece of the segment `p` gives, running the same way; both ends of
every segment are ends of its pieces, and the segments of the crossing `c` are those of the
crossing `σ c`. -/
structure IsSegmentSubdivision (D D' : DrawnDiagram) (p : Fin D'.numEdges → Fin D.numEdges)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) : Prop where
  /-- A piece starts on its segment. -/
  tail_mem : ∀ e, D'.tail e ∈ segment ℝ (D.tail (p e)) (D.head (p e))
  /-- A piece ends on its segment. -/
  head_mem : ∀ e, D'.head e ∈ segment ℝ (D.tail (p e)) (D.head (p e))
  /-- A piece runs along its segment. -/
  forward : ∀ e, ∃ t : ℝ, 0 < t ∧ D'.head e - D'.tail e = t • (D.head (p e) - D.tail (p e))
  /-- A piece starts at the tail of every segment. -/
  exists_first : ∀ a, ∃ e, p e = a ∧ D'.tail e = D.tail a
  /-- A piece ends at the head of every segment. -/
  exists_last : ∀ a, ∃ e, p e = a ∧ D'.head e = D.head a
  /-- The over segment of a crossing is kept. -/
  over : ∀ c, p (D'.overEdge (σ c)) = D.overEdge c ∧
    D'.tail (D'.overEdge (σ c)) = D.tail (D.overEdge c) ∧
    D'.head (D'.overEdge (σ c)) = D.head (D.overEdge c)
  /-- The under segment of a crossing is kept. -/
  under : ∀ c, p (D'.underEdge (σ c)) = D.underEdge c ∧
    D'.tail (D'.underEdge (σ c)) = D.tail (D.underEdge c) ∧
    D'.head (D'.underEdge (σ c)) = D.head (D.underEdge c)

/-- Segments with one start are equal. -/
theorem tail_injective (D : DrawnDiagram) : Function.Injective D.tail := fun a b h => by
  obtain ⟨z, hz, -⟩ := D.existsUnique_prev a
  exact (D.existsUnique_next z).unique hz.symm (h.symm.trans hz.symm)

/-- Two segments of which one is in no crossing meet at most in common ends. -/
theorem meet_of_isPlain (D : DrawnDiagram) {a b : Fin D.numEdges} (hne : a ≠ b)
    (ha : D.IsPlain a) :
    segment ℝ (D.tail a) (D.head a) ∩ segment ℝ (D.tail b) (D.head b) ⊆
      ({D.tail a, D.head a} : Set (ℝ × ℝ)) ∩ {D.tail b, D.head b} :=
  D.meet a b hne fun c => ⟨fun h => (ha c).1 h.1, fun h => (ha c).2 h.2⟩

/-- A walk through given segments is a walk. -/
theorem follows_of_walk {P : Fin D.numEdges → Prop} {a b : Fin D.numEdges}
    (hw : ReflTransGen (fun x y => P y ∧ D.Follows x y) a b) : ReflTransGen D.Follows a b := by
  induction hw with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail hxy.2

namespace IsSegmentSubdivision

variable {p : Fin D'.numEdges → Fin D.numEdges}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (h : IsSegmentSubdivision D D' p σ)

include h

/-- The parameters of the ends of a piece along its segment. -/
theorem exists_params (e : Fin D'.numEdges) : ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
    D'.tail e = lineMap (D.tail (p e)) (D.head (p e)) s ∧
    D'.head e = lineMap (D.tail (p e)) (D.head (p e)) t := by
  have hs := h.tail_mem e
  have ht := h.head_mem e
  rw [segment_eq_image_lineMap] at hs ht
  obtain ⟨s, hs, es⟩ := hs
  obtain ⟨t, ht, et⟩ := ht
  obtain ⟨r, hr, hd⟩ := h.forward e
  refine ⟨s, t, hs.1, ?_, ht.2, es.symm, et.symm⟩
  have hne : D.head (p e) - D.tail (p e) ≠ 0 := sub_ne_zero.2 (D.tail_ne_head _).symm
  have he : (t - s) • (D.head (p e) - D.tail (p e)) = r • (D.head (p e) - D.tail (p e)) := by
    rw [← hd, ← et, ← es, lineMap_apply_module', lineMap_apply_module']
    module
  exact sub_pos.1 (hr.trans_eq (smul_left_injective ℝ hne he).symm)

/-- A piece lies on its segment. -/
theorem segment_subset (e : Fin D'.numEdges) : segment ℝ (D'.tail e) (D'.head e) ⊆
    segment ℝ (D.tail (p e)) (D.head (p e)) :=
  (convex_segment _ _).segment_subset (h.tail_mem e) (h.head_mem e)

/-- A piece at a whole segment is the only one of it. -/
theorem eq_of_whole {e f : Fin D'.numEdges} (hp : p f = p e)
    (ht : D'.tail e = D.tail (p e)) (hh : D'.head e = D.head (p e)) : f = e := by
  obtain ⟨s, t, hs, hst, ht1, es, et⟩ := h.exists_params f
  rw [hp] at es et
  by_contra hne
  have hseg : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → lineMap (D.tail (p e)) (D.head (p e)) u ∈
      segment ℝ (D'.tail e) (D'.head e) := fun u h0 h1 => by
    rw [ht, hh, segment_eq_image_lineMap]
    exact ⟨u, ⟨h0, h1⟩, rfl⟩
  have hm : lineMap (D.tail (p e)) (D.head (p e)) ((s + t) / 2) ∈
      segment ℝ (D'.tail f) (D'.head f) := by
    rw [es, et, segment_eq_image_lineMap]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [lineMap_apply_module']
    module
  have hcross : ∀ c, ¬(D'.overEdge c = f ∧ D'.underEdge c = e) ∧
      ¬(D'.overEdge c = e ∧ D'.underEdge c = f) := by
    intro c
    obtain ⟨c, rfl⟩ := σ.surjective c
    have hne' : D.overEdge c ≠ D.underEdge c := fun hc =>
      Sum.inl_ne_inr (D.crossing_injective (a₁ := .inl c) (a₂ := .inr c) hc)
    constructor <;> rintro ⟨h1, h2⟩ <;> refine hne' ?_ <;>
      rw [← (h.over c).1, ← (h.under c).1, h1, h2, hp]
  obtain ⟨h1, -⟩ := D'.meet f e hne hcross
    ⟨hm, hseg _ (div_nonneg (add_nonneg hs (hs.trans hst.le)) zero_le_two) (by linarith)⟩
  have hinj := lineMap_injective ℝ (D.tail_ne_head (p e))
  rcases h1 with h1 | h1
  · rw [es] at h1
    linarith [hinj h1]
  · rw [Set.mem_singleton_iff, et] at h1
    linarith [hinj h1]

/-- A piece is plain when its segment is. -/
theorem isPlain_iff (e : Fin D'.numEdges) : D'.IsPlain e ↔ D.IsPlain (p e) := by
  constructor
  · intro he c
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := h.over c
      exact (he (σ c)).1 (h.eq_of_whole (hc.symm.trans h1.symm) (h2.trans (by rw [h1]))
        (h3.trans (by rw [h1]))).symm
    · obtain ⟨h1, h2, h3⟩ := h.under c
      exact (he (σ c)).2 (h.eq_of_whole (hc.symm.trans h1.symm) (h2.trans (by rw [h1]))
        (h3.trans (by rw [h1]))).symm
  · intro he c
    obtain ⟨c, rfl⟩ := σ.surjective c
    exact ⟨fun hc => (he c).1 ((h.over c).1.symm.trans (congrArg p hc)),
      fun hc => (he c).2 ((h.under c).1.symm.trans (congrArg p hc))⟩

/-- A segment in a crossing is not cut. -/
theorem whole_of_not_isPlain {e : Fin D'.numEdges} (he : ¬ D.IsPlain (p e)) :
    D'.tail e = D.tail (p e) ∧ D'.head e = D.head (p e) := by
  simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at he
  obtain ⟨c, hc | hc⟩ := he
  · obtain ⟨h1, h2, h3⟩ := h.over c
    rw [h.eq_of_whole (e := D'.overEdge (σ c)) (hc.symm.trans h1.symm)
      (h2.trans (by rw [h1])) (h3.trans (by rw [h1])), h1]
    exact ⟨h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := h.under c
    rw [h.eq_of_whole (e := D'.underEdge (σ c)) (hc.symm.trans h1.symm)
      (h2.trans (by rw [h1])) (h3.trans (by rw [h1])), h1]
    exact ⟨h2, h3⟩

/-- The piece after a piece is one of the same segment, or the first of the following one. -/
theorem follows_cases {e f : Fin D'.numEdges} (hf : D'.Follows e f) :
    (p f = p e ∧ D'.head e ≠ D.head (p e)) ∨
      (D.Follows (p e) (p f) ∧ D'.head e = D.head (p e) ∧ D'.tail f = D.tail (p f)) := by
  have hf' : D'.tail f = D'.head e := hf
  by_cases hlast : D'.head e = D.head (p e)
  · obtain ⟨b, hb, -⟩ := D.existsUnique_next (p e)
    obtain ⟨g, hg, hg'⟩ := h.exists_first b
    obtain rfl : f = g := tail_injective D' (hf'.trans (hlast.trans (hb.symm.trans hg'.symm)))
    subst hg
    exact .inr ⟨hb, hlast, hg'⟩
  · refine .inl ⟨?_, hlast⟩
    have hp : D.IsPlain (p e) := by
      by_contra hp
      exact hlast (h.whole_of_not_isPlain hp).2
    by_contra hne
    obtain ⟨h1, -⟩ := meet_of_isPlain D (Ne.symm hne) hp ⟨h.head_mem e, hf' ▸ h.tail_mem f⟩
    rcases h1 with h1 | h1
    · obtain ⟨s, t, hs, hst, -, -, et⟩ := h.exists_params e
      have ht0 : t = 0 := lineMap_injective ℝ (D.tail_ne_head (p e))
        (et.symm.trans (h1.trans (lineMap_apply_zero _ _).symm))
      exact hs.not_gt (hst.trans_le ht0.le)
    · exact hlast h1

/-- A piece after which another follows on the same segment. -/
theorem exists_follows_of_ne {e : Fin D'.numEdges} (hne : D'.head e ≠ D.head (p e)) :
    ∃ f, p f = p e ∧ D'.Follows e f := by
  obtain ⟨f, hf, -⟩ := D'.existsUnique_next e
  rcases h.follows_cases hf with ⟨hp, -⟩ | ⟨-, hl, -⟩
  · exact ⟨f, hp, hf⟩
  · exact absurd hl hne

/-- From a piece the pieces after it on its segment lead to the last one. -/
theorem exists_walk_to_last (e : Fin D'.numEdges) :
    ∃ l, p l = p e ∧ D'.head l = D.head (p e) ∧
      ReflTransGen (fun x y => p y = p e ∧ D'.Follows x y) e l := by
  classical
  suffices key : ∀ (k : ℕ) (f : Fin D'.numEdges) (s : ℝ), p f = p e →
      D'.tail f = lineMap (D.tail (p e)) (D.head (p e)) s →
      (Finset.univ.filter fun g => p g = p e ∧ ∃ r, s < r ∧
        D'.tail g = lineMap (D.tail (p e)) (D.head (p e)) r).card ≤ k →
      ∃ l, p l = p e ∧ D'.head l = D.head (p e) ∧
        ReflTransGen (fun x y => p y = p e ∧ D'.Follows x y) f l by
    obtain ⟨s, -, -, -, -, es, -⟩ := h.exists_params e
    exact key _ e s rfl es le_rfl
  intro k
  induction k with
  | zero =>
    intro f s hpf es hk
    by_cases hlast : D'.head f = D.head (p e)
    · exact ⟨f, hpf, hlast, .refl⟩
    · obtain ⟨g, hg, hfg⟩ := h.exists_follows_of_ne (hpf.symm ▸ hlast)
      obtain ⟨s', t', -, hst, -, es', et'⟩ := h.exists_params f
      rw [hpf] at es' et'
      obtain rfl : s = s' := lineMap_injective ℝ (D.tail_ne_head (p e)) (es.symm.trans es')
      refine absurd ((Finset.card_pos.2 ⟨g, ?_⟩).trans_le hk) (lt_irrefl 0)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hg.trans hpf, t', hst,
        (show D'.tail g = D'.head f from hfg).trans et'⟩
  | succ k ih =>
    intro f s hpf es hk
    by_cases hlast : D'.head f = D.head (p e)
    · exact ⟨f, hpf, hlast, .refl⟩
    · obtain ⟨g, hg, hfg⟩ := h.exists_follows_of_ne (hpf.symm ▸ hlast)
      obtain ⟨s', t', -, hst, -, es', et'⟩ := h.exists_params f
      rw [hpf] at es' et'
      obtain rfl : s = s' := lineMap_injective ℝ (D.tail_ne_head (p e)) (es.symm.trans es')
      have eg : D'.tail g = lineMap (D.tail (p e)) (D.head (p e)) t' :=
        (show D'.tail g = D'.head f from hfg).trans et'
      obtain ⟨l, hl, hl', hw⟩ := ih g t' (hg.trans hpf) eg (by
        refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card
          (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨g, ?_, ?_⟩)) hk)
        · intro x hx
          obtain ⟨hx1, r, hr, hx2⟩ := (Finset.mem_filter.1 hx).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx1, r, hst.trans hr, hx2⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hg.trans hpf, t', hst, eg⟩
        · intro hx
          obtain ⟨-, r, hr, hx2⟩ := (Finset.mem_filter.1 hx).2
          exact hr.ne (lineMap_injective ℝ (D.tail_ne_head (p e)) (eg.symm.trans hx2)))
      exact ⟨l, hl, hl', hw.head ⟨hg.trans hpf, hfg⟩⟩

/-- The pieces of a segment follow each other from the first one. -/
theorem walk_from_first {a : Fin D.numEdges} {e f : Fin D'.numEdges}
    (het : D'.tail e = D.tail a) (hf : p f = a) :
    ReflTransGen (fun x y => p y = a ∧ D'.Follows x y) e f := by
  classical
  suffices key : ∀ (k : ℕ) (g : Fin D'.numEdges) (s : ℝ), p g = a →
      D'.tail g = lineMap (D.tail a) (D.head a) s →
      (Finset.univ.filter fun x => p x = a ∧ ∃ r, r < s ∧
        D'.tail x = lineMap (D.tail a) (D.head a) r).card ≤ k →
      ReflTransGen (fun x y => p y = a ∧ D'.Follows x y) e g by
    obtain ⟨s, -, -, -, -, es, -⟩ := h.exists_params f
    exact key _ f s hf (hf ▸ es) le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g s hg es hk
    by_cases hfirst : D'.tail g = D.tail a
    · rw [tail_injective D' (hfirst.trans het.symm)]
    · obtain ⟨z, hz, -⟩ := D'.existsUnique_prev g
      rcases h.follows_cases (e := z) (f := g) hz.symm with ⟨hp, -⟩ | ⟨-, -, ht⟩
      · have hz' : p z = a := hp.symm.trans hg
        obtain ⟨s', t', -, hst, -, es', et'⟩ := h.exists_params z
        rw [hz'] at es' et'
        obtain rfl : s = t' := lineMap_injective ℝ (D.tail_ne_head a)
          (es.symm.trans ((hz.symm.trans et')))
        have hlt : (Finset.univ.filter fun x => p x = a ∧ ∃ r, r < s' ∧
            D'.tail x = lineMap (D.tail a) (D.head a) r).card < k := by
          refine lt_of_lt_of_le (Finset.card_lt_card
            (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨z, ?_, ?_⟩)) hk
          · intro x hx
            obtain ⟨hx1, r, hr, hx2⟩ := (Finset.mem_filter.1 hx).2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx1, r, hr.trans hst, hx2⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz', s', hst, es'⟩
          · intro hx
            obtain ⟨-, r, hr, hx2⟩ := (Finset.mem_filter.1 hx).2
            exact hr.ne (lineMap_injective ℝ (D.tail_ne_head a) (hx2.symm.trans es'))
        exact (ih _ hlt z s' hz' es' le_rfl).tail ⟨hg, hz.symm⟩
      · exact absurd (hg ▸ ht) hfirst

/-- The over and the under segment of a crossing are the strands from the same sides. -/
theorem positive_iff (c : Fin D.numCrossings) : D'.IsPositive (σ c) ↔ D.IsPositive c := by
  obtain ⟨-, h1, h2⟩ := h.over c
  obtain ⟨-, h3, h4⟩ := h.under c
  simp only [DrawnDiagram.IsPositive, h1, h2, h3, h4]

/-- The strand of a crossing is kept. -/
theorem parent_strand (x : Fin D.numCrossings × Bool) :
    p (D'.strand (Prod.map σ id x)) = D.strand x ∧
      D'.tail (D'.strand (Prod.map σ id x)) = D.tail (D.strand x) ∧
      D'.head (D'.strand (Prod.map σ id x)) = D.head (D.strand x) := by
  classical
  obtain ⟨c, b⟩ := x
  have hpos := h.positive_iff c
  cases b <;> simp only [Prod.map, id, DrawnDiagram.strand, DrawnDiagram.leftStrand,
    DrawnDiagram.rightStrand, cond_true, cond_false, hpos] <;> split_ifs <;>
      first | exact h.over c | exact h.under c

/-- Arcs arrive at kept crossings. -/
theorem arcTo (x : Fin D.numCrossings × Bool) :
    D'.ArcTo (D'.strand (Prod.map σ id x)) (D'.strand (Prod.map σ id (D.arcEnd x))) := by
  obtain ⟨hy, a, ha, hw⟩ := (D.arcTo_iff x _).2 rfl
  obtain ⟨px, tx, hx⟩ := h.parent_strand x
  obtain ⟨py, ty, -⟩ := h.parent_strand (D.arcEnd x)
  refine ⟨D'.not_isPlain_strand _, ?_⟩
  obtain ⟨f₀, hf₀, hf₀'⟩ := h.exists_first a
  have hstart : D'.Follows (D'.strand (Prod.map σ id x)) f₀ := by
    show D'.tail f₀ = D'.head _
    rw [hf₀', hx]
    exact ha
  refine ⟨f₀, hstart, ?_⟩
  suffices key : ∀ b, ReflTransGen (fun u v => D.IsPlain u ∧ D.Follows u v) a b → ∀ g, p g = b →
      D'.tail g = D.tail b →
      ReflTransGen (fun u v => D'.IsPlain u ∧ D'.Follows u v) f₀ g from key _ hw _ py ty
  intro b hb
  induction hb with
  | refl =>
    intro g hg hg'
    rw [tail_injective D' (hg'.trans hf₀'.symm)]
  | @tail u v _ huv ih =>
    intro g hg hg'
    obtain ⟨g₀, hg₀, hg₀'⟩ := h.exists_first u
    obtain ⟨l, hl, hl', hwalk⟩ := h.exists_walk_to_last g₀
    have hplain : ∀ z, p z = u → D'.IsPlain z := fun z hz => (h.isPlain_iff z).2 (hz ▸ huv.1)
    have hmid : ∀ z, ReflTransGen (fun s t => p t = p g₀ ∧ D'.Follows s t) g₀ z → p z = u ∧
        ReflTransGen (fun s t => D'.IsPlain s ∧ D'.Follows s t) g₀ z := fun z hz => by
      induction hz with
      | refl => exact ⟨hg₀, .refl⟩
      | @tail s t _ hst ih' => exact ⟨hst.1.trans hg₀, ih'.2.tail ⟨hplain s ih'.1, hst.2⟩⟩
    refine ((ih g₀ hg₀ hg₀').trans (hmid l hwalk).2).tail ⟨hplain l (hl.trans hg₀), ?_⟩
    show D'.tail g = D'.head l
    rw [hg', hl', hg₀]
    exact huv.2

/-- Walking along `D` is walking along `D'` between first pieces. -/
theorem reflTransGen_lift {a b : Fin D.numEdges} {e f : Fin D'.numEdges}
    (hw : ReflTransGen D.Follows a b) (het : D'.tail e = D.tail a)
    (hf : p f = b) : ReflTransGen D'.Follows e f := by
  induction hw generalizing f with
  | refl => exact follows_of_walk (h.walk_from_first het hf)
  | @tail u v _ huv ih =>
    obtain ⟨g₀, hg₀, hg₀'⟩ := h.exists_first v
    obtain ⟨l, hl, hl'⟩ := h.exists_last u
    have hstep : D'.Follows l g₀ := by
      show D'.tail g₀ = D'.head l
      rw [hg₀', hl']
      exact huv
    exact ((ih hl).tail hstep).trans
      (follows_of_walk (h.walk_from_first hg₀' hf))

/-- Walking along `D'` is walking along `D`. -/
theorem reflTransGen_parent {e f : Fin D'.numEdges} (hw : ReflTransGen D'.Follows e f) :
    ReflTransGen D.Follows (p e) (p f) := by
  induction hw with
  | refl => exact .refl
  | tail _ hst ih =>
    rcases h.follows_cases hst with ⟨hp, -⟩ | ⟨hp, -, -⟩
    · rw [hp]; exact ih
    · exact ih.tail hp

/-- The pieces of a component without crossings form one. -/
theorem preimage_mem_plainComponents {S : Set (Fin D.numEdges)}
    (hS : S ∈ D.plainComponents) : p ⁻¹' S ∈ D'.plainComponents := by
  obtain ⟨a, rfl, hpl⟩ := hS
  obtain ⟨e, he, het⟩ := h.exists_first a
  refine ⟨e, ?_, fun f hf => (h.isPlain_iff f).2 (hpl _ hf)⟩
  ext f
  exact ⟨fun hf => h.reflTransGen_lift hf het rfl,
    fun hf => by
      show ReflTransGen D.Follows a (p f)
      exact he ▸ h.reflTransGen_parent hf⟩

/-- The components without crossings correspond. -/
def loopEquiv : D.PlainLoop ≃ D'.PlainLoop :=
  Equiv.ofBijective (fun S => ⟨p ⁻¹' S.1, h.preimage_mem_plainComponents S.2⟩) <| by
    constructor
    · intro S T hST
      obtain ⟨e, he, -⟩ := h.exists_first (D.loopBase S)
      have hS : D.loopBase S ∈ S.1 := (D.mem_loop_iff S _).2 ⟨0, rfl⟩
      refine D.loop_ext hS ?_
      have h1 : e ∈ p ⁻¹' S.1 := by rw [Set.mem_preimage, he]; exact hS
      have h2 : e ∈ p ⁻¹' T.1 := (Set.ext_iff.1 (congrArg Subtype.val hST) e).1 h1
      exact he ▸ h2
    · intro T
      obtain ⟨f, hT, hpl⟩ := T.2
      have hmem : ∀ a, ReflTransGen D.Follows (p f) a → D.IsPlain a := fun a ha => by
        obtain ⟨l, hl, hl', hwalk⟩ := h.exists_walk_to_last f
        have hback : ∀ b, ReflTransGen D.Follows (p f) b → ∀ g, p g = b → D'.head g = D.head b →
            ReflTransGen D'.Follows f g := by
          intro b hb
          induction hb with
          | refl =>
            intro g _ hg'
            rw [D'.head_injective (hg'.trans hl'.symm)]
            exact follows_of_walk hwalk
          | @tail u v _ huv ih =>
            intro g hg _
            obtain ⟨g₀, hg₀, hg₀'⟩ := h.exists_first v
            obtain ⟨g₁, hg₁, hg₁'⟩ := h.exists_last u
            have hstep : D'.Follows g₁ g₀ := by
              show D'.tail g₀ = D'.head g₁
              rw [hg₀', hg₁']
              exact huv
            exact ((ih g₁ hg₁ hg₁').tail hstep).trans
              (follows_of_walk (h.walk_from_first hg₀' hg))
        obtain ⟨g, hg, hg'⟩ := h.exists_last a
        have hgT : g ∈ T.1 := by rw [hT]; exact hback a ha g hg hg'
        exact hg ▸ (h.isPlain_iff g).1 (hpl g hgT)
      refine ⟨⟨_, p f, rfl, hmem⟩, D'.loop_ext (e := f) ?_ ?_⟩
      · show ReflTransGen D.Follows (p f) (p f)
        exact .refl
      · rw [hT]
        exact ReflTransGen.refl

/-- A diagram and its subdivision have one code. -/
def codeMatch : DrawnDiagram.CodeMatch D D' where
  crossing := σ
  positive_iff := h.positive_iff
  arcEnd_map x := (D'.strand_injective ((D'.arcTo_iff _ _).1 (h.arcTo x))).symm
  loop := h.loopEquiv

end IsSegmentSubdivision

end FloerLinks
