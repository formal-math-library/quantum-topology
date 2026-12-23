/-
Diagrams drawn by closed integer polygons with symmetric crossings.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FloerLinks.Reidemeister.LatticePicture

/-!
# Pictures by boxes

Polygonal turns with integer nodes, closing up by a permutation of the turns, form a drawn
diagram when, for each two pieces, a linear form parts their hulls.  The pieces are the segments
and the quadrilaterals of the crossings, and the two segments of a crossing have one middle.
Boxes that lie apart or touch at a corner are parted by such forms, whatever the directions of the
crossings are.

## Main definitions and results

* `FloerLinks.Sweep.HullsMeet`: hulls that meet at most in one common corner.
* `FloerLinks.Sweep.IsBoxPicture`: the criterion.
* `FloerLinks.Sweep.IsBoxPicture.diagram`: the drawn diagram.
* `FloerLinks.Sweep.IsBoxPicture.crossingsApart`: its crossings are apart.
-/

open GlFoam GlFoam.Witness Set

noncomputable section

namespace FloerLinks.Sweep

/-- The value of an integral linear form. -/
def formVal (t w : ℤ × ℤ) : ℤ := t.1 * w.1 + t.2 * w.2

/-- A form parts the two hulls strictly, or strictly except at one common corner. -/
def HullsMeet (K K' : List (ℤ × ℤ)) : Prop :=
  ∃ t : ℤ × ℤ, (∀ w ∈ K, ∀ w' ∈ K', formVal t w < formVal t w') ∨
    ∃ z ∈ K, z ∈ K' ∧ (∀ w ∈ K, w ≠ z → formVal t w < formVal t z) ∧
      ∀ w' ∈ K', formVal t z ≤ formVal t w'

/-- Points with smaller abscissae. -/
theorem hullsMeet_of_fst {K K' : List (ℤ × ℤ)} (h : ∀ w ∈ K, ∀ w' ∈ K', w.1 < w'.1) :
    HullsMeet K K' :=
  ⟨(1, 0), .inl fun w hw w' hw' => by simpa [formVal] using h w hw w' hw'⟩

/-- Points with smaller ordinates. -/
theorem hullsMeet_of_snd {K K' : List (ℤ × ℤ)} (h : ∀ w ∈ K, ∀ w' ∈ K', w.2 < w'.2) :
    HullsMeet K K' :=
  ⟨(0, 1), .inl fun w hw w' hw' => by simpa [formVal] using h w hw w' hw'⟩

/-- Boxes that touch at a common corner `z`, the first in the quadrant against the signs `s`. -/
theorem hullsMeet_of_corner {K K' : List (ℤ × ℤ)} {z s : ℤ × ℤ} (hs : 0 < |s.1| ∧ 0 < |s.2|)
    (hz : z ∈ K) (hz' : z ∈ K')
    (hK : ∀ w ∈ K, s.1 * w.1 ≤ s.1 * z.1 ∧ s.2 * w.2 ≤ s.2 * z.2)
    (hK' : ∀ w ∈ K', s.1 * z.1 ≤ s.1 * w.1 ∧ s.2 * z.2 ≤ s.2 * w.2) : HullsMeet K K' := by
  refine ⟨s, .inr ⟨z, hz, hz', fun w hw hne => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hK w hw
    unfold formVal
    rcases lt_or_eq_of_le h1 with h1 | h1
    · linarith
    rcases lt_or_eq_of_le h2 with h2 | h2
    · linarith
    refine absurd (Prod.ext ?_ ?_) hne
    · exact mul_left_cancel₀ (abs_pos.1 hs.1) h1
    · exact mul_left_cancel₀ (abs_pos.1 hs.2) h2
  · obtain ⟨h1, h2⟩ := hK' w hw
    unfold formVal
    linarith

/-- The hulls of parted pieces meet at most in their common points. -/
theorem HullsMeet.inter_subset {K K' : List (ℤ × ℤ)} (h : HullsMeet K K') :
    convexHull ℝ (intPoint '' {w | w ∈ K}) ∩ convexHull ℝ (intPoint '' {w | w ∈ K'}) ⊆
      intPoint '' {w | w ∈ K} ∩ intPoint '' {w | w ∈ K'} := by
  obtain ⟨t, ht⟩ := h
  let f : ℝ × ℝ →ₗ[ℝ] ℝ := (t.1 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (t.2 : ℝ) • LinearMap.snd ℝ ℝ ℝ
  have hf : ∀ z, f (intPoint z) = (formVal t z : ℝ) := fun z => by simp [f, intPoint, formVal]
  rcases ht with ht | ⟨z, hz, hz', hlt, hle⟩
  · intro x hx
    obtain ⟨_, w₀, hw₀, rfl⟩ := convexHull_nonempty_iff.1 ⟨x, hx.1⟩
    obtain ⟨m, hm, hmax⟩ :=
      Finset.exists_max_image K.toFinset (formVal t) ⟨w₀, List.mem_toFinset.2 hw₀⟩
    rw [List.mem_toFinset] at hm
    refine absurd (hull_inter_hull_subset f (formVal t m + 1 : ℝ) ?_ ?_ hx) ?_
    · rintro _ ⟨w, hw, rfl⟩
      rw [hf]
      have : formVal t w ≤ formVal t m + 1 :=
        (hmax w (List.mem_toFinset.2 hw)).trans (le_add_of_nonneg_right zero_le_one)
      exact_mod_cast this
    · rintro _ ⟨w, hw, rfl⟩
      rw [hf]
      exact_mod_cast ht m hm w hw
    · intro hx'
      obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := convexHull_nonempty_iff.1 ⟨x, hx'⟩
      rw [hf] at he
      have h1 := hmax w (List.mem_toFinset.2 hw)
      have : formVal t w = formVal t m + 1 := by exact_mod_cast he
      omega
  · intro x hx
    have hx' := hull_inter_hull_subset f (formVal t z : ℝ) (by
        rintro _ ⟨w, hw, rfl⟩
        rw [hf]
        rcases eq_or_ne w z with rfl | hne
        · exact le_rfl
        · exact_mod_cast (hlt w hw hne).le) (by
        rintro _ ⟨w, hw, rfl⟩
        rw [hf]
        exact_mod_cast hle w hw) hx
    obtain rfl : x = intPoint z := by
      refine Set.mem_singleton_iff.1 (convexHull_min ?_ (convex_singleton _) hx')
      rintro _ ⟨⟨w, hw, rfl⟩, he⟩
      rw [hf] at he
      refine congrArg intPoint (by_contra fun hne => ?_)
      exact (hlt w hw hne).ne (by exact_mod_cast he)
    exact ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz'⟩

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (size : Fin n → ℕ) (node : Fin n → ℕ → ℤ × ℤ) {X : Type*}
  (over under : X → Σ i, Fin (size i))

/-- The ends of a segment of the polygons. -/
def ends (e : Σ i, Fin (size i)) : List (ℤ × ℤ) :=
  [node e.1 e.2, node e.1 (e.2 + 1)]

/-- The ends of the two segments of a crossing. -/
def crossEnds (c : X) : List (ℤ × ℤ) :=
  ends size node (over c) ++ ends size node (under c)

/-- The point where a segment starts. -/
def segTail (e : Σ i, Fin (size i)) : ℝ × ℝ :=
  intPoint (node e.1 e.2)

/-- The point where a segment ends. -/
def segHead (e : Σ i, Fin (size i)) : ℝ × ℝ :=
  intPoint (node e.1 (e.2 + 1))

/-- The ends of a segment as points. -/
theorem image_ends (e : Σ i, Fin (size i)) :
    intPoint '' {w | w ∈ ends size node e} = {segTail size node e, segHead size node e} := by
  ext x
  simp [ends, segTail, segHead, eq_comm]

/-- The ends at a crossing as points. -/
theorem image_crossEnds (c : X) :
    intPoint '' {w | w ∈ crossEnds size node over under c} =
      {segTail size node (over c), segHead size node (over c), segTail size node (under c),
        segHead size node (under c)} := by
  ext x
  simp [crossEnds, ends, segTail, segHead, eq_comm]

/-- The segment is in no crossing. -/
def IsFree (e : Σ i, Fin (size i)) : Prop :=
  ∀ c, over c ≠ e ∧ under c ≠ e

/-- The segment after a segment: the next of its turn, after the last the first of the turn to
which `σ` leads. -/
def after (pos : ∀ i, 0 < size i) (e : Σ i, Fin (size i)) : Σ i, Fin (size i) :=
  if h : (e.2 : ℕ) + 1 < size e.1 then ⟨e.1, ⟨e.2 + 1, h⟩⟩ else ⟨σ e.1, ⟨0, pos _⟩⟩

/-- **The criterion.**  The segment `j` of the turn `i` runs from its node `j` to the node
`j + 1`, and the turn `σ i` follows the turn `i`. -/
structure IsBoxPicture : Prop where
  /-- A turn has segments. -/
  pos : ∀ i, 0 < size i
  /-- A turn ends where the following begins. -/
  wrap : ∀ i, node i (size i) = node (σ i) 0
  /-- Different segments start at different nodes. -/
  node_injective : ∀ e e' : Σ i, Fin (size i), node e.1 e.2 = node e'.1 e'.2 → e = e'
  /-- No segment is a point. -/
  ne : ∀ e : Σ i, Fin (size i), node e.1 e.2 ≠ node e.1 (e.2 + 1)
  /-- A segment is in one crossing at most. -/
  crossing_injective : Function.Injective (Sum.elim over under)
  /-- The segments of a crossing have one middle. -/
  middle : ∀ c, node (over c).1 (over c).2 + node (over c).1 ((over c).2 + 1) =
    node (under c).1 (under c).2 + node (under c).1 ((under c).2 + 1)
  /-- The segments of a crossing have two directions. -/
  transverse : ∀ c, let u := node (over c).1 ((over c).2 + 1) - node (over c).1 (over c).2
    let v := node (under c).1 ((under c).2 + 1) - node (under c).1 (under c).2
    u.1 * v.2 - u.2 * v.1 ≠ 0
  /-- Segments that form no crossing are parted. -/
  meet : ∀ e e', e ≠ e' → (∀ c, ¬(over c = e ∧ under c = e') ∧ ¬(over c = e' ∧ under c = e)) →
    HullsMeet (ends size node e) (ends size node e') ∨
      HullsMeet (ends size node e') (ends size node e)
  /-- The other segments are parted from a crossing. -/
  quad_edge : ∀ c e, e ≠ over c → e ≠ under c →
    HullsMeet (crossEnds size node over under c) (ends size node e) ∨
      HullsMeet (ends size node e) (crossEnds size node over under c)
  /-- Two crossings are parted. -/
  quad_quad : ∀ c c', c ≠ c' →
    HullsMeet (crossEnds size node over under c) (crossEnds size node over under c') ∨
      HullsMeet (crossEnds size node over under c') (crossEnds size node over under c)
  /-- Of two segments in succession one is free. -/
  apart : ∀ e, IsFree size over under e ∨ IsFree size over under (after σ size pos e)

/-- Different segments are followed by different segments. -/
theorem after_bijective (pos : ∀ i, 0 < size i) : Function.Bijective (after σ size pos) :=
  Finite.injective_iff_bijective.1 fun ⟨i, j⟩ ⟨i', j'⟩ he => by
    unfold after at he
    split_ifs at he with h h' h'
    · simp only [Sigma.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      exact congrArg (Sigma.mk i) (Fin.ext (Nat.succ_injective (congrArg Fin.val (eq_of_heq he))))
    · simp only [Sigma.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      exact absurd (congrArg Fin.val (eq_of_heq he)) (Nat.succ_ne_zero _)
    · simp only [Sigma.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      exact absurd (congrArg Fin.val (eq_of_heq he)).symm (Nat.succ_ne_zero _)
    · simp only [Sigma.mk.injEq] at he
      obtain rfl : i = i' := σ.injective he.1
      exact congrArg (Sigma.mk i) (Fin.ext (by
        have := j.isLt
        have := j'.isLt
        simp only at h h'
        omega))

namespace IsBoxPicture

variable {σ size node over under} (h : IsBoxPicture σ size node over under)
include h

/-- A segment ends at the node where the following starts. -/
theorem node_after (e : Σ i, Fin (size i)) :
    node (after σ size h.pos e).1 (after σ size h.pos e).2 = node e.1 (e.2 + 1) := by
  by_cases h' : (e.2 : ℕ) + 1 < size e.1
  · have he : after σ size h.pos e = ⟨e.1, ⟨e.2 + 1, h'⟩⟩ := dif_pos h'
    rw [he]
  · have he : after σ size h.pos e = ⟨σ e.1, ⟨0, h.pos _⟩⟩ := dif_neg h'
    rw [he, show (e.2 : ℕ) + 1 = size e.1 by have := e.2.isLt; omega]
    exact (h.wrap _).symm

variable [Fintype X]

omit h [Fintype X] in
/-- Two segments of one number are one. -/
theorem equivFin_eq_iff {e : Σ i, Fin (size i)} {a : Fin (Fintype.card (Σ i, Fin (size i)))} :
    Fintype.equivFin _ e = a ↔ e = (Fintype.equivFin _).symm a :=
  (Fintype.equivFin _).eq_symm_apply.symm

/-- **The diagram.**  The segments and crossings are numbered by `Fintype.equivFin`. -/
def diagram : DrawnDiagram where
  numEdges := Fintype.card (Σ i, Fin (size i))
  tail a := segTail size node ((Fintype.equivFin _).symm a)
  head a := segHead size node ((Fintype.equivFin _).symm a)
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head _ := intPoint_injective.ne (h.ne _)
  existsUnique_next a := by
    refine ⟨Fintype.equivFin _ (after σ size h.pos ((Fintype.equivFin _).symm a)), ?_,
      fun b hb => ?_⟩
    · simp only [Equiv.symm_apply_apply]
      exact congrArg intPoint (h.node_after _)
    · exact (equivFin_eq_iff.2 (h.node_injective _ _
        ((intPoint_injective hb).trans (h.node_after _).symm)).symm).symm
  existsUnique_prev a := by
    obtain ⟨e, he⟩ := (after_bijective σ size h.pos).2 ((Fintype.equivFin _).symm a)
    refine ⟨Fintype.equivFin _ e, ?_, fun b hb => ?_⟩
    · simp only [Equiv.symm_apply_apply, ← he]
      exact congrArg intPoint (h.node_after _).symm
    · rw [← he] at hb
      exact (equivFin_eq_iff.2 ((after_bijective σ size h.pos).1 (h.node_injective _ _
        ((h.node_after _).trans (intPoint_injective hb)))).symm).symm
  colour_next _ _ _ := rfl
  numCrossings := Fintype.card X
  overEdge c := Fintype.equivFin _ (over ((Fintype.equivFin X).symm c))
  underEdge c := Fintype.equivFin _ (under ((Fintype.equivFin X).symm c))
  crossing_injective := by
    rintro (c | c) (d | d) he <;> have he' := (Fintype.equivFin _).injective he
    · exact congrArg _ ((Equiv.injective _) (Sum.inl_injective
        (h.crossing_injective (a₁ := .inl _) (a₂ := .inl _) he')))
    · exact absurd (h.crossing_injective (a₁ := .inl _) (a₂ := .inr _) he') Sum.inl_ne_inr
    · exact absurd (h.crossing_injective (a₁ := .inr _) (a₂ := .inl _) he') Sum.inr_ne_inl
    · exact congrArg _ ((Equiv.injective _) (Sum.inr_injective
        (h.crossing_injective (a₁ := .inr _) (a₂ := .inr _) he')))
  crosses c := by
    simp only [Equiv.symm_apply_apply]
    set o := over ((Fintype.equivFin X).symm c) with ho
    set u := under ((Fintype.equivFin X).symm c) with hu
    refine ⟨?_, (1 / 2 : ℝ) • (segTail size node o + segHead size node o), ?_, ?_⟩
    · have ht := h.transverse ((Fintype.equivFin X).symm c)
      simp only [Prod.fst_sub, Prod.snd_sub, ← ho, ← hu] at ht
      simp only [det2, segTail, segHead, intPoint, Prod.fst_sub, Prod.snd_sub]
      exact_mod_cast ht
    · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
    · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [← smul_add]
      have hm := h.middle ((Fintype.equivFin X).symm c)
      rw [← ho, ← hu] at hm
      have h1 := congrArg (fun z : ℤ × ℤ => (z.1 : ℝ)) hm
      have h2 := congrArg (fun z : ℤ × ℤ => (z.2 : ℝ)) hm
      simp only [Prod.fst_add, Prod.snd_add, Int.cast_add] at h1 h2
      congr 1
      exact Prod.ext h1.symm h2.symm
  meet a b hab hc := by
    rcases h.meet ((Fintype.equivFin _).symm a) ((Fintype.equivFin _).symm b)
        ((Equiv.injective _).ne hab) (fun x => ⟨fun ⟨h1, h2⟩ => (hc (Fintype.equivFin X x)).1
          ⟨by simp [h1], by simp [h2]⟩, fun ⟨h1, h2⟩ => (hc (Fintype.equivFin X x)).2
          ⟨by simp [h1], by simp [h2]⟩⟩) with hh | hh <;>
      have := hh.inter_subset <;>
      simp only [image_ends, convexHull_pair] at this
    · exact this
    · exact fun x hx => (this hx.symm).symm
  quad_edge c a ho hu := by
    simp only [Equiv.symm_apply_apply]
    rcases h.quad_edge ((Fintype.equivFin X).symm c) ((Fintype.equivFin _).symm a)
        (fun he => ho (by rw [← he, Equiv.apply_symm_apply]))
        (fun he => hu (by rw [← he, Equiv.apply_symm_apply])) with hh | hh <;>
      have := hh.inter_subset <;>
      simp only [image_ends, image_crossEnds, convexHull_pair] at this
    · exact this
    · exact fun x hx => (this hx.symm).symm
  quad_quad c d hcd := by
    simp only [Equiv.symm_apply_apply]
    rcases h.quad_quad ((Fintype.equivFin X).symm c) ((Fintype.equivFin X).symm d)
        ((Equiv.injective _).ne hcd) with hh | hh <;>
      have := hh.inter_subset <;>
      simp only [image_crossEnds] at this
    · exact this
    · exact fun x hx => (this hx.symm).symm

/-- The start of a segment. -/
@[simp]
theorem tail_diagram (e : Σ i, Fin (size i)) :
    h.diagram.tail (Fintype.equivFin _ e) = intPoint (node e.1 e.2) := by
  show segTail size node ((Fintype.equivFin _).symm (Fintype.equivFin _ e)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The end of a segment. -/
@[simp]
theorem head_diagram (e : Σ i, Fin (size i)) :
    h.diagram.head (Fintype.equivFin _ e) = intPoint (node e.1 (e.2 + 1)) := by
  show segHead size node ((Fintype.equivFin _).symm (Fintype.equivFin _ e)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The segments of a crossing. -/
theorem edges_diagram (c : X) :
    h.diagram.overEdge (Fintype.equivFin X c) = Fintype.equivFin _ (over c) ∧
      h.diagram.underEdge (Fintype.equivFin X c) = Fintype.equivFin _ (under c) := by
  simp [diagram]

/-- The diagram is uncoloured. -/
theorem isUncoloured : h.diagram.IsUncoloured := fun _ => rfl

/-- Free segments are plain. -/
theorem isPlain_of_isFree {a : Fin h.diagram.numEdges}
    (ha : IsFree size over under ((Fintype.equivFin _).symm a)) : h.diagram.IsPlain a :=
  fun c => ⟨fun he => (ha ((Fintype.equivFin X).symm c)).1 (equivFin_eq_iff.1 he),
    fun he => (ha ((Fintype.equivFin X).symm c)).2 (equivFin_eq_iff.1 he)⟩

/-- **The crossings are apart.** -/
theorem crossingsApart : FoamCat.CrossingsApart h.diagram := fun a b hab => by
  have hb : (Fintype.equivFin _).symm b = after σ size h.pos ((Fintype.equivFin _).symm a) :=
    h.node_injective _ _ ((intPoint_injective hab).trans (h.node_after _).symm)
  exact (h.apart ((Fintype.equivFin _).symm a)).imp (fun h' => isPlain_of_isFree h h')
    fun h' => isPlain_of_isFree h (hb ▸ h')

end IsBoxPicture

end FloerLinks.Sweep

end
