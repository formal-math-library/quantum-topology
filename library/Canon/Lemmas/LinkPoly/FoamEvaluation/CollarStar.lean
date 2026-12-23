/-
The star of a point of a collar of a foam in space.
-/
import Canon.LinkPoly.FoamEvaluation.Slab
import Canon.Lemmas.LinkPoly.FoamEvaluation.StarGlue
import Canon.Lemmas.LinkPoly.FoamEvaluation.TurnRightHand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Collar stars

Over a point `p` of a web a collar has one upright edge, to the tip, and for every segment at `p`
two triangles: one at the segment and one at the upright edge, both through the centre of the
rectangle over the segment.

* `GlFoam.PlaneWeb.SegmentsAt`, `GlFoam.PlaneWeb.card_segmentsAt`: the two or three segments at
  a point.
* `GlFoam.exists_isCollarStar`: the star of a point at the outer level of a collar.
* `GlFoam.IsCollarStar.exists_turn`, `GlFoam.IsCollarStar.exists_turn_of_rightHandOrder`: the turn
  about the upright edge.
-/

namespace GlFoam

open Triangulation

namespace PlaneWeb

/-- The segments with an end at `p`. -/
abbrev SegmentsAt (Γ : PlaneWeb) (p : ℝ × ℝ) : Type :=
  {e : Fin Γ.numEdges // Γ.tail e = p ∨ Γ.head e = p}

/-- The middle of a segment. -/
noncomputable def segmentMiddle (Γ : PlaneWeb) (e : Fin Γ.numEdges) : ℝ × ℝ :=
  (1 / 2 : ℝ) • (Γ.tail e + Γ.head e)

open scoped Classical in
/-- The end other than `p` of a segment at `p`. -/
noncomputable def farEnd (Γ : PlaneWeb) {p : ℝ × ℝ} (e : Γ.SegmentsAt p) : ℝ × ℝ :=
  if Γ.tail e.1 = p then Γ.head e.1 else Γ.tail e.1

/-- Two or three segments end at an end point. -/
theorem card_segmentsAt (Γ : PlaneWeb) {p : ℝ × ℝ} [Fintype (Γ.SegmentsAt p)]
    (h : Nonempty (Γ.SegmentsAt p)) :
    Fintype.card (Γ.SegmentsAt p) = 2 ∨ Fintype.card (Γ.SegmentsAt p) = 3 := by
  classical
  obtain ⟨e, he⟩ := h
  have := Γ.degree p (he.imp (fun x => ⟨e, x⟩) fun x => ⟨e, x⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rw [← Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert this

/-- The middle of a segment is none of its ends. -/
theorem segmentMiddle_ne (Γ : PlaneWeb) (e : Fin Γ.numEdges) :
    Γ.segmentMiddle e ≠ Γ.tail e ∧ Γ.segmentMiddle e ≠ Γ.head e := by
  constructor <;> intro h <;> refine Γ.tail_ne_head e ?_ <;>
  · simp only [segmentMiddle, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul] at h
    exact Prod.ext (by linarith [h.1]) (by linarith [h.2])

/-- Different segments have different middles. -/
theorem segmentMiddle_injective (Γ : PlaneWeb) : Function.Injective Γ.segmentMiddle := by
  intro e e' h
  by_contra hne
  have hm : ∀ a, Γ.segmentMiddle a ∈ segment ℝ (Γ.tail a) (Γ.head a) := fun a =>
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
  rcases (Γ.meet e e' hne ⟨hm e, h ▸ hm e'⟩).1 with hh | hh
  · exact (Γ.segmentMiddle_ne e).1 hh
  · exact (Γ.segmentMiddle_ne e).2 hh

/-- The far end is not the point. -/
theorem farEnd_ne (Γ : PlaneWeb) {p : ℝ × ℝ} (e : Γ.SegmentsAt p) : Γ.farEnd e ≠ p := by
  unfold farEnd
  split_ifs with h
  · exact fun h' => Γ.tail_ne_head e.1 (h.trans h'.symm)
  · exact h

/-- Different segments at a point have different far ends. -/
theorem farEnd_injective (Γ : PlaneWeb) {p : ℝ × ℝ} :
    Function.Injective (Γ.farEnd (p := p)) := by
  have hmid : ∀ a : Γ.SegmentsAt p, Γ.segmentMiddle a.1 = (1 / 2 : ℝ) • (p + Γ.farEnd a) := by
    intro a
    unfold farEnd segmentMiddle
    split_ifs with h
    · rw [h]
    · rw [a.2.resolve_left h, add_comm]
  intro e e' h
  refine Subtype.ext (Γ.segmentMiddle_injective ?_)
  rw [hmid, hmid, h]

end PlaneWeb

/-- The star of the point `v` of a collar: `tip` at the other end of the upright edge, and for
every segment the middle point and the far end, spanning two triangles with `v`. -/
structure IsCollarStar {E : Type} {T : ℕ} (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ)
    (v tip : (ℝ × ℝ) × ℝ) (mid far : E → (ℝ × ℝ) × ℝ) (top side : E → Fin T) : Prop where
  range_top : ∀ e, Set.range (vertex (top e)) = {v, mid e, far e}
  range_side : ∀ e, Set.range (vertex (side e)) = {v, mid e, tip}
  exhaust : ∀ t, v ∈ Set.range (vertex t) → ∃ e, t = top e ∨ t = side e
  mid_injective : Function.Injective mid
  mid_ne : ∀ e, mid e ≠ v ∧ mid e ≠ tip
  tip_ne : tip ≠ v ∧ ∀ e, tip ≠ far e

/-- In a collar given by fans over the segments of a web, the outer end of the upright edge over a
point has a collar star. -/
theorem exists_isCollarStar {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {Γ : PlaneWeb}
    (fan : Fin Γ.numEdges × Fin 4 → Fin T) (a b : Fin Γ.numEdges → ℝ × ℝ)
    (hab : ∀ e, (a e = Γ.tail e ∧ b e = Γ.head e) ∨ (a e = Γ.head e ∧ b e = Γ.tail e))
    {z z' : ℝ} (hz : z ≠ z')
    (hfan : ∀ e j, ∃ r, ∀ k, vertex (fan (e, j)) (k + r) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (vertex t k).2 = z → t ∈ Set.range fan) (p : ℝ × ℝ) :
    ∃ top side : Γ.SegmentsAt p → Fin T,
      IsCollarStar vertex (p, z) (p, z') (fun e => (Γ.segmentMiddle e.1, (z + z') / 2))
        (fun e => (Γ.farEnd e, z)) top side := by
  classical
  have hrange : ∀ e j, Set.range (vertex (fan (e, j))) =
      {collarFan (a e) (b e) z z' j 0, collarFan (a e) (b e) z z' j 1,
        collarFan (a e) (b e) z z' j 2} := by
    intro e j
    obtain ⟨r, hr⟩ := hfan e j
    have : Set.range (vertex (fan (e, j))) = Set.range (collarFan (a e) (b e) z z' j) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨k, rfl⟩
        exact ⟨k - r, by rw [← hr, sub_add_cancel]⟩
      · rintro _ ⟨k, rfl⟩
        exact ⟨k + r, hr k⟩
    rw [this]
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have hmid : ∀ e, (1 / 2 : ℝ) • (a e + b e) = Γ.segmentMiddle e := by
    intro e
    rcases hab e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · rfl
    · rw [PlaneWeb.segmentMiddle, add_comm]
  have hne : ∀ e, a e ≠ b e := fun e => by
    rcases hab e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact Γ.tail_ne_head e
    · exact (Γ.tail_ne_head e).symm
  have hz2 : (z + z') / 2 ≠ z ∧ z' ≠ (z + z') / 2 :=
    ⟨fun h => hz (by linarith), fun h => hz (by linarith)⟩
  have hends : ∀ e : Γ.SegmentsAt p,
      (a e.1 = p ∧ b e.1 = Γ.farEnd e) ∨ (b e.1 = p ∧ a e.1 = Γ.farEnd e ∧ a e.1 ≠ p) := by
    intro e
    have := hne e.1
    unfold PlaneWeb.farEnd
    rcases hab e.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases e.2 with h | h <;> rw [h1, h2] at this ⊢ <;>
      split_ifs <;> simp_all
  refine ⟨fun e => fan (e.1, 0), fun e => if a e.1 = p then fan (e.1, 3) else fan (e.1, 1),
    ⟨fun e => ?_, fun e => ?_, fun t ht => ?_, ?_, fun e => ⟨?_, ?_⟩, ⟨?_, fun e => ?_⟩⟩⟩
  · rw [hrange]
    show ({(a e.1, z), (b e.1, z), ((1 / 2 : ℝ) • (a e.1 + b e.1), (z + z') / 2)} : Set _) = _
    rcases hends e with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ <;>
    · rw [hmid, h1, h2]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  · show Set.range (vertex (if a e.1 = p then fan (e.1, 3) else fan (e.1, 1))) = _
    rcases hends e with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [if_pos h1, hrange]
      show ({(a e.1, z'), (a e.1, z), ((1 / 2 : ℝ) • (a e.1 + b e.1), (z + z') / 2)} : Set _) = _
      rw [hmid, h1]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · rw [if_neg h3, hrange]
      show ({(b e.1, z), (b e.1, z'), ((1 / 2 : ℝ) • (a e.1 + b e.1), (z + z') / 2)} : Set _) = _
      rw [hmid, h1]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  · obtain ⟨k, hk⟩ := ht
    obtain ⟨⟨e, j⟩, rfl⟩ := hcover t k (by rw [hk])
    have hm : (p, z) ∈ Set.range (vertex (fan (e, j))) := ⟨k, hk⟩
    rw [hrange] at hm
    have ha : a e = p → Γ.tail e = p ∨ Γ.head e = p := fun h => by
      rcases hab e with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl (h1.symm.trans h)
      · exact Or.inr (h1.symm.trans h)
    have hb : b e = p → Γ.tail e = p ∨ Γ.head e = p := fun h => by
      rcases hab e with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact Or.inr (h1.symm.trans h)
      · exact Or.inl (h1.symm.trans h)
    fin_cases j <;>
      simp [collarFan, hz, hz2.1.symm] at hm ⊢
    · refine ⟨e, ?_, Or.inl rfl⟩
      rcases hm with hm | hm
      · exact ha hm.symm
      · exact hb hm.symm
    · have hp : b e = p := hm.symm
      exact ⟨e, hb hp, Or.inr (by rw [if_neg fun h => hne e (h.trans hp.symm)])⟩
    · have hp : a e = p := hm.symm
      exact ⟨e, ha hp, Or.inr (by rw [if_pos hp])⟩
  · intro e e' h
    exact Subtype.ext (Γ.segmentMiddle_injective (congrArg Prod.fst h))
  · exact fun h => hz2.1 (congrArg Prod.snd h)
  · exact fun h => hz2.2 (congrArg Prod.snd h).symm
  · exact fun h => hz (congrArg Prod.snd h).symm
  · exact fun h => hz (congrArg Prod.snd h).symm

namespace IsCollarStar

variable {E : Type} {F : Foam ((ℝ × ℝ) × ℝ)} {v tip : (ℝ × ℝ) × ℝ} {mid far : E → (ℝ × ℝ) × ℝ}
  {top side : E → Fin F.numTriangles} (h : IsCollarStar F.vertex v tip mid far top side)

include h

/-- The triangles at the upright edge differ. -/
theorem side_injective : Function.Injective side := by
  intro e e' he
  have : mid e ∈ Set.range (F.vertex (side e')) := by rw [← he, h.range_side]; simp
  rw [h.range_side] at this
  rcases this with hm | hm | hm
  · exact absurd hm (h.mid_ne e).1
  · exact h.mid_injective hm
  · exact absurd hm (h.mid_ne e).2

/-- The triangles at the upright edge. -/
theorem both_iff (t : Fin F.numTriangles) :
    v ∈ Set.range (F.vertex t) ∧ tip ∈ Set.range (F.vertex t) ↔ ∃ e, t = side e := by
  constructor
  · rintro ⟨hv, ht⟩
    obtain ⟨e, rfl | rfl⟩ := h.exhaust t hv
    · rw [h.range_top] at ht
      rcases ht with ht | ht | ht
      · exact absurd ht h.tip_ne.1
      · exact absurd ht.symm (h.mid_ne e).2
      · exact absurd ht (h.tip_ne.2 e)
    · exact ⟨e, rfl⟩
  · rintro ⟨e, rfl⟩
    simp [h.range_side]

/-- The third point of a dart at the upright edge. -/
theorem apex_eq {e : E} {d : F.Dart} (hd : IsDartAt F.vertex (side e) v tip d) :
    F.vertex d.1.1 (d.1.2 + 2) = mid e := by
  obtain ⟨ht, -, he⟩ := hd
  have hm : F.vertex d.1.1 (d.1.2 + 2) ∈ Set.range (F.vertex (side e)) :=
    ⟨d.1.2 + 2, by rw [ht]⟩
  rw [h.range_side] at hm
  rcases hm with hm | hm | hm
  · exfalso
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd (F.vertex_injective _ (h1.trans hm.symm)) (by omega)
    · exact absurd (F.vertex_injective _ (h2.trans hm.symm)) (by omega)
  · exact hm
  · exfalso
    rcases Sym2.eq_iff.1 he with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd (F.vertex_injective _ (h2.trans hm.symm)) (by omega)
    · exact absurd (F.vertex_injective _ (h1.trans hm.symm)) (by omega)

/-- The turn about the upright edge, if the facets there follow each other by the right hand. -/
theorem exists_turn_of_rightHandOrder [Fintype E]
    (hF : ∀ s, IsThick F.vertex F.prev s → edge F.vertex s = s(v, tip) →
      RightHandOrder (tail F.vertex s - head F.vertex s)
        (F.vertex s.1 (s.2 + 2) - head F.vertex s)
        (F.vertex (F.prev s).1 ((F.prev s).2 + 2) - head F.vertex s)
        (F.vertex (F.prev (F.prev s)).1 ((F.prev (F.prev s)).2 + 2) - head F.vertex s))
    (hE : Fintype.card E = 2 ∨ Fintype.card E = 3) :
    ∃ f : E → E,
      (∀ e d y, IsDartAt F.vertex (side e) v tip d →
        (TurnsTo F.vertex F.prev d y ↔ IsDartAt F.vertex (side (f e)) v tip y)) ∧
      (∀ e, f e ≠ e) ∧
      (Fintype.card E = 3 → ∀ e, f (f e) ≠ e ∧
        RightHandOrder (tip - v) (mid e - v) (mid (f e) - v) (mid (f (f e)) - v)) := by
  classical
  rcases hE with h2 | h3
  · choose f hf using fun e => Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card E) e
    refine ⟨f, fun e d y hd => ?_, hf, fun h3 => absurd h3 (by omega)⟩
    have hall : ∀ x, x = e ∨ x = f e := fun x => by
      have := Finset.eq_univ_of_card ({e, f e} : Finset E)
        (by rw [Finset.card_pair (hf e).symm, h2])
      have hx := Finset.mem_univ x
      rw [← this] at hx
      simpa using hx
    refine turnsTo_pair F.vertex_injective (fun t => ?_)
      (fun he => (hf e) (h.side_injective he).symm) hd
    rw [h.both_iff]
    constructor
    · rintro ⟨x, rfl⟩
      exact (hall x).imp (congrArg side) (congrArg side)
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  · have hbind : ∀ {e d}, IsDartAt F.vertex (side e) v tip d → IsBinding F.vertex d.1 := by
      intro e d hd
      rw [IsBinding, card_sidesAlong_eq F.vertex_injective hd.2.2]
      refine Eq.trans ?_ (Nat.card_eq_fintype_card.trans h3)
      refine (Nat.card_eq_of_bijective
        (fun x : E => (⟨side x, (h.both_iff _).2 ⟨x, rfl⟩⟩ :
          {t // v ∈ Set.range (F.vertex t) ∧ tip ∈ Set.range (F.vertex t)})) ⟨?_, ?_⟩).symm
      · exact fun x x' hx => h.side_injective (congrArg Subtype.val hx)
      · rintro ⟨t, ht⟩
        obtain ⟨x, rfl⟩ := (h.both_iff t).1 ht
        exact ⟨x, rfl⟩
    choose D hD using fun e => exists_dart (vertex := F.vertex) ((h.both_iff (side e)).2 ⟨e, rfl⟩).1
      ((h.both_iff (side e)).2 ⟨e, rfl⟩).2 h.tip_ne.1.symm
    have huniq : ∀ {e y}, IsDartAt F.vertex (side e) v tip y → y = D e := fun {e y} hy =>
      dart_unique F.vertex_injective (hy.1.trans (hD e).1.symm) (hy.2.1.trans (hD e).2.1.symm)
        (hy.2.2.trans (hD e).2.2.symm)
    have hsucc : ∀ e, ∃ e', TurnsTo F.vertex F.prev (D e) (D e') ∧ e' ≠ e ∧
        ∀ y, TurnsTo F.vertex F.prev (D e) y → y = D e' := by
      intro e
      obtain ⟨d1, -, t1, -, n1, -, -, u1, -⟩ :=
        Foam.exists_turn_of_rightHandOrder (hbind (hD e)) (hD e).2.1 (hD e).2.2 hF
      have hy : edge F.vertex d1.1 = s(v, tip) := t1.2.1.trans (hD e).2.2
      obtain ⟨e', he'⟩ := (h.both_iff _).1 (mem_range_of_edge hy)
      obtain rfl := huniq (e := e') ⟨he', t1.1.trans (hD e).2.1, hy⟩
      exact ⟨e', t1, fun e0 => n1 (by rw [e0]), u1⟩
    choose f hf hne hu using hsucc
    refine ⟨f, fun e d y hd => ?_, hne, fun _ e => ?_⟩
    · obtain rfl := huniq hd
      exact ⟨fun hy => hu e y hy ▸ hD (f e), fun hy => huniq hy ▸ hf e⟩
    · obtain ⟨d1, d2, t1, t2, -, n2, -, -, ho⟩ :=
        Foam.exists_turn_of_rightHandOrder (hbind (hD e)) (hD e).2.1 (hD e).2.2 hF
      obtain rfl := hu e d1 t1
      obtain rfl := hu (f e) d2 t2
      refine ⟨fun e0 => n2 (by rw [e0]), ?_⟩
      rwa [h.apex_eq (hD e), h.apex_eq (hD (f e)), h.apex_eq (hD (f (f e)))] at ho

/-- The turn about the upright edge of a collar star passes to another segment, with three
segments in the right-hand order about the direction to the tip. -/
theorem exists_turn [Fintype E] (hF : F.IsEmbedded id)
    (hE : Fintype.card E = 2 ∨ Fintype.card E = 3) :
    ∃ f : E → E,
      (∀ e d y, IsDartAt F.vertex (side e) v tip d →
        (TurnsTo F.vertex F.prev d y ↔ IsDartAt F.vertex (side (f e)) v tip y)) ∧
      (∀ e, f e ≠ e) ∧
      (Fintype.card E = 3 → ∀ e, f (f e) ≠ e ∧
        RightHandOrder (tip - v) (mid e - v) (mid (f e) - v) (mid (f (f e)) - v)) :=
  h.exists_turn_of_rightHandOrder (fun s hs _ => hF.2.2.2 s hs) hE

end IsCollarStar

end GlFoam
