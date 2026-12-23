/-
The reflected code is a loop code.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Corners
import Canon.Lemmas.BorderedFloer.CodeGluing.Halves
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The reflected code is a loop code

The unmarked faces of the reflected code are the inner squares of the piece, the triangles at the
new extra point, the squares that continue the old triangles across the piece and the images of
the old faces away from the old extra point.

## Main statements

* `FloerTheory.DiagonalPiece.hasSmallFaces`: the faces are small.
* `FloerTheory.DiagonalPiece.isLoopCode`: the new code is a loop code.
* `FloerTheory.DiagonalPiece.up_edge`: a row stays on its circle.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CurveClassification
  BorderedFloer.CodeGluing HeegaardFloer FloerAnalysis.CodeDarts Function

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}

/-- A reflected corner is none at the new extra point. -/
theorem reflectCorner_fst_ne (c : Fin m × ZMod 4) : (reflectCorner p₀ c).1 ≠ oldPoint p₀ :=
  reflectEnd_fst_ne c

/-- Along an old circuit away from the old extra point the new circuit runs backwards. -/
theorem iterate_reflectCorner (h : ∀ d, edge₀ (edge₀ d) = d) (n : ℕ) (c : Fin m × ZMod 4)
    (hc : ∀ k, ((faceNext edge₀)^[k] c).1 ≠ p₀) :
    (faceNext (edge p₀ edge₀))^[n] (reflectCorner p₀ ((faceNext edge₀)^[n] c)) =
      reflectCorner p₀ c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply (faceNext edge₀) n c]
    rw [ih (faceNext edge₀ c) fun k => by rw [← iterate_succ_apply]; exact hc _]
    exact faceNext_reflectCorner h c (hc 1)

/-- The image of an old circuit away from the old extra point has as many corners, none at the new
one. -/
theorem card_faceOf_reflectCorner (h : ∀ d, edge₀ (edge₀ d) = d) (c : Fin m × ZMod 4)
    (hc : p₀ ∉ (faceOf edge₀ c).image Prod.fst) :
    (faceOf (edge p₀ edge₀) (reflectCorner p₀ c)).card = (faceOf edge₀ c).card ∧
      oldPoint p₀ ∉ (faceOf (edge p₀ edge₀) (reflectCorner p₀ c)).image Prod.fst := by
  set f := faceNext edge₀
  set f' := faceNext (edge p₀ edge₀)
  have hk : ∀ k, (f^[k] c).1 ≠ p₀ := fun k e =>
    hc (Finset.mem_image.2 ⟨_, (mem_faceOf_iff h).2 ⟨k, rfl⟩, e⟩)
  have hall : ∀ i k, (f^[k] (f^[i] c)).1 ≠ p₀ := fun i k => by
    rw [← iterate_add_apply]
    exact hk _
  refine ⟨?_, ?_⟩
  · rw [card_faceOf (edge_edge h), card_faceOf h]
    refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ⟨fun hn => ?_, fun hn => ?_⟩
    · have hinj : Injective f' := faceNext_injective (edge_edge h)
      exact (reflectCorner_injective (p₀ := p₀)
        (hinj.iterate n (hn.eq.trans (iterate_reflectCorner h n c hk).symm))).symm
    · have := iterate_reflectCorner h n c hk
      rwa [hn.eq] at this
  · simp only [Finset.mem_image, not_exists, not_and]
    intro e he
    obtain ⟨n, rfl⟩ := (mem_faceOf_iff (edge_edge h)).1 he
    have hper := minimalPeriod_pos_of_mem_periodicPts ((faceNext_injective h).mem_periodicPts c)
    obtain ⟨k, hk'⟩ : ∃ k, f^[n] (f^[k] c) = c := by
      refine ⟨n * minimalPeriod f c - n, ?_⟩
      rw [← iterate_add_apply, Nat.add_sub_cancel' (Nat.le_mul_of_pos_right n hper)]
      exact ((isPeriodicPt_minimalPeriod f c).const_mul n)
    have e := iterate_reflectCorner h n (f^[k] c) (hall k)
    rw [hk'] at e
    rw [e]
    exact reflectCorner_fst_ne _

/-- A circuit of three corners. -/
theorem faceOf_three {n : ℕ} {e : Fin n × ZMod 4 → Fin n × ZMod 4} (he : ∀ d, e (e d) = d)
    {a b c : Fin n × ZMod 4} (hab : faceNext e a = b) (hbc : faceNext e b = c)
    (hca : faceNext e c = a) (hne : b ≠ a) : (faceOf e a).card = 3 ∧ faceOf e a = {a, b, c} := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hper : IsPeriodicPt (faceNext e) 3 a := by
    show faceNext e (faceNext e (faceNext e a)) = a
    rw [hab, hbc, hca]
  refine ⟨?_, ?_⟩
  · rw [card_faceOf he]
    exact minimalPeriod_eq_prime hper fun hf => hne (hab.symm.trans hf)
  · ext x
    simp only [mem_faceOf_iff he, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨k, hk⟩ => ?_, ?_⟩
    · rw [← hper.iterate_mod_apply k] at hk
      rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h3 | h3 | h3 <;>
        simp [h3, hab, hbc] at hk <;> simp [hk]
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, hab⟩, ⟨2, by simp [hab, hbc]⟩]

/-- A circuit of four corners. -/
theorem faceOf_four {n : ℕ} {e : Fin n × ZMod 4 → Fin n × ZMod 4} (he : ∀ d, e (e d) = d)
    {a b c d : Fin n × ZMod 4} (hab : faceNext e a = b) (hbc : faceNext e b = c)
    (hcd : faceNext e c = d) (hda : faceNext e d = a) (hne : c ≠ a) :
    (faceOf e a).card = 4 ∧ faceOf e a = {a, b, c, d} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hper : IsPeriodicPt (faceNext e) 4 a := by
    show faceNext e (faceNext e (faceNext e (faceNext e a))) = a
    rw [hab, hbc, hcd, hda]
  refine ⟨?_, ?_⟩
  · rw [card_faceOf he]
    exact minimalPeriod_eq_prime_pow (p := 2) (k := 1)
      (fun h2 : IsPeriodicPt (faceNext e) (2 ^ 1) a => hne (by
        have : faceNext e (faceNext e a) = a := h2
        rwa [hab, hbc] at this)) hper
  · ext x
    simp only [mem_faceOf_iff he, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨k, hk⟩ => ?_, ?_⟩
    · rw [← hper.iterate_mod_apply k] at hk
      rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with
        h4 | h4 | h4 | h4 <;> simp [h4, hab, hbc, hcd] at hk <;> simp [hk]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, hab⟩, ⟨2, by simp [hab, hbc]⟩, ⟨3, by simp [hab, hbc, hcd]⟩]

/-- An unmarked corner at the new extra point lies on a triangle. -/
theorem exists_triangle (h : ∀ d, edge₀ (edge₀ d) = d) {j : ZMod 4} (hj : j ≠ 0) :
    ∃ t, pieceNext (topCorner j) = some t ∧
      (faceOf (edge p₀ edge₀) (oldPoint p₀, j)).card = 3 ∧
      faceOf (edge p₀ edge₀) (oldPoint p₀, j) =
        {(oldPoint p₀, j), (newPoint (topCorner j).1, (topCorner j).2), (newPoint t.1, t.2)} := by
  obtain ⟨t, ht, htop, -⟩ := top_triangle j hj
  refine ⟨t, ht, faceOf_three (edge_edge h) (faceNext_extra j) (faceNext_inner ht) ?_ ?_⟩
  · rw [faceNext_top htop, add_sub_cancel_right]
  · exact fun e => oldPoint_ne_newPoint _ _ (congrArg Prod.fst e).symm

/-- The triangle of an unmarked corner at the old extra point continues as a square. -/
theorem exists_square (h : IsLoopCode p₀ edge₀ low₀ P₀) {i : ZMod 4} (hi : (p₀, i) ∉ P₀) :
    ∃ u, pieceNext (sideCorner i) = some u ∧
      (faceOf (edge p₀ edge₀) (reflectCorner p₀ (p₀, i))).card = 4 ∧
      faceOf (edge p₀ edge₀) (reflectCorner p₀ (p₀, i)) = {reflectCorner p₀ (p₀, i),
        (newPoint u.1, u.2), reflectCorner p₀ (faceNext edge₀ (faceNext edge₀ (p₀, i))),
        reflectCorner p₀ (faceNext edge₀ (p₀, i))} := by
  obtain ⟨hb, ha, htri, -⟩ := h.triangle hi
  obtain ⟨u, hu, hside, -⟩ := side_pair i fun e => hi (e ▸ h.base_mem)
  refine ⟨u, hu, faceOf_four (edge_edge h.edge_edge) ?_ ?_
    (faceNext_reflectCorner h.edge_edge _ ha) (faceNext_reflectCorner h.edge_edge _ hb) ?_⟩
  · rw [reflectCorner_point, faceNext_inner hu]
  · have e : edge₀ (p₀, i + 1) = faceNext edge₀ (faceNext edge₀ (p₀, i)) := by
      rw [← edge_eq_of_faceNext_eq htri, h.edge_edge]
    rw [show (newPoint u.1, u.2) = reflectEnd p₀ (p₀, i + 1) by
      rw [reflectEnd_point, (pathEdge_side u.1 u.2 (i + 1)).1 hside], faceNext_reflectEnd, e]
  · exact fun e => ha (congrArg Prod.fst (reflectCorner_injective e))

/-- The corners of the square that continues an old triangle. -/
theorem reflectCorner_mem_square (h : IsLoopCode p₀ edge₀ low₀ P₀) {i : ZMod 4}
    (hi : (p₀, i) ∉ P₀) {c : Fin m × ZMod 4} (hc : (p₀, i) ∈ faceOf edge₀ c) :
    reflectCorner p₀ c ∈ faceOf (edge p₀ edge₀) (reflectCorner p₀ (p₀, i)) := by
  obtain ⟨u, -, -, heq⟩ := exists_square h hi
  obtain ⟨n, hn⟩ := (mem_faceOf_iff h.edge_edge).1 ((mem_faceOf_comm h.edge_edge).1 hc)
  obtain ⟨-, -, htri, -⟩ := h.triangle hi
  have hper : IsPeriodicPt (faceNext edge₀) 3 (p₀, i) := htri
  rw [← hper.iterate_mod_apply n] at hn
  rw [heq]
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h3 | h3 | h3 <;>
    simp [h3] at hn <;> simp [hn]

/-- An unmarked corner in the piece lies on a triangle at the new extra point, on a square that
continues an old triangle, or on an inner square. -/
theorem newPoint_face_cases (h : IsLoopCode p₀ edge₀ low₀ P₀) {q : Path} {j : ZMod 4}
    (hd : (newPoint q, j) ∉ marked p₀ P₀) :
    (∃ i : ZMod 4, i ≠ 0 ∧ (newPoint q, j) ∈ faceOf (edge p₀ edge₀) (oldPoint p₀, i)) ∨
      (∃ i, (p₀, i) ∉ P₀ ∧
        (newPoint q, j) ∈ faceOf (edge p₀ edge₀) (reflectCorner p₀ (p₀, i))) ∨
      ((faceOf (edge p₀ edge₀) (newPoint q, j)).card = 4 ∧
        oldPoint p₀ ∉ (faceOf (edge p₀ edge₀) (newPoint q, j)).image Prod.fst) := by
  have hcell : ¬IsMarkedCell p₀ P₀ (cornerCell q j) := mt (mem_marked_new q j).2 hd
  obtain ⟨ho, hr⟩ := not_or.1 hcell
  by_cases h3 : (cornerCell q j).2 = 3
  · obtain ⟨-, hs⟩ := side_corners (q, j) ho h3
    set i := endOfSide (cornerCell q j).1
    have hi : (p₀, i) ∉ P₀ := fun e => hr ⟨h3, e⟩
    obtain ⟨u, hu, -, heq⟩ := exists_square h hi
    refine Or.inr (Or.inl ⟨i, hi, ?_⟩)
    rw [heq]
    rcases hs with e | e
    · rw [reflectCorner_point, ← e]
      simp
    · obtain rfl : u = (q, j) := Option.some.inj (hu.symm.trans e)
      simp
  by_cases h0 : (cornerCell q j).1 = 0
  · obtain ⟨i, hi, -, hs⟩ := top_corners (q, j) ho h0
    obtain ⟨t, ht, -, heq⟩ := exists_triangle (p₀ := p₀) h.edge_edge hi
    refine Or.inl ⟨i, hi, ?_⟩
    rw [heq]
    rcases hs with e | e
    · simp [← e]
    · obtain rfl : t = (q, j) := Option.some.inj (ht.symm.trans e)
      simp
  · obtain ⟨hsq, hne, hsome⟩ := inner_square (q, j) ho h0 h3
    obtain ⟨b, hb⟩ : ∃ b, pieceNext (q, j) = some b := by
      rcases hb : pieceNext (q, j) with _ | b
      · simp [hb] at hsq
      · exact ⟨b, rfl⟩
    simp only [hb, Option.bind_some] at hsq hne hsome
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hsome
    simp only [hc, Option.bind_some] at hsq hne
    obtain ⟨e, he, he'⟩ : ∃ e, pieceNext c = some e ∧ pieceNext e = some (q, j) := by
      rcases he : pieceNext c with _ | e
      · simp [he] at hsq
      · exact ⟨e, rfl, by simpa [he] using hsq⟩
    obtain ⟨hcard, heq⟩ := faceOf_four (edge_edge h.edge_edge) (faceNext_inner hb)
      (faceNext_inner hc) (faceNext_inner he) (faceNext_inner he') fun e' => hne (congrArg some
        (Prod.ext (newPoint_injective (congrArg Prod.fst e' : _)) (congrArg Prod.snd e' : _)))
    refine Or.inr (Or.inr ⟨hcard, ?_⟩)
    rw [heq]
    simp [oldPoint_ne_newPoint]

/-- The bound on the corners of the face of a corner. -/
theorem hasSmallFaces (h : IsLoopCode p₀ edge₀ low₀ P₀) :
    HasSmallFaces (oldPoint p₀) (edge p₀ edge₀) (marked p₀ P₀) := by
  have hee := edge_edge (p₀ := p₀) h.edge_edge
  have htop : ∀ {d : Fin (m + 8) × ZMod 4} {j : ZMod 4}, j ≠ 0 →
      d ∈ faceOf (edge p₀ edge₀) (oldPoint p₀, j) →
        (faceOf (edge p₀ edge₀) d).card = 3 ∧
          ((faceOf (edge p₀ edge₀) d).filter fun e => e.1 = oldPoint p₀).card = 1 := by
    intro d j hj hd
    obtain ⟨t, -, hcard, heq⟩ := exists_triangle (p₀ := p₀) h.edge_edge hj
    rw [faceOf_eq_of_mem hee hd]
    refine ⟨hcard, ?_⟩
    rw [heq]
    simp [Finset.filter_insert, Finset.filter_singleton, (oldPoint_ne_newPoint _ _).symm]
  have hmem : ∀ {d : Fin (m + 8) × ZMod 4}, d ∈ faceOf (edge p₀ edge₀) d :=
    fun {d} => mem_faceOf_self hee d
  have hside : ∀ {d : Fin (m + 8) × ZMod 4} {i : ZMod 4}, (p₀, i) ∉ P₀ →
      d ∈ faceOf (edge p₀ edge₀) (reflectCorner p₀ (p₀, i)) →
        oldPoint p₀ ∉ (faceOf (edge p₀ edge₀) d).image Prod.fst ∧
          (faceOf (edge p₀ edge₀) d).card = 4 := by
    intro d i hi hd
    obtain ⟨u, -, hcard, heq⟩ := exists_square h hi
    rw [faceOf_eq_of_mem hee hd]
    refine ⟨?_, hcard⟩
    rw [heq]
    simp [(reflectCorner_fst_ne _).symm, oldPoint_ne_newPoint]
  intro d hd
  obtain ⟨z, j⟩ := d
  rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · by_cases hp : p = p₀
    · subst hp
      rw [if_pos (Finset.mem_image.2 ⟨_, hmem, rfl⟩)]
      exact htop (mt (mem_marked_extra j).2 hd) hmem
    have hR : (oldPoint p, j) = reflectCorner p₀ (p, -j) := by
      rw [reflectCorner_old hp, neg_neg]
    have hc : (p, -j) ∉ P₀ := mt (mem_marked_old hp j).2 hd
    have hs := h.hasSmallFaces _ hc
    rw [hR]
    by_cases hmeet : p₀ ∈ (faceOf edge₀ (p, -j)).image Prod.fst
    · obtain ⟨⟨q, i⟩, hqi, rfl⟩ := Finset.mem_image.1 hmeet
      have hi : (q, i) ∉ P₀ := mt (h.mem_iff_of_mem_faceOf hqi).1 hc
      obtain ⟨hno, hcard⟩ := hside hi (reflectCorner_mem_square h hi hqi)
      rw [if_neg hno]
      exact Or.inr hcard
    · obtain ⟨hcard, hno⟩ := card_faceOf_reflectCorner h.edge_edge _ hmeet
      rw [if_neg hmeet] at hs
      rw [if_neg hno, hcard]
      exact hs
  · rcases newPoint_face_cases h hd with ⟨i, hi, hm⟩ | ⟨i, hi, hm⟩ | ⟨hcard, hno⟩
    · rw [if_pos (Finset.mem_image.2 ⟨(oldPoint p₀, i), (mem_faceOf_comm hee).1 hm, rfl⟩)]
      exact htop hi hm
    · obtain ⟨hno, hcard⟩ := hside hi hm
      rw [if_neg hno]
      exact Or.inr hcard
    · rw [if_neg hno]
      exact Or.inr hcard

/-- The loop of a side is its idempotent. -/
theorem loopOfSide_eq : ∀ k l : Fin 4, sideIdem k = sideIdem l → loopOfSide k = loopOfSide l := by
  decide

/-- The columns at the new extra point are on the loops of their ends. -/
theorem loopOfSide_topTarget : ∀ j : ZMod 4,
    loopOfSide (topTarget j).1.1.2 = if j = 0 ∨ j = 2 then 0 else 1 := by
  decide +kernel

/-- The rows on the right continue the loops of their ends. -/
theorem loopOfSide_sideTarget : ∀ i : ZMod 4,
    loopOfSide (sideTarget i).1.1.1 = if i = 0 ∨ i = 2 then 0 else 1 := by
  decide +kernel

/-- Reflection exchanges the two kinds of ends. -/
theorem isAlphaEnd_reflectEnd (t : Fin m × ZMod 4) :
    IsAlphaEnd (oldPoint p₀) (reflectEnd p₀ t) ↔ ¬IsAlphaEnd p₀ t := by
  obtain ⟨p, k⟩ := t
  have key : ∀ k : ZMod 4, (1 - k = 0 ∨ 1 - k = 2) ↔ ¬(k = 0 ∨ k = 2) := by decide
  by_cases hp : p = p₀
  · subst hp
    rw [reflectEnd_point]
    simp [IsAlphaEnd, (oldPoint_ne_newPoint _ _).symm, (sideTarget_kind k).1]
  · rw [reflectEnd_old hp]
    simp only [IsAlphaEnd, oldPoint_injective.eq_iff, hp, false_or]
    exact key k

/-- **The reflected and capped code is a loop code.** -/
theorem isLoopCode (h : IsLoopCode p₀ edge₀ low₀ P₀)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up₀ (edge₀ d).1 = up₀ d.1) :
    IsLoopCode (oldPoint p₀) (edge p₀ edge₀) (low up₀) (marked p₀ P₀) where
  edge_edge := edge_edge h.edge_edge
  edge_ne := edge_ne h.edge_ne
  isAlphaEnd_edge d hd := by
    rcases end_cases (p₀ := p₀) d with
      ⟨j, rfl⟩ | ⟨q, j, t, hq, rfl⟩ | ⟨q, j, i, hq, rfl⟩ | ⟨t, rfl⟩
    · rw [edge_extra]
      exact Or.inr (topTarget_kind j).1
    · have hj : j = 0 ∨ j = 2 := hd.resolve_left (oldPoint_ne_newPoint _ _).symm
      have := pathEdge_inner_kind (q, j) t hq
      rw [if_pos hj] at this
      rw [edge_inner hq]
      exact Or.inr this.1
    · rw [edge_top hq]
      exact Or.inl rfl
    · rw [edge_reflectEnd]
      rw [isAlphaEnd_reflectEnd] at hd ⊢
      exact fun e => hd (h.edge_edge t ▸ h.isAlphaEnd_edge _ e)
  alphaLabel_edge d hd := by
    rcases end_cases (p₀ := p₀) d with
      ⟨j, rfl⟩ | ⟨q, j, t, hq, rfl⟩ | ⟨q, j, i, hq, rfl⟩ | ⟨t, rfl⟩
    · rw [edge_extra]
      simp [alphaLabel, low, newPoint, loopOfSide_topTarget]
      simp [oldPoint]
    · have hj : j = 0 ∨ j = 2 := hd.resolve_left (oldPoint_ne_newPoint _ _).symm
      have := pathEdge_inner_kind (q, j) t hq
      rw [if_pos hj] at this
      rw [edge_inner hq]
      simp [alphaLabel, low, newPoint, oldPoint, loopOfSide_eq _ _ this.2]
    · rw [edge_top hq]
      obtain ⟨rfl, -⟩ := Prod.ext_iff.1 ((pathEdge_top q j i).1 hq)
      simp [alphaLabel, low, newPoint, oldPoint, loopOfSide_topTarget]
    · rw [edge_reflectEnd]
      have hkey : ∀ s : Fin m × ZMod 4, ¬IsAlphaEnd p₀ s →
          alphaLabel (oldPoint p₀) (low up₀) (reflectEnd p₀ s) = Sum.inl (up₀ s.1) := by
        intro s hs
        obtain ⟨hp, -⟩ := not_or.1 hs
        rw [show reflectEnd p₀ s = (oldPoint s.1, 1 - s.2) from reflectEnd_old hp _]
        simp [alphaLabel, low, oldPoint, hp]
      rw [isAlphaEnd_reflectEnd] at hd
      rw [hkey t hd, hkey _ fun e => hd (h.edge_edge t ▸ h.isAlphaEnd_edge _ e), hup t hd]
  faceNext_mem := faceNext_mem_marked h.base_mem h.edge_edge h.faceNext_mem
  base_mem := (mem_marked_extra 0).2 rfl
  hasSmallFaces := hasSmallFaces h

/-- **A β-curve stays on one circle.** -/
theorem up_edge (h : IsLoopCode p₀ edge₀ low₀ P₀) (d : Fin (m + 8) × ZMod 4)
    (hd : ¬IsAlphaEnd (oldPoint p₀) d) :
    up low₀ (edge p₀ edge₀ d).1 = up low₀ d.1 := by
  rcases end_cases (p₀ := p₀) d with
    ⟨j, rfl⟩ | ⟨q, j, t, hq, rfl⟩ | ⟨q, j, i, hq, rfl⟩ | ⟨t, rfl⟩
  · exact absurd (Or.inl rfl) hd
  · have := pathEdge_inner_kind (q, j) t hq
    rw [if_neg fun e => hd (Or.inr e)] at this
    rw [edge_inner hq]
    simp [up, newPoint, loopOfSide_eq _ _ this.2]
  · refine absurd (Or.inr ?_) hd
    have e := congrArg Prod.snd ((pathEdge_top q j i).1 hq)
    exact e ▸ (topTarget_kind i).1
  · rw [edge_reflectEnd]
    have hkey : ∀ s : Fin m × ZMod 4, IsAlphaEnd p₀ s →
        up low₀ (reflectEnd p₀ s).1 = circleIndex (alphaLabel p₀ low₀ s) := by
      rintro ⟨p, k⟩ -
      by_cases hp : p = p₀
      · subst hp
        rw [reflectEnd_point]
        simp [up, newPoint, alphaLabel, loopOfSide_sideTarget]
      · rw [reflectEnd_old hp]
        simp [up, oldPoint, alphaLabel, hp]
    rw [isAlphaEnd_reflectEnd, not_not] at hd
    rw [hkey t hd, hkey _ (h.isAlphaEnd_edge _ hd), h.alphaLabel_edge _ hd]

end FloerTheory.DiagonalPiece
