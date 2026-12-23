/-
The straight foam of a subdivision in space.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamEdges
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepMiddle
import Mathlib.Analysis.Convex.Join

/-!
# The straight foam of a subdivision in space

All triangles stand upright over segments of the web.  Over one segment they make up fans in the
three rectangles, the middle one with the pieces along one side; over different segments they meet
over common ends, and two layers meet in their common level.

* `GlFoam.IsSubdivision.straight_affineIndependent`, `GlFoam.IsSubdivision.straight_inter`: the
  triangulation is embedded.
-/

namespace GlFoam

open Triangulation

/-- Cones from one point over sets on a level away from it meet in the cone over the common part
of their hulls. -/
theorem apex_inter {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E →ᵃ[ℝ] ℝ) {C : E}
    {A B : Set E} (hC : f C = 0) (hA : ∀ y ∈ A, f y = 1) (hB : ∀ y ∈ B, f y = 1) :
    convexHull ℝ (insert C A) ∩ convexHull ℝ (insert C B) ⊆
      convexHull ℝ (insert C (convexHull ℝ A ∩ convexHull ℝ B)) := by
  rintro x ⟨hx, hx'⟩
  have hmem : C ∈ convexHull ℝ (insert C (convexHull ℝ A ∩ convexHull ℝ B)) :=
    subset_convexHull ℝ _ (Set.mem_insert _ _)
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp only [insert_empty_eq, convexHull_singleton, Set.mem_singleton_iff] at hx
    rwa [hx]
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp only [insert_empty_eq, convexHull_singleton, Set.mem_singleton_iff] at hx'
    rwa [hx']
  rw [convexHull_insert hAne, mem_convexJoin] at hx
  rw [convexHull_insert hBne, mem_convexJoin] at hx'
  obtain ⟨c, rfl, y, hy, s, t, hs, ht, hst, rfl⟩ := hx
  obtain ⟨c, rfl, y', hy', s', t', hs', ht', hst', he⟩ := hx'
  have hlev : ∀ S : Set E, (∀ y ∈ S, f y = 1) → ∀ z ∈ convexHull ℝ S, f z = 1 := fun S hS z hz =>
    convexHull_min (t := f ⁻¹' {1}) hS ((convex_singleton 1).affine_preimage f) hz
  have htt : t' = t := by
    have := congrArg f he
    rw [Convex.combo_affine_apply hst', Convex.combo_affine_apply hst, hC, hlev A hA y hy,
      hlev B hB y' hy'] at this
    simpa using this
  subst htt
  obtain rfl : s' = s := by linarith
  rcases eq_or_ne t' 0 with rfl | hne
  · rw [show s' = 1 by linarith]
    simpa using hmem
  · rw [add_right_inj] at he
    obtain rfl : y' = y := smul_right_injective E hne he
    exact (convex_convexHull ℝ _) hmem (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨hy, hy'⟩))
      hs ht hst

/-- A triangle with two corners at one level and one off it is not degenerate. -/
theorem affineIndependent_level_apex {q r c : ℝ × ℝ} {z zc : ℝ} (hne : q ≠ r) (hz : zc ≠ z) :
    AffineIndependent ℝ ![(q, z), (r, z), (c, zc)] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hsum
  simp only [Fin.sum_univ_three, Matrix.cons_val, Prod.ext_iff (x := w 0 • (q, z) + _ + _),
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at hw hsum
  have h2 : w 2 = 0 := by
    have : w 2 * (zc - z) = 0 := by linear_combination hsum.2 - z * hw
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hz)
  have h1 : w 1 = -w 0 := by linarith
  have h0 : w 0 = 0 := by
    have := hsum.1
    rw [h2, h1] at this
    have : w 0 • (q - r) = 0 := by linear_combination (norm := module) this
    exact (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  intro k
  fin_cases k <;> simp_all

variable {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges} {rev : Bool}

/-- The side of a rectangle that a frame side of a polygon is. -/
def frameIndex (j : Fin 3) : Fin 4 := ![0, 1, 3] j

/-- A frame triangle is one of the rectangle of the middle layer. -/
theorem subdivisionVertex_frame (e : Fin Γ.numEdges) (j : Fin 3) :
    subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' (.inr (.inr (.inl (e, j))))) =
      collarFan (fanStart Γ rev e) (fanFinish Γ rev e) (subdivisionLevel rev 1)
        (subdivisionLevel rev 2) (frameIndex j) := by
  rw [subdivisionVertex_cell]
  funext k
  fin_cases j <;> fin_cases k <;>
    simp [rimTail, rimHead, cellFan, fanApex, collarFan, frameIndex, ← fan_middle Γ rev]

/-- A triangle next to the plane of the web is one of a rectangle. -/
theorem subdivisionVertex_lower (e : Fin Γ.numEdges) (j : Fin 4) :
    subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' (.inl (e, j))) =
      collarFan (fanStart Γ rev e) (fanFinish Γ rev e) (subdivisionLevel rev 0)
        (subdivisionLevel rev 1) j := by
  rw [subdivisionVertex_cell]
  funext k
  fin_cases j <;> fin_cases k <;>
    simp [rimTail, rimHead, cellFan, fanApex, collarFan, ← fan_middle Γ rev]

/-- A triangle next to the plane of the subdivision is one of a rectangle. -/
theorem subdivisionVertex_upper (e : Fin Γ'.numEdges) (j : Fin 4) :
    subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' (.inr (.inl (e, j)))) =
      collarFan (fanFinish Γ' rev e) (fanStart Γ' rev e) (subdivisionLevel rev 3)
        (subdivisionLevel rev 2) j := by
  rw [subdivisionVertex_cell]
  funext k
  fin_cases j <;> fin_cases k <;>
    simp [rimTail, rimHead, cellFan, fanApex, collarFan, ← fan_middle Γ' rev, add_comm]

/-- The heights over the three layers are apart. -/
theorem level_between {z : ℝ} :
    ((z ∈ segment ℝ (subdivisionLevel rev 0) (subdivisionLevel rev 1) →
        z ∈ segment ℝ (subdivisionLevel rev 1) (subdivisionLevel rev 2) →
        z = subdivisionLevel rev 1) ∧
      (z ∈ segment ℝ (subdivisionLevel rev 3) (subdivisionLevel rev 2) →
        z ∈ segment ℝ (subdivisionLevel rev 1) (subdivisionLevel rev 2) →
        z = subdivisionLevel rev 2) ∧
      (z ∈ segment ℝ (subdivisionLevel rev 3) (subdivisionLevel rev 2) →
        ¬ z ∈ segment ℝ (subdivisionLevel rev 0) (subdivisionLevel rev 1)) ∧
      (z ∈ segment ℝ (subdivisionLevel rev 2)
          ((subdivisionLevel rev 1 + subdivisionLevel rev 2) / 2) →
        z ≠ subdivisionLevel rev 1)) := by
  simp only [segment_eq_uIcc, Set.mem_uIcc]
  cases rev <;> norm_num [subdivisionLevel] <;> refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (h | h) (h' | h') <;> linarith
  · rintro (h | h) (h' | h') <;> linarith
  · rintro (h | h) <;> refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> linarith
  · rintro (h | h) <;> intro h' <;> linarith
  · rintro (h | h) (h' | h') <;> linarith
  · rintro (h | h) (h' | h') <;> linarith
  · rintro (h | h) <;> refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> linarith
  · rintro (h | h) <;> intro h' <;> linarith

namespace IsSubdivision

variable (h : IsSubdivision Γ Γ' parent)

include h

/-- An end of a segment on a piece is an end of the piece. -/
theorem end_of_mem_piece {e : Fin Γ.numEdges} {f : Fin Γ'.numEdges} {p : ℝ × ℝ}
    (he : p = fanStart Γ rev e ∨ p = fanFinish Γ rev e)
    (hp : p ∈ segment ℝ (fanStart Γ' rev f) (fanFinish Γ' rev f)) :
    p = fanStart Γ' rev f ∨ p = fanFinish Γ' rev f := by
  have hs : ∀ (Δ : PlaneWeb) (a : Fin Δ.numEdges) (q : ℝ × ℝ),
      (q = fanStart Δ rev a ∨ q = fanFinish Δ rev a) ↔ (Δ.tail a = q ∨ Δ.head a = q) := by
    intro Δ a q
    cases rev <;> simp [fanStart, fanFinish, eq_comm, or_comm]
  rw [hs] at he ⊢
  have hseg : p ∈ segment ℝ (Γ'.tail f) (Γ'.head f) := by
    cases rev
    · exact segment_symm ℝ (fanStart Γ' false f) _ ▸ hp
    · exact hp
  obtain ⟨g, -, hg⟩ := h.exists_piece_at he
  rcases eq_or_ne f g with rfl | hne
  · exact hg
  · have hmem : p ∈ segment ℝ (Γ'.tail g) (Γ'.head g) := by
      rcases hg with hg | hg <;> rw [← hg]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    simpa [eq_comm] using (Γ'.meet f g hne ⟨hseg, hmem⟩).1

/-- The rim of a piece lies on the side of the rectangle of its segment. -/
theorem piece_subset (f : Fin Γ'.numEdges) :
    convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev
        (subdivisionCell Γ Γ' (.inr (.inr (.inr f)))))) ⊆
      convexHull ℝ (Set.range (collarFan (fanStart Γ rev (parent f)) (fanFinish Γ rev (parent f))
        (subdivisionLevel rev 1) (subdivisionLevel rev 2) 2)) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rw [subdivisionVertex_cell]
  set a := fanStart Γ rev (parent f)
  set b := fanFinish Γ rev (parent f)
  set S := Set.range (collarFan a b (subdivisionLevel rev 1) (subdivisionLevel rev 2) 2)
  have hab : segment ℝ a b = segment ℝ (Γ.tail (parent f)) (Γ.head (parent f)) := by
    cases rev
    · exact segment_symm ℝ _ _
    · rfl
  have hside : ∀ q, q ∈ segment ℝ (Γ.tail (parent f)) (Γ.head (parent f)) →
      (q, subdivisionLevel rev 2) ∈ convexHull ℝ S := by
    intro q hq
    rw [← hab] at hq
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
    have hp : (s • a + t • b, subdivisionLevel rev 2) =
        s • (a, subdivisionLevel rev 2) + t • (b, subdivisionLevel rev 2) := by
      simp [← add_mul, hst]
    rw [hp]
    exact (convex_convexHull ℝ S) (subset_convexHull ℝ S ⟨1, rfl⟩) (subset_convexHull ℝ S ⟨0, rfl⟩)
      hs ht hst
  rintro _ ⟨k, rfl⟩
  fin_cases k
  · exact hside _ (by cases rev; exacts [h.tail_mem f, h.head_mem f])
  · exact hside _ (by cases rev; exacts [h.head_mem f, h.tail_mem f])
  · refine subset_convexHull ℝ S ⟨2, ?_⟩
    simp [collarFan, cellFan, fanApex, a, b, ← fan_middle Γ rev]

omit h in
/-- The triangles are not degenerate. -/
theorem straight_affineIndependent (t : Fin (subdivisionSize Γ Γ')) :
    AffineIndependent ℝ (id ∘ subdivisionVertex Γ Γ' parent rev t) := by
  have hinj := (subdivisionLevel_ne (rev := rev)).1
  obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  rw [Function.id_comp]
  rcases i with ⟨e, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  · rw [subdivisionVertex_lower]
    exact wall_affineIndependent (fan_ends Γ rev e).1 (hinj.ne (by decide)) j
  · rw [subdivisionVertex_upper]
    exact wall_affineIndependent (fan_ends Γ' rev e).1.symm (hinj.ne (by decide)) j
  · rw [subdivisionVertex_frame]
    exact wall_affineIndependent (fan_ends Γ rev e).1 (hinj.ne (by decide)) _
  · rw [subdivisionVertex_cell]
    exact affineIndependent_level_apex (fan_ends Γ' rev e).1.symm
      (fanApex_ne_level (Γ' := Γ') (.inr (.inr (parent e))) 2)

/-- The middle layer over a segment at one of its ends. -/
theorem middle_over {i : SubdivisionCell Γ Γ'} {e : Fin Γ.numEdges}
    (hi : cellFan Γ Γ' parent i = .inr (.inr e)) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ
      (Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i))))
    (hp : x.1 = fanStart Γ rev e ∨ x.1 = fanFinish Γ rev e) :
    x ∈ convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i)) ∩
      {(x.1, subdivisionLevel rev 1), (x.1, subdivisionLevel rev 2)}) := by
  rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | f <;> simp [cellFan] at hi
  · subst hi
    rw [subdivisionVertex_frame] at hx ⊢
    refine convexHull_mono ?_ (wall_over (fan_ends Γ rev a).1 hx hp)
    exact fun v hv => ⟨hv.1, wall_over_subset (fan_ends Γ rev a).1 hp _ hv⟩
  · subst hi
    have h2 := wall_over (fan_ends Γ rev (parent f)).1 (h.piece_subset f hx) hp
    have hsub : Set.range (collarFan (fanStart Γ rev (parent f)) (fanFinish Γ rev (parent f))
        (subdivisionLevel rev 1) (subdivisionLevel rev 2) 2) ∩ {v | v.1 = x.1} ⊆
          {(x.1, subdivisionLevel rev 2)} := by
      rintro v ⟨⟨k, rfl⟩, hk⟩
      fin_cases k <;> simp [collarFan] at hk ⊢
      · exact hk
      · exact hk
      · exfalso
        have hm := wall_over_subset (z := subdivisionLevel rev 1) (z' := subdivisionLevel rev 2)
          (fan_ends Γ rev (parent f)).1 hp 2 ⟨⟨2, rfl⟩, by simpa [collarFan] using hk⟩
        simp [collarFan, Prod.ext_iff] at hm
        obtain ⟨n₁, n₂, -⟩ := (subdivisionLevel_ne (rev := rev)).2 1
        obtain ⟨m₁, m₂, -⟩ := (subdivisionLevel_ne (rev := rev)).2 2
        rcases hm with hm | hm
        · exact n₂ hm.2.symm
        · exact m₂ hm.2.symm
    have hxe : x = (x.1, subdivisionLevel rev 2) := by
      have := convexHull_mono hsub h2
      rwa [convexHull_singleton] at this
    rw [subdivisionVertex_cell] at hx ⊢
    refine subset_convexHull ℝ _ ⟨?_, Or.inr hxe⟩
    -- the point is on the rim of the piece
    let g : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ :=
      ((fanApex Γ Γ' rev (.inr (.inr (parent f)))).2 - subdivisionLevel rev 2) •
        ((LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap -
          AffineMap.const ℝ _ (subdivisionLevel rev 2))
    have hg : ∀ y, g y = ((fanApex Γ Γ' rev (.inr (.inr (parent f)))).2 - subdivisionLevel rev 2) *
        (y.2 - subdivisionLevel rev 2) := fun y => by simp [g]
    have hface := mem_convexHull_face g (s := Set.range ![rimTail Γ Γ' rev (.inr (.inr (.inr f))),
        rimHead Γ Γ' rev (.inr (.inr (.inr f))), fanApex Γ Γ' rev (.inr (.inr (parent f)))]) (by
      rintro _ ⟨k, rfl⟩
      rw [hg]
      fin_cases k <;> simp [rimTail, rimHead]
      exact mul_self_nonneg _) hx (by rw [hg, hxe]; simp)
    have hseg : x.1 ∈ segment ℝ (fanStart Γ' rev f) (fanFinish Γ' rev f) :=
      (level_proj (h := subdivisionLevel rev 2) ?_ hface).1
    · rcases h.end_of_mem_piece hp hseg with e | e <;> rw [hxe, e]
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · rintro v ⟨⟨k, rfl⟩, hk⟩
      rw [Set.mem_ofPred_eq, hg] at hk
      fin_cases k <;> simp [rimTail, rimHead, sub_eq_zero,
        fanApex_ne_level (rev := rev) (Sum.inr (Sum.inr (parent f)) : SubdivisionFan Γ Γ') 2] at hk ⊢

/-- The middle layer at a level. -/
theorem middle_level {i : SubdivisionCell Γ Γ'} {e : Fin Γ.numEdges}
    (hi : cellFan Γ Γ' parent i = .inr (.inr e)) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ
      (Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i)))) :
    x.1 ∈ segment ℝ (fanStart Γ rev e) (fanFinish Γ rev e) ∧
      x.2 ∈ segment ℝ (subdivisionLevel rev 1) (subdivisionLevel rev 2) := by
  rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | f <;> simp [cellFan] at hi
  · subst hi
    rw [subdivisionVertex_frame] at hx
    exact wall_proj hx
  · subst hi
    exact wall_proj (h.piece_subset f hx)

/-- A triangle next to the plane of the web and one of the middle layer. -/
theorem lower_middle {a : Fin Γ.numEdges} {j : Fin 4} {i : SubdivisionCell Γ Γ'}
    {e : Fin Γ.numEdges} (hi : cellFan Γ Γ' parent i = .inr (.inr e)) :
    convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev
        (subdivisionCell Γ Γ' (.inl (a, j))))) ∩
      convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i))) ⊆
    convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev
        (subdivisionCell Γ Γ' (.inl (a, j)))) ∩
      Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i))) := by
  rintro x ⟨hx, hx'⟩
  have hz := subdivisionLevel_ne (rev := rev)
  rw [subdivisionVertex_lower] at hx ⊢
  have hh : x.2 = subdivisionLevel rev 1 :=
    level_between.1 (wall_proj hx).2 (h.middle_level hi hx').2
  rcases i with ⟨b, l⟩ | ⟨b, l⟩ | ⟨b, l⟩ | f <;> simp [cellFan] at hi
  · subst hi
    rw [subdivisionVertex_frame] at hx' ⊢
    set w := collarFan (fanStart Γ rev b) (fanFinish Γ rev b) (subdivisionLevel rev 1)
      (subdivisionLevel rev 2) (frameIndex l) with hw
    have hw' : w = collarFan (fanFinish Γ rev b) (fanStart Γ rev b) (subdivisionLevel rev 2)
        (subdivisionLevel rev 1) (frameIndex l + 2) := by
      rw [hw, ← collarFan_reverse]
    rw [hw'] at hx' ⊢
    refine convexHull_mono ?_ (level_inter Set.inter_subset_right Set.inter_subset_right ?_
      ⟨wall_level (hz.1.ne (by decide)) hx hh, wall_level (hz.1.ne (by decide)) hx' hh⟩)
    · exact fun v hv => ⟨hv.1.1, hv.2.1⟩
    · rcases eq_or_ne a b with rfl | hne
      · exact Or.inl (Set.pair_comm _ _)
      · right
        have := Γ.meet a b hne
        cases rev <;> simpa [fanStart, fanFinish, segment_symm, Set.pair_comm] using this
  · exfalso
    rw [subdivisionVertex_cell] at hx'
    refine level_between.2.2.2 ?_ hh
    refine convexHull_min (t := {v : (ℝ × ℝ) × ℝ | v.2 ∈ segment ℝ (subdivisionLevel rev 2)
      ((subdivisionLevel rev 1 + subdivisionLevel rev 2) / 2)}) ?_
      ((convex_segment _ _).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)) hx'
    rintro _ ⟨k, rfl⟩
    fin_cases k
    exacts [left_mem_segment ℝ _ _, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

omit h in
/-- A piece of the rim at the level of the subdivision. -/
theorem piece_level {f : Fin Γ'.numEdges} {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev
      (subdivisionCell Γ Γ' (.inr (.inr (.inr f)))))))
    (hh : x.2 = subdivisionLevel rev 2) :
    x ∈ convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev
        (subdivisionCell Γ Γ' (.inr (.inr (.inr f))))) ∩
      {(fanStart Γ' rev f, subdivisionLevel rev 2),
        (fanFinish Γ' rev f, subdivisionLevel rev 2)}) := by
  rw [subdivisionVertex_cell] at hx ⊢
  let g : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ :=
    ((fanApex Γ Γ' rev (.inr (.inr (parent f)))).2 - subdivisionLevel rev 2) •
      ((LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap - AffineMap.const ℝ _ (subdivisionLevel rev 2))
  have hg : ∀ y, g y = ((fanApex Γ Γ' rev (.inr (.inr (parent f)))).2 - subdivisionLevel rev 2) *
      (y.2 - subdivisionLevel rev 2) := fun y => by simp [g]
  refine convexHull_mono ?_ (mem_convexHull_face g ?_ hx (by rw [hg, hh]; simp))
  · rintro v ⟨⟨k, rfl⟩, hk⟩
    rw [Set.mem_ofPred_eq, hg] at hk
    refine ⟨⟨k, rfl⟩, ?_⟩
    fin_cases k <;> simp [rimTail, rimHead, cellFan, sub_eq_zero,
      fanApex_ne_level (rev := rev) (Sum.inr (Sum.inr (parent f)) : SubdivisionFan Γ Γ') 2] at hk ⊢
  · rintro _ ⟨k, rfl⟩
    rw [hg]
    fin_cases k <;> simp [rimTail, rimHead, cellFan]
    exact mul_self_nonneg _

/-- A triangle next to the plane of the subdivision and one of the middle layer. -/
theorem upper_middle {a : Fin Γ'.numEdges} {j : Fin 4} {i : SubdivisionCell Γ Γ'}
    {e : Fin Γ.numEdges} (hi : cellFan Γ Γ' parent i = .inr (.inr e)) :
    convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev
        (subdivisionCell Γ Γ' (.inr (.inl (a, j)))))) ∩
      convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i))) ⊆
    convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev
        (subdivisionCell Γ Γ' (.inr (.inl (a, j))))) ∩
      Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i))) := by
  rintro x ⟨hx, hx'⟩
  have hz := (subdivisionLevel_ne (rev := rev)).1
  rw [subdivisionVertex_upper] at hx ⊢
  have hh : x.2 = subdivisionLevel rev 2 :=
    level_between.2.1 (wall_proj hx).2 (h.middle_level hi hx').2
  have h1 := wall_level (hz.ne (by decide)) hx hh
  rcases i with ⟨b, l⟩ | ⟨b, l⟩ | ⟨b, l⟩ | f <;> simp [cellFan] at hi
  · subst hi
    rw [subdivisionVertex_frame] at hx' ⊢
    have h2 := wall_level (hz.ne (by decide)) hx' hh
    -- only one corner of the frame triangle is at this level
    obtain ⟨p, hp, hsub⟩ : ∃ p, (p = fanStart Γ rev b ∨ p = fanFinish Γ rev b) ∧
        Set.range (collarFan (fanStart Γ rev b) (fanFinish Γ rev b) (subdivisionLevel rev 1)
          (subdivisionLevel rev 2) (frameIndex l)) ∩
        {(fanStart Γ rev b, subdivisionLevel rev 2), (fanFinish Γ rev b, subdivisionLevel rev 2)} ⊆
          {(p, subdivisionLevel rev 2)} := by
      refine ⟨if l = 1 then fanFinish Γ rev b else fanStart Γ rev b,
        by split_ifs; exacts [Or.inr rfl, Or.inl rfl], ?_⟩
      have hc : (subdivisionLevel rev 1 + subdivisionLevel rev 2) / 2 ≠ subdivisionLevel rev 2 :=
        fun e => ((subdivisionLevel_ne (rev := rev)).2 2).2.1 e.symm
      rintro v ⟨⟨k, rfl⟩, hv⟩
      fin_cases l <;> fin_cases k <;>
        simp [frameIndex, collarFan, hc, hz.eq_iff] at hv ⊢
    have hx2 := convexHull_mono hsub h2
    rw [convexHull_singleton, Set.mem_singleton_iff] at hx2
    subst hx2
    have hseg := (level_proj Set.inter_subset_right h1).1
    refine subset_convexHull ℝ _ ⟨(level_end Set.inter_subset_right ?_ h1 rfl).1,
      (level_end Set.inter_subset_right hp h2 rfl).1⟩
    exact (h.end_of_mem_piece hp (segment_symm ℝ (fanFinish Γ' rev a) _ ▸ hseg)).symm
  · refine convexHull_mono ?_ (level_inter Set.inter_subset_right Set.inter_subset_right ?_
      ⟨h1, piece_level hx' hh⟩)
    · exact fun v hv => ⟨hv.1.1, hv.2.1⟩
    · rcases eq_or_ne a f with rfl | hne
      · exact Or.inl (Set.pair_comm _ _)
      · right
        have := Γ'.meet a f hne
        cases rev <;> simpa [fanStart, fanFinish, segment_symm, Set.pair_comm] using this

/-- Two triangles of the middle layer over one segment. -/
theorem middle_same {i i' : SubdivisionCell Γ Γ'} {e : Fin Γ.numEdges}
    (hi : cellFan Γ Γ' parent i = .inr (.inr e)) (hi' : cellFan Γ Γ' parent i' = .inr (.inr e)) :
    convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i))) ∩
      convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i'))) ⊆
    convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i)) ∩
      Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i'))) := by
  set z₂ := subdivisionLevel rev 2
  set C := fanApex Γ Γ' rev (.inr (.inr e)) with hCdef
  have hab := (fan_ends Γ rev e).1
  have hz : subdivisionLevel rev 1 ≠ z₂ := (subdivisionLevel_ne (rev := rev)).1.ne (by decide)
  have hC : C.2 ≠ z₂ := fanApex_ne_level _ _
  let g : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ :=
    (z₂ - C.2)⁻¹ • ((LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap - AffineMap.const ℝ _ C.2)
  have hg : ∀ y, g y = (z₂ - C.2)⁻¹ * (y.2 - C.2) := fun y => by simp [g]
  have h0 : g C = 0 := by rw [hg, sub_self, mul_zero]
  have h1 : ∀ q : ℝ × ℝ, g (q, z₂) = 1 := fun q => by
    rw [hg, inv_mul_cancel₀ (sub_ne_zero.2 hC.symm)]
  -- a piece as a cone over its rim
  have hcone : ∀ f, parent f = e →
      Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' (.inr (.inr (.inr f))))) =
        insert C {(fanStart Γ' rev f, z₂), (fanFinish Γ' rev f, z₂)} := by
    intro f hf
    subst hf
    rw [subdivisionVertex_cell]
    ext v
    simp [rimTail, rimHead, cellFan, C, z₂]
  have mixed : ∀ (l : Fin 3) (f : Fin Γ'.numEdges), parent f = e →
      convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev
          (subdivisionCell Γ Γ' (.inr (.inr (.inl (e, l))))))) ∩
        convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev
          (subdivisionCell Γ Γ' (.inr (.inr (.inr f)))))) ⊆
      convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev
          (subdivisionCell Γ Γ' (.inr (.inr (.inl (e, l)))))) ∩
        Set.range (subdivisionVertex Γ Γ' parent rev
          (subdivisionCell Γ Γ' (.inr (.inr (.inr f)))))) := by
    rintro l f hf x ⟨hx, hx'⟩
    have hx2 := h.piece_subset f hx'
    rw [hf] at hx2
    rw [subdivisionVertex_frame] at hx ⊢
    rw [hcone f hf] at hx' ⊢
    set T := Set.range (collarFan (fanStart Γ rev e) (fanFinish Γ rev e) (subdivisionLevel rev 1) z₂
      (frameIndex l))
    set R : Set ((ℝ × ℝ) × ℝ) := {(fanStart Γ rev e, z₂), (fanFinish Γ rev e, z₂)}
    have hCT : C ∈ T := ⟨2, by
      obtain ⟨j, hj⟩ : ∃ j, j = frameIndex l := ⟨_, rfl⟩
      rw [← hj]
      fin_cases j <;> simp [collarFan, C, fanApex, ← fan_middle Γ rev, z₂]⟩
    have hTR : T ∩ Set.range (collarFan (fanStart Γ rev e) (fanFinish Γ rev e)
        (subdivisionLevel rev 1) z₂ 2) ⊆ insert C (T ∩ R) := by
      rintro v ⟨hv, k, rfl⟩
      fin_cases k
      · exact Or.inr ⟨hv, Or.inr rfl⟩
      · exact Or.inr ⟨hv, Or.inl rfl⟩
      · exact Or.inl (by simp [collarFan, C, fanApex, ← fan_middle Γ rev, z₂])
    have hx3 := convexHull_mono hTR (wall_inter hab hz _ 2 ⟨hx, hx2⟩)
    have hpair : ∀ (Δ : PlaneWeb) (a : Fin Δ.numEdges) y,
        y ∈ ({(fanStart Δ rev a, z₂), (fanFinish Δ rev a, z₂)} : Set _) → g y = 1 := by
      rintro Δ a y (rfl | rfl) <;> exact h1 _
    refine convexHull_min ?_ (convex_convexHull ℝ _)
      (apex_inter g h0 (fun y hy => hpair Γ e y hy.2) (hpair Γ' f) ⟨hx3, hx'⟩)
    rintro v (rfl | ⟨hv, hv'⟩)
    · exact subset_convexHull ℝ _ ⟨hCT, Set.mem_insert _ _⟩
    · have hv2 : v ∈ T ∩ R := by
        obtain ⟨p, hp, hsub⟩ : ∃ p, (p = fanStart Γ rev e ∨ p = fanFinish Γ rev e) ∧
            T ∩ R ⊆ {(p, z₂)} := by
          refine ⟨if l = 1 then fanFinish Γ rev e else fanStart Γ rev e,
            by split_ifs; exacts [Or.inr rfl, Or.inl rfl], ?_⟩
          have hc : (subdivisionLevel rev 1 + z₂) / 2 ≠ z₂ := fun e => hC (by
            simp [C, fanApex, z₂] at e ⊢; linarith)
          rintro v ⟨⟨k, rfl⟩, hv⟩
          fin_cases l <;> fin_cases k <;>
            simp [R, frameIndex, collarFan, hc, hz] at hv ⊢
        have := convexHull_mono hsub hv
        rw [convexHull_singleton, Set.mem_singleton_iff] at this
        subst this
        exact level_end Set.inter_subset_right hp hv rfl
      have hp : v.1 = fanStart Γ rev e ∨ v.1 = fanFinish Γ rev e := by
        rcases hv2.2 with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      have hpf := h.end_of_mem_piece hp (level_proj subset_rfl hv').1
      exact subset_convexHull ℝ _ ⟨hv2.1, Or.inr (level_end subset_rfl hpf hv' rfl)⟩
  rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | f <;> simp [cellFan] at hi <;>
    rcases i' with ⟨b, l⟩ | ⟨b, l⟩ | ⟨b, l⟩ | f' <;> simp [cellFan] at hi'
  · subst hi; subst hi'
    simp only [subdivisionVertex_frame]
    exact wall_inter hab hz _ _
  · subst hi
    exact mixed j f' hi'
  · subst hi'
    rw [Set.inter_comm, Set.inter_comm (Set.range _)]
    exact mixed l f hi
  · rintro x ⟨hx, hx'⟩
    rw [hcone f hi] at hx ⊢
    rw [hcone f' hi'] at hx' ⊢
    have hpair : ∀ (a : Fin Γ'.numEdges) y,
        y ∈ ({(fanStart Γ' rev a, z₂), (fanFinish Γ' rev a, z₂)} : Set _) → g y = 1 := by
      rintro a y (rfl | rfl) <;> exact h1 _
    refine convexHull_min ?_ (convex_convexHull ℝ _) (apex_inter g h0 (hpair f) (hpair f') ⟨hx, hx'⟩)
    rintro v (rfl | hv)
    · exact subset_convexHull ℝ _ ⟨Set.mem_insert _ _, Set.mem_insert _ _⟩
    · refine convexHull_mono ?_ (level_inter subset_rfl subset_rfl ?_ hv)
      · exact fun w hw => ⟨Or.inr hw.1, Or.inr hw.2⟩
      rcases eq_or_ne f f' with rfl | hne
      · exact Or.inl rfl
      · right
        have := Γ'.meet f f' hne
        cases rev <;> simpa [fanStart, fanFinish, segment_symm, Set.pair_comm] using this

/-- Two triangles of the middle layer. -/
theorem middle_middle {i i' : SubdivisionCell Γ Γ'} {e e' : Fin Γ.numEdges}
    (hi : cellFan Γ Γ' parent i = .inr (.inr e)) (hi' : cellFan Γ Γ' parent i' = .inr (.inr e')) :
    convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i))) ∩
      convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i'))) ⊆
    convexHull ℝ (Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i)) ∩
      Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i'))) := by
  rintro x ⟨hx, hx'⟩
  rcases eq_or_ne e e' with rfl | hne
  · exact h.middle_same hi hi' ⟨hx, hx'⟩
  · have hm : ∀ a, segment ℝ (fanStart Γ rev a) (fanFinish Γ rev a) =
        segment ℝ (Γ.tail a) (Γ.head a) := fun a => by
      cases rev
      · exact segment_symm ℝ _ _
      · rfl
    have hseg := (h.middle_level hi hx).1
    have hseg' := (h.middle_level hi' hx').1
    rw [hm] at hseg hseg'
    obtain ⟨h1, h2⟩ := Γ.meet e e' hne ⟨hseg, hseg'⟩
    have hp : ∀ a, x.1 ∈ ({Γ.tail a, Γ.head a} : Set (ℝ × ℝ)) →
        x.1 = fanStart Γ rev a ∨ x.1 = fanFinish Γ rev a := fun a ha => by
      cases rev <;> simpa [fanStart, fanFinish, or_comm] using ha
    refine convexHull_mono ?_ (convexHull_inter_of_subset_pair Set.inter_subset_right
      Set.inter_subset_right ⟨h.middle_over hi hx (hp _ h1), h.middle_over hi' hx' (hp _ h2)⟩)
    exact fun v hv => ⟨hv.1.1, hv.2.1⟩

/-- Two triangles meet only in what their common vertices span. -/
theorem straight_inter (t t' : Fin (subdivisionSize Γ Γ')) :
    convexHull ℝ (Set.range (id ∘ subdivisionVertex Γ Γ' parent rev t)) ∩
        convexHull ℝ (Set.range (id ∘ subdivisionVertex Γ Γ' parent rev t')) ⊆
      convexHull ℝ (id '' (Set.range (subdivisionVertex Γ Γ' parent rev t) ∩
        Set.range (subdivisionVertex Γ Γ' parent rev t'))) := by
  simp only [Function.id_comp, Set.image_id]
  obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  obtain ⟨i', rfl⟩ := (subdivisionCell Γ Γ').surjective t'
  have hz := (subdivisionLevel_ne (rev := rev)).1
  have hap : ∀ a b : Fin 4, ∀ (u v : Fin Γ'.numEdges) x,
      x ∈ convexHull ℝ (Set.range (collarFan (fanFinish Γ' rev u) (fanStart Γ' rev u)
        (subdivisionLevel rev 3) (subdivisionLevel rev 2) a)) →
      ∀ w : Fin Γ.numEdges, x ∉ convexHull ℝ (Set.range (collarFan (fanStart Γ rev w)
        (fanFinish Γ rev w) (subdivisionLevel rev 0) (subdivisionLevel rev 1) b)) :=
    fun a b u v x hx w hx' => level_between.2.2.1 (wall_proj hx).2 (wall_proj hx').2
  by_cases hm : ∃ e, cellFan Γ Γ' parent i = .inr (.inr e)
  · obtain ⟨e, he⟩ := hm
    rcases i' with ⟨b, l⟩ | ⟨b, l⟩ | ⟨b, l⟩ | f'
    · rw [Set.inter_comm, Set.inter_comm (Set.range _)]
      exact h.lower_middle he
    · rw [Set.inter_comm, Set.inter_comm (Set.range _)]
      exact h.upper_middle he
    · exact h.middle_middle he rfl
    · exact h.middle_middle he rfl
  · rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | f
    rotate_left 2
    · exact absurd ⟨a, rfl⟩ hm
    · exact absurd ⟨parent f, rfl⟩ hm
    all_goals rcases i' with ⟨b, l⟩ | ⟨b, l⟩ | ⟨b, l⟩ | f'
    · simp only [subdivisionVertex_lower]
      rcases eq_or_ne a b with rfl | hne
      · exact wall_inter (fan_ends Γ rev a).1 (hz.ne (by decide)) j l
      · refine wall_inter_of_meet (fan_ends Γ rev a).1 (fan_ends Γ rev b).1 ?_ j l
        have := Γ.meet a b hne
        cases rev <;> simpa [fanStart, fanFinish, segment_symm, Set.pair_comm] using this
    · simp only [subdivisionVertex_lower, subdivisionVertex_upper]
      exact fun x hx => absurd hx.1 (hap l j b b x hx.2 a)
    · exact h.lower_middle rfl
    · exact h.lower_middle rfl
    · simp only [subdivisionVertex_lower, subdivisionVertex_upper]
      exact fun x hx => absurd hx.2 (hap j l a a x hx.1 b)
    · simp only [subdivisionVertex_upper]
      rcases eq_or_ne a b with rfl | hne
      · exact wall_inter (fan_ends Γ' rev a).1.symm (hz.ne (by decide)) j l
      · refine wall_inter_of_meet (fan_ends Γ' rev a).1.symm (fan_ends Γ' rev b).1.symm ?_ j l
        have := Γ'.meet a b hne
        cases rev <;> simpa [fanStart, fanFinish, segment_symm, Set.pair_comm] using this
    · exact h.upper_middle rfl
    · exact h.upper_middle rfl

end IsSubdivision

end GlFoam
