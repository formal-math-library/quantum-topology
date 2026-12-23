/-
The flows of pigments at a step at a brick.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebLegs
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepPigments

/-!
# Pigments at a step at a brick

The flow of a pigment in the colouring of a family is that of its height.  So the colourings of two
brick webs differ by the flow round a brick for a set of pigments exactly when their families do
at that brick, and the curves of two pigments are seen on the sides and legs of the brick.

* `GlFoam.Brick.pigmentFlow_familyColouring`: the flow of a pigment.
* `GlFoam.Brick.isPigmentStep_iff`: the steps of families.
* `GlFoam.Brick.two_mul_card_corners`: the curves of two pigments at a brick.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)

variable {N : ℕ} {H H' : ℤ × ℤ →₀ ℤ}

/-- A segment of the grid is the only one between its ends, and none runs back. -/
theorem netFlow_web_segment (g : ℤ × ℤ →₀ ℤ) (s : Segment) :
    (web g).netFlow (point (start s)) (point (finish s)) = jump g s := by
  classical
  rw [netFlow_web g (S := segments g ∪ {s}) Finset.subset_union_left,
    Finset.sum_eq_single_of_mem s (by simp) fun t _ hne => ?_]
  · have h := start_ne_finish s
    simp [point_injective.eq_iff, h]
  · rw [if_neg, if_neg, sub_zero, mul_zero]
    · rintro ⟨h₁, h₂⟩
      obtain ⟨⟨i, j⟩, k⟩ := s
      obtain ⟨⟨i', j'⟩, k'⟩ := t
      have h₁' := point_injective h₁
      have h₂' := point_injective h₂
      fin_cases k <;> fin_cases k' <;> simp [start, finish, Prod.ext_iff] at h₁' h₂' <;> omega
    · exact fun ⟨h₁, h₂⟩ => hne (segment_ext (point_injective h₁) (point_injective h₂))

/-- A height is determined by the flows of its web. -/
theorem eq_of_netFlow {g g' : ℤ × ℤ →₀ ℤ}
    (h : ∀ a b, (web g).netFlow a b = (web g').netFlow a b) : g = g' :=
  jump_injective fun s => by rw [← netFlow_web_segment, ← netFlow_web_segment, h]

/-- The flow of a pigment in the colouring of a family is the flow of its height. -/
theorem pigmentFlow_familyColouring {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h)
    (x : Fin N) (a b : ℝ × ℝ) :
    (web H).pigmentFlow (familyColouring H h) x a b = (web (h x)).netFlow a b := by
  classical
  rw [netFlow_web (h x) (S := segments H) fun s hs =>
      mem_segments.2 (hh.jump_eq (mem_segments.1 hs)).2, ← sum_segmentOf]
  unfold PlaneWeb.pigmentFlow
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [web, familyColouring, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : jump (h x) (segmentOf H e) = 0
  · simp [hj]
  · obtain ⟨h₁, h₂⟩ := hh.jump_eq hj
    simp only [source, target]
    rcases lt_or_gt_of_ne h₂ with h₃ | h₃
    · rw [h₁, Int.sign_eq_neg_one_of_neg h₃]
      simp [h₃.not_gt, and_comm]
    · rw [h₁, Int.sign_eq_one_of_pos h₃]
      simp [h₃, and_comm]

/-- A change of one at a brick adds to the flows those round its hexagon. -/
theorem netFlow_add_single (g : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (a b : ℝ × ℝ) :
    (web (g + single p 1)).netFlow a b = (web g).netFlow a b + polygonTurns (hexPoint p) a b ∧
      (web (g + single p (-1))).netFlow a b =
        (web g).netFlow a b + polygonTurns (hexPoint p ∘ Fin.rev) a b := by
  classical
  have hturn : ∀ P : Fin 6 → ℝ × ℝ, ((1 : ℕ) : ℤ) *
      (((Finset.univ.filter fun j => P j = a ∧ P (j + 1) = b).card : ℤ) -
        (Finset.univ.filter fun j => P j = b ∧ P (j + 1) = a).card) = polygonTurns P a b :=
    fun P => by simp [polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole]
  constructor
  · rw [← hturn]; exact_mod_cast (isPolygonStep_raise g p (m := 1) one_pos).step a b
  · rw [← hturn]; exact_mod_cast (isPolygonStep_lower g p (m := 1) one_pos).step a b

/-- Colourings of two brick webs differ by the flow round a brick for the pigments of `S` exactly
when the heights of these pigments differ by `ε` there and the others agree. -/
theorem isPigmentStep_iff {b a : Fin N → ℤ × ℤ →₀ ℤ} (hb : IsHeightFamily H b)
    (ha : IsHeightFamily H' a) (p : ℤ × ℤ) (S : Finset (Fin N)) {P : Fin 6 → ℝ × ℝ} {ε : ℤ}
    (hP : ∀ g u v, (web (g + single p ε)).netFlow u v = (web g).netFlow u v + polygonTurns P u v) :
    IsPigmentStep (Γ := web H) (Γ' := web H') (familyColouring H b) (familyColouring H' a) S P ↔
      ∀ x, a x = b x + single p (if x ∈ S then ε else 0) := by
  have key : ∀ x u v, (web (b x + single p (if x ∈ S then ε else 0))).netFlow u v =
      (web (b x)).netFlow u v + if x ∈ S then polygonTurns P u v else 0 := fun x u v => by
    by_cases hx : x ∈ S <;> simp [hx, hP]
  refine ⟨fun h x => eq_of_netFlow fun u v => ?_, fun h x u v => ?_⟩
  · rw [key, ← pigmentFlow_familyColouring ha, ← pigmentFlow_familyColouring hb, h x u v]
  · rw [pigmentFlow_familyColouring ha, pigmentFlow_familyColouring hb, h x, key]

/-- The curves of two pigments run along the segments across which the difference of their heights
changes. -/
theorem mem_bichromePairs_familyColouring {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h)
    (i j : Fin N) (s : Segment) :
    s(point (start s), point (finish s)) ∈ (web H).bichromePairs (familyColouring H h) i j ↔
      jump (h i - h j) s ≠ 0 := by
  refine PlaneWeb.mem_bichromePairs.trans ?_
  rw [pigmentFlow_familyColouring hh, pigmentFlow_familyColouring hh, netFlow_web_segment,
    netFlow_web_segment, jump_sub, sub_ne_zero]

/-- The curves of two pigments pass a grid point exactly when the difference of their heights
changes across a segment there. -/
theorem mem_pairEnds_familyColouring {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h)
    (i j : Fin N) (c : ℤ × ℤ) :
    point c ∈ pairEnds ((web H).bichromePairs (familyColouring H h) i j) ↔
      ∃ s ∈ segmentsAt c, jump (h i - h j) s ≠ 0 := by
  classical
  constructor
  · rw [mem_pairEnds]
    rintro ⟨u, hu, hc⟩
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hu
    have hs : segmentOf H e ∈ segmentsAt c := (source_or_target (H := H)).1 <| by
      rcases Sym2.mem_iff.1 hc with hc | hc
      exacts [Or.inl (point_injective hc.symm), Or.inr (point_injective hc.symm)]
    refine ⟨segmentOf H e, hs, (mem_bichromePairs_familyColouring hh i j _).1 ?_⟩
    convert hu using 1
    simp only [web, source, target]
    split_ifs
    exacts [rfl, Sym2.eq_swap]
  · rintro ⟨s, hs, hne⟩
    refine mem_pairEnds.2 ⟨_, (mem_bichromePairs_familyColouring hh i j s).2 hne, ?_⟩
    rcases mem_segmentsAt.1 hs with rfl | rfl <;> simp

/-- A side carries a change exactly when the bricks across it differ. -/
theorem natAbs_jump_hexSide (g : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (k : Fin 6) :
    (jump g (hexSide p k)).natAbs = (g p - g (hexNeighbour p k)).natAbs := by
  obtain ⟨i, j⟩ := p
  fin_cases k <;>
    simp [jump, leftBrick, rightBrick, hexSide, hexNeighbour,
      show j - 1 + 1 = j by ring, show i + 1 - 1 = i by ring] <;>
    omega

/-- A leg carries the change between the neighbours on its two sides. -/
theorem natAbs_jump_hexLeg (g : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (k : Fin 6) :
    (jump g (hexLeg p k)).natAbs =
      (g (hexNeighbour p (k - 1)) - g (hexNeighbour p k)).natAbs := by
  obtain ⟨i, j⟩ := p
  fin_cases k <;>
    simp [jump, leftBrick, rightBrick, hexLeg, hexNeighbour,
      show j - 1 + 1 = j by ring, show i + 1 - 1 = i by ring] <;>
    omega

/-- The sides of the hexagon of a brick as pairs of points differ. -/
theorem hexPair_injective (p : ℤ × ℤ) :
    Function.Injective fun k => s(hexPoint p k, hexPoint p (k + 1)) := by
  intro k l e
  rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, h'⟩
  · exact (isConvexFan_hex p).injective h
  · have h₁ := (isConvexFan_hex p).injective h
    have h₂ := (isConvexFan_hex p).injective h'
    omega

open Classical in
/-- **Two pigments at a brick.**  Twice the corners on their curves are twice the sides on them and
the legs on them. -/
theorem two_mul_card_corners {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) (i j : Fin N)
    (p : ℤ × ℤ) :
    2 * (Finset.univ.filter fun k =>
        hexPoint p k ∈ pairEnds ((web H).bichromePairs (familyColouring H h) i j)).card =
      2 * ((web H).bichromePairs (familyColouring H h) i j ∩
          Finset.univ.image fun k => s(hexPoint p k, hexPoint p (k + 1))).card +
        legCount (h i - h j) p := by
  set g := h i - h j
  have hsides : ((web H).bichromePairs (familyColouring H h) i j ∩
      Finset.univ.image fun k => s(hexPoint p k, hexPoint p (k + 1))) =
        (Finset.univ.filter fun k => jump g (hexSide p k) ≠ 0).image
          fun k => s(hexPoint p k, hexPoint p (k + 1)) := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_image]
    refine congrArg _ (Finset.filter_congr fun k _ => ?_)
    rw [← mem_bichromePairs_familyColouring hh]
    rcases hexSide_ends p k with ⟨-, h₀, h₁⟩ | ⟨-, h₀, h₁⟩
    · rw [h₀, h₁]; rfl
    · rw [h₀, h₁, Sym2.eq_swap]; rfl
  have hcorner : ∀ k, 2 * (if hexPoint p k ∈
      pairEnds ((web H).bichromePairs (familyColouring H h) i j) then 1 else 0) =
      (if jump g (hexSide p (k - 1)) ≠ 0 then 1 else 0) +
        (if jump g (hexSide p k) ≠ 0 then 1 else 0) +
          if jump g (hexLeg p k) ≠ 0 then 1 else 0 := fun k => by
    have hk : hexPoint p k ∈ pairEnds ((web H).bichromePairs (familyColouring H h) i j) ↔
        jump g (hexSide p (k - 1)) ≠ 0 ∨ jump g (hexSide p k) ≠ 0 ∨ jump g (hexLeg p k) ≠ 0 := by
      rw [hexPoint, mem_pairEnds_familyColouring hh, segmentsAt_hexCorner]
      simp [g]
    have e₁ := natAbs_jump_hexSide g p (k - 1)
    have e₂ := natAbs_jump_hexSide g p k
    have e₃ := natAbs_jump_hexLeg g p k
    have l₁ := hh.natAbs_jump_sub_le i j (hexSide p (k - 1))
    have l₂ := hh.natAbs_jump_sub_le i j (hexSide p k)
    have l₃ := hh.natAbs_jump_sub_le i j (hexLeg p k)
    simp only [hk, g] at *
    split_ifs <;> omega
  rw [hsides, Finset.card_image_of_injective _ (hexPair_injective p), Finset.card_filter,
    Finset.card_filter, Finset.mul_sum, Finset.sum_congr rfl fun k _ => hcorner k,
    Finset.sum_add_distrib, Finset.sum_add_distrib, legCount, Finset.card_filter,
    show (∑ k, if jump g (hexSide p (k - 1)) ≠ 0 then 1 else 0) =
        ∑ k, if jump g (hexSide p k) ≠ 0 then (1 : ℕ) else 0 from
      (Equiv.subRight (1 : Fin 6)).sum_comp fun k => if jump g (hexSide p k) ≠ 0 then (1 : ℕ) else 0]
  ring

end Brick

end GlFoam
