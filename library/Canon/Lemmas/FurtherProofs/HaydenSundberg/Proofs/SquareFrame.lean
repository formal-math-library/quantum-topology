/-
A frame of the knot of Hayden and Sundberg in which the face of the two bands is a square.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RealisationHomotopy
import Canon.Lemmas.Knot.PolygonChain.Isotopy
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.SquareSides

/-!
# A frame with a square face

A rounding of the polygon of the knot `J` is the link of a frame that shows the face of the two
bands as a square, and a homeomorphism of space that fixes all points over the square carries the
polygon to it.

## Main results

* `FurtherProofs.HaydenSundberg.exists_squareFrame`
-/

noncomputable section

open Set Knot Diagram Diagram.IntPolygons Knot.HaydenSundberg FurtherProofs.DiscPair
open scoped Manifold

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The polygon runs straight on at its vertices near the square. -/
theorem straight_or_far : ∀ i : Fin 86, (∃ q ∈ [((1 : ℤ), (1 : ℤ)), (1, 5), (5, 1)], ∀ l,
    q.1 * (coord (knotPoint 0 (i + 1)) l - coord (knotPoint 0 i) l) =
      q.2 * (coord (knotPoint 0 i) l - coord (knotPoint 0 (i - 1)) l)) ∨
    coord (knotPoint 0 i) 0 ≤ 11 ∨ 25 ≤ coord (knotPoint 0 i) 0 ∨
    coord (knotPoint 0 i) 1 ≤ 15 ∨ 29 ≤ coord (knotPoint 0 i) 1 := by
  decide +kernel

/-- The points of the path round the polygon. -/
theorem iUnion_range_polygonLoop_knotPoint :
    (⋃ j, range (polygonLoop (vertices 1 knotPoint j))) =
      (PolygonChain.polyLink 1 1 [knotVertices]).carrier := by
  have hinj : ∀ j, Function.Injective (vertices 1 knotPoint j) := fun j a b h => by
    have hmem : ∀ a, ((⟨j, a⟩, 0) : (Σ j : Fin 1, Fin (knotSize j + 1)) × ℝ) ∈
        univ ×ˢ Ico (0 : ℝ) 1 := fun a => ⟨mem_univ _, by norm_num⟩
    have h' := draws_knotPD.injOn_polygonPoint one_pos (hmem a) (hmem b)
      (by simpa [polygonPoint, polygonPath] using h)
    simpa using h'
  obtain ⟨γ, h⟩ := FarFloer.HaydenSundberg.realises_polygonLoop hinj
  rw [h.iUnion_range]
  congr 1
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have : [knotVertices].getD ((0 : Fin 1) : ℕ) [] = List.ofFn (knotPoint 0) := by decide +kernel
  simp only [PolygonChain.polyLink, this, List.map_ofFn]
  congr 1

/-- **A frame with a square face.**  There is a frame of the knot `J` that shows the face of the two
bands as a square, and a homeomorphism of space that fixes the points over the square carries the
polygon of `J` to its link. -/
theorem exists_squareFrame : ∃ F : Frame knotCode, HasSquareFace F ∧ ∃ H : E3 ≃ₜ E3,
    H '' (PolygonChain.polyLink 1 1 [knotVertices]).carrier = F.link.carrier ∧
      ∀ x : E3, x 0 ∈ Icc (12 : ℝ) 24 → x 1 ∈ Icc (16 : ℝ) 28 → H x = x := by
  have hv := draws_knotPD.injOn_polygonPoint one_pos
  have hQ : ∀ p : Σ j : Fin 1, Fin (knotSize j + 1), IsStraight knotPoint p ∨
      ∀ x ∈ {x : E3 | x 0 ∈ Icc (12 : ℝ) 24 ∧ x 1 ∈ Icc (16 : ℝ) 28},
        (1 : ℝ) ≤ ‖vertices 1 knotPoint p.1 p.2 - x‖ := by
    rintro ⟨j, i⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hcast : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) ≤ b := fun h => Int.cast_le.2 h
    have hfar : ∀ (x : E3) (l : Fin 3), 1 ≤ |vertices 1 knotPoint 0 i l - x l| →
        1 ≤ ‖vertices 1 knotPoint 0 i - x‖ := fun x l h =>
      h.trans (PiLp.norm_apply_le (vertices 1 knotPoint 0 i - x) l)
    rcases straight_or_far i with ⟨q, hq, h⟩ | h | h | h | h
    · left
      have hq' : (0 : ℝ) < q.1 ∧ (0 : ℝ) < q.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> norm_num
      refine ⟨q.2 / q.1, div_pos hq'.2 hq'.1, ?_⟩
      ext l
      have := congrArg (Int.cast (R := ℝ)) (h l)
      push_cast at this
      simp only [← vertices_knotPoint] at this
      change vertices 1 knotPoint 0 (i + 1) l - vertices 1 knotPoint 0 i l =
        (q.2 / q.1 : ℝ) * (vertices 1 knotPoint 0 (i - 1 + 1) l - vertices 1 knotPoint 0 (i - 1) l)
      rw [sub_add_cancel, div_mul_eq_mul_div, eq_div_iff hq'.1.ne', ← this, mul_comm]
    · right
      rintro x ⟨hx, -⟩
      refine hfar x 0 ?_
      rw [vertices_knotPoint]
      have := hcast h
      push_cast at this
      rw [abs_of_nonpos] <;> linarith [hx.1]
    · right
      rintro x ⟨hx, -⟩
      refine hfar x 0 ?_
      rw [vertices_knotPoint]
      have := hcast h
      push_cast at this
      rw [abs_of_nonneg] <;> linarith [hx.2]
    · right
      rintro x ⟨-, hx⟩
      refine hfar x 1 ?_
      rw [vertices_knotPoint]
      have := hcast h
      push_cast at this
      rw [abs_of_nonpos] <;> linarith [hx.1]
    · right
      rintro x ⟨-, hx⟩
      refine hfar x 1 ?_
      rw [vertices_knotPoint]
      have := hcast h
      push_cast at this
      rw [abs_of_nonneg] <;> linarith [hx.2]
  obtain ⟨r₀, hr₀, ρ₀, hρ₀, η₀, hη₀, h⟩ := exists_homeomorph_of_isRounding hv one_pos hQ
  obtain ⟨M, hM⟩ := (Set.finite_range fun i : Fin 86 =>
    ‖vertices 1 knotPoint 0 (i + 1) - vertices 1 knotPoint 0 i‖).bddAbove
  have hM' : ∀ i, ‖vertices 1 knotPoint 0 (i + 1) - vertices 1 knotPoint 0 i‖ ≤ max 0 M := fun i =>
    (hM (mem_range_self i)).trans (le_max_right _ _)
  have hM0 := le_max_left 0 M
  generalize max 0 M = Λ at hM' hM0
  obtain ⟨r, hr, L, P, hL, hnear, hP, hm⟩ := exists_marked_rounding draws_knotPD out_knotCode_iff
    (r₀ := min r₀ (1 / 4 / (Λ + 1))) (ρ := min ρ₀ (2 * Real.pi / 86 / 4)) (η := min η₀ (1 / 4))
    (by positivity) (by positivity) (by positivity)
  have hρ : min ρ₀ (2 * Real.pi / 86 / 4) * ((85 : ℕ) + 1) / (2 * Real.pi) ≤ 1 / 4 := by
    have := min_le_right ρ₀ (2 * Real.pi / 86 / 4)
    rw [div_le_iff₀ Real.two_pi_pos]
    push_cast
    linarith
  have hr' : Λ * r + min η₀ (1 / 4) ≤ 1 / 2 := by
    have h1 := hr.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith [min_le_right η₀ (1 / 4), hL.pos]
  obtain ⟨H, hH, hHQ⟩ := h r (hr.trans (min_le_left _ _)) L hL
    (hnear.mono (min_le_left _ _) (min_le_left _ _))
  refine ⟨_, hasSquareFace_of_isRounding hL hnear hρ hM' hr' hP hm
    (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm, H, ?_, fun x h0 h1 => hHQ x ⟨h0, h1⟩⟩
  rw [← iUnion_range_polygonLoop_knotPoint]
  exact hH

end FurtherProofs.HaydenSundberg

end
