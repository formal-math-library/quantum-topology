/-
Nine links of Euclidean 3-space for a model cube of resolutions with two balls.
-/
import Canon.Lemmas.Knot.CubeOfResolutions.Family
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Basic
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Triple
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Skein.SurfaceChart

/-!
# Nine links for a model cube of resolutions with two balls

The three model links lie in a bounded part of `ℝ³`.  A copy of them moved far away by a
translation does not meet them, and there are nine unions of a model link with a moved model
link.

## Main definitions and results

* `Knot.tetraShift`: the translation vector.
* `Knot.tetraSquare`: the nine links.
* `Knot.carrier_tetraSquare_inter`, `Knot.carrier_tetraSquare_inter_image`,
  `Knot.carrier_tetraSquare_diff`: the nine links inside the unit ball, inside the moved unit
  ball, and outside both.
* `Knot.isUnorientedSkeinTriple_tetra_add`: the three model links, in each of their cyclic
  orders, form an unoriented skein triple.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-! ### Unions and translates as sets -/

section Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ}

/-- The image of a translated link is the translated image. -/
theorem Link.carrier_translate (L : Link 𝓘(ℝ, F) F n) (a : F) :
    (L.translate a).carrier = (fun x => x + a) '' L.carrier := by
  ext x
  simp only [Link.carrier, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨L i t, ⟨i, t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, rfl⟩

end Link

section Normed

variable {F : Type*} [NormedAddCommGroup F]

/-- A bounded set and a far translate of a bounded set: the part of their union in the unit
ball. -/
theorem union_image_add_inter_closedBall {A B : Set F} {R : ℝ} {a : F}
    (hB : ∀ x ∈ B, ‖x‖ ≤ R) (ha : R + 1 < ‖a‖) :
    (A ∪ (fun x => x + a) '' B) ∩ closedBall 0 1 = A ∩ closedBall 0 1 := by
  ext x
  simp only [mem_inter_iff, mem_union, mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨hx | ⟨y, hy, rfl⟩, h1⟩
    · exact ⟨hx, h1⟩
    · have h2 : ‖a‖ ≤ ‖y + a‖ + ‖y‖ := by
        have := norm_sub_le (y + a) y
        rwa [add_sub_cancel_left] at this
      linarith [hB y hy]
  · rintro ⟨hx, h1⟩
    exact ⟨Or.inl hx, h1⟩

/-- A bounded set and a far translate of a bounded set: the part of their union in the
translated unit ball. -/
theorem union_image_add_inter_image_closedBall {A B : Set F} {R : ℝ} {a : F}
    (hA : ∀ x ∈ A, ‖x‖ ≤ R) (ha : R + 1 < ‖a‖) :
    (A ∪ (fun x => x + a) '' B) ∩ (fun x => x + a) '' closedBall 0 1 =
      (fun x => x + a) '' (B ∩ closedBall 0 1) := by
  ext x
  simp only [mem_inter_iff, mem_union, mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨hx | ⟨y, hy, rfl⟩, z, hz, hzx⟩
    · have h2 : ‖a‖ ≤ ‖x‖ + ‖z‖ := by
        have := norm_sub_le x z
        rwa [show x - z = a by rw [← hzx, add_sub_cancel_left]] at this
      linarith [hA x hx]
    · exact ⟨y, ⟨hy, by rwa [add_right_cancel hzx] at hz⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h1⟩, rfl⟩
    exact ⟨Or.inr ⟨y, hy, rfl⟩, y, h1, rfl⟩

/-- A bounded set and a far translate of a bounded set: the part of their union outside the unit
ball and the translated unit ball. -/
theorem union_image_add_diff {A B : Set F} {R : ℝ} {a : F} (hA : ∀ x ∈ A, ‖x‖ ≤ R)
    (hB : ∀ x ∈ B, ‖x‖ ≤ R) (ha : R + 1 < ‖a‖) :
    (A ∪ (fun x => x + a) '' B) \ (closedBall 0 1 ∪ (fun x => x + a) '' closedBall 0 1) =
      A \ closedBall 0 1 ∪ (fun x => x + a) '' (B \ closedBall 0 1) := by
  ext x
  simp only [mem_sdiff, mem_union, mem_image, mem_closedBall_zero_iff, not_or, not_exists,
    not_and]
  constructor
  · rintro ⟨hx | ⟨y, hy, rfl⟩, h1, h2⟩
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨y, ⟨hy, fun hy1 => h2 y hy1 rfl⟩, rfl⟩
  · rintro (⟨hx, h1⟩ | ⟨y, ⟨hy, h1⟩, rfl⟩)
    · refine ⟨Or.inl hx, h1, fun z hz hzx => ?_⟩
      have h2 : ‖a‖ ≤ ‖x‖ + ‖z‖ := by
        have := norm_sub_le x z
        rwa [show x - z = a by rw [← hzx, add_sub_cancel_left]] at this
      linarith [hA x hx]
    · refine ⟨Or.inr ⟨y, hy, rfl⟩, fun h2 => ?_,
        fun z hz hzx => h1 (by rwa [add_right_cancel hzx] at hz)⟩
      have h3 : ‖a‖ ≤ ‖y + a‖ + ‖y‖ := by
        have := norm_sub_le (y + a) y
        rwa [add_sub_cancel_left] at this
      linarith [hB y hy]

end Normed

/-! ### The model links are bounded -/

/-- A property of the residues modulo `3` holds for all of them when it holds for `0`, `1` and `2`.
-/
theorem forall_zmod_three {P : ZMod 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ j, P j := by
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- The points of the three model links lie within one positive distance from the origin. -/
theorem exists_norm_tetra_le :
    ∃ R : ℝ, 0 < R ∧ ∀ (j : ZMod 3) (i : Fin (![1, 1, 2] j)) (t : ℝ),
      ‖Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j i t‖ ≤ R := by
  obtain ⟨R₀, h₀, H₀⟩ := tetraLinkZero.exists_forall_norm_le
  obtain ⟨R₁, h₁, H₁⟩ := tetraLinkOne.exists_forall_norm_le
  obtain ⟨R₂, h₂, H₂⟩ := tetraLinkTwo.exists_forall_norm_le
  refine ⟨R₀ + R₁ + R₂, by positivity, forall_zmod_three (fun i t => ?_) (fun i t => ?_)
    fun i t => ?_⟩
  · exact (H₀ i t).trans (by linarith)
  · exact (H₁ i t).trans (by linarith)
  · exact (H₂ i t).trans (by linarith)

/-- A bound for the distance from the origin of the points of the three model links. -/
def tetraReach : ℝ := Classical.choose exists_norm_tetra_le

/-- The bound `Knot.tetraReach` is positive. -/
theorem tetraReach_pos : 0 < tetraReach := (Classical.choose_spec exists_norm_tetra_le).1

/-- Every point of a component of a model link has norm at most `Knot.tetraReach`. -/
theorem norm_ofTriple_tetra_le (j : ZMod 3) (i : Fin (![1, 1, 2] j)) (t : ℝ) :
    ‖Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j i t‖ ≤ tetraReach :=
  (Classical.choose_spec exists_norm_tetra_le).2 j i t

/-- Every point of a model link, taken as a set, has norm at most `Knot.tetraReach`. -/
theorem norm_le_of_mem_carrier_ofTriple_tetra (j : ZMod 3) :
    ∀ x ∈ (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j).carrier, ‖x‖ ≤ tetraReach := by
  intro x hx
  simp only [Link.carrier, mem_iUnion, mem_range] at hx
  obtain ⟨i, t, rfl⟩ := hx
  exact norm_ofTriple_tetra_le j i t

/-- The translation vector of the second ball: it points from the centre to the vertex `v₀`, and
its length is twice the bound `Knot.tetraReach` for the model links, and `3` more. -/
def tetraShift : EuclideanSpace ℝ (Fin 3) := (2 * tetraReach + 3) • tetraVertex 0

/-- The translation vector `Knot.tetraShift` has the length `2 * Knot.tetraReach + 3`. -/
theorem norm_tetraShift : ‖tetraShift‖ = 2 * tetraReach + 3 := by
  rw [tetraShift, norm_smul, norm_tetraVertex, mul_one, Real.norm_of_nonneg]
  linarith [tetraReach_pos]

/-- The translation vector `Knot.tetraShift` is longer than `Knot.tetraReach + 1`. -/
theorem tetraReach_add_one_lt : tetraReach + 1 < ‖tetraShift‖ := by
  rw [norm_tetraShift]
  linarith [tetraReach_pos]

/-! ### The three model links inside and outside the unit ball -/

/-- Inside the closed unit ball the model link with the index `j` is the image of the picture
with the index `j`. -/
theorem carrier_ofTriple_tetra_inter (j : ZMod 3) :
    (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j).carrier ∩ closedBall 0 1 =
      ballSqueeze '' skeinPicture j :=
  forall_zmod_three (P := fun j =>
    (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j).carrier ∩ closedBall 0 1 =
      ballSqueeze '' skeinPicture j) carrier_tetraLinkZero_inter carrier_tetraLinkOne_inter
    carrier_tetraLinkTwo_inter j

/-- Outside the closed unit ball the three model links are the same. -/
theorem carrier_ofTriple_tetra_diff (j : ZMod 3) :
    (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j).carrier \ closedBall 0 1 =
      tetraLinkTwo.carrier \ closedBall 0 1 :=
  forall_zmod_three (P := fun j =>
    (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j).carrier \ closedBall 0 1 =
      tetraLinkTwo.carrier \ closedBall 0 1) carrier_tetraLinkZero_diff carrier_tetraLinkOne_diff
    rfl j

/-! ### The nine links -/

/-- A model link does not meet a model link moved by the translation. -/
theorem ofTriple_tetra_ne_translate (j k : ZMod 3) (i : Fin (![1, 1, 2] j))
    (i' : Fin (![1, 1, 2] k)) (s t : ℝ) :
    Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo j i s ≠
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo k).translate tetraShift i' t := by
  intro h
  rw [Link.translate_apply] at h
  have h1 := norm_ofTriple_tetra_le j i s
  have h2 := norm_ofTriple_tetra_le k i' t
  have h3 : ‖tetraShift‖ ≤
      ‖Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo k i' t + tetraShift‖ +
        ‖Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo k i' t‖ := by
    have := norm_sub_le (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo k i' t + tetraShift)
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo k i' t)
    rwa [add_sub_cancel_left] at this
  rw [← h, norm_tetraShift] at h3
  linarith [tetraReach_pos]

/-- The nine links of the model cube with two balls: the link with the indices `(a, b)` is the
union of the model link with the index `a` and of the model link with the index `b` moved by the
translation `Knot.tetraShift`. -/
def tetraSquare (v : Fin 2 → ZMod 3) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (![1, 1, 2] (v 0) + ![1, 1, 2] (v 1)) :=
  (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0)).append
    ((Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 1)).translate tetraShift)
    (ofTriple_tetra_ne_translate (v 0) (v 1))

/-- As a set, the link `Knot.tetraSquare v` is the union of the model link with the index `v 0` and
of the model link with the index `v 1` moved by `Knot.tetraShift`. -/
theorem carrier_tetraSquare (v : Fin 2 → ZMod 3) :
    (tetraSquare v).carrier =
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0)).carrier ∪
        (fun x => x + tetraShift) ''
          (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 1)).carrier := by
  rw [tetraSquare, Link.carrier_append, Link.carrier_translate]

/-- The translation `Knot.tetraShift` is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_add_tetraShift :
    Skein.IsOrientedBall (Manifold.Orientation.euclidean 3)
      (fun p : EuclideanSpace ℝ (Fin 3) => p + tetraShift) := by
  have h := Skein.isOrientedBall_id.comp_affine tetraShift one_pos Function.injective_id.injOn
  have e : (fun p : EuclideanSpace ℝ (Fin 3) => id (tetraShift + (1 : ℝ) • p)) =
      fun p => p + tetraShift := by
    funext p
    rw [id, one_smul, add_comm]
  rwa [e] at h

/-- The unit ball and the moved unit ball do not meet. -/
theorem disjoint_closedBall_image_add_tetraShift :
    Disjoint (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ((fun p : EuclideanSpace ℝ (Fin 3) => p + tetraShift) '' closedBall 0 1) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨z, hz, rfl⟩
  rw [mem_closedBall_zero_iff] at hx hz
  have hx' : ‖z + tetraShift‖ ≤ 1 := hx
  have h3 : ‖tetraShift‖ ≤ ‖z + tetraShift‖ + ‖z‖ := by
    have := norm_sub_le (z + tetraShift) z
    rwa [add_sub_cancel_left] at this
  rw [norm_tetraShift] at h3
  linarith [tetraReach_pos]

/-! ### The nine links inside and outside the two balls -/

/-- Inside the closed unit ball the link with the indices `v` is the image of the picture with
the index `v 0`. -/
theorem carrier_tetraSquare_inter (v : Fin 2 → ZMod 3) :
    (tetraSquare v).carrier ∩ closedBall 0 1 = ballSqueeze '' skeinPicture (v 0) := by
  rw [carrier_tetraSquare,
    union_image_add_inter_closedBall (norm_le_of_mem_carrier_ofTriple_tetra (v 1))
      tetraReach_add_one_lt, carrier_ofTriple_tetra_inter]

/-- Inside the moved closed unit ball the link with the indices `v` is the moved image of the
picture with the index `v 1`. -/
theorem carrier_tetraSquare_inter_image (v : Fin 2 → ZMod 3) :
    (tetraSquare v).carrier ∩ (fun p => p + tetraShift) '' closedBall 0 1 =
      (fun p => p + tetraShift) '' (ballSqueeze '' skeinPicture (v 1)) := by
  rw [carrier_tetraSquare,
    union_image_add_inter_image_closedBall (norm_le_of_mem_carrier_ofTriple_tetra (v 0))
      tetraReach_add_one_lt, carrier_ofTriple_tetra_inter]

/-- Outside the two balls the nine links are the same. -/
theorem carrier_tetraSquare_diff (v : Fin 2 → ZMod 3) :
    (tetraSquare v).carrier \ (closedBall 0 1 ∪ (fun p => p + tetraShift) '' closedBall 0 1) =
      tetraLinkTwo.carrier \ closedBall 0 1 ∪
        (fun p => p + tetraShift) '' (tetraLinkTwo.carrier \ closedBall 0 1) := by
  rw [carrier_tetraSquare,
    union_image_add_diff (norm_le_of_mem_carrier_ofTriple_tetra (v 0))
      (norm_le_of_mem_carrier_ofTriple_tetra (v 1)) tetraReach_add_one_lt,
    carrier_ofTriple_tetra_diff, carrier_ofTriple_tetra_diff]

/-- Links with different first indices are different sets. -/
theorem carrier_tetraSquare_ne {v w : Fin 2 → ZMod 3} (h : v 0 ≠ w 0) :
    (tetraSquare v).carrier ≠ (tetraSquare w).carrier := by
  intro e
  have h1 := carrier_tetraSquare_inter v
  rw [e, carrier_tetraSquare_inter w] at h1
  exact h (skeinPicture_injective (ballSqueeze.injective.image_injective h1)).symm

/-! ### The model triple in its cyclic orders -/

/-- The three model links, in each of their three cyclic orders, form an unoriented skein
triple. -/
theorem isUnorientedSkeinTriple_tetra_add (c : ZMod 3) :
    IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3)
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (2 + c))
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (1 + c))
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (0 + c)) := by
  fin_cases c
  · exact isUnorientedSkeinTriple_tetra
  · exact isUnorientedSkeinTriple_tetra.rotate.rotate
  · exact isUnorientedSkeinTriple_tetra.rotate

/-- The same with the sums written the other way round. -/
theorem isUnorientedSkeinTriple_tetra_add' (c : ZMod 3) :
    IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3)
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (c + 2))
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (c + 1))
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (c + 0)) := by
  fin_cases c
  · exact isUnorientedSkeinTriple_tetra
  · exact isUnorientedSkeinTriple_tetra.rotate.rotate
  · exact isUnorientedSkeinTriple_tetra.rotate

/-- In the family of the nine links with the indices `a + b`, the three links on every edge form
an unoriented skein triple. -/
theorem isUnorientedSkeinTriple_tetra_sum (v : Fin 2 → ZMod 3) (i : Fin 2) :
    IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3)
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo
        (Function.update v i 2 0 + Function.update v i 2 1))
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo
        (Function.update v i 1 0 + Function.update v i 1 1))
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo
        (Function.update v i 0 0 + Function.update v i 0 1)) := by
  fin_cases i
  · exact isUnorientedSkeinTriple_tetra_add (v 1)
  · exact isUnorientedSkeinTriple_tetra_add' (v 0)

end Knot
