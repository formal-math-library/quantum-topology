/-
An orientation of the regions and a frame of the germs of three discs on a circle.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.CornerWalk
import Canon.Lemmas.FurtherTheory.ShadowStateSum.ThreeDiscs.Complex
import Canon.Lemmas.Topology.PiecewiseLinear.CoordinateSurface

/-!
# An orientation and a frame of three discs on a circle

Each of the two cones is oriented as the boundary of a tetrahedron, with the middle disc as its
fourth side.  The frame goes round the circle and lists the middle disc first, then the two cones.

## Main definitions

* `FurtherTheory.ThreeDiscs.orientation`, `FurtherTheory.ThreeDiscs.frame`.

## Main results

* `FurtherTheory.ThreeDiscs.isOrderedFace_corner`: the listings of the triangles.
* `FurtherTheory.ThreeDiscs.branches_corner`: the singular edges at a point of the circle.
-/

open Set Geometry Geometry.SimplicialComplex SpineModels
open Geometry.SimplicialComplex.CoordinateSurface (listingSign listingSign_eq_one_or
  listingSign_comp)

noncomputable section

namespace FurtherTheory.ThreeDiscs

/-- Three labels list a triangle. -/
def IsTriple (a b c : Fin 5) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ IsCell {a, b, c}

instance (a b c : Fin 5) : Decidable (IsTriple a b c) := by unfold IsTriple; infer_instance

/-- The listings of the triangles by their labels. -/
theorem isOrderedFace_corner {a b c : Fin 5} :
    threeDiscs.IsOrderedFace ![corner a, corner b, corner c] ↔ IsTriple a b c := by
  have h : ({corner a, corner b, corner c} : Finset (Fin 5 → ℝ)) =
      ({a, b, c} : Finset (Fin 5)).image corner := by
    simp [Finset.image_insert]
  rw [ShadowFrames.isOrderedFace_triple, h, image_mem_faces, corner_injective.ne_iff,
    corner_injective.ne_iff, corner_injective.ne_iff, IsTriple]

/-- Both apices as the fourth point of a tetrahedron. -/
def collapse : Fin 5 → Fin 4 :=
  ![0, 1, 2, 3, 3]

/-- The labels of a listing of a triangle are different in the tetrahedron. -/
theorem injective_collapse {a b c : Fin 5}
    (h : threeDiscs.IsOrderedFace ![corner a, corner b, corner c]) :
    Function.Injective (collapse ∘ ![a, b, c]) :=
  (by decide +kernel : ∀ a b c, IsTriple a b c → Function.Injective (collapse ∘ ![a, b, c]))
    a b c (isOrderedFace_corner.1 h)

theorem corner_comp (a b c : Fin 5) :
    (corner ∘ ![a, b, c] : Fin 3 → Fin 5 → ℝ) = ![corner a, corner b, corner c] := by
  ext i : 1
  fin_cases i <;> rfl

/-- The listings of the triangles are listings of labels. -/
theorem exists_corner_of_isOrderedFace {v : Fin 3 → Fin 5 → ℝ} (hv : threeDiscs.IsOrderedFace v) :
    ∃ a b c : Fin 5, v = corner ∘ ![a, b, c] := by
  obtain ⟨s, -, hs⟩ := mem_faces.1 hv.2
  have : ∀ a, ∃ i, corner i = v a := fun a => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ a))
    exact ⟨i, hi⟩
  choose u hu using this
  refine ⟨u 0, u 1, u 2, ?_⟩
  ext i : 1
  fin_cases i <;> simp [← hu]

open Classical in
/-- Each cone with the middle disc is the oriented boundary of a tetrahedron. -/
def orientation : threeDiscs.RegionOrientation where
  toFun v := if threeDiscs.IsOrderedFace v then
    Function.extend (fun u : Fin 3 → Fin 5 => (corner ∘ u : Fin 3 → Fin 5 → ℝ))
      (fun u => listingSign (collapse ∘ u)) 0 v else 0
  toFun_eq_zero _ h := if_neg h
  toFun_eq_one_or v h := by
    obtain ⟨a, b, c, rfl⟩ := exists_corner_of_isOrderedFace h
    rw [if_pos h, (corner_injective.comp_left).extend_apply]
    exact listingSign_eq_one_or _ (injective_collapse (by rwa [← corner_comp]))
  toFun_comp_perm v π := by
    have himg : Finset.univ.image (v ∘ π) = Finset.univ.image v := by
      rw [← Finset.image_image]; simp
    have hiff : threeDiscs.IsOrderedFace (v ∘ π) ↔ threeDiscs.IsOrderedFace v :=
      and_congr ⟨fun h => by simpa [Function.comp_assoc] using h.comp π.symm.injective,
        fun h => h.comp π.injective⟩ (by rw [himg])
    by_cases h : threeDiscs.IsOrderedFace v
    · obtain ⟨a, b, c, rfl⟩ := exists_corner_of_isOrderedFace h
      rw [if_pos h, if_pos (hiff.2 h), Function.comp_assoc,
        (corner_injective.comp_left).extend_apply, (corner_injective.comp_left).extend_apply,
        ← Function.comp_assoc, listingSign_comp]
    · rw [if_neg h, if_neg (hiff.not.2 h), mul_zero]
  opposite a b x y hab hxy ha hb := by
    have key : ∀ i j p q : Fin 5, i ≠ j → ¬(p ≠ q ∧ p ∈ circle ∧ q ∈ circle) →
        IsTriple i p q → IsTriple j p q →
          listingSign (collapse ∘ ![i, p, q]) = -listingSign (collapse ∘ ![j, p, q]) := by
      decide +kernel
    obtain ⟨i, p, q, e⟩ := exists_corner_of_isOrderedFace ha
    obtain ⟨j, p', q', e'⟩ := exists_corner_of_isOrderedFace hb
    obtain rfl : a = corner i := congrFun e 0
    obtain rfl : x = corner p := congrFun e 1
    obtain rfl : y = corner q := congrFun e 2
    obtain rfl : b = corner j := congrFun e' 0
    rw [if_pos ha, if_pos hb, ← corner_comp, ← corner_comp,
      (corner_injective.comp_left).extend_apply, (corner_injective.comp_left).extend_apply]
    exact key i j p q (fun h => hab (h ▸ rfl)) (isSingularEdge_corner.not.1 hxy)
      (isOrderedFace_corner.1 ha) (isOrderedFace_corner.1 hb)

/-- The next point on the circle. -/
def next : Fin 5 → Fin 5 :=
  ![1, 2, 0, 3, 4]

/-- The third points at an edge of the circle: the middle disc first, then the two cones, and in
the opposite order at the other end. -/
def third (a b : Fin 5) : Fin 3 → Fin 5 :=
  if b = next a then ![3 - a - b, 3, 4] else ![4, 3, 3 - a - b]

/-- The label of a point of the complex. -/
def label : (Fin 5 → ℝ) → Fin 5 :=
  Function.invFun corner

theorem label_corner (a : Fin 5) : label (corner a) = a :=
  Function.leftInverse_invFun corner_injective a

/-- The singular edges by their labels. -/
theorem exists_corner_of_isSingularEdge {w x : Fin 5 → ℝ} (h : threeDiscs.IsSingularEdge w x) :
    ∃ a b : Fin 5, w = corner a ∧ x = corner b := by
  obtain ⟨-, hw, hx⟩ := isSingularEdge_iff.1 h
  exact ⟨label w, label x, by rcases hw with rfl | rfl | rfl <;> rw [label_corner],
    by rcases hx with rfl | rfl | rfl <;> rw [label_corner]⟩

/-- The singular edges at a point of the circle. -/
theorem branches_corner (a : Fin 5) : threeDiscs.branches (corner a) =
    ((Finset.univ.filter fun b => a ≠ b ∧ a ∈ circle ∧ b ∈ circle).image corner :
      Finset (Fin 5 → ℝ)) := by
  ext x
  constructor
  · intro h
    obtain ⟨a', b, e, rfl⟩ := exists_corner_of_isSingularEdge h
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, isSingularEdge_corner.1 h⟩))
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
    exact isSingularEdge_corner.2 (Finset.mem_filter.1 hb).2

/-- The points with a singular edge are on the circle. -/
theorem exists_corner_of_ncard {w : Fin 5 → ℝ} (h : (threeDiscs.branches w).ncard ≠ 0) :
    ∃ a ∈ circle, w = corner a := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero h
  obtain ⟨a, b, rfl, rfl⟩ := exists_corner_of_isSingularEdge hx
  exact ⟨a, (isSingularEdge_corner.1 hx).2.1, rfl⟩

/-- A point of the circle has two singular edges. -/
theorem ncard_branches {a : Fin 5} (ha : a ∈ circle) :
    (threeDiscs.branches (corner a)).ncard = 2 := by
  rw [branches_corner, Set.ncard_coe_finset, Finset.card_image_of_injective _ corner_injective]
  exact (by decide +kernel : ∀ a ∈ circle,
    (Finset.univ.filter fun b => a ≠ b ∧ a ∈ circle ∧ b ∈ circle).card = 2) a ha

/-- The triangles on the two sides of an edge from the circle to an apex lie in one corner. -/
theorem sameCorner_corner {a b c d : Fin 5} (hb : threeDiscs.IsOrderedFace
    ![corner a, corner b, corner d]) (hc : threeDiscs.IsOrderedFace
    ![corner a, corner c, corner d]) (hbc : b ≠ c) (hd : d ∉ circle) :
    threeDiscs.SameCorner (corner a) {corner a, corner b, corner d}
      {corner a, corner c, corner d} := by
  obtain ⟨hab, had, hbd, hf⟩ := ShadowFrames.isOrderedFace_triple.1 hb
  obtain ⟨hac, -, hcd, hf'⟩ := ShadowFrames.isOrderedFace_triple.1 hc
  refine .single ⟨hf, hf', Finset.card_eq_three.2 ⟨_, _, _, hab, had, hbd, rfl⟩,
    Finset.card_eq_three.2 ⟨_, _, _, hac, had, hcd, rfl⟩, corner d, ?_, had,
    fun h => hd (isSingularEdge_corner.1 h).2.2⟩
  have hbc' := corner_injective.ne hbc
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, h⟩
    · exact .inl rfl
    · simp_all
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨.inl rfl, .inl rfl⟩
    · exact ⟨.inr (.inr rfl), .inr (.inr rfl)⟩

/-- The frame that goes round the circle and lists the middle disc first, then the two cones. -/
def frame : threeDiscs.GermFrame where
  side w x j := corner (third (label w) (label x) j)
  isFirst w x := label x = next (label w)
  pairNumbering w i := corner (![next (label w), next (next (label w))] i)
  quadNumbering _ _ := 0
  side_spec w x h := by
    obtain ⟨a, b, rfl, rfl⟩ := exists_corner_of_isSingularEdge h
    have key : ∀ a b : Fin 5, a ≠ b ∧ a ∈ circle ∧ b ∈ circle →
        Function.Injective (third a b) ∧ ∀ c, IsTriple a b c ↔ ∃ j, third a b j = c := by
      decide +kernel
    obtain ⟨h1, h2⟩ := key a b (isSingularEdge_corner.1 h)
    rw [label_corner, label_corner]
    refine ⟨corner_injective.comp h1, fun y => ⟨fun hy => ?_, ?_⟩⟩
    · obtain ⟨_, _, c, e⟩ := exists_corner_of_isOrderedFace hy
      obtain rfl : y = corner c := congrFun e 2
      obtain ⟨j, rfl⟩ := (h2 c).1 (isOrderedFace_corner.1 hy)
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact isOrderedFace_corner.2 ((h2 _).2 ⟨j, rfl⟩)
  isFirst_spec w x h := by
    obtain ⟨a, b, rfl, rfl⟩ := exists_corner_of_isSingularEdge h
    rw [label_corner, label_corner]
    exact (by decide +kernel : ∀ a b, a ≠ b ∧ a ∈ circle ∧ b ∈ circle →
      (b = next a ↔ ¬a = next b)) a b (isSingularEdge_corner.1 h)
  pair_spec w h := by
    obtain ⟨a, ha, rfl⟩ := exists_corner_of_ncard (h ▸ two_ne_zero)
    simp only [label_corner]
    constructor
    · rw [branches_corner, Finset.coe_image]
      refine (Set.range_comp corner _).trans (congrArg _ (Set.ext fun b => ?_))
      rw [Finset.mem_coe, Finset.mem_filter, and_iff_right (Finset.mem_univ b)]
      exact (by decide +kernel : ∀ a ∈ circle, ∀ b, (∃ i, ![next a, next (next a)] i = b) ↔
        a ≠ b ∧ a ∈ circle ∧ b ∈ circle) a ha b
    · have key : ∀ a ∈ circle, next a ≠ next (next a) ∧
          third a (next a) = ![next (next a), 3, 4] ∧
          third a (next (next a)) = ![4, 3, next a] ∧ ∀ b ∈ ({next a, next (next a)} : Finset _),
            ∀ d ∈ ({3, 4} : Finset _), IsTriple a b d := by
        decide +kernel
      obtain ⟨h1, h2, h3, h4⟩ := key a ha
      have step : ∀ d ∈ ({3, 4} : Finset (Fin 5)), threeDiscs.SameCorner (corner a)
          {corner a, corner (next a), corner d} {corner a, corner (next (next a)), corner d} :=
        fun d hd => sameCorner_corner (isOrderedFace_corner.2 (h4 _ (by simp) d hd))
          (isOrderedFace_corner.2 (h4 _ (by simp) d hd)) h1
            ((by decide : ∀ d ∈ ({3, 4} : Finset (Fin 5)), d ∉ circle) d hd)
      intro j
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2, h3]
      fin_cases j
      · show threeDiscs.SameCorner (corner a) {corner a, corner (next a), corner (next (next a))}
          {corner a, corner (next (next a)), corner (next a)}
        rw [Finset.pair_comm]
        exact .refl
      · exact step 3 (by simp)
      · exact step 4 (by simp)
  quad_spec w h := by
    obtain ⟨a, ha, rfl⟩ := exists_corner_of_ncard (h ▸ four_ne_zero)
    rw [ncard_branches ha] at h
    exact absurd h (by decide)

end FurtherTheory.ThreeDiscs
