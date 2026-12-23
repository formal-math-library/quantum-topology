/-
Upright walls over segments of the plane.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ConvexFan
import Canon.LinkPoly.FoamEvaluation.Slab
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Walls

The fan of an upright rectangle is the affine image of the fan of the unit square, so it is
embedded; it lies over its segment between its two levels, and over an end of the segment or at a
level it is spanned by the corners there.

* `GlFoam.wallMap`, `GlFoam.collarFan_eq`: the fan as an image of that of the square.
* `GlFoam.wall_affineIndependent`, `GlFoam.wall_inter`: the fan is embedded.
* `GlFoam.wall_proj`, `GlFoam.wall_height`, `GlFoam.wall_over`, `GlFoam.wall_level`: its place.
* `GlFoam.level_inter`: parts of two segments at one height meet in their common part.
-/

namespace GlFoam

/-- The corners of the unit square. -/
def squareCorner : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- The middle of the unit square. -/
noncomputable def squareCentre : ℝ × ℝ := (1 / 2, 1 / 2)

/-- The fan of the unit square is convex and turns to the left. -/
theorem squareCorner_isConvexFan : IsConvexFan squareCorner squareCentre 1 where
  turn i := by fin_cases i <;> simp [det2, squareCorner, squareCentre, Fin.add_def] <;> norm_num
  side i k := by fin_cases i <;> fin_cases k <;> simp [det2, squareCorner, Fin.add_def]
  injective i k h := by
    fin_cases i <;> fin_cases k <;> simp [squareCorner] at h <;> rfl

variable (a b : ℝ × ℝ) (z z' : ℝ)

/-- The rectangle over a segment between two levels, parametrised by the unit square. -/
noncomputable def wallMap : ℝ × ℝ →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
  ((LinearMap.fst ℝ ℝ ℝ).smulRight ((b - a, 0) : (ℝ × ℝ) × ℝ) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (((0, 0), z' - z) : (ℝ × ℝ) × ℝ)).toAffineMap +
    AffineMap.const ℝ (ℝ × ℝ) ((a, z) : (ℝ × ℝ) × ℝ)

/-- The point of the rectangle with given parameters. -/
theorem wallMap_apply (y : ℝ × ℝ) :
    wallMap a b z z' y = (a + y.1 • (b - a), z + y.2 * (z' - z)) := by
  simp [wallMap, Prod.ext_iff]
  constructor
  · constructor <;> ring
  · ring

/-- The parameters of a point of the rectangle are unique. -/
theorem wallMap_injective {a b : ℝ × ℝ} {z z' : ℝ} (hab : a ≠ b) (hz : z ≠ z') :
    Function.Injective (wallMap a b z z') := by
  intro y y' h
  rw [wallMap_apply, wallMap_apply, Prod.mk.injEq, add_right_inj, add_right_inj] at h
  exact Prod.ext (smul_left_injective ℝ (sub_ne_zero.2 hab.symm) h.1)
    (mul_right_cancel₀ (sub_ne_zero.2 hz.symm) h.2)

/-- The corners of the rectangle. -/
theorem wallMap_corner : wallMap a b z z' (0, 0) = (a, z) ∧ wallMap a b z z' (1, 0) = (b, z) ∧
    wallMap a b z z' (1, 1) = (b, z') ∧ wallMap a b z z' (0, 1) = (a, z') ∧
      wallMap a b z z' squareCentre = ((1 / 2 : ℝ) • (a + b), (z + z') / 2) := by
  simp only [wallMap_apply, squareCentre]
  refine ⟨by simp, by simp, by simp, by simp, Prod.ext ?_ ?_⟩
  · module
  · dsimp only
    ring

/-- The fan of a rectangle is the image of the fan of the square. -/
theorem collarFan_eq (j : Fin 4) :
    collarFan a b z z' j = wallMap a b z z' ∘ quadFan squareCorner squareCentre j := by
  obtain ⟨h00, h10, h11, h01, hc⟩ := wallMap_corner a b z z'
  funext k
  fin_cases j <;> fin_cases k <;>
    first | exact h00.symm | exact h10.symm | exact h11.symm | exact h01.symm | exact hc.symm

/-- The corners of a triangle of the rectangle. -/
theorem range_collarFan (j : Fin 4) : Set.range (collarFan a b z z' j) =
    wallMap a b z z' '' Set.range (quadFan squareCorner squareCentre j) := by
  rw [collarFan_eq, Set.range_comp]

/-- The corners of the square lie in it. -/
theorem quadFan_square_subset (j : Fin 4) :
    Set.range (quadFan squareCorner squareCentre j) ⊆
      {(0, 0), (1, 0), (1, 1), (0, 1), squareCentre} := by
  rw [range_quadFan]
  fin_cases j <;> simp [squareCorner, Set.insert_subset_iff]

variable {a b z z'}

/-- The triangles of the rectangle are not degenerate. -/
theorem wall_affineIndependent (hab : a ≠ b) (hz : z ≠ z') (j : Fin 4) :
    AffineIndependent ℝ (collarFan a b z z' j) := by
  rw [collarFan_eq]
  exact (squareCorner_isConvexFan.fan_affineIndependent j).map' _ (wallMap_injective hab hz)

/-- Two triangles of one rectangle meet in what their common corners span. -/
theorem wall_inter (hab : a ≠ b) (hz : z ≠ z') (i j : Fin 4) :
    convexHull ℝ (Set.range (collarFan a b z z' i)) ∩
        convexHull ℝ (Set.range (collarFan a b z z' j)) ⊆
      convexHull ℝ (Set.range (collarFan a b z z' i) ∩ Set.range (collarFan a b z z' j)) := by
  have hf := wallMap_injective hab hz
  simp only [range_collarFan, ← AffineMap.image_convexHull, ← Set.image_inter hf]
  exact Set.image_mono (squareCorner_isConvexFan.fan_inter i j)

/-- A rectangle lies over its segment and between its levels. -/
theorem wall_proj {j : Fin 4} {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (Set.range (collarFan a b z z' j))) :
    x.1 ∈ segment ℝ a b ∧ x.2 ∈ segment ℝ z z' := by
  refine convexHull_min (t := segment ℝ a b ×ˢ segment ℝ z z') ?_
    ((convex_segment a b).prod (convex_segment z z')) hx
  obtain ⟨h00, h10, h11, h01, hc⟩ := wallMap_corner a b z z'
  rintro _ ⟨k, rfl⟩
  rw [collarFan_eq]
  have hm : (1 / 2 : ℝ) • (a + b) ∈ segment ℝ a b :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hm' : (z + z') / 2 ∈ segment ℝ z z' :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp only [smul_eq_mul]; ring⟩
  rcases quadFan_square_subset j (Set.mem_range_self k) with h | h | h | h | h <;>
    rw [Function.comp_apply, h]
  · rw [h00]; exact ⟨left_mem_segment ℝ a b, left_mem_segment ℝ z z'⟩
  · rw [h10]; exact ⟨right_mem_segment ℝ a b, left_mem_segment ℝ z z'⟩
  · rw [h11]; exact ⟨right_mem_segment ℝ a b, right_mem_segment ℝ z z'⟩
  · rw [h01]; exact ⟨left_mem_segment ℝ a b, right_mem_segment ℝ z z'⟩
  · rw [hc]; exact ⟨hm, hm'⟩

/-- Over an end of its segment a triangle of a rectangle is spanned by its corners there. -/
theorem wall_over (hab : a ≠ b) {j : Fin 4} {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (Set.range (collarFan a b z z' j))) (hend : x.1 = a ∨ x.1 = b) :
    x ∈ convexHull ℝ (Set.range (collarFan a b z z' j) ∩ {v | v.1 = x.1}) := by
  rw [range_collarFan, ← AffineMap.image_convexHull] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hba := sub_ne_zero.2 hab.symm
  let g : ℝ × ℝ →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  have hbox : ∀ q ∈ Set.range (quadFan squareCorner squareCentre j), 0 ≤ q.1 ∧ q.1 ≤ 1 := by
    intro q hq
    rcases quadFan_square_subset j hq with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [squareCentre]
  have fin : ∀ f : ℝ × ℝ →ᵃ[ℝ] ℝ,
      (∀ q ∈ Set.range (quadFan squareCorner squareCentre j), 0 ≤ f q) → f y = 0 →
      (∀ q, f q = 0 → (wallMap a b z z' q).1 = (wallMap a b z z' y).1) →
      wallMap a b z z' y ∈ convexHull ℝ
        (Set.range (collarFan a b z z' j) ∩ {v | v.1 = (wallMap a b z z' y).1}) := by
    intro f hf hfy hq
    have h := Set.mem_image_of_mem (wallMap a b z z') (mem_convexHull_face f hf hy hfy)
    rw [AffineMap.image_convexHull] at h
    refine convexHull_mono ?_ h
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact ⟨by rw [range_collarFan]; exact Set.mem_image_of_mem _ hq1, hq q hq2⟩
  simp only [wallMap_apply] at hend
  rcases hend with h | h
  · have hy0 : y.1 = 0 := by
      rw [add_eq_left, smul_eq_zero] at h
      exact h.resolve_right hba
    refine fin g (fun q hq => (hbox q hq).1) hy0 fun q hq => ?_
    simp only [wallMap_apply, hy0, show q.1 = 0 from hq]
  · have hy1 : y.1 = 1 := by
      have : y.1 • (b - a) = (1 : ℝ) • (b - a) := by rw [one_smul]; exact eq_sub_of_add_eq' h
      exact smul_left_injective ℝ hba this
    refine fin (AffineMap.const ℝ (ℝ × ℝ) 1 - g) (fun q hq => ?_) (by simp [g, hy1]) fun q hq => ?_
    · simp [g, (hbox q hq).2]
    · simp only [wallMap_apply, hy1]
      simp [g] at hq
      rw [show q.1 = 1 by linarith]

/-- The corners of a rectangle over an end of its segment are at its two levels. -/
theorem wall_over_subset (hab : a ≠ b) {p : ℝ × ℝ} (hp : p = a ∨ p = b) (j : Fin 4) :
    Set.range (collarFan a b z z' j) ∩ {v | v.1 = p} ⊆ {(p, z), (p, z')} := by
  obtain ⟨h00, h10, h11, h01, hc⟩ := wallMap_corner a b z z'
  rw [range_collarFan]
  rintro _ ⟨⟨y, hy, rfl⟩, h⟩
  simp only [Set.mem_ofPred_eq] at h
  rcases quadFan_square_subset j hy with rfl | rfl | rfl | rfl | rfl
  · rw [h00] at h ⊢; simp only at h; subst h; exact Or.inl rfl
  · rw [h10] at h ⊢; simp only at h; subst h; exact Or.inl rfl
  · rw [h11] at h ⊢; simp only at h; subst h; exact Or.inr rfl
  · rw [h01] at h ⊢; simp only at h; subst h; exact Or.inr rfl
  · rw [hc] at h
    exfalso
    apply hab
    simp only at h
    rcases hp with rfl | rfl
    · have h2 : (1 / 2 : ℝ) • (b - p) = 0 := by linear_combination (norm := module) h
      exact ((sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left (by norm_num)))).symm
    · have h2 : (1 / 2 : ℝ) • (a - p) = 0 := by linear_combination (norm := module) h
      exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left (by norm_num))

/-- At its second level a triangle of a rectangle is spanned by its corners there. -/
theorem wall_level (hz : z ≠ z') {j : Fin 4} {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (Set.range (collarFan a b z z' j))) (hlev : x.2 = z') :
    x ∈ convexHull ℝ (Set.range (collarFan a b z z' j) ∩ {(a, z'), (b, z')}) := by
  rw [range_collarFan, ← AffineMap.image_convexHull] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy1 : y.2 = 1 := by
    rw [wallMap_apply] at hlev
    have h : (y.2 - 1) * (z' - z) = 0 := by simp only at hlev; linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hz.symm))
  let f : ℝ × ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ (ℝ × ℝ) 1 - (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  have hf : ∀ q, f q = 1 - q.2 := fun q => by simp [f]
  have h := Set.mem_image_of_mem (wallMap a b z z') (mem_convexHull_face f (fun q hq => by
    rw [hf]
    rcases quadFan_square_subset j hq with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [squareCentre]) hy (by rw [hf, hy1]; norm_num))
  rw [AffineMap.image_convexHull] at h
  refine convexHull_mono ?_ h
  rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
  refine ⟨by rw [range_collarFan]; exact Set.mem_image_of_mem _ hq1, ?_⟩
  obtain ⟨-, -, h11, h01, -⟩ := wallMap_corner a b z z'
  simp only [Set.mem_ofPred_eq, hf] at hq2
  rcases quadFan_square_subset j hq1 with rfl | rfl | rfl | rfl | rfl
  · norm_num at hq2
  · norm_num at hq2
  · rw [h11]; exact Or.inr rfl
  · rw [h01]; exact Or.inl rfl
  · norm_num [squareCentre] at hq2

/-- A part of a segment at a height lies over the segment at that height. -/
theorem level_proj {a b : ℝ × ℝ} {h : ℝ} {A : Set ((ℝ × ℝ) × ℝ)}
    (hA : A ⊆ {(a, h), (b, h)}) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ convexHull ℝ A) :
    x.1 ∈ segment ℝ a b ∧ x.2 = h :=
  convexHull_min (t := segment ℝ a b ×ˢ {h}) (fun v hv => by
      rcases hA hv with rfl | rfl
      · exact ⟨left_mem_segment ℝ a b, rfl⟩
      · exact ⟨right_mem_segment ℝ a b, rfl⟩)
    ((convex_segment a b).prod (convex_singleton h)) hx

/-- An end of a segment in a part of it at a height is one of the points of that part. -/
theorem level_end {a b p : ℝ × ℝ} {h : ℝ} {A : Set ((ℝ × ℝ) × ℝ)}
    (hA : A ⊆ {(a, h), (b, h)}) (hp : p = a ∨ p = b) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ A) (hxp : x.1 = p) : x ∈ A := by
  refine mem_of_mem_convexHull_pair hA ?_ hx
  have := (level_proj hA hx).2
  rcases hp with rfl | rfl
  · exact Or.inl (Prod.ext hxp this)
  · exact Or.inr (Prod.ext hxp this)

/-- Parts at one height of two segments which coincide or meet in common ends meet in their common
part. -/
theorem level_inter {a b a' b' : ℝ × ℝ} {h : ℝ} {A B : Set ((ℝ × ℝ) × ℝ)}
    (hA : A ⊆ {(a, h), (b, h)}) (hB : B ⊆ {(a', h), (b', h)})
    (hmeet : ({a, b} : Set (ℝ × ℝ)) = {a', b'} ∨
      segment ℝ a b ∩ segment ℝ a' b' ⊆ ({a, b} : Set (ℝ × ℝ)) ∩ {a', b'}) :
    convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
  rintro x ⟨hx, hx'⟩
  rcases hmeet with he | hm
  · have hB' : B ⊆ {(a, h), (b, h)} := by
      have := congrArg (Set.image fun q : ℝ × ℝ => (q, h)) he
      rw [Set.image_pair, Set.image_pair] at this
      rwa [this]
    exact convexHull_inter_of_subset_pair hA hB' ⟨hx, hx'⟩
  · obtain ⟨h1, h2⟩ := hm ⟨(level_proj hA hx).1, (level_proj hB hx').1⟩
    exact subset_convexHull ℝ _ ⟨level_end hA h1 hx rfl, level_end hB h2 hx' rfl⟩

/-- Rectangles between the same levels over segments that meet in common ends meet in what their
common corners span. -/
theorem wall_inter_of_meet {a b a' b' : ℝ × ℝ} {z z' : ℝ} (hab : a ≠ b) (hab' : a' ≠ b')
    (hm : segment ℝ a b ∩ segment ℝ a' b' ⊆ ({a, b} : Set (ℝ × ℝ)) ∩ {a', b'}) (i j : Fin 4) :
    convexHull ℝ (Set.range (collarFan a b z z' i)) ∩
        convexHull ℝ (Set.range (collarFan a' b' z z' j)) ⊆
      convexHull ℝ (Set.range (collarFan a b z z' i) ∩ Set.range (collarFan a' b' z z' j)) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨h1, h2⟩ := hm ⟨(wall_proj hx).1, (wall_proj hx').1⟩
  refine convexHull_mono ?_ (convexHull_inter_of_subset_pair (wall_over_subset hab h1 i)
    (wall_over_subset hab' h2 j) ⟨wall_over hab hx h1, wall_over hab' hx' h2⟩)
  exact fun v hv => ⟨hv.1.1, hv.2.1⟩

end GlFoam
