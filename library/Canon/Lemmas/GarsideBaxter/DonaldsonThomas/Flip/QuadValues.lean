import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.QuadFaces
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.TriangleMonomials

/-!
# The values of a quadrilateral before and after a flip

Four frames `G 0, G 1, G 2, G 3` follow each other counterclockwise at the corners `S, E, N, W` of
a quadrilateral, whose old diagonal is `NS`.  The monomial point of their minors has, before the
flip and after it, the vertex functions inside the triangles, the edge function on the diagonal
and, on each of the four sides, the ratio of minors that the triangle at that side contributes.

## Main statements

* `GarsideBaxter.DonaldsonThomas.stageMinor_zero_ne_zero`,
  `GarsideBaxter.DonaldsonThomas.isGenericTriple_of_stageMinor`: genericity.
* `GarsideBaxter.DonaldsonThomas.quadStart_firstLabel_inner` and its three companions: the
  vertices inside the four triangles.
* `GarsideBaxter.DonaldsonThomas.quadStart_diagonal`, `quadEnd_upper_diagonal`,
  `quadEnd_lower_diagonal`: the two diagonals.
* `GarsideBaxter.DonaldsonThomas.quadStart_west_north` and its seven companions: the sides.
-/

open Cluster Cluster.FlipSeed Matrix FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ} {K : Type*} [Field K]

section Fibre

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {g : J → I} {W : Matrix J J ℤ}
  {a : I → K}

/-- The monomial of an amalgamation at a label that is used once. -/
theorem monomialPoint_amalgamate_of_injective (ha : ∀ j, a j ≠ 0) (hg : Function.Injective g)
    (p : J) : monomialPoint (amalgamate g W) a (g p) = monomialPoint W (a ∘ g) p := by
  rw [monomialPoint_amalgamate g W ha, Finset.prod_filter, Finset.prod_eq_single p
    (fun r _ hr => if_neg fun h => hr (hg h)) (fun h => absurd (Finset.mem_univ p) h), if_pos rfl]

/-- The monomial of an amalgamation at a vertex without a label. -/
theorem monomialPoint_amalgamate_of_ne (ha : ∀ j, a j ≠ 0) {u : I} (hu : ∀ p, g p ≠ u) :
    monomialPoint (amalgamate g W) a u = 1 := by
  rw [monomialPoint_amalgamate g W ha, Finset.filter_false_of_mem fun p _ => hu p,
    Finset.prod_empty]

end Fibre

/-! ### The points of the vertices of the four triangles -/

/-- The point of a vertex of the upper triangle. -/
theorem upperLabel_val (r : TriangleVertex m) :
    (Flip.upper (firstLabel (m := m)) secondLabel r).1 =
      ((r.y : ℤ) + r.z - r.x, (r.z : ℤ) - r.x) := by
  have := r.valid
  rw [Flip.upper]
  split_ifs <;>
    simp only [firstLabel, secondLabel, firstPoint, secondPoint, Prod.mk.injEq] <;> omega

/-- The point of a vertex of the lower triangle. -/
theorem lowerLabel_val (r : TriangleVertex m) :
    (Flip.lower (firstLabel (m := m)) secondLabel r).1 =
      ((r.x : ℤ) - r.y - r.z, (r.x : ℤ) - r.z) := by
  have := r.valid
  rw [Flip.lower]
  split_ifs <;>
    simp only [firstLabel, secondLabel, firstPoint, secondPoint, Prod.mk.injEq] <;> omega

/-- Equal labels have equal points. -/
theorem label_eq_iff {u v : QuadPoint m} : u = v ↔ u.1.1 = v.1.1 ∧ u.1.2 = v.1.2 := by
  rw [Subtype.ext_iff, Prod.ext_iff]

/-- The first labelling is injective. -/
theorem firstLabel_injective : Function.Injective (firstLabel (m := m)) := fun p r h => by
  rw [label_eq_iff] at h
  simp only [firstLabel, firstPoint] at h
  have := p.valid
  have := r.valid
  ext <;> omega

/-- The second labelling is injective. -/
theorem secondLabel_injective : Function.Injective (secondLabel (m := m)) := fun p r h => by
  rw [label_eq_iff] at h
  simp only [secondLabel, secondPoint] at h
  have := p.valid
  have := r.valid
  ext <;> omega

/-- The upper labelling after the flip is injective. -/
theorem upperLabel_injective :
    Function.Injective (Flip.upper (firstLabel (m := m)) secondLabel) := fun p r h => by
  rw [label_eq_iff, upperLabel_val, upperLabel_val] at h
  have := p.valid
  have := r.valid
  ext <;> omega

/-- The lower labelling after the flip is injective. -/
theorem lowerLabel_injective :
    Function.Injective (Flip.lower (firstLabel (m := m)) secondLabel) := fun p r h => by
  rw [label_eq_iff, lowerLabel_val, lowerLabel_val] at h
  have := p.valid
  have := r.valid
  ext <;> omega

/-- The vertices of the new triangles inside the quadrilateral. -/
theorem isInner_flipLabel (r : TriangleVertex m) :
    (IsInner (m : ℤ) (Flip.upper (firstLabel (m := m)) secondLabel r).1 ↔ r.x ≠ 0 ∧ r.z ≠ 0) ∧
      (IsInner (m : ℤ) (Flip.lower (firstLabel (m := m)) secondLabel r).1 ↔
        r.x ≠ 0 ∧ r.z ≠ 0) := by
  have := r.valid
  simp only [IsInner, upperLabel_val, lowerLabel_val]
  omega

/-! ### Frames and flags -/

variable (G : Fin 4 → GL (Fin m) K)

/-- The four frames as matrices. -/
abbrev quadFrames : Fin 4 → Matrix (Fin m) (Fin m) K :=
  fun i => (G i : Matrix (Fin m) (Fin m) K)

/-- Three of the four frames. -/
abbrev quadTriple (i j k : Fin 4) : Fin 3 → Matrix (Fin m) (Fin m) K :=
  fun n => quadFrames G (![i, j, k] n)

/-- Rotating a triple of the quadrilateral. -/
theorem rotateFrames_quadTriple (i j k : Fin 4) :
    rotateFrames (quadTriple G i j k) = quadTriple G j k i := by
  funext n
  fin_cases n <;> rfl

/-- The flags of three frames. -/
theorem flags_eq (i j k : Fin 4) :
    (![(G i : Flag K m), G j, G k] : Fin 3 → Flag K m) =
      fun n => (G (![i, j, k] n) : Flag K m) := by
  funext n
  fin_cases n <;> rfl

/-- Three frames are generic when their flags are. -/
theorem isGenericFrames_quadTriple_iff (i j k : Fin 4) :
    IsGenericFrames (quadTriple G i j k) ↔ IsGenericTriple ![(G i : Flag K m), G j, G k] := by
  rw [flags_eq]
  exact isGenericFrames_iff fun l => G (![i, j, k] l)

/-- The vertex function of three flags on frames. -/
theorem vertexCoordinate_quadTriple (i j k : Fin 4) {q : TriangleVertex m}
    (hq : ∀ n, faceWeight q n ≠ 0) :
    vertexCoordinate ![(G i : Flag K m), G j, G k] (faceWeight q) =
      frameVertexRatio (quadTriple G i j k) (faceWeight q 0) (faceWeight q 1) (faceWeight q 2) := by
  rw [flags_eq]
  exact vertexCoordinate_eq_frameVertexRatio (fun l => G (![i, j, k] l)) _
    (sum_faceWeight q 0) hq

/-- The minors on the first triangle as those of its frames. -/
theorem stageMinor_first (r : TriangleVertex m) :
    stageMinor (quadFrames G) 0 (firstLabel r).1 =
      triangleMinor (quadTriple G 0 2 3) (rotate 1 r) := by
  rw [stageMinor_firstLabel, triangleMinor,
    show faceWeight (rotate 1 r) 0 = r.y from faceWeight_rotate 1 r 2,
    show faceWeight (rotate 1 r) 1 = r.x from faceWeight_rotate 1 r 0,
    show faceWeight (rotate 1 r) 2 = r.z from faceWeight_rotate 1 r 1]
  simp [quadMinor, frameMinor, prefixCols_zero]
  rfl

/-- The minors on the second triangle as those of its frames. -/
theorem stageMinor_second (r : TriangleVertex m) :
    stageMinor (quadFrames G) 0 (secondLabel r).1 = triangleMinor (quadTriple G 0 1 2) r := by
  rw [stageMinor_secondLabel, triangleMinor]
  simp [quadMinor, frameMinor, prefixCols_zero, faceWeight]
  rfl

/-- The minors on the upper triangle as those of its frames. -/
theorem stageMinor_upper (r : TriangleVertex m) :
    stageMinor (quadFrames G) (m - 1) (Flip.upper (firstLabel (m := m)) secondLabel r).1 =
      triangleMinor (quadTriple G 1 2 3) (rotate 2 r) := by
  rw [stageMinor_upperLabel, triangleMinor,
    show faceWeight (rotate 2 r) 0 = r.z from faceWeight_rotate 2 r 1,
    show faceWeight (rotate 2 r) 1 = r.y from faceWeight_rotate 2 r 2,
    show faceWeight (rotate 2 r) 2 = r.x from faceWeight_rotate 2 r 0]
  simp [quadMinor, frameMinor, prefixCols_zero]
  rfl

/-- The minors on the lower triangle as those of its frames. -/
theorem stageMinor_lower (r : TriangleVertex m) :
    stageMinor (quadFrames G) (m - 1) (Flip.lower (firstLabel (m := m)) secondLabel r).1 =
      triangleMinor (quadTriple G 0 1 3) (rotate 1 r) := by
  rw [stageMinor_lowerLabel, triangleMinor,
    show faceWeight (rotate 1 r) 0 = r.y from faceWeight_rotate 1 r 2,
    show faceWeight (rotate 1 r) 1 = r.x from faceWeight_rotate 1 r 0,
    show faceWeight (rotate 1 r) 2 = r.z from faceWeight_rotate 1 r 1]
  simp [quadMinor, frameMinor, prefixCols_zero]
  rfl

/-- **Two generic triangles before the flip** give minors none of which is zero. -/
theorem stageMinor_zero_ne_zero (h₁ : IsGenericTriple ![(G 2 : Flag K m), G 3, G 0])
    (h₂ : IsGenericTriple ![(G 0 : Flag K m), G 1, G 2]) (p : QuadPoint m) :
    stageMinor (quadFrames G) 0 p.1 ≠ 0 := by
  rw [← isGenericFrames_quadTriple_iff] at h₁ h₂
  have h₁' : IsGenericFrames (quadTriple G 0 2 3) := by
    have h := h₁.rotate.rotate
    rwa [rotateFrames_quadTriple, rotateFrames_quadTriple] at h
  rcases le_total p.1.2 0 with h | h
  · obtain ⟨r, hr⟩ := exists_firstPoint p.2 h
    rw [show p = firstLabel r from Subtype.ext hr.symm, stageMinor_first]
    exact triangleMinor_ne_zero h₁' _
  · obtain ⟨r, hr⟩ := exists_secondPoint p.2 h
    rw [show p = secondLabel r from Subtype.ext hr.symm, stageMinor_second]
    exact triangleMinor_ne_zero h₂ _

/-- The frames of the new triangles, generic when no minor after the flip is zero. -/
theorem isGenericFrames_of_stageMinor
    (hne : ∀ p : QuadPoint m, stageMinor (quadFrames G) (m - 1) p.1 ≠ 0) :
    IsGenericFrames (quadTriple G 1 2 3) ∧ IsGenericFrames (quadTriple G 0 1 3) := by
  constructor
  · refine (isGenericFrames_iff_triangleMinor fun l => G (![1, 2, 3] l)).2 fun r => ?_
    obtain ⟨q, rfl⟩ := (rotate 2).surjective r
    change triangleMinor (quadTriple G 1 2 3) (rotate 2 q) ≠ 0
    rw [← stageMinor_upper]
    exact hne _
  · refine (isGenericFrames_iff_triangleMinor fun l => G (![0, 1, 3] l)).2 fun r => ?_
    obtain ⟨q, rfl⟩ := (rotate 1).surjective r
    change triangleMinor (quadTriple G 0 1 3) (rotate 1 q) ≠ 0
    rw [← stageMinor_lower]
    exact hne _

/-- **The new triangles are generic** when no minor after the flip is zero. -/
theorem isGenericTriple_of_stageMinor
    (hne : ∀ p : QuadPoint m, stageMinor (quadFrames G) (m - 1) p.1 ≠ 0) :
    IsGenericTriple ![(G 1 : Flag K m), G 3, G 0] ∧
      IsGenericTriple ![(G 3 : Flag K m), G 1, G 2] := by
  obtain ⟨hu, hl⟩ := isGenericFrames_of_stageMinor G hne
  rw [← isGenericFrames_quadTriple_iff, ← isGenericFrames_quadTriple_iff]
  constructor
  · have h := hl.rotate
    rwa [rotateFrames_quadTriple] at h
  · have h := hu.rotate.rotate
    rwa [rotateFrames_quadTriple, rotateFrames_quadTriple] at h

/-- The point of the minors before the flip. -/
def quadStart : QuadPoint m → K :=
  monomialPoint (quadMatrix m) fun p => stageMinor (quadFrames G) 0 p.1

/-- The point of the minors after the flip. -/
def quadEnd : QuadPoint m → K :=
  monomialPoint ((quadMutations m).foldl (matrixMutation id) (quadMatrix m))
    fun p => stageMinor (quadFrames G) (m - 1) p.1

/-! ### Before the flip -/

section Start

variable {G} (hm : 2 ≤ m) (hne : ∀ p : QuadPoint m, stageMinor (quadFrames G) 0 p.1 ≠ 0)

include hne in
/-- The factor of the first triangle. -/
theorem monomialPoint_first (q : TriangleVertex m) :
    monomialPoint (amalgamate (firstLabel (m := m)) (innerArrows m))
        (fun p => stageMinor (quadFrames G) 0 p.1) (firstLabel q) =
      monomialPoint (innerArrows m) (triangleMinor (quadTriple G 0 2 3)) (rotate 1 q) := by
  rw [monomialPoint_amalgamate_of_injective hne firstLabel_injective, ← monomialPoint_rotate]
  simp only [Function.comp_def, stageMinor_first]

include hne in
/-- The factor of the second triangle. -/
theorem monomialPoint_second (q : TriangleVertex m) :
    monomialPoint (amalgamate (secondLabel (m := m)) (innerArrows m))
        (fun p => stageMinor (quadFrames G) 0 p.1) (secondLabel q) =
      monomialPoint (innerArrows m) (triangleMinor (quadTriple G 0 1 2)) q := by
  rw [monomialPoint_amalgamate_of_injective hne secondLabel_injective]
  simp only [Function.comp_def, stageMinor_second]

include hm hne in
/-- Off the diagonal only the first triangle counts at its vertices. -/
theorem quadStart_firstLabel {q : TriangleVertex m} (hz : q.z ≠ 0) :
    quadStart G (firstLabel q) =
      monomialPoint (innerArrows m) (triangleMinor (quadTriple G 0 2 3)) (rotate 1 q) := by
  rw [quadStart, quadMatrix_eq_amalgamate hm, monomialPoint_add hne, monomialPoint_first hne,
    monomialPoint_amalgamate_of_ne (g := secondLabel (m := m)) hne (fun r h => ?_), mul_one]
  rw [label_eq_iff] at h
  simp only [firstLabel, secondLabel, firstPoint, secondPoint] at h
  omega

include hm hne in
/-- Off the diagonal only the second triangle counts at its vertices. -/
theorem quadStart_secondLabel {q : TriangleVertex m} (hz : q.z ≠ 0) :
    quadStart G (secondLabel q) =
      monomialPoint (innerArrows m) (triangleMinor (quadTriple G 0 1 2)) q := by
  rw [quadStart, quadMatrix_eq_amalgamate hm, monomialPoint_add hne, monomialPoint_second hne,
    monomialPoint_amalgamate_of_ne (g := firstLabel (m := m)) hne (fun r h => ?_), one_mul]
  rw [label_eq_iff] at h
  simp only [firstLabel, secondLabel, firstPoint, secondPoint] at h
  omega

variable (h₁ : IsGenericTriple ![(G 2 : Flag K m), G 3, G 0])
  (h₂ : IsGenericTriple ![(G 0 : Flag K m), G 1, G 2])

include h₁ in
/-- The first triangle is generic. -/
theorem isGenericFrames_first : IsGenericFrames (quadTriple G 0 2 3) := by
  have h := ((isGenericFrames_quadTriple_iff G 2 3 0).2 h₁).rotate.rotate
  rwa [rotateFrames_quadTriple, rotateFrames_quadTriple] at h

include hm h₁ h₂ in
/-- Inside the first triangle the point is the vertex function. -/
theorem quadStart_firstLabel_inner {q : TriangleVertex m} (hq : ∀ n, faceWeight q n ≠ 0) :
    quadStart G (firstLabel q) =
      vertexCoordinate ![(G 2 : Flag K m), G 3, G 0] (faceWeight q) := by
  have hx : q.x ≠ 0 := hq 0
  have hy : q.y ≠ 0 := hq 2
  have hz : q.z ≠ 0 := hq 1
  have := q.valid
  rw [quadStart_firstLabel hm (stageMinor_zero_ne_zero G h₁ h₂) hz,
    monomialPoint_triangleMinor_inner (isGenericFrames_first h₁)
      (fun n => by
        obtain ⟨k, rfl⟩ : ∃ k, k + 1 = n := ⟨n - 1, sub_add_cancel _ _⟩
        rw [faceWeight_rotate]
        exact hq k),
    vertexCoordinate_quadTriple G _ _ _ hq, ← rotateFrames_quadTriple G 0 2 3,
    show faceWeight (rotate 1 q) 0 = q.y from faceWeight_rotate 1 q 2,
    show faceWeight (rotate 1 q) 1 = q.x from faceWeight_rotate 1 q 0,
    show faceWeight (rotate 1 q) 2 = q.z from faceWeight_rotate 1 q 1]
  exact (frameVertexRatio_rotateFrames _ (a := q.y) (b := q.x) (c := q.z) (by omega) (by omega)
    (by omega) (by omega)).symm

include hm h₁ h₂ in
/-- Inside the second triangle the point is the vertex function. -/
theorem quadStart_secondLabel_inner {q : TriangleVertex m} (hq : ∀ n, faceWeight q n ≠ 0) :
    quadStart G (secondLabel q) =
      vertexCoordinate ![(G 0 : Flag K m), G 1, G 2] (faceWeight q) := by
  rw [quadStart_secondLabel hm (stageMinor_zero_ne_zero G h₁ h₂)
      (show q.z ≠ 0 from hq 1),
    monomialPoint_triangleMinor_inner ((isGenericFrames_quadTriple_iff G 0 1 2).2 h₂) hq,
    vertexCoordinate_quadTriple G _ _ _ hq]

include hm h₁ h₂ in
/-- On the old diagonal the point is the edge function. -/
theorem quadStart_diagonal {q : TriangleVertex m} (hz : q.z = 0) :
    quadStart G (firstLabel q) =
      edgeCoordinate ![(G 0 : Flag K m), G 1, G 2, G 3] q.y := by
  have hne := stageMinor_zero_ne_zero G h₁ h₂
  have := q.valid
  let q' : TriangleVertex m := .of q.y q.x 0 (by omega)
  have he : firstLabel q = secondLabel q' := by
    rw [label_eq_iff]
    simp only [q', firstLabel, secondLabel, firstPoint, secondPoint]
    omega
  rw [quadStart, quadMatrix_eq_amalgamate hm, monomialPoint_add hne, monomialPoint_first hne, he,
    monomialPoint_second hne,
    monomialPoint_triangleMinor_zero (isGenericFrames_first h₁)
      ((faceWeight_rotate 1 q 1).trans hz),
    monomialPoint_triangleMinor_two ((isGenericFrames_quadTriple_iff G 0 1 2).2 h₂)
      (show faceWeight q' 1 = 0 from rfl),
    edgeCoordinate_eq_mul_sideFactor (G 0) (G 1) (G 2) (G 3) (by omega) (by omega),
    show faceWeight (rotate 1 q) 0 = q.y from faceWeight_rotate 1 q 2,
    show faceWeight q' 2 = m - q.y by simp [q', faceWeight]; omega]
  exact mul_left_comm _ _ _

include hm h₁ h₂ in
/-- The side from the north to the west, before the flip. -/
theorem quadStart_west_north {q : TriangleVertex m} (hy : q.y = 0) :
    quadStart G (firstLabel q) =
      sideFactor (G 2).1 (G 3).1 (G 0).1 q.x := by
  have := q.valid
  rw [quadStart_firstLabel hm (stageMinor_zero_ne_zero G h₁ h₂) (by omega),
    monomialPoint_triangleMinor_one (isGenericFrames_first h₁)
      ((faceWeight_rotate 1 q 2).trans hy),
    show faceWeight (rotate 1 q) 1 = q.x from faceWeight_rotate 1 q 0]
  rfl

include hm h₁ h₂ in
/-- The side from the west to the south, before the flip. -/
theorem quadStart_west_south {q : TriangleVertex m} (hx : q.x = 0) :
    quadStart G (firstLabel q) =
      (-1) ^ (m + 1) * sideFactor (G 3).1 (G 0).1 (G 2).1 q.z := by
  have := q.valid
  rw [quadStart_firstLabel hm (stageMinor_zero_ne_zero G h₁ h₂) (by omega),
    monomialPoint_triangleMinor_two (isGenericFrames_first h₁)
      ((faceWeight_rotate 1 q 0).trans hx),
    show faceWeight (rotate 1 q) 2 = q.z from faceWeight_rotate 1 q 1]
  rfl

include hm h₁ h₂ in
/-- The side from the south to the east, before the flip. -/
theorem quadStart_east_south {q : TriangleVertex m} (hy : q.y = 0) :
    quadStart G (secondLabel q) = sideFactor (G 0).1 (G 1).1 (G 2).1 q.x := by
  have := q.valid
  rw [quadStart_secondLabel hm (stageMinor_zero_ne_zero G h₁ h₂) (by omega),
    monomialPoint_triangleMinor_zero ((isGenericFrames_quadTriple_iff G 0 1 2).2 h₂)
      (show faceWeight q 2 = 0 from hy)]
  rfl

include hm h₁ h₂ in
/-- The side from the east to the north, before the flip. -/
theorem quadStart_east_north {q : TriangleVertex m} (hx : q.x = 0) :
    quadStart G (secondLabel q) = sideFactor (G 1).1 (G 2).1 (G 0).1 q.z := by
  have := q.valid
  rw [quadStart_secondLabel hm (stageMinor_zero_ne_zero G h₁ h₂) (by omega),
    monomialPoint_triangleMinor_one ((isGenericFrames_quadTriple_iff G 0 1 2).2 h₂)
      (show faceWeight q 0 = 0 from hx)]
  rfl

end Start

/-! ### After the flip -/

section End

variable {G} (hm : 2 ≤ m) (hne : ∀ p : QuadPoint m, stageMinor (quadFrames G) (m - 1) p.1 ≠ 0)

include hne in
/-- The factor of the upper triangle. -/
theorem monomialPoint_upper (r : TriangleVertex m) :
    monomialPoint (amalgamate (Flip.upper (firstLabel (m := m)) secondLabel) (innerArrows m))
        (fun p => stageMinor (quadFrames G) (m - 1) p.1) (Flip.upper firstLabel secondLabel r) =
      monomialPoint (innerArrows m) (triangleMinor (quadTriple G 1 2 3)) (rotate 2 r) := by
  rw [monomialPoint_amalgamate_of_injective hne upperLabel_injective, ← monomialPoint_rotate]
  simp only [Function.comp_def, stageMinor_upper]

include hne in
/-- The factor of the lower triangle. -/
theorem monomialPoint_lower (r : TriangleVertex m) :
    monomialPoint (amalgamate (Flip.lower (firstLabel (m := m)) secondLabel) (innerArrows m))
        (fun p => stageMinor (quadFrames G) (m - 1) p.1) (Flip.lower firstLabel secondLabel r) =
      monomialPoint (innerArrows m) (triangleMinor (quadTriple G 0 1 3)) (rotate 1 r) := by
  rw [monomialPoint_amalgamate_of_injective hne lowerLabel_injective, ← monomialPoint_rotate]
  simp only [Function.comp_def, stageMinor_lower]

include hm hne in
/-- Off the new diagonal only the upper triangle counts at its vertices. -/
theorem quadEnd_upperLabel {r : TriangleVertex m} (hy : r.y ≠ 0) :
    quadEnd G (Flip.upper firstLabel secondLabel r) =
      monomialPoint (innerArrows m) (triangleMinor (quadTriple G 1 2 3)) (rotate 2 r) := by
  rw [quadEnd, foldl_quadMutations hm, monomialPoint_add hne, monomialPoint_upper hne,
    monomialPoint_amalgamate_of_ne (g := Flip.lower (firstLabel (m := m)) secondLabel) hne
      (fun p h => ?_), mul_one]
  rw [label_eq_iff, lowerLabel_val, upperLabel_val] at h
  omega

include hm hne in
/-- Off the new diagonal only the lower triangle counts at its vertices. -/
theorem quadEnd_lowerLabel {r : TriangleVertex m} (hy : r.y ≠ 0) :
    quadEnd G (Flip.lower firstLabel secondLabel r) =
      monomialPoint (innerArrows m) (triangleMinor (quadTriple G 0 1 3)) (rotate 1 r) := by
  rw [quadEnd, foldl_quadMutations hm, monomialPoint_add hne, monomialPoint_lower hne,
    monomialPoint_amalgamate_of_ne (g := Flip.upper (firstLabel (m := m)) secondLabel) hne
      (fun p h => ?_), one_mul]
  rw [label_eq_iff, lowerLabel_val, upperLabel_val] at h
  omega

include hm hne in
/-- Inside the upper triangle the point is the vertex function. -/
theorem quadEnd_upperLabel_inner {r : TriangleVertex m} (hr : ∀ n, faceWeight r n ≠ 0) :
    quadEnd G (Flip.upper firstLabel secondLabel r) =
      vertexCoordinate ![(G 3 : Flag K m), G 1, G 2] (faceWeight r) := by
  have hx : r.x ≠ 0 := hr 0
  have hy : r.y ≠ 0 := hr 2
  have hz : r.z ≠ 0 := hr 1
  have := r.valid
  rw [quadEnd_upperLabel hm hne hy,
    monomialPoint_triangleMinor_inner (isGenericFrames_of_stageMinor G hne).1
      (fun n => by
        obtain ⟨k, rfl⟩ : ∃ k, k + 2 = n := ⟨n - 2, sub_add_cancel _ _⟩
        rw [faceWeight_rotate]
        exact hr k),
    vertexCoordinate_quadTriple G _ _ _ hr,
    show faceWeight (rotate 2 r) 0 = r.z from faceWeight_rotate 2 r 1,
    show faceWeight (rotate 2 r) 1 = r.y from faceWeight_rotate 2 r 2,
    show faceWeight (rotate 2 r) 2 = r.x from faceWeight_rotate 2 r 0,
    ← rotateFrames_quadTriple G 3 1 2]
  exact frameVertexRatio_rotateFrames _ (a := r.x) (b := r.z) (c := r.y) (by omega) (by omega)
    (by omega) (by omega)

include hm hne in
/-- Inside the lower triangle the point is the vertex function. -/
theorem quadEnd_lowerLabel_inner {r : TriangleVertex m} (hr : ∀ n, faceWeight r n ≠ 0) :
    quadEnd G (Flip.lower firstLabel secondLabel r) =
      vertexCoordinate ![(G 1 : Flag K m), G 3, G 0] (faceWeight r) := by
  have hx : r.x ≠ 0 := hr 0
  have hy : r.y ≠ 0 := hr 2
  have hz : r.z ≠ 0 := hr 1
  have := r.valid
  rw [quadEnd_lowerLabel hm hne hy,
    monomialPoint_triangleMinor_inner (isGenericFrames_of_stageMinor G hne).2
      (fun n => by
        obtain ⟨k, rfl⟩ : ∃ k, k + 1 = n := ⟨n - 1, sub_add_cancel _ _⟩
        rw [faceWeight_rotate]
        exact hr k),
    vertexCoordinate_quadTriple G _ _ _ hr, ← rotateFrames_quadTriple G 0 1 3,
    show faceWeight (rotate 1 r) 0 = r.y from faceWeight_rotate 1 r 2,
    show faceWeight (rotate 1 r) 1 = r.x from faceWeight_rotate 1 r 0,
    show faceWeight (rotate 1 r) 2 = r.z from faceWeight_rotate 1 r 1]
  exact (frameVertexRatio_rotateFrames _ (a := r.y) (b := r.x) (c := r.z) (by omega) (by omega)
    (by omega) (by omega)).symm

include hm hne in
/-- On the new diagonal, seen from the upper triangle, the point is the edge function. -/
theorem quadEnd_upper_diagonal {r : TriangleVertex m} (hy : r.y = 0) :
    quadEnd G (Flip.upper firstLabel secondLabel r) =
      edgeCoordinate ![(G 3 : Flag K m), G 0, G 1, G 2] r.x := by
  have := r.valid
  let r' : TriangleVertex m := .of r.z 0 r.x (by omega)
  have he : Flip.upper (firstLabel (m := m)) secondLabel r =
      Flip.lower firstLabel secondLabel r' := by
    rw [label_eq_iff, lowerLabel_val, upperLabel_val]
    simp only [r', Nat.cast_zero, hy, and_true]
    omega
  rw [quadEnd, foldl_quadMutations hm, monomialPoint_add hne, monomialPoint_upper hne, he,
    monomialPoint_lower hne,
    monomialPoint_triangleMinor_two (isGenericFrames_of_stageMinor G hne).1
      ((faceWeight_rotate 2 r 2).trans hy),
    monomialPoint_triangleMinor_one (isGenericFrames_of_stageMinor G hne).2
      ((faceWeight_rotate 1 r' 2).trans rfl),
    edgeCoordinate_eq_mul_sideFactor (G 3) (G 0) (G 1) (G 2) (by omega) (by omega),
    show faceWeight (rotate 2 r) 2 = r.x from faceWeight_rotate 2 r 0,
    show faceWeight (rotate 1 r') 1 = m - r.x from
      (faceWeight_rotate 1 r' 0).trans (show r.z = m - r.x by omega)]
  exact mul_assoc _ _ _

include hm hne in
/-- On the new diagonal, seen from the lower triangle, the point is the edge function. -/
theorem quadEnd_lower_diagonal {r : TriangleVertex m} (hy : r.y = 0) :
    quadEnd G (Flip.lower firstLabel secondLabel r) =
      edgeCoordinate ![(G 1 : Flag K m), G 2, G 3, G 0] r.x := by
  have := r.valid
  let r' : TriangleVertex m := .of r.z 0 r.x (by omega)
  have he : Flip.lower (firstLabel (m := m)) secondLabel r =
      Flip.upper firstLabel secondLabel r' := by
    rw [label_eq_iff, lowerLabel_val, upperLabel_val]
    simp only [r', Nat.cast_zero, hy, and_true]
    omega
  rw [quadEnd, foldl_quadMutations hm, monomialPoint_add hne, monomialPoint_lower hne, he,
    monomialPoint_upper hne,
    monomialPoint_triangleMinor_one (isGenericFrames_of_stageMinor G hne).2
      ((faceWeight_rotate 1 r 2).trans hy),
    monomialPoint_triangleMinor_two (isGenericFrames_of_stageMinor G hne).1
      ((faceWeight_rotate 2 r' 2).trans rfl),
    edgeCoordinate_eq_mul_sideFactor (G 1) (G 2) (G 3) (G 0) (by omega) (by omega),
    show faceWeight (rotate 1 r) 1 = r.x from faceWeight_rotate 1 r 0,
    show faceWeight (rotate 2 r') 2 = m - r.x from
      (faceWeight_rotate 2 r' 0).trans (show r.z = m - r.x by omega), mul_assoc]
  exact congrArg _ (mul_comm _ _)

include hm hne in
/-- The side from the north to the west, after the flip. -/
theorem quadEnd_west_north {q : TriangleVertex m} (hy : q.y = 0) :
    quadEnd G (firstLabel q) = sideFactor (G 2).1 (G 3).1 (G 1).1 q.x := by
  have := q.valid
  let r : TriangleVertex m := .of q.z q.x 0 (by omega)
  have he : firstLabel q = Flip.upper firstLabel secondLabel r := by
    rw [label_eq_iff, upperLabel_val]
    simp only [r, firstLabel, firstPoint]
    omega
  rw [he, quadEnd_upperLabel hm hne (by simp only [r]; omega),
    monomialPoint_triangleMinor_one (isGenericFrames_of_stageMinor G hne).1
      ((faceWeight_rotate 2 r 1).trans rfl),
    show faceWeight (rotate 2 r) 1 = q.x from faceWeight_rotate 2 r 2]
  rfl

include hm hne in
/-- The side from the west to the south, after the flip. -/
theorem quadEnd_west_south {q : TriangleVertex m} (hx : q.x = 0) :
    quadEnd G (firstLabel q) =
      (-1) ^ (m + 1) * sideFactor (G 3).1 (G 0).1 (G 1).1 q.z := by
  have := q.valid
  let r : TriangleVertex m := .of 0 q.y q.z (by omega)
  have he : firstLabel q = Flip.lower firstLabel secondLabel r := by
    rw [label_eq_iff, lowerLabel_val]
    simp only [r, firstLabel, firstPoint]
    omega
  rw [he, quadEnd_lowerLabel hm hne (by simp only [r]; omega),
    monomialPoint_triangleMinor_two (isGenericFrames_of_stageMinor G hne).2
      ((faceWeight_rotate 1 r 0).trans rfl),
    show faceWeight (rotate 1 r) 2 = q.z from faceWeight_rotate 1 r 1]
  rfl

include hm hne in
/-- The side from the south to the east, after the flip. -/
theorem quadEnd_east_south {q : TriangleVertex m} (hy : q.y = 0) :
    quadEnd G (secondLabel q) = sideFactor (G 0).1 (G 1).1 (G 3).1 q.x := by
  have := q.valid
  let r : TriangleVertex m := .of q.z q.x 0 (by omega)
  have he : secondLabel q = Flip.lower firstLabel secondLabel r := by
    rw [label_eq_iff, lowerLabel_val]
    simp only [r, secondLabel, secondPoint]
    omega
  rw [he, quadEnd_lowerLabel hm hne (by simp only [r]; omega),
    monomialPoint_triangleMinor_zero (isGenericFrames_of_stageMinor G hne).2
      ((faceWeight_rotate 1 r 1).trans rfl),
    show faceWeight (rotate 1 r) 0 = q.x from faceWeight_rotate 1 r 2]
  rfl

include hm hne in
/-- The side from the east to the north, after the flip. -/
theorem quadEnd_east_north {q : TriangleVertex m} (hx : q.x = 0) :
    quadEnd G (secondLabel q) = sideFactor (G 1).1 (G 2).1 (G 3).1 q.z := by
  have := q.valid
  let r : TriangleVertex m := .of 0 q.y q.z (by omega)
  have he : secondLabel q = Flip.upper firstLabel secondLabel r := by
    rw [label_eq_iff, upperLabel_val]
    simp only [r, secondLabel, secondPoint]
    omega
  rw [he, quadEnd_upperLabel hm hne (by simp only [r]; omega),
    monomialPoint_triangleMinor_zero (isGenericFrames_of_stageMinor G hne).1
      ((faceWeight_rotate 2 r 0).trans rfl),
    show faceWeight (rotate 2 r) 0 = q.z from faceWeight_rotate 2 r 1]
  rfl

end End

end GarsideBaxter.DonaldsonThomas
