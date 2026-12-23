import Canon.Lemmas.Cluster.FlipGram
import Canon.Lemmas.Cluster.FlipQuiver
import Canon.Published3.Cluster.Quadrilateral

/-!
# Coordinates on an `m`-triangulated quadrilateral

In `Cluster.FlipSeed` a vertex of the `m`-triangulated quadrilateral is a pair of integers. In the
official quiver `Published3.Cluster.QuadVertex m` it has weights `n`, `e`, `s`, `w` at the corners.
The pair of a vertex is `(n - s + e - w, e - w)`.

## Main definitions and results

* `equiv`: the official vertices are the points with `Cluster.FlipSeed.InQuad`.
* `isInner_iff`: the inner vertices are the points with `Cluster.FlipSeed.IsInner`.
* `quadMatrix_eq`, `quadExchange_eq`: the matrices of the quiver are `Cluster.FlipSeed.quadForm`
  and, when one of the vertices is inner, `Cluster.FlipSeed.pairing`.
-/

noncomputable section

namespace Published3.Links.QuadCoordinates

open _root_.Cluster _root_.Cluster.FlipSeed Published3.Cluster

variable {m : ℕ}

/-- The coordinates of a vertex of the quadrilateral. -/
def coord (p : QuadVertex m) : ℤ × ℤ :=
  ((p.n : ℤ) - p.s + p.e - p.w, (p.e : ℤ) - p.w)

/-- The vertices have coordinates in the quadrilateral. -/
theorem inQuad_coord (p : QuadVertex m) : InQuad (m : ℤ) (coord p) := by
  have := p.valid
  simp only [InQuad, coord]
  omega

/-- **The vertices of the quadrilateral** are the points of `Cluster.FlipSeed.InQuad`. -/
def equiv (m : ℕ) : QuadVertex m ≃ {p : ℤ × ℤ // InQuad (m : ℤ) p} where
  toFun p := ⟨coord p, inQuad_coord p⟩
  invFun u := .of (((m : ℤ) + u.1.1 - u.1.2 - |u.1.2|) / 2).toNat u.1.2.toNat
    (((m : ℤ) - u.1.1 + u.1.2 - |u.1.2|) / 2).toNat (-u.1.2).toNat (by
      have h := u.2
      simp only [InQuad] at h
      rcases abs_cases u.1.2 with h' | h' <;> omega)
  left_inv p := by
    have := p.valid
    rcases abs_cases ((p.e : ℤ) - p.w) with h' | h' <;> ext <;> simp only [coord] <;> omega
  right_inv u := by
    have h := u.2
    simp only [InQuad] at h
    rcases abs_cases u.1.2 with h' | h' <;> ext <;> simp only [coord] <;> omega

/-- **The inner vertices of the quadrilateral** are the points of `Cluster.FlipSeed.IsInner`. -/
theorem isInner_iff (u : ℤ × ℤ) :
    FlipSeed.IsInner (m : ℤ) u ↔ ∃ p : QuadVertex m, p.IsInner ∧ coord p = u := by
  constructor
  · intro h
    have hu := inQuad_of_isInner h
    obtain ⟨p, hp⟩ := (equiv m).surjective ⟨u, hu⟩
    obtain rfl : coord p = u := congrArg Subtype.val hp
    refine ⟨p, ?_, rfl⟩
    have := p.valid
    simp only [FlipSeed.IsInner, QuadVertex.IsInner, coord] at h ⊢
    omega
  · rintro ⟨p, hp, rfl⟩
    have := p.valid
    simp only [FlipSeed.IsInner, QuadVertex.IsInner, coord] at hp ⊢
    omega

/-- The labellings of the two triangles by the official vertices, in the coordinates. -/
theorem coord_quadVertex (hm : 2 ≤ m) {u : ℤ × ℤ} (hu : InQuad (m : ℤ) u) :
    coord (quadVertex hm QuadVertex.west QuadVertex.east u) = u := by
  rw [quadVertex, dif_pos hu]
  simp only [InQuad] at hu
  split_ifs with h <;> ext <;>
    simp only [coord, QuadVertex.west, QuadVertex.east] <;> omega

/-- The official vertex with the coordinates of a vertex is this vertex. -/
theorem quadVertex_coord (hm : 2 ≤ m) (p : QuadVertex m) :
    quadVertex hm QuadVertex.west QuadVertex.east (coord p) = p :=
  (equiv m).injective (Subtype.ext (coord_quadVertex hm (inQuad_coord p)))

/-- The triangles `NSW` and `SNE` agree on the diagonal only. -/
theorem isFlipPair (hm : 2 ≤ m) : IsFlipPair hm (QuadVertex.west (m := m)) QuadVertex.east := by
  refine ⟨fun p r hz hx hy => ?_, fun u hu v hv h => ?_⟩
  · have := r.valid
    have := p.valid
    ext <;> simp only [QuadVertex.west, QuadVertex.east] <;> omega
  · rw [← coord_quadVertex hm hu, h, coord_quadVertex hm hv]

/-- The amalgamation of two quivers is the sum of their amalgamations. -/
theorem amalgamate_fromBlocks {I I' J : Type*} [Fintype I] [Fintype I'] [DecidableEq J]
    (g : I → J) (g' : I' → J) (M : Matrix I I ℤ) (M' : Matrix I' I' ℤ) (a b : J) :
    amalgamate (Sum.elim g g') (Matrix.fromBlocks M 0 0 M') a b =
      amalgamate g M a b + amalgamate g' M' a b := by
  have hf : ∀ c, (Finset.univ.filter fun i => Sum.elim g g' i = c) =
      (Finset.univ.filter fun i => g i = c).disjSum (Finset.univ.filter fun i => g' i = c) :=
    fun c => by ext (i | i) <;> simp
  simp [amalgamate, hf, Finset.sum_disjSum]

/-- **The doubled exchange matrix** of the quadrilateral is `Cluster.FlipSeed.quadForm` with the two
vertices exchanged. -/
theorem quadMatrix_eq (p r : QuadVertex m) :
    quadMatrix m p r = quadForm m (coord r) (coord p) := by
  have hm : 2 ≤ m := by
    have := p.valid
    omega
  have h := amalgamate_quadVertex hm (isFlipPair hm) (inQuad_coord p) (inQuad_coord r)
  rw [quadVertex_coord, quadVertex_coord] at h
  rw [quadMatrix, amalgamate_fromBlocks, h, ← quadForm_skew]

/-- **The exchange matrix** of the quadrilateral is `Cluster.FlipSeed.pairing`, when one of the two
vertices is inner. -/
theorem quadExchange_eq {p r : QuadVertex m} (h : p.IsInner ∨ r.IsInner) :
    quadExchange m p r = pairing (coord p) (coord r) := by
  have h2 : quadForm m (coord p) (coord r) = 2 * pairing (coord p) (coord r) := by
    rcases h with h | h
    · exact quadForm_of_isInner ((isInner_iff _).2 ⟨p, h, rfl⟩) _
    · rw [quadForm_skew, quadForm_of_isInner ((isInner_iff _).2 ⟨r, h, rfl⟩), pairing_skew]
      ring
  rw [quadExchange, Matrix.of_apply, quadMatrix_eq, h2]
  push_cast
  ring

end Published3.Links.QuadCoordinates
