import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.QuadFaces
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.SeedQuiver

/-!
# The `m`-triangulated quadrilateral as a triangulated surface

The points of the `m`-triangulated quadrilateral are the seed vertices of two triangles glued
along one side, and its matrix is the exchange matrix of their seed.

## Main statements

* `Published3.Links.Quadrilateral.seedVertexEquiv`: the seed vertices are the points of the
  quadrilateral.
* `Published3.Links.Quadrilateral.seedExchange_eq`: the exchange matrix of the seed is that of the
  quadrilateral.
* `Published3.Links.Quadrilateral.exists_quadrilateral`: such triangulations exist.
-/

noncomputable section

open Cluster Cluster.FlipSeed GarsideBaxter GarsideBaxter.DonaldsonThomas

namespace Published3.Links.Quadrilateral

variable {E : Type*} {m : ℕ}

/-- Two triangles glued along the side `2` of both, and along no other sides. -/
def IsQuadrilateral (side : Fin 2 → Fin 3 → E) : Prop :=
  ∀ f k g l, side f k = side g l ↔ (f, k) = (g, l) ∨ k = 2 ∧ l = 2

/-- The point of the quadrilateral at a vertex of one of its two triangles. -/
def label : Fin 2 × TriangleVertex m → QuadPoint m
  | (0, p) => firstLabel p
  | (1, p) => secondLabel p

/-- Glued vertices are one point of the quadrilateral. -/
theorem label_eq_of_glued {side : Fin 2 → Fin 3 → E} (hs : IsQuadrilateral side)
    {a b : Fin 2 × TriangleVertex m} (h : VertexGlued side m a b) : label a = label b := by
  obtain ⟨k, l, hne, h, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨rfl, rfl⟩ := ((hs _ _ _ _).1 h).resolve_left hne
  obtain ⟨f, p⟩ := a
  obtain ⟨g, r⟩ := b
  have h₁ : p.z = 0 := h₁
  have h₂ : r.z = 0 := h₂
  have h₃ : r.y = p.x := h₃
  have h₄ : r.x = p.y := h₄
  fin_cases f <;> fin_cases g
  · exact absurd rfl hne
  · refine Subtype.ext (Prod.ext ?_ ?_) <;>
      simp only [label, firstLabel, secondLabel, firstPoint, secondPoint] <;> omega
  · refine Subtype.ext (Prod.ext ?_ ?_) <;>
      simp only [label, firstLabel, secondLabel, firstPoint, secondPoint] <;> omega
  · exact absurd rfl hne

/-- Two vertices of triangles at one point of the quadrilateral are equal or glued. -/
theorem mk_eq_of_label_eq {side : Fin 2 → Fin 3 → E} (hs : IsQuadrilateral side)
    {a b : Fin 2 × TriangleVertex m} (h : label a = label b) :
    Quot.mk (VertexGlued side m) a = Quot.mk _ b := by
  obtain ⟨f, p⟩ := a
  obtain ⟨g, r⟩ := b
  have hp := p.valid
  have hr := r.valid
  fin_cases f <;> fin_cases g <;>
    simp only [label, firstLabel, secondLabel, firstPoint, secondPoint, Subtype.mk.injEq,
      Prod.mk.injEq] at h
  · congr 2
    ext <;> omega
  · exact Quot.sound ⟨2, 2, by simp, (hs _ _ _ _).2 (.inr ⟨rfl, rfl⟩), by
      change p.z = 0 ∧ r.z = 0 ∧ r.y = p.x ∧ r.x = p.y
      omega⟩
  · exact Quot.sound ⟨2, 2, by simp, (hs _ _ _ _).2 (.inr ⟨rfl, rfl⟩), by
      change p.z = 0 ∧ r.z = 0 ∧ r.y = p.x ∧ r.x = p.y
      omega⟩
  · congr 2
    ext <;> omega

/-- **The seed vertices of two triangles glued along one side** are the points of the
quadrilateral. -/
def seedVertexEquiv {side : Fin 2 → Fin 3 → E} (hs : IsQuadrilateral side) (m : ℕ) :
    SeedVertex side m ≃ QuadPoint m :=
  .ofBijective (Quot.lift label fun _ _ => label_eq_of_glued hs) <| by
    refine ⟨fun u w => ?_, fun u => ?_⟩
    · induction u using Quot.ind
      induction w using Quot.ind
      exact mk_eq_of_label_eq hs
    · rcases le_total u.1.2 0 with h | h
      · obtain ⟨p, hp⟩ := exists_firstPoint u.2 h
        exact ⟨.ofFace 0 p, Subtype.ext hp⟩
      · obtain ⟨p, hp⟩ := exists_secondPoint u.2 h
        exact ⟨.ofFace 1 p, Subtype.ext hp⟩

/-- An injective renaming of the vertices keeps the entries of an amalgamation. -/
theorem amalgamate_comp {I J K : Type*} [Fintype I] [DecidableEq J] [DecidableEq K] {e : J → K}
    (he : e.Injective) (g : I → J) (M : Matrix I I ℤ) (a b : J) :
    amalgamate (e ∘ g) M (e a) (e b) = amalgamate g M a b := by
  simp [amalgamate, he.eq_iff]

variable {S : Type*} [TopologicalSpace S]

/-- **The exchange matrix of the seed of two triangles glued along one side** is the matrix of the
quadrilateral. -/
theorem seedExchange_eq (T : Surface.IdealTriangulation S (Fin 2) E)
    (hs : IsQuadrilateral T.side) (m : ℕ) :
    seedExchange T m = (quadMatrix m).submatrix (seedVertexEquiv hs m) (seedVertexEquiv hs m) := by
  ext u w
  rcases lt_or_ge m 2 with hm | hm
  · have := (seedVertexEquiv hs m u).2
    simp only [InQuad] at this
    omega
  · rw [seedExchange_eq_vertexExchange, quadMatrix_eq_amalgamate hm, vertexExchange,
      Fin.sum_univ_two, Matrix.submatrix_apply, Matrix.add_apply]
    have h (f : Fin 2) := amalgamate_comp (seedVertexEquiv hs m).injective (SeedVertex.ofFace f)
      (innerArrows m) u w
    exact (congrArg₂ (· + ·) (h 0) (h 1)).symm

/-- There are triangulated surfaces of two triangles glued along one side. -/
theorem exists_quadrilateral : ∃ (side : Fin 2 → Fin 3 → Fin 5)
    (T : Surface.IdealTriangulation (Surface.IdealRealization side) (Fin 2) (Fin 5)),
    IsQuadrilateral T.side :=
  ⟨![![0, 1, 4], ![2, 3, 4]], ⟨_, inferInstance, by decide, by decide, .refl _⟩, by
    unfold IsQuadrilateral; decide⟩

end Published3.Links.Quadrilateral
