/-
Finitely many cusps meet every orbit of lifted faces.
-/
import Canon.FareySet.IdealTriangulation

/-!
# Representatives of the lifted faces

An ideal triangulation of a surface has finitely many faces, so the faces of its lift to the
universal cover have representatives modulo deck transformations with finitely many vertices.

## Main results

* `FurtherTheory.exists_finite_representatives`: every lifted face has a translate whose vertices
  lie in a fixed finite set of cusps.
-/

namespace FurtherTheory

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- There is a finite set of cusps that contains the vertices of a translate of every lifted
face. -/
theorem exists_finite_representatives (T : IdealTriangulation G p cusp ι) :
    ∃ R : Set C, R.Finite ∧ ∀ v x y : C, IsCorner T.label v x y →
      ∃ g : G, g • v ∈ R ∧ g • x ∈ R ∧ g • y ∈ R := by
  obtain ⟨n, -, π, -, -, h3, h4, -⟩ := T.exists_surface
  choose v x y hc hπ using h3
  refine ⟨⋃ c, {v c, x c, y c}, Set.finite_iUnion fun c => Set.toFinite _, fun a b c h => ?_⟩
  obtain ⟨g, hg⟩ := (h4 a b c _ _ _ h (hc (π (a, b, c)))).mp (hπ _).symm
  simp only [Prod.smul_mk, Prod.mk.injEq] at hg
  refine ⟨g, ?_, ?_, ?_⟩ <;> refine Set.mem_iUnion.mpr ⟨π (a, b, c), ?_⟩
  · exact Or.inl hg.1
  · exact Or.inr (Or.inl hg.2.1)
  · exact Or.inr (Or.inr hg.2.2)

end FurtherTheory
