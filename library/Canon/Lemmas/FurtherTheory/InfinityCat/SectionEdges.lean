import Canon.Lemmas.ChainFactorization.JoinFamiliesMaps
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.MappingVertices

/-!
# Morphisms of sections from cylinders

A cylinder over a map to the base between two sections in a full simplicial subset of the
sections is an edge of that subset.

## Main results

* `FurtherTheory.SectionEdges.exists_edge_of_cylinder`
* `FurtherTheory.SectionEdges.nonempty_edge_of_cylinder`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FurtherTheory.SectionEdges

variable {O T S : SSet.{u}}

/-- The vertex over `z` of a transposed map is the restriction of that map to the copy over `z`. -/
theorem curry_app_vertex {Z : SSet.{u}} (H : O ⊗ Z ⟶ T) (z : Z _⦋0⦌) :
    (MonoidalClosed.curry H).app _ z = homVertexEquiv O T (lift (𝟙 O) (SSet.const z) ≫ H) := by
  have e : ∀ π : O ⟶ T, homVertexEquiv O T π =
      yonedaEquiv (MonoidalClosed.curry (fst O Δ[0] ≫ π)) := fun π =>
    Functor.functorHom_ext fun _ _ => rfl
  rw [e]
  have h : fst O Δ[0] ≫ lift (𝟙 O) (SSet.const z) = O ◁ SSet.const (X := Δ[0]) z := by
    ext Δ x
    · rfl
    · rfl
  rw [← Category.assoc, h, MonoidalClosed.curry_natural_left, const_comp, yonedaEquiv_const]

/-- A cylinder over `π` between two selected sections is an edge between them, whose values are
those of the cylinder. -/
theorem exists_edge_of_cylinder (p : T ⟶ S) (π : O ⟶ S) (P : Set (((ihom O).obj T) _⦋0⦌))
    (H : O ⊗ Δ[1] ⟶ T) (hp : H ≫ p = fst O Δ[1] ≫ π)
    (x y : (fibre ((ihom O).map p) (homVertexEquiv O S π) ⊓ InfinityCat.fullSubcomplex _ P :
      ((ihom O).obj T).Subcomplex).toSSet _⦋0⦌)
    (hx : homVertexEquiv O T (ι₀ ≫ H) = x.1) (hy : homVertexEquiv O T (ι₁ ≫ H) = y.1) :
    ∃ e : Edge x y, ∀ s : O _⦋1⦌,
      ((ihom.ev O).app T).app _ (s, e.edge.1) = H.app _ (s, SSet.yonedaEquiv (𝟙 Δ[1])) := by
  let g : Δ[1] ⟶ (ihom O).obj T := MonoidalClosed.curry H
  have h₀ : g.app _ (stdSimplex.obj₀Equiv.symm 0) = x.1 := (curry_app_vertex H _).trans hx
  have h₁ : g.app _ (stdSimplex.obj₀Equiv.symm 1) = y.1 := (curry_app_vertex H _).trans hy
  have hle : Subcomplex.range g ≤
      fibre ((ihom O).map p) (homVertexEquiv O S π) ⊓ InfinityCat.fullSubcomplex _ P := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun v => ?_)
    · exact (MonoidalClosed.curry_natural_right _ _).symm.trans ((congrArg MonoidalClosed.curry
        (hp.trans (ChainFactorization.JoinFam.uncurry_const (T := Δ[1]) π).symm)).trans
          (MonoidalClosed.curry_uncurry _))
    · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i
      · exact h₀.symm ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2.2
      · exact h₁.symm ▸ (vertex_mem_fullSubcomplex_iff _).1 y.2.2
  let q : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 _)) (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
  refine ⟨(q.map (Subcomplex.lift g hle)).ofEq (Subtype.ext h₀) (Subtype.ext h₁), fun s => ?_⟩
  have h := congrArg (fun F : O ⊗ Δ[1] ⟶ T => F.app (op ⦋1⦌) (s, SSet.yonedaEquiv (𝟙 Δ[1])))
    (MonoidalClosed.whiskerLeft_curry_ihom_ev_app O _ H)
  exact h

/-- A cylinder over `π` between two selected sections is an edge between them. -/
theorem nonempty_edge_of_cylinder (p : T ⟶ S) (π : O ⟶ S) (P : Set (((ihom O).obj T) _⦋0⦌))
    (H : O ⊗ Δ[1] ⟶ T) (hp : H ≫ p = fst O Δ[1] ≫ π)
    (x y : (fibre ((ihom O).map p) (homVertexEquiv O S π) ⊓ InfinityCat.fullSubcomplex _ P :
      ((ihom O).obj T).Subcomplex).toSSet _⦋0⦌)
    (hx : homVertexEquiv O T (ι₀ ≫ H) = x.1) (hy : homVertexEquiv O T (ι₁ ≫ H) = y.1) :
    Nonempty (Edge x y) :=
  ⟨(exists_edge_of_cylinder p π P H hp x y hx hy).choose⟩

end FurtherTheory.SectionEdges
