/-
Vertices of left fibrations and weak equivalences onto fibres.
-/
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.FibreClasses

/-!
# Vertices of a fibre up to equivalence

A weak equivalence onto a fibre of a left fibration reaches every vertex of the fibre, up to an
invertible edge.

## Main result

* `SSet.leftFibrations.exists_isInvertibleEdge`
-/

universe u

open CategoryTheory Limits Simplicial

namespace SSet.leftFibrations

variable {X B K : SSet.{u}} {q : X ⟶ B} {b : B _⦋0⦌} {x : X _⦋0⦌}

/-- Every vertex of a fibre is equivalent to the value of a weak equivalence onto the fibre. -/
theorem exists_isInvertibleEdge (hq : leftFibrations q) (hx : q.app _ x = b)
    {f : K ⟶ pullback q (const b : (Δ[0] : SSet.{u}) ⟶ B)} (hf : HigherCat.IsWeakEquivalence f) :
    ∃ (a : K _⦋0⦌) (e : Edge x ((f ≫ pullback.fst _ _).app _ a)),
      InfinityCat.IsInvertibleEdge e := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hq b
  let z : (Δ[0] : SSet.{u}) ⟶ pullback q (const b : (Δ[0] : SSet.{u}) ⟶ B) :=
    pullback.lift (const x) (𝟙 _) (by rw [const_comp, hx, Category.id_comp])
  obtain ⟨y, hy⟩ := hf.bijective_mapπ₀.2 (π₀.mk (yonedaEquiv z))
  obtain ⟨a, rfl⟩ := π₀.mk_surjective y
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ (hy.symm.trans (mapπ₀_mk _ _))
  have h : (pullback.fst q (const b : (Δ[0] : SSet.{u}) ⟶ B)).app _ (yonedaEquiv z) = x := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, yonedaEquiv_const]
  exact ⟨a, (e.map (pullback.fst _ _)).ofEq h rfl, InfinityCat.isInvertibleEdge_of_edge_eq
    (f := e.map (pullback.fst _ _)) rfl ((InfinityCat.isInvertibleEdge_of_kanComplex e).map _)⟩

end SSet.leftFibrations
