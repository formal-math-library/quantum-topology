/-
The labels of the points of a foam with a ribbon graph exist.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.PointLabel
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.UnitFilling

/-!
# The labels of the points of a foam with a ribbon graph

A ribbon graph of bimodules with crossings may lie along some of the lines dual to a triangulation
of a bordism.  The label of its coupon at the point of a tetrahedron is a morphism between the
products of the colours of the lines there, those that have one, and so this point has a label.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_coupon_eq`: the colours at a coupon.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isPointLabel`: the label of a point.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Coupon

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S S' : DecoratedSurface V} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {G : CobordismGraph W}
  {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {x : t.toTriangulation.Simplex 2 → Option V}

/-- **The colours at a coupon** along the dual of a triangulation are those of the lines there. -/
theorem exists_coupon_eq (hG : IsAlongDual t G line point)
    (hx : ∀ ρ, x (line ρ) = some (G.diagram.colouring.ribbon ρ))
    (hx' : ∀ F ∉ range line, x F = none) (s : t.toTriangulation.Simplex 3) :
    ∃ f : tensorList ((legFaces (t.sign s) false).filterMap fun i => x (s.face i)) ⟶
        tensorList ((legFaces (t.sign s) true).filterMap fun i => x (s.face i)),
      Arrow.mk (G.diagram.colouring.coupon (point.symm s)) = Arrow.mk f := by
  obtain ⟨φ, r, -, -, -, hl, -⟩ := hG
  obtain ⟨c, rfl⟩ := point.surjective s
  rw [point.symm_apply_apply]
  have key : ∀ top, G.diagram.graph.baseColour G.diagram.colouring.ribbon c top = tensorList
      ((legFaces (t.sign (point c)) top).filterMap fun i => x ((point c).face i)) := fun top => by
    have h1 := congrArg (List.filterMap x) (hl c top).1
    rw [List.filterMap_map, List.filterMap_filter, List.filterMap_map] at h1
    refine congrArg tensorList (Eq.trans ?_ (h1.trans (List.filterMap_congr fun i _ => ?_)))
    · rw [← List.filterMap_eq_map]
      refine List.filterMap_congr fun b hb => ?_
      exact (congrArg some (if_pos ((hl c top).2 b hb))).trans (hx b.1).symm
    · by_cases h : (point c).face i ∈ range line
      · exact if_pos (decide_eq_true h)
      · exact (if_neg (by simpa using h)).trans (hx' _ h).symm
  exact ⟨_, ((Arrow.mk_eq_mk_iff _ _).2 ⟨(key false).symm, (key true).symm, rfl⟩).symm⟩

end Coupon

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (CrossingObject.forget D).LaxMonoidal}

/-- **The point of every tetrahedron has a label**, for any colours `x` of the strands at its faces
and any coupon `f` that fits. -/
theorem exists_isPointLabel (hL : D.IsCanonicalStructure θ' L) (ε : ℤˣ)
    (x : Fin 4 → Option D.CrossingObject)
    (f : tensorList ((legFaces ε false).filterMap x) ⟶ tensorList ((legFaces ε true).filterMap x)) :
    ∃ a : tensorList ((legFaces ε false).map fun i => lineWith (x i)) ⟶
        tensorList ((legFaces ε true).map fun i => lineWith (x i)),
      IsPointLabel L ε x (Arrow.mk f) (Arrow.mk a) := by
  obtain ⟨_, hf⟩ := exists_isUnitFilling ε x f
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨f₀, -, hf⟩ := hf
    obtain ⟨a, ha, -⟩ := (existsUnique_isPointLabel hL x).1 f₀
    obtain ⟨-, -, a₀, -, -, rfl, -⟩ := id ha
    exact ⟨a₀, hf ▸ ha⟩
  · obtain ⟨f₀, -, hf⟩ := hf
    obtain ⟨a, ha, -⟩ := (existsUnique_isPointLabel hL x).2 f₀
    obtain ⟨-, -, a₀, -, -, rfl, -⟩ := id ha
    exact ⟨a₀, hf ▸ ha⟩

end FurtherTheorems.GeneralisedOrbifolds

end
