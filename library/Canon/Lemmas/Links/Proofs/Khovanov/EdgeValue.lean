import Canon.Khovanov.CubeOfModules
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.KhovanovR3.EdgeTransfer

/-!
# The maps of the cube of modules and the edge values of a cube of circles

`KhovanovR3.edgeValue` gives the coefficient of an edge of any cube of circles, between two
labellings of the circles at its ends, for any structure constants of a product and a coproduct.
`KhovanovB.cubeOfModules` is the linear map along an edge of the cube of resolutions of a link
diagram. On the circles of the resolutions, and for the structure constants of the algebra
`ℚ[x]/(x²)`, the edge values are the matrix entries of this map.

This holds for every edge that merges two circles or splits one, so for every edge of the cube of a
planar diagram, and for no other edge.

## Main definitions

* `Published.Links.CubeEdge.edgeMatrix`: the edge values of an edge of the cube of a diagram.

## Main results

* `Published.Links.CubeEdge.cubeOfModules_eq`: the agreement for planar diagrams.
* `Published.Links.CubeEdge.cubeOfModules_eq_iff`: the edges for which the two agree.
-/

namespace Published.Links.CubeEdge

open Diagram KhovanovB

variable {D : PD} {J : D.State} {c : D.Crossing}

/-- The values `KhovanovR3.edgeValue` for the edge of the cube of resolutions of the diagram `D`
that starts at the vertex `J` and changes the crossing `c`, as a matrix indexed by the labellings
of the circles at its two ends. The two arcs at the crossing pass through its darts `0` and `2`. -/
def edgeMatrix (D : PD) (J : D.State) (c : D.Crossing) :
    Matrix (D.Circle J → Bool) (D.Circle (Function.update J c true) → Bool) ℚ :=
  Matrix.of (KhovanovR3.edgeValue (D.circleOf J) (D.circleOf (Function.update J c true))
    (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) (fun a b e => (mulCoeff a b e : ℚ))
    fun a b e => (comulCoeff a b e : ℚ))

/-- The entries of the matrix of edge values, in terms of the circles through the two arcs at the
crossing. -/
theorem edgeMatrix_apply (ℓ : D.Circle J → Bool)
    (ℓ' : D.Circle (Function.update J c true) → Bool) :
    edgeMatrix D J c ℓ ℓ' =
      if ∀ z : D.Edge, D.circleOf J z ≠ D.dartCircle J (c, 0) →
          D.circleOf J z ≠ D.dartCircle J (c, 2) →
          ℓ' (D.circleOf (Function.update J c true) z) = ℓ (D.circleOf J z) then
        (if D.dartCircle J (c, 0) = D.dartCircle J (c, 2) then
          (comulCoeff (ℓ (D.dartCircle J (c, 0)))
            (ℓ' (D.dartCircle (Function.update J c true) (c, 0)))
            (ℓ' (D.dartCircle (Function.update J c true) (c, 2))) : ℚ)
        else (mulCoeff (ℓ (D.dartCircle J (c, 0))) (ℓ (D.dartCircle J (c, 2)))
            (ℓ' (D.dartCircle (Function.update J c true) (c, 0))) : ℚ))
      else 0 :=
  rfl

/-- The entries of the matrix of `KhovanovB.cubeOfModules` on an edge of the cube. -/
theorem edgeIncidence_apply (hc : J c = false) (ℓ : D.Circle J → Bool)
    (ℓ' : D.Circle (Function.update J c true) → Bool) :
    edgeIncidence mulCoeff comulCoeff D c ⟨J, ℓ⟩ ⟨Function.update J c true, ℓ'⟩ =
      if ∀ z : D.Edge, D.circleOf J z ≠ D.dartCircle J (c, 0) →
          D.circleOf J z ≠ D.dartCircle J (c, 2) →
          ℓ' (D.circleOf (Function.update J c true) z) = ℓ (D.circleOf J z) then
        (if D.dartCircle J (c, 0) ≠ D.dartCircle J (c, 2) ∧
            D.dartCircle (Function.update J c true) (c, 0) =
              D.dartCircle (Function.update J c true) (c, 2) then
          mulCoeff (ℓ (D.dartCircle J (c, 0))) (ℓ (D.dartCircle J (c, 2)))
            (ℓ' (D.dartCircle (Function.update J c true) (c, 0)))
        else if D.dartCircle J (c, 0) = D.dartCircle J (c, 2) ∧
            D.dartCircle (Function.update J c true) (c, 0) ≠
              D.dartCircle (Function.update J c true) (c, 2) then
          comulCoeff (ℓ (D.dartCircle J (c, 0)))
            (ℓ' (D.dartCircle (Function.update J c true) (c, 0)))
            (ℓ' (D.dartCircle (Function.update J c true) (c, 2)))
        else 0)
      else 0 := by
  refine if_congr ?_ rfl rfl
  refine Iff.trans ?_ (forall_edge_label_iff (⟨J, ℓ⟩ : EnhancedState D)
    ⟨Function.update J c true, ℓ'⟩ _ _).symm
  refine ⟨fun h => ⟨h.2.2.1, fun l _ _ => h.2.2.2 l⟩, fun h => ⟨hc, rfl, h.1, fun l => h.2 l ?_ ?_⟩⟩
  · exact (D.dartCircle_ne_loopCircle J _ l).symm
  · exact (D.dartCircle_ne_loopCircle J _ l).symm

/-- **The edges on which the two agree.** Along an edge of the cube of resolutions of a diagram the
linear map `KhovanovB.cubeOfModules` has the values `KhovanovR3.edgeValue` as its matrix exactly
when the edge merges two circles or splits one: the two arcs at the crossing lie on one circle at
the start of the edge if and only if they lie on two circles at its end. -/
theorem cubeOfModules_eq_iff (hc : J c = false) :
    cubeOfModules D J c = Matrix.vecMulLinear (edgeMatrix D J c) ↔
      (D.dartCircle J (c, 0) = D.dartCircle J (c, 2) ↔
        D.dartCircle (Function.update J c true) (c, 0) ≠
          D.dartCircle (Function.update J c true) (c, 2)) := by
  constructor
  · intro h
    have key : ∀ b : Bool, ((edgeIncidence mulCoeff comulCoeff D c ⟨J, fun _ => b⟩
        ⟨Function.update J c true, fun _ => b⟩ : ℤ) : ℚ) =
          edgeMatrix D J c (fun _ => b) fun _ => b := fun b => by
      have h1 := congrFun (LinearMap.congr_fun h (Pi.single (fun _ => b) 1)) fun _ => b
      simpa [cubeOfModules] using h1
    by_cases h1 : D.dartCircle J (c, 0) = D.dartCircle J (c, 2) <;>
      by_cases h2 : D.dartCircle (Function.update J c true) (c, 0) =
        D.dartCircle (Function.update J c true) (c, 2)
    · have h3 := key true
      rw [edgeIncidence_apply hc, edgeMatrix_apply] at h3
      simp [h1, h2, comulCoeff] at h3
    · exact iff_of_true h1 h2
    · exact iff_of_false h1 (not_not.2 h2)
    · have h3 := key false
      rw [edgeIncidence_apply hc, edgeMatrix_apply] at h3
      simp [h1, h2, mulCoeff] at h3
  · intro h
    refine congrArg Matrix.vecMulLinear (Matrix.ext fun ℓ ℓ' => ?_)
    refine (congrArg (Int.cast (R := ℚ)) (edgeIncidence_apply hc ℓ ℓ')).trans ?_
    rw [edgeMatrix_apply]
    by_cases h1 : D.dartCircle J (c, 0) = D.dartCircle J (c, 2)
    · simp [h1, h.1 h1]
    · simp [h1, not_not.1 (fun h2 => h1 (h.2 h2))]

/-- **The cube of modules of a planar diagram.** Along every edge of the cube of resolutions of a
planar diagram the linear map `KhovanovB.cubeOfModules` has the values `KhovanovR3.edgeValue` as
its matrix. -/
theorem cubeOfModules_eq (hD : D.IsPlanar) (hc : J c = false) :
    cubeOfModules D J c = Matrix.vecMulLinear (edgeMatrix D J c) := by
  refine (cubeOfModules_eq_iff hc).2 ?_
  rcases hD.circleOf_merge_or_split J c hc with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact iff_of_false h1 (not_not.2 h2)
  · exact iff_of_true h1 h2

end Published.Links.CubeEdge
