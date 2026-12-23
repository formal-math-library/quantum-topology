import Canon.Lemmas.FurtherTheory.PointDefects.OrbifoldPoints
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.Existence

/-!
# Labels of points with the states of point defects

In a theory that extends the trivial theory without points, a label of points has the states of a
label of the trivial theory with points, to which it then corresponds.

* `DefectTQFT.HasStates`: a label of points has the states of one of the trivial theory.
* `DefectTQFT.HasStates.sameStates`: it corresponds to that label.
-/

universe u

open CategoryTheory DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.PointDefects

noncomputable section

namespace DefectTQFT

open Ribbonisation

variable {k : Type u} [Field k] {D : DefectData.{u + 1} 3} {h : DefectMap (eulerRTData k) D}
  {Z' : DefectObj D ⥤ ModuleCat.{u} k} [Z'.Braided]
  {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
    (h.functor ⋙ Z').obj X →ₗ[k] (EndColouring X.complex → k)}

/-- The points with the label `p` have the states of the label `x`. -/
structure HasStates (ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
    (h.functor ⋙ Z').obj X →ₗ[k] (EndColouring X.complex → k)) (p : D.Label 0)
    (x : SignedPointDefect k) : Prop where
  exists_sphere : ∀ s, ∃ S : PointSphere (eulerRTData k), .mk S.1.complex = (x.1 s).sphere ∧
    Class.mk (h.obj S.1).complex = D.adjacency 0 p s
  state_eq : ∀ s T (B : DefectBordism (DefectObj.empty D) (h.obj T)),
    FurtherTheory.IsPointBall B p s → ∀ hT μ, (x.1 s).state T hT μ = ι T μ (stateOf Z' B)

/-- A label with the states of one of the trivial theory corresponds to it. -/
theorem HasStates.sameStates {p : D.Label 0} {x : SignedPointDefect k} (H : HasStates ι p x)
    (hι : IsEulerRTTheory (h.functor ⋙ Z') ι)
    {Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k} [Z.Braided]
    {e : (addPoints k).functor ⋙ Z ≅ h.functor ⋙ Z'}
    (he : ∀ (x : SignedPointDefect k) (ε : ℤˣ) (S : DefectObj (eulerRTData k))
      (B : DefectBordism (DefectObj.empty (trivialRTData k)) ((addPoints k).obj S)),
      FurtherTheory.IsPointBall B x ε → ∀ hS μ,
        ι S μ ((e.hom.app S).hom (stateOf Z B)) = (x.1 ε).state S hS μ) :
    SameStates e x p := by
  obtain ⟨S, hS, hp⟩ := H.exists_sphere 1
  refine ⟨⟨S, 1, congrArg pointedClass hS, hp⟩, fun s T B₁ B₂ hB₁ hB₂ => ?_⟩
  obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming T
  have hT := class_mk_eq_sphere (class_mk_eq_of_isPointBall hB₁)
  exact hι.1 T μ ((he x s T B₁ hB₁ hT μ).trans (H.state_eq s T B₂ hB₂ hT μ))

end DefectTQFT
