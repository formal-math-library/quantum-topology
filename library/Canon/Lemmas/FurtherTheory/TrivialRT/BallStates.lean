import Canon.Lemmas.FurtherTheory.DefectMap.MappingCylinder
import Canon.Lemmas.FurtherTheory.PointDefects.BallChange
import Canon.Lemmas.FurtherTheory.TrivialRT.InvariantStates

/-!
# States of balls as point defects

## Main results

* `DefectTQFT.PointDefect.exists_of_isPointBall`: in every theory with points that extends the
  theory without points, the balls around points of one label and sign have the states of a point
  defect.
-/

universe u

open CategoryTheory FurtherTheory FurtherTheory.PointDefects

noncomputable section

namespace DefectTQFT

open StratifiedComplex Ribbonisation

variable {k : Type u} [Field k]

/-- In a theory that extends the theory without points the balls around the points of a label have
the states of a point defect. -/
theorem PointDefect.exists_of_isPointBall {D : DefectData.{u + 1} 3}
    (h : DefectMap (eulerRTData k) D) {Z : DefectObj D ⥤ ModuleCat.{u} k} [Z.Braided]
    {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
      (h.functor ⋙ Z).obj X →ₗ[k] (EndColouring X.complex → k)}
    (hZ : IsEulerRTTheory (h.functor ⋙ Z) ι) {p : D.Label 0} {ε : ℤˣ}
    {S : DefectObj (eulerRTData k)}
    (hS : IsDefectSphere (eulerRTData k).adjacency (i := 0) S.complex)
    (hp : Class.mk (h.obj S).complex = D.adjacency 0 p ε) :
    ∃ x : PointDefect k, .mk S.complex = x.sphere ∧
      ∀ (T : DefectObj (eulerRTData k)) (B : DefectBordism (DefectObj.empty D) (h.obj T)),
        FurtherTheory.IsPointBall B p ε → ∀ hT μ, x.state T hT μ = ι T μ (stateOf Z B) := by
  obtain ⟨B, hB⟩ := exists_isPointBall (h.obj S) p ε hp
  have key {T : DefectObj (eulerRTData k)} {C : DefectBordism (DefectObj.empty D) (h.obj T)}
      (hC : FurtherTheory.IsPointBall C p ε) {W : DefectBordism S T} (hW : IsShell W) :
      ((h.functor ⋙ Z).map W.toHom).hom (stateOf Z B) = stateOf Z C := by
    obtain ⟨e, he⟩ := isShell_iff.1 hW
    have h' : B.toHom ≫ h.functor.map W.toHom = C.toHom := by
      rw [he, h.map_isoHom]
      exact toHom_comp_isoHom_of_isPointBall hB hC (e.mapLabel h.label)
    exact congrArg (fun f => (Functor.LaxMonoidal.ε Z ≫ f).hom (1 : k))
      ((Z.map_comp _ _).symm.trans (congrArg Z.map h'))
  obtain ⟨x, hx, hx'⟩ := PointDefect.exists_of_invariant hZ hS fun W => key hB
  refine ⟨x, hx, fun T C hC hT μ => ?_⟩
  obtain ⟨ψ, hψ, hψ'⟩ := x.exists_state_eq hZ
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hx.trans hT.symm)
  obtain ⟨W, hW, -⟩ := exists_isShell e
  obtain ⟨ν⟩ := FurtherTheory.EulerRT.nonempty_endFraming S
  have h₁ : ψ S hx = stateOf Z B := hZ.1 S ν ((hψ S hx ν).symm.trans (hx' ν))
  exact (hψ T hT μ).trans (congrArg (ι T μ) ((hψ' S T hx hT W hW).symm.trans
    ((congrArg _ h₁).trans (key hC hW))))

end DefectTQFT
