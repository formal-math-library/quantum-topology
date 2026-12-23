import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Orbit

/-!
# Frames over smooth covers

The frames of a family of torsors at a point of the curve form a torsor over the parameters.  So the
family has a frame after a smooth and faithfully flat change of the parameters.

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_frameCover`
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

open LanglandsStatement.OrbitClosure

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [CommRing R] [Algebra k R] {C : TwoChartCurve k}

/-- **Frames exist over a smooth cover** of the parameters. -/
theorem exists_frameCover (T : TwoChartTorsor H C R) (w : C.A →ₐ[k] k) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (f : R →ₐ[k] R')
      (T' : TwoChartTorsor H C R'), f.toRingHom.Smooth ∧ f.toRingHom.FaithfullyFlat ∧
        Nonempty (Hom f T T') ∧ Nonempty (T'.FrameAt w) := by
  let := (valueAt R w).toRingHom.toAlgebra
  have : IsScalarTower k (R ⊗[k] C.A) R := .of_algebraMap_eq fun c => ((valueAt R w).commutes _).symm
  have := T.P.isTorsor.smooth
  have := T.P.isTorsor.faithfullyFlat
  let f : R →ₐ[k] R ⊗[R ⊗[k] C.A] T.P.A := IsScalarTower.toAlgHom k R _
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom f
  obtain ⟨φ, -⟩ := h.exists_frame (w := w) ((Algebra.TensorProduct.includeRight :
    T.P.A →ₐ[R ⊗[k] C.A] R ⊗[R ⊗[k] C.A] T.P.A).restrictScalars k) fun x => by
      exact (Algebra.TensorProduct.algebraMap_apply' x).symm
  exact ⟨_, inferInstance, inferInstance, f, T', RingHom.smooth_algebraMap.2 inferInstance,
    RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance, ⟨h⟩, ⟨φ⟩⟩

end ClassicalLanglands.BunG.TwoChartTorsor
