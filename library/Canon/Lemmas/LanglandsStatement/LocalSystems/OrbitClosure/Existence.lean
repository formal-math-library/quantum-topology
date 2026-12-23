/-
The closure of the orbit of a framed family of local systems.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Action

/-!
# The closure of the orbit of a framed family

Let `T` be a framed family of local systems for a reductive group over a noetherian ring `R`. The
closure of its orbit in the stack of framed local systems over `R` is affine: it is given by an
equivariant framed family over a subalgebra of the functions on the group, with `T` as its value at
the unit element.

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_orbitClosure`
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

open LanglandsStatement.OrbitClosure

variable {k H R P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing P] [Algebra k P] {C : TwoChartCurve k} {F : C.CoordinateFields} {w : C.A →ₐ[k] k}
  {T : TwoChartTorsor H C R} {U : TwoChartTorsor H C P} {DU : U.Connection F}

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FiniteType k P]
  [IsNoetherianRing R]

/-- **The closure of the orbit of a framed family.** -/
theorem exists_orbitClosure (hF : F.IsDual) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (hU : IsSmoothCover DU) (DT : T.Connection F)
    (φ : T.FrameAt w) :
    ∃ (B : Subalgebra R (R ⊗[k] H)) (σ : B →ₐ[R] B ⊗[k] H) (N : TwoChartTorsor H C B)
      (DN : N.Connection F) (φN : N.FrameAt w)
      (e : Hom (((valueAtOne H R).restrictScalars k).comp (B.val.restrictScalars k)) N T),
      (∀ b, Algebra.TensorProduct.map B.val (AlgHom.id k H) (σ b) = orbitAction H R b) ∧
        IsEquivariant (σ.restrictScalars k) DN φN ∧ IsClosedFamily R DN φN DU ∧ e.Carries DN DT ∧
          e.CarriesFrame φN φ := by
  obtain ⟨T', D', φ', c, hc, hcφ⟩ := exists_isTwist DT φ
  obtain ⟨J, _, _, f, g, V, DV, a, v, -, -, hJ⟩ := hU _ T' D'
  obtain ⟨φV, hφa⟩ := a.exists_frame (w := w) (f.comp φ'.toAlgHom) fun x ↦
    congrArg f (φ'.apply_algebraMap x)
  let _ : Algebra R J := (f.toRingHom.comp (algebraMap R (R ⊗[k] H))).toAlgebra
  have : IsScalarTower k R J := .of_algebraMap_eq fun x ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k R _]
    exact (f.commutes x).symm
  let q : R ⊗[k] H →ₐ[R] J := { f with commutes' := fun _ ↦ rfl }
  obtain ⟨N, DN, φN, i, hi, hiφ, hN⟩ := exists_closure hF hμ (f := q) (a := a) (φ' := φ') (c := c)
    hc hJ hφa
  obtain ⟨σ, hσ⟩ := exists_action_closureRing (f := q) (a := a) (φ := φ') hJ hφa
    (ρ := orbitAction H R) (hcφ.isEquivariant hc)
  have := hN.finiteType hU
  have : IsNoetherianRing (closureRing q v φV) := Algebra.FiniteType.isNoetherianRing R _
  obtain ⟨t, ht⟩ := c.exists_factor (χ := (valueAtOne H R).restrictScalars k) (χ' := AlgHom.id k R)
    (AlgHom.ext fun x ↦ by simp [valueAtOne]) (Hom.id T)
  have h₁ : IsEquivariant (σ.restrictScalars k) DN φN :=
    .of_injective hF hμ Subtype.val_injective hi hiφ (ρ := (orbitAction H R).restrictScalars k)
      (AlgHom.ext fun b ↦ (hσ b).symm) (hcφ.isEquivariant hc)
  have h₂ : t.Carries D' DT := hc.of_comp ht ⟨AffineTorsor.Hom.isRestriction_one.2 fun _ ↦ rfl,
    AffineTorsor.Hom.isRestriction_one.2 fun _ ↦ rfl⟩
  exact ⟨closureRing q v φV, σ, N, DN, φN, t.comp i, hσ, h₁, hN, h₂.comp hi,
    (hcφ.carriesFrame_valueAtOne ht).comp hiφ⟩

end ClassicalLanglands.BunG.TwoChartTorsor
