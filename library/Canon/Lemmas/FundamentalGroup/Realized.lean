import Canon.AlgebraicTopology.FundamentalGroupoid.Realized

/-!
# Realised homomorphisms and induced homomorphisms

A map realises a homomorphism of fundamental groups exactly when it induces it after a change of
the base point: `FundamentalGroup.isRealizedBy_iff`.
-/

open CategoryTheory

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- **Realised means induced.**  The map `f` realises `φ : π₁(X, x) → π₁(Y, y)` if and only if `φ`
is the homomorphism `π₁(X, x) → π₁(Y, f x)` that `f` induces, followed by the isomorphism
`π₁(Y, f x) ≃ π₁(Y, y)` of some path. -/
theorem isRealizedBy_iff (φ : FundamentalGroup X x →* FundamentalGroup Y y) (f : C(X, Y)) :
    IsRealizedBy φ f ↔ ∃ γ : Path (f x) y,
      φ = (fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp (map f x) := by
  refine exists_congr fun γ => ?_
  have h (α : Path x x) :
      (fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp (map f x) (fromPath ⟦α⟧) =
        fromPath ⟦(γ.symm.trans (α.map f.continuous)).trans γ⟧ :=
    (Category.assoc (W := FundamentalGroupoid.mk y) (X := .mk (f x)) (Y := .mk (f x)) (Z := .mk y)
      ⟦γ.symm⟧ ⟦α.map f.continuous⟧ ⟦γ⟧).symm
  refine ⟨fun hφ => MonoidHom.ext fun a => ?_, fun hφ α => hφ ▸ h α⟩
  obtain ⟨α, rfl⟩ := Quotient.exists_rep a
  exact (hφ α).trans (h α).symm

end FundamentalGroup
