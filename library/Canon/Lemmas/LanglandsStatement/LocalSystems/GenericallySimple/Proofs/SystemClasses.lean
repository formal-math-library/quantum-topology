/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AffineGroup.AdjointMatrix
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.Proofs.Components
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.LinkedBundles

/-!
# The classes of bundles with connection

Bundles with connection on a curve of genus at least two are joined by families over smooth domains
if their bundles are linked. Every bundle is linked to one from a cocharacter, and cocharacters that
differ by coroots give linked bundles. So there is at most one component for each class of
cocharacters modulo coroots.

## Main results

* `ClassicalLanglands.LocalSystemPoint.reflTransGen_isJoined_of_isLinked`: linked bundles give one
  component.
* `ClassicalLanglands.LocalSystemPoint.exists_line_reflTransGen`: **the components**.
-/

noncomputable section

open TensorProduct Module CategoryTheory AlgebraicGeometry MonoidalCategory Opposite
open HopfAlgebra (PointDerivation adjointCoact CellDatum)
open ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover specOver)

universe u

namespace ClassicalLanglands

namespace LocalSystemPoint

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

variable [IsAlgClosed k] [CharZero k] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] {C : TwoChartCover X.hom}
  {E : C.toTwoChartCurve.CoordinateFields}
  (hH : HopfAlgebra.IsReductive k H) (hE : E.IsDual)
  (hg : 2 ≤ finrank k (C.toTwoChartCurve.A ⧸
    (LinearMap.range C.toTwoChartCurve.i₀.toLinearMap ⊔
      LinearMap.range C.toTwoChartCurve.i₁.toLinearMap)))

include hH hE hg

/-- **The bundle of a bundle with connection is linked to one over the ground field.** -/
theorem exists_isLinked_torsor (σ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    {F : Type u} [Field F] [IsAlgClosed F] (e : σ.toBunPoint.algebra ≃+* F) :
    ∃ P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver k k),
      IsLinked Bun.toBase (bunOfPoint σ.toBunPoint) ⟨specOver k k, P⟩ := by
  obtain ⟨n, b, d, hb⟩ := HopfAlgebra.exists_adjoint_matrix k H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, P, c, -, -, -, h, -⟩ :=
    σ.exists_simple_member hH hg hE hb e
  have : Nontrivial (CommAlgCat.of k k) := inferInstanceAs (Nontrivial k)
  exact ⟨P, h.isLinked⟩

/-- **Bundles with connection whose bundles are linked are in one component**: they are joined by a
chain of families over smooth domains. -/
theorem reflTransGen_isJoined_of_isLinked
    (σ σ' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {F F' : Type u} [Field F]
    [IsAlgClosed F] (e : σ.toBunPoint.algebra ≃+* F) [Field F'] [IsAlgClosed F']
    (e' : σ'.toBunPoint.algebra ≃+* F')
    (h : IsLinked Bun.toBase (bunOfPoint σ.toBunPoint) (bunOfPoint σ'.toBunPoint)) :
    Relation.ReflTransGen (fun a b : LocalSystemPoint X _ ↦ IsField a.toBunPoint.algebra ∧
      IsField b.toBunPoint.algebra ∧ a.IsJoined b) σ σ' := by
  obtain ⟨n, b, d, hb⟩ := HopfAlgebra.exists_adjoint_matrix k H
  obtain ⟨τ₀, τ₁, τ₂, ⟨h₀, h₁, h₂⟩, j₀, j₁, j₂, j₃⟩ :=
    exists_isJoined_of_isLinked hH hg hE hb σ σ' e e' h
  have hk {τ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
      (h : τ.toBunPoint.algebra = CommAlgCat.of k k) : IsField τ.toBunPoint.algebra :=
    h ▸ Field.toIsField k
  have hσ : IsField σ.toBunPoint.algebra := e.toMulEquiv.isField (Field.toIsField F)
  have hσ' : IsField σ'.toBunPoint.algebra := e'.toMulEquiv.isField (Field.toIsField F')
  exact .head ⟨hσ, hk h₀, j₀⟩ (.head ⟨hk h₀, hk h₁, j₁⟩ (.head ⟨hk h₁, hk h₂, j₂⟩
    (.single ⟨hk h₂, hσ', j₃⟩)))

/-- **The components of the stack of bundles with connection**: each bundle with connection has a
class, which is a cocharacter, and those whose cocharacters differ by coroots are in one component.
The trivial bundle has the class zero. -/
theorem exists_line_reflTransGen {ι M : Type*} {Λ : Type u} [AddCommGroup Λ] [AddMonoid.FG Λ]
    [Module.Free ℤ Λ] [AddCommGroup M] (D : CellDatum k H ι Λ M) :
    ∃ L : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k ℤ)) (X ⊗ specOver k k),
      (∀ (σ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {F : Type u} [Field F]
        [IsAlgClosed F], (σ.toBunPoint.algebra ≃+* F) → ∃ y : Λ →+ ℤ,
          IsLinked Bun.toBase (bunOfPoint σ.toBunPoint) (cocharacterBundle D L y)) ∧
      (∀ (σ σ' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {F F' : Type u}
        [Field F] [IsAlgClosed F] [Field F'] [IsAlgClosed F'], (σ.toBunPoint.algebra ≃+* F) →
        (σ'.toBunPoint.algebra ≃+* F') → ∀ y y' : Λ →+ ℤ,
          IsLinked Bun.toBase (bunOfPoint σ.toBunPoint) (cocharacterBundle D L y) →
          IsLinked Bun.toBase (bunOfPoint σ'.toBunPoint) (cocharacterBundle D L y') →
          y'.toIntLinearMap - y.toIntLinearMap ∈ AddSubgroup.closure (Set.range D.P.coroot') →
          Relation.ReflTransGen (fun a b : LocalSystemPoint X _ ↦ IsField a.toBunPoint.algebra ∧
            IsField b.toBunPoint.algebra ∧ a.IsJoined b) σ σ') ∧
      IsLinked Bun.toBase (⟨specOver k k, SchemeTorsor.trivial _ _⟩ : Bun X (hopfGroup k H))
        (cocharacterBundle D L 0) := by
  obtain ⟨L, h₁, h₂, h₃⟩ := exists_line_isLinked X D hH
  refine ⟨L, fun σ F _ _ e ↦ ?_, fun σ σ' F F' _ _ _ _ e e' y y' h h' hy ↦ ?_, h₃.symm ?_⟩
  · obtain ⟨P, hP⟩ := σ.exists_isLinked_torsor hH hE hg e
    obtain ⟨y, hy⟩ := h₁ P
    exact ⟨y, hP.trans hy⟩
  · have := e'.toEquiv.nontrivial
    exact reflTransGen_isJoined_of_isLinked hH hE hg σ σ' e e' ((h.trans (h₂ y y' hy)).trans
      (h'.symm (inferInstanceAs (Nonempty (PrimeSpectrum σ'.toBunPoint.algebra)))))
  · exact inferInstanceAs (Nonempty (PrimeSpectrum k))

end LocalSystemPoint

end ClassicalLanglands
