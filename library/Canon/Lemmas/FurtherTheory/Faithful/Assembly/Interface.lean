/-
What the asymptotic faithfulness of the quantum SU(n) representations needs of the Verlinde
bundle and of Hitchin's connection.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.QuantumRep.SUn.HitchinFlatness

/-!
# The Verlinde bundle in families

Three properties of the Verlinde bundle `V_k` of a prequantised moduli space and of the operators
of a connection in it, from which the flat sections of its projectivisation are built:

* `FurtherTheory.Faithful.HasSmoothFrames`: along a smooth two-parameter family of markings the
  fibres have smooth frames;
* `FurtherTheory.Faithful.IsProjectivelyFlat`: the two covariant derivatives of a smooth family
  of holomorphic sections commute up to a scalar;
* `FurtherTheory.Faithful.IsRigid`: first order operators that are symmetric under the twists and
  keep sections holomorphic are scalars.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) (k : ℕ+)

/-- The Verlinde bundle of level `k` has smooth frames: along a smooth two-parameter family of
markings there are, near every parameter, finitely many families of holomorphic sections, smooth
in the parameters and in the point together, that form a basis of the fibre. -/
def HasSmoothFrames : Prop :=
  ∀ (Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hΓ : IsSmoothMarkingFamily Γ) (z₀ : ℝ × ℝ),
    ∃ (N : ℕ) (e : Fin N → ℝ × ℝ → IrrTotal Q → ℂ),
      (∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        fun q : (ℝ × ℝ) × IrrTotal Q => e i q.1 q.2) ∧
      (∀ i z, e i z ∈ Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2)) ∧
      (∀ i z v, HasContinuousExtension (fun p : IrrTotal Q => p.1)
        fun p => fderiv ℝ (fun z' => e i z' p) z v) ∧
      ∀ᶠ z in 𝓝 z₀, LinearIndependent ℂ (fun i => e i z) ∧
        Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2) ≤
          Submodule.span ℂ (Set.range fun i => e i z)

/-- The connection `∇̂ᵗ - u` is projectively flat: on every smooth two-parameter family of
holomorphic sections, over a smooth family of markings, the commutator of the covariant
derivatives in the two parameters is a scalar at every parameter. -/
def IsProjectivelyFlat (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)) : Prop :=
  ∀ (Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hΓ : IsSmoothMarkingFamily Γ)
    (S : ℝ → ℝ → IrrTotal Q → ℂ),
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      (fun q : (ℝ × ℝ) × IrrTotal Q => S q.1.1 q.1.2 q.2) →
    (∀ σ τ, S σ τ ∈ Q.verlindeFibre k (Γ σ τ) ((hΓ.1 σ).1 τ)) →
    ∀ σ τ : ℝ, ∃ r : ℂ, ∀ p,
      covDerivAlong markingVelocity u (fun σ' => Γ σ' τ)
          (fun σ' => covDerivAlong markingVelocity u (Γ σ') (S σ') τ) σ p -
        covDerivAlong markingVelocity u (Γ σ)
          (fun τ' => covDerivAlong markingVelocity u (fun σ' => Γ σ' τ') (fun σ' => S σ' τ') σ)
          τ p = r * S σ τ p

/-- The moduli space is rigid at level `k`: a linear operator that keeps sections holomorphic on
open sets, maps the global ones to such, has order at most one and commutes with the lifts of the
twists acts on the global holomorphic sections as a scalar. -/
def IsRigid : Prop :=
  ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (D : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)),
    (∀ s ∈ Q.verlindeFibre k h hh, D s ∈ Q.verlindeFibre k h hh) →
    (∀ U, IsOpen U → ∀ s ∈ holomorphicOn Q k h hh U, D s ∈ holomorphicOn Q k h hh U) →
    (∀ (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
      ∀ s ∈ Q.smoothSections k, D (s ∘ Ψ.restrict) = D s ∘ Ψ.restrict) →
    (∀ s ∈ Q.smoothSections k, ∀ f : irreducibleModuli g n d → ℝ, Q.IsSmoothFunction f →
      ∀ (p : IrrTotal Q) (X : EuclideanSpace ℝ (Fin (moduliDim g n))), f (Q.projIrr p) = 0 →
        (∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) →
          D (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p = 0) →
    ∃ a : ℂ, ∀ s ∈ Q.verlindeFibre k h hh, D s = a • s

end FurtherTheory.Faithful

end
