/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.LineMap

/-!
# Frames over a product of tori

A product `T₁ × T₂` of tori times a representation `W` is openly embedded in `B × V`, for a space `B` with
a twisting and a representation `V`, so that the translations of `T₁` act on `V` by linear maps.  Frames
of the twisting over it, moved by the group as by one representation on the fibre, differ from those
over `1 × T₂` by theta functions.

## Main definitions

* `KTheory.TorusPair`: the product of the tori, with its chart `KTheory.torusChart`.
* `KTheory.CompactOperatorBundle.TorusFrames`: the embedding with its frames.
-/

noncomputable section

open Topology

namespace KTheory

variable (K κ : Type) [Group K] [TopologicalSpace K] [Fintype κ]

/-- A product of two tori with trivial action. -/
abbrev TorusPair : Type :=
  WithTrivialAction K ((κ → Circle) × (κ → Circle))

/-- The directions of this product. -/
abbrev TorusPlane : Type :=
  WithTrivialAction K ((κ → ℝ) × (κ → ℝ))

omit [TopologicalSpace K] [Fintype κ] in
instance : CompactSpace (TorusPair K κ) :=
  inferInstanceAs (CompactSpace ((κ → Circle) × (κ → Circle)))

/-- The point of the tori with given coordinates, of period one. -/
def torusPoint (a b : κ → ℝ) : TorusPair K κ :=
  WithTrivialAction.mk (fun i => Circle.exp (2 * Real.pi * a i),
    fun i => Circle.exp (2 * Real.pi * b i))

/-- The squares around the unit, for a function `r` with values between `-π` and `π`. -/
def torusChart {r : ℝ → ℝ} (hr : Continuous r) :
    EquivariantMap K (TorusPlane K κ) (TorusPair K κ) :=
  ⟨⟨fun v => WithTrivialAction.mk
      (fun i => Circle.exp (r (v.out.1 i)), fun i => Circle.exp (r (v.out.2 i))),
    show Continuous fun v : (κ → ℝ) × (κ → ℝ) =>
      ((fun i => Circle.exp (r (v.1 i)), fun i => Circle.exp (r (v.2 i))) :
        (κ → Circle) × (κ → Circle)) by fun_prop⟩, fun _ _ => rfl⟩

namespace CompactOperatorBundle

variable {K B H P : Type} [TopologicalSpace B] [Group K] [TopologicalSpace K] [MulAction K B]
  [ContinuousSMul K B] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction K P] (τ : CompactOperatorBundle K B H P)
  (κ W V : Type) [Fintype κ] [AddCommGroup W] [TopologicalSpace W] [MulAction K W]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction K V]

/-- **Frames over a product of tori** times `W` that is openly embedded in `B × V`. -/
structure TorusFrames where
  /-- The embedding. -/
  J : EquivariantMap K (TorusPair K κ × W) (B × V)
  /-- It is open. -/
  isOpenEmbedding : IsOpenEmbedding J.1
  /-- The translations of the first torus on `V`. -/
  ρ : (κ → Circle) →* (V →L[ℝ] V)
  /-- They are continuous. -/
  continuous_rho : Continuous fun q : (κ → Circle) × V => ρ q.1 q.2
  /-- They commute with the group. -/
  rho_smul : ∀ s (k : K) (v : V), ρ s (k • v) = k • ρ s v
  /-- They translate the embedding. -/
  map_mul : ∀ s x₁ x₂ w, J.1 (WithTrivialAction.mk (s * x₁, x₂), w) =
    ((J.1 (WithTrivialAction.mk (x₁, x₂), w)).1, ρ s (J.1 (WithTrivialAction.mk (x₁, x₂), w)).2)
  /-- The frames. -/
  F : TorusPair K κ × W → P
  /-- They are continuous. -/
  continuous_frame : Continuous F
  /-- They lie over the embedding. -/
  proj_frame : ∀ q, τ.proj (F q) = (J.1 q).1
  /-- The representation on the fibre. -/
  π : K → unitary (H →L[ℂ] H)
  /-- It moves the frames. -/
  smul_frame : ∀ k q, k • F q = τ.act (F (k • q)) (π k)
  /-- The type of the theta functions. -/
  M : Matrix κ κ ℤ
  /-- The theta functions. -/
  θ : (κ → ℝ) → (κ → ℝ) → unitary (H →L[ℂ] H)
  /-- They are continuous. -/
  continuous_theta : ∀ v, Continuous fun q : (κ → ℝ) × (κ → ℝ) => (θ q.1 q.2 : H →L[ℂ] H) v
  /-- They compare the frames with those over the second torus. -/
  frame_eq : ∀ a b, F (torusPoint K κ a b, 0) = τ.act (F (torusPoint K κ 0 b, 0)) (θ a b)
  /-- They are of type `M`. -/
  theta_add : ∀ a b (m m' : κ → ℤ),
    (θ (a + fun i => (m i : ℝ)) (b + fun i => (m' i : ℝ)) : H →L[ℂ] H) =
      (Circle.exp (2 * Real.pi * ∑ i, ∑ j, a i * M i j * m' j) : ℂ) • (θ a b : H →L[ℂ] H)

end CompactOperatorBundle

end KTheory
