/-
The maps of instanton homology which belong to bordisms, as numbers with their laws.
-/
import Canon.InstantonFloer.Admissible.Operators
import Canon.Lemmas.InstantonFloer.Admissible.MapOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Shift
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Values of bordisms

A bordism belongs to a linear map between the tensor products of the instanton homologies of its
ends.  Its matrix is a number for each family of classes at the incoming ends and each family of
linear forms at the outgoing ones.  These numbers are determined up to a factor which is not zero.

The structure `Values` lists what the theorems on closed three-manifolds need of them.

## Main definitions

* `FurtherProofs.InstantonKnot.FloerSlice.HasDegree x p`,
  `FurtherProofs.InstantonKnot.FloerSlice.HasDualDegree ξ p`: degrees modulo two.
* `FurtherProofs.InstantonKnot.Bordism.IsCircleFunction`: functions with values in the circle
  which do not depend on the time far out.
* `FurtherProofs.InstantonKnot.Values`: the values and their laws.
-/

open scoped Manifold ContDiff
open Set Module Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

namespace FloerSlice

/-- The class `x i` has the degree `p i` modulo two. -/
def HasDegree (x : ∀ i, (N i).homology) (p : ι → ZMod 2) : Prop := ∀ i, x i ∈ (N i).part (p i)

/-- The linear form `ξ i` has the degree `p i` modulo two. -/
def HasDualDegree (ξ : ∀ i, Dual ℂ (N i).homology) (p : ι → ZMod 2) : Prop :=
  ∀ i, ∀ v ∈ (N i).part (p i + 1), ξ i v = 0

end FloerSlice

namespace Bordism

/-- The map `θ` to the circle is `f i` and `g k` on the slices of the ends from the time one on. -/
structure IsCircleFunction (X : Bordism N N') (θ : X.Space → ℂ) (f : ∀ i, (N i).Space → ℂ)
    (g : ∀ k, (N' k).Space → ℂ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ θ
  norm_eq_one (x : X.Space) : ‖θ x‖ = 1
  incoming (i : ι) (p : ℝ × (N i).Space) : p.1 < -1 → θ (X.incoming i p) = f i p.2
  outgoing (k : κ) (p : ℝ × (N' k).Space) : 1 < p.1 → θ (X.outgoing k p) = g k p.2

/-- The part of the bordism that belongs to an end. -/
def target (X : Bordism N N') : ι ⊕ κ → Set X.Space :=
  Sum.elim (fun i => (X.incoming i).target) fun k => (X.outgoing k).target

end Bordism

-- nothing uses the lemmas on equal constructors, which would repeat all laws
set_option genInjectivity false in
set_option genSizeOf false in
/-- The values of bordisms and their laws. -/
structure Values where
  /-- The value for classes at the incoming ends and linear forms at the outgoing ones. -/
  value : ∀ {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}, Bordism N N' →
    MultilinearMap ℂ (fun i => (N i).homology)
      (MultilinearMap ℂ (fun k => Dual ℂ (N' k).homology) ℂ)
  /-- The value of a cylinder is the pairing. -/
  value_cylinder : ∀ {N : FloerSlice} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N},
    X.IsCylinder → ∃ c : ℂ, c ≠ 0 ∧ ∀ x ξ, value X x ξ = c * ξ () (x ())
  /-- Isomorphic bordisms have the same values. -/
  value_isIsomorphism : ∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice}
    {N' : κ → FloerSlice} {X X' : Bordism N N'} {j U}, X.IsIsomorphism X' j U →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ξ, value X' x ξ = c * value X x ξ
  /-- The order of the ends changes the values by signs which depend on the degrees alone. -/
  value_reindex : ∀ {ι κ ι' κ' : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice}
    {N' : κ → FloerSlice} (X : Bordism N N') (e : ι' ≃ ι) (e' : κ' ≃ κ),
    ∃ σ : (ι → ZMod 2) → (κ → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧ ∀ x ξ p q,
      FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
        value (X.reindex e e') (fun i => x (e i)) (fun k => ξ (e' k)) = σ p q * value X x ξ
  /-- The value of a composite is a sum over bases of the homologies of the slices.  The signs
  depend on the degrees alone. -/
  value_composite : ∀ {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [Fintype η] [Fintype η'] [DecidableEq η] [DecidableEq η'] [IsEmpty η'] {N₁ : ι₁ → FloerSlice}
    {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice}
    {K' : η' → FloerSlice} {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
    {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)} {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}
    [Nonempty L.Space] [Nonempty R.Space] {left right c c'}, X.IsComposite L R left right c c' →
    ∃ σ : (ι₁ ⊕ ι₂ → ZMod 2) → (κ₁ ⊕ κ₂ → ZMod 2) → (η → ZMod 2) → (η' → ZMod 2) → ℂ,
      (∀ p q d d', σ p q d d' ≠ 0) ∧
      ∀ {β : η → Type} {β' : η' → Type} [∀ k, Fintype (β k)] [∀ k, Fintype (β' k)]
        (b : ∀ k, Basis (β k) ℂ (K k).homology) (b' : ∀ k, Basis (β' k) ℂ (K' k).homology)
        (d : ∀ k, β k → ZMod 2) (d' : ∀ k, β' k → ZMod 2),
        (∀ k i, b k i ∈ (K k).part (d k i)) → (∀ k i, b' k i ∈ (K' k).part (d' k i)) →
        ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
          value X x ξ = ∑ i : ∀ k, β k, ∑ i' : ∀ k, β' k,
            σ p q (fun k => d k (i k)) (fun k => d' k (i' k)) *
              value L (Sum.rec (fun k => x (.inl k)) fun k => b' k (i' k))
                (Sum.rec (fun k => ξ (.inl k)) fun k => (b k).coord (i k)) *
              value R (Sum.rec (fun k => x (.inr k)) fun k => b k (i k))
                (Sum.rec (fun k => ξ (.inr k)) fun k => (b' k).coord (i' k))
  /-- Surfaces may be moved through the bordism. -/
  value_mu : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'} {θ f g},
    X.IsCircleFunction θ f g → ∀ x ξ,
      ∑ i, value X (update x i ((N i).orientation.muOfMap (f i) (x i))) ξ =
        ∑ k, value X x (update ξ k (ξ k ∘ₗ (N' k).orientation.muOfMap (g k)))
  /-- A point may be moved from one end of a component to another. -/
  value_muPoint : ∀ {ι κ : Type} [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
    {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'} (x ξ),
    let a : ι ⊕ κ → ℂ := Sum.elim
      (fun i => value X (update x i ((N i).orientation.muPoint (x i))) ξ)
      fun k => value X x (update ξ k (ξ k ∘ₗ (N' k).orientation.muPoint))
    ∀ e e', ∀ y ∈ X.target e, ∀ y' ∈ X.target e', y' ∈ connectedComponent y → a e = a e'
  /-- The map of a bordism has a degree modulo two. -/
  exists_degree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → FloerSlice}
    {N' : κ → FloerSlice} (X : Bordism N N'), ∃ s : ZMod 2, ∀ x ξ p q,
      FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q → value X x ξ ≠ 0 →
        ∑ k, q k = ∑ i, p i + s
  /-- The degree belongs to the index of the linearised equation. -/
  degree_eq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} {s}, X.HasShift s → ∀ {x ξ p q}, FloerSlice.HasDegree x p →
      FloerSlice.HasDualDegree ξ q → value X x ξ ≠ 0 → ∑ k, q k = ∑ i, p i + s

end FurtherProofs.InstantonKnot
