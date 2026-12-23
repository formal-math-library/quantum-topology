/-
Signed numbers of solutions on bordisms and their laws.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Shift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Mathlib.Data.Matrix.Mul

/-!
# Numbers of bordisms

The numbers of solutions on a bordism are the matrix of a map between the tensor products of the
chains at its ends.  The signs depend on the order of the ends: a map of odd degree which acts on
one factor changes its sign with the degrees of the later factors.

The structure `Numbers` lists what the values of bordisms need of these matrices.

## Main definitions

* `FurtherProofs.InstantonKnot.factorSum T f`: the sum of the maps `T i`, which act on one factor
  each.
* `FurtherProofs.InstantonKnot.signedSum r d T f`: the same for maps of odd degree.
* `FurtherProofs.InstantonKnot.FloerSlice.matrix T`: the matrix of a map of the chains.
* `FurtherProofs.InstantonKnot.Numbers`: the matrices of bordisms and their laws.
-/

open scoped Manifold ContDiff
open Set Module Function InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Sums

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  (T : ∀ i, Matrix (S i) (S i) ℂ) (f : (∀ i, S i) → ℂ) (x : ∀ i, S i)

/-- The sum of the maps `T i`, which act on one factor each. -/
def factorSum : ℂ := ∑ i, ∑ s, T i (x i) s * f (update x i s)

/-- The number `(-1) ^ p`. -/
def degreeSign (p : ZMod 2) : ℂ := if p = 0 then 1 else -1

/-- The sum of the maps `T i` of odd degree, which act on one factor each.  The degrees are `d`, and
`r` is the order of the factors. -/
def signedSum (r : ι → ℕ) (d : ∀ i, S i → ZMod 2) : ℂ :=
  ∑ i, degreeSign (∑ j with r i < r j, d j (x j)) * ∑ s, T i (x i) s * f (update x i s)

end Sums

namespace FloerSlice

variable (N : FloerSlice)

/-- The generators of the chains. -/
abbrev Generator : Type := N.data.CriticalClass

instance : Finite N.Generator :=
  GaugeAnalysis.finite_criticalClass_of_isTransverseCurve N.data N.marked.isTransverseCurve

instance : Fintype N.Generator := .ofFinite _

instance : DecidableEq N.Generator := Classical.decEq _

/-- The matrix of a map of the chains. -/
def matrix (T : (N.Generator →₀ ℂ) →ₗ[ℂ] N.Generator →₀ ℂ) : Matrix N.Generator N.Generator ℂ :=
  fun s t => T (.single s 1) t

/-- The matrix of the differential. -/
def differential : Matrix N.Generator N.Generator ℂ := N.matrix N.orientation.differential

/-- The matrix of the operator of the surface dual to `θ`. -/
def surfaceMatrix (θ : N.Space → ℂ) : Matrix N.Generator N.Generator ℂ :=
  N.matrix <| N.orientation.capOperator fun s => IsDualClassValue N.data.metric
    (N.orientation.rep s).bundle N.marked.orientation (Manifold.angularForm (𝓡 3) θ)

/-- The matrix of the operator of a point. -/
def pointMatrix : Matrix N.Generator N.Generator ℂ :=
  N.matrix <| N.orientation.capOperator fun s => IsPointClassValue N.data.metric
    (N.orientation.rep s).bundle N.marked.orientation

end FloerSlice

section

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The degrees of the generators. -/
def degrees (x : ∀ i, (N i).Generator) (i : ι) : ZMod 2 := (N i).parity (x i)

/-- The matrices of the maps from the tensor product of the chains of `N` to that of `N'`. -/
abbrev Entries (N : ι → FloerSlice) (N' : κ → FloerSlice) : Type :=
  (∀ i, (N i).Generator) → (∀ k, (N' k).Generator) → ℂ

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (r : ι → ℕ) (r' : κ → ℕ)
  (c : Entries N N')

namespace Entries

/-- The map after the differential. -/
def differentialRight : Entries N N' := fun x y =>
  signedSum (fun i => (N i).differential) (fun x => c x y) x r fun i => (N i).parity

/-- The differential after the map. -/
def differentialLeft : Entries N N' := fun x y =>
  signedSum (fun k => (N' k).differential.transpose) (c x) y r' fun k => (N' k).parity

/-- The matrix is homotopic to zero, up to signs which depend on the degrees. -/
def IsNullHomotopic : Prop :=
  ∃ (h : Entries N N') (σ σ' : (ι → ZMod 2) → (κ → ZMod 2) → ℂ), ∀ x y,
    c x y = σ (degrees x) (degrees y) * differentialRight r h x y +
      σ' (degrees x) (degrees y) * differentialLeft r' h x y

end Entries

end

/-- The matrices of bordisms and their laws.  The incoming ends have the order `r`, the outgoing
ones the order `r'`. -/
structure Numbers where
  differential_mul_self (N : FloerSlice) : N.differential * N.differential = 0
  parity_of_differential_ne_zero {N : FloerSlice} {s t : N.Generator} :
    N.differential s t ≠ 0 → N.parity t = N.parity s + 1
  commute_surfaceMatrix {N : FloerSlice} {θ : N.Space → ℂ} :
    IsCircleMap θ → Commute N.differential (N.surfaceMatrix θ)
  parity_of_surfaceMatrix_ne_zero {N : FloerSlice} {θ : N.Space → ℂ} {s t : N.Generator} :
    IsCircleMap θ → N.surfaceMatrix θ s t ≠ 0 → N.parity t = N.parity s
  commute_pointMatrix (N : FloerSlice) : Commute N.differential N.pointMatrix
  parity_of_pointMatrix_ne_zero {N : FloerSlice} {s t : N.Generator} :
    N.pointMatrix s t ≠ 0 → N.parity t = N.parity s
  /-- The function `c` is the matrix of a bordism. -/
  IsMatrix : ∀ {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}, Bordism N N' →
    (ι → ℕ) → (κ → ℕ) → Entries N N' → Prop
  exists_isMatrix : ∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice}
    {N' : κ → FloerSlice} (X : Bordism N N') {r r'}, Injective r → Injective r' →
    ∃ c, IsMatrix X r r' c
  /-- The map of a bordism has a degree modulo two. -/
  exists_degree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → FloerSlice}
    {N' : κ → FloerSlice} {X : Bordism N N'} {r r' c}, IsMatrix X r r' c →
    ∃ s : ZMod 2, ∀ x y, c x y ≠ 0 → ∑ k, degrees y k = ∑ i, degrees x i + s
  degree_eq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} {r r' c s}, IsMatrix X r r' c → X.HasShift s →
    ∀ x y, c x y ≠ 0 → ∑ k, degrees y k = ∑ i, degrees x i + s
  /-- The map of a bordism is a chain map up to signs. -/
  differentialRight_eq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'} {r r' c}, IsMatrix X r r' c →
    ∃ σ : (ι → ZMod 2) → (κ → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧ ∀ x y,
      c.differentialRight r x y = σ (degrees x) (degrees y) * c.differentialLeft r' x y
  /-- It is determined up to homotopy and a factor, also for isomorphic bordisms. -/
  isNullHomotopic_sub : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : ι → FloerSlice} {N' : κ → FloerSlice} {X X' : Bordism N N'} {j U},
    X.IsIsomorphism X' j U → ∀ {r r'} {c c' : Entries N N'}, IsMatrix X r r' c →
    IsMatrix X' r r' c' → ∃ a : ℂ, a ≠ 0 ∧ Entries.IsNullHomotopic r r' (c' - a • c)
  /-- Another order of the ends changes the signs. -/
  exists_order : ∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} {r r' c}, IsMatrix X r r' c → ∀ {r₁ r₁'}, Injective r₁ → Injective r₁' →
    ∃ σ : (ι → ZMod 2) → (κ → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧
      IsMatrix X r₁ r₁' fun x y => σ (degrees x) (degrees y) * c x y
  isMatrix_reindex : ∀ {ι κ ι' κ' : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} {e : ι' ≃ ι} {e' : κ' ≃ κ} {r r' c},
    IsMatrix (X.reindex e e') (r ∘ e) (r' ∘ e') c →
      IsMatrix X r r' fun x y => c (fun i => x (e i)) fun k => y (e' k)
  /-- The map of a cylinder is homotopic to a multiple of the identity. -/
  isNullHomotopic_of_isCylinder : ∀ {N : FloerSlice}
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} {r r' c}, X.IsCylinder →
    IsMatrix X r r' c → ∃ a : ℂ, a ≠ 0 ∧ Entries.IsNullHomotopic r r' fun x y =>
      c x y - a * (1 : Matrix N.Generator N.Generator ℂ) (x ()) (y ())
  /-- The matrix of a composite is a product, if the ends which meet come last in the same order. -/
  exists_of_isComposite : ∀ {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Finite ι₁] [Finite ι₂] [Finite κ₁]
    [Finite κ₂] [Fintype η] [DecidableEq η] [IsEmpty η'] {N₁ : ι₁ → FloerSlice}
    {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice}
    {K' : η' → FloerSlice} {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
    {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)} {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}
    {left right c c'}, X.IsComposite L R left right c c' → Nonempty L.Space → Nonempty R.Space →
    ∀ {r r' r₁ r₁' r₂ r₂'},
    Injective r → Injective r' → Injective r₁ → Injective r₁' → Injective r₂ → Injective r₂' →
    (∀ k j, r₁' (.inl k) < r₁' (.inr j)) → (∀ i j, r₂ (.inl i) < r₂ (.inr j)) →
    (∀ j j', r₁' (.inr j) < r₁' (.inr j') → r₂ (.inr j) < r₂ (.inr j')) →
    ∀ {a b}, IsMatrix L r₁ r₁' a → IsMatrix R r₂ r₂' b →
    ∃ σ : (ι₁ ⊕ ι₂ → ZMod 2) → (κ₁ ⊕ κ₂ → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧
      IsMatrix X r r' fun x y => σ (degrees x) (degrees y) * ∑ s : ∀ j, (K j).Generator,
        a (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) s) *
          b (Sum.rec (fun i => x (.inr i)) s) (Sum.rec (fun k => y (.inr k)) isEmptyElim)
  /-- Surfaces may be moved through the bordism, up to homotopy. -/
  isNullHomotopic_surfaceMatrix : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'} {r r' c θ f g},
    IsMatrix X r r' c → X.IsCircleFunction θ f g → Entries.IsNullHomotopic r r' fun x y =>
      factorSum (fun i => (N i).surfaceMatrix (f i)) (fun x => c x y) x -
        factorSum (fun k => ((N' k).surfaceMatrix (g k)).transpose) (c x) y
  /-- Points may be moved from one end of a component to another, up to homotopy. -/
  isNullHomotopic_pointMatrix : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'} {r r' c},
    IsMatrix X r r' c →
    let a : ι ⊕ κ → Entries N N' := Sum.elim
      (fun i x y => ∑ s, (N i).pointMatrix (x i) s * c (update x i s) y)
      fun k x y => ∑ s, (N' k).pointMatrix s (y k) * c x (update y k s)
    ∀ e e', ∀ z ∈ X.target e, ∀ z' ∈ X.target e', z' ∈ connectedComponent z →
      Entries.IsNullHomotopic r r' (a e - a e')

end FurtherProofs.InstantonKnot
