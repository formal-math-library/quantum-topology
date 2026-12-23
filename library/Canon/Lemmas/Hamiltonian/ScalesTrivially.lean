/-
Symplectic varieties on which the scaling is trivial.
-/
import Canon.Lemmas.Hamiltonian.TrivialScaling
import Canon.Lemmas.Supplements.Hamiltonian.SymplecticComposite
import Canon.Lemmas.Supplements.MooreTachikawa.CapVariety
import Canon.Lemmas.RingTheory.RegularLocal.Smooth

/-!
# Trivial scalings

On a symplectic variety without bracket, a finite set of points, `ℂ^×` may act trivially.  For such
varieties being isomorphic, a product or a composite does not involve the scalings.

## Main definitions

* `HamiltonianWitness.ScalesTrivially X`: the group `ℂ^×` acts trivially on `X`.
* `HamiltonianWitness.withTrivialScaling X`: the variety `X` with the trivial scaling.
-/

noncomputable section

open TensorProduct HamiltonianAlgebra
open FurtherTheorems.MooreTachikawa (Scaling trivialScaling trivialScaling_act)

namespace HamiltonianWitness

section

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}

/-- A Poisson algebra whose bracket vanishes. -/
theorem zeroBracket_eq (hb : ∀ a b, P.bracket a b = 0) : PoissonPlane.zeroBracket ℂ A = P := by
  obtain ⟨b, _, _, _⟩ := P
  obtain rfl : (PoissonPlane.zeroBracket ℂ A).bracket = b :=
    LinearMap.ext₂ fun x y ↦ (hb x y).symm
  rfl

/-- The trivial scaling of a variety whose bracket vanishes. -/
def trivialScalingOf (hb : ∀ a b, P.bracket a b = 0) : Scaling P :=
  zeroBracket_eq hb ▸ trivialScaling A

theorem trivialScalingOf_act (hb : ∀ a b, P.bracket a b = 0) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (x : A) : (trivialScalingOf hb).act t x = x := by
  obtain rfl := zeroBracket_eq hb
  exact trivialScaling_act t x

end

section

variable {ι : Type} {G : ι → ComplexAlgebraicGroup}

/-- The group `ℂ^×` acts trivially on the symplectic variety. -/
def ScalesTrivially (X : HamiltonianAlgebra G True) : Prop :=
  ∀ t x, (X.scaling ⟨⟩).act t x = x

/-- A symplectic variety without bracket and moment maps, with the trivial scaling. -/
def withTrivialScaling (X : HamiltonianAlgebra G) (hX : X.poisson.IsHolomorphicSymplecticVariety)
    (hb : ∀ a b, X.poisson.bracket a b = 0) (hm : ∀ i ξ, (X.action i).comoment ξ = 0) :
    HamiltonianAlgebra G True :=
  Supplements.MooreTachikawa.scaled X hX (s := trivialScalingOf hb)
    ⟨fun _ _ _ _ ↦ by rw [trivialScalingOf_act, trivialScalingOf_act], fun i _ ξ ↦ by
      rw [hm, map_zero, smul_zero]⟩

theorem scalesTrivially_withTrivialScaling {X : HamiltonianAlgebra G}
    {hX : X.poisson.IsHolomorphicSymplecticVariety} {hb : ∀ a b, X.poisson.bracket a b = 0}
    {hm : ∀ i ξ, (X.action i).comoment ξ = 0} :
    ScalesTrivially (withTrivialScaling X hX hb hm) :=
  trivialScalingOf_act hb

/-- Varieties with trivial scalings are isomorphic when they are so without the scalings. -/
theorem ScalesTrivially.isomorphic {X Y : HamiltonianAlgebra G True} (hX : ScalesTrivially X)
    (hY : ScalesTrivially Y) (h : X.underlying.Isomorphic Y.underlying) : X.Isomorphic Y := by
  obtain ⟨e, h₁, h₂, h₃⟩ := isomorphic_iff.1 h
  exact ⟨e, h₁, h₂, h₃, fun _ t a ↦ (congrArg e (hX t a)).trans (hY t (e a)).symm⟩

end

/-- The product of two identities is the identity. -/
theorem map_eq_self {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {f : A →ₐ[ℂ] A} {g : B →ₐ[ℂ] B} (hf : ∀ x, f x = x) (hg : ∀ y, g y = y) (z : A ⊗[ℂ] B) :
    Algebra.TensorProduct.map f g z = z := by
  rw [show f = AlgHom.id ℂ A from AlgHom.ext hf, show g = AlgHom.id ℂ B from AlgHom.ext hg,
    Algebra.TensorProduct.map_id, AlgHom.id_apply]

/-- The product of varieties with trivial scalings is known without the scalings. -/
theorem ScalesTrivially.isProduct {ι κ α : Type} {K : α → ComplexAlgebraicGroup} {p : ι → α}
    {q : κ → α} {X : HamiltonianAlgebra (fun i ↦ K (p i)) True}
    {Y : HamiltonianAlgebra (fun j ↦ K (q j)) True} {Z : HamiltonianAlgebra K True}
    (hX : ScalesTrivially X) (hY : ScalesTrivially Y) (hZ : ScalesTrivially Z)
    (h : IsProduct (K := K) (p := p) (q := q) X.underlying Y.underlying Z.underlying) :
    X.IsProduct Y Z := by
  obtain ⟨hpq, e, h₁, h₂, h₃, h₄, h₅, -⟩ := h
  refine ⟨hpq, e, h₁, h₂, h₃, h₄, h₅, fun h' t u ↦ (congrArg e ?_).trans (hZ t (e u)).symm⟩
  exact (DFunLike.congr_fun ((X.scaling h').prod_act (Y.scaling h') t) u).trans
    (map_eq_self (hX t) (hY t) u)

/-- The composite of varieties with trivial scalings is known without the scalings. -/
theorem ScalesTrivially.isSymplecticComposite {α β γ : Type} {A : α → ComplexAlgebraicGroup}
    {B : β → ComplexAlgebraicGroup} {C : γ → ComplexAlgebraicGroup}
    {X : HamiltonianAlgebra (Sum.elim A B) True} {Y : HamiltonianAlgebra (Sum.elim B C) True}
    {Z : HamiltonianAlgebra (Sum.elim A C) True} (hX : ScalesTrivially X) (hY : ScalesTrivially Y)
    (hZ : ScalesTrivially Z)
    (h : IsReducedComposite X.underlying Y.underlying Z.underlying) :
    X.IsSymplecticComposite Y Z := by
  obtain ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  exact ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun _ t z ↦ ⟨z, (map_eq_self (hX t) (hY t) z.1).symm,
    (hZ t (π z)).symm⟩⟩

end HamiltonianWitness

end
