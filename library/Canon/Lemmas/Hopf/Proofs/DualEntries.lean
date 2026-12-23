import Canon.Bridge.Proofs.Hopf.PieceEntries
import Canon.Lemmas.Hopf.CoendForm

/-!
# Matrix representations of the duals of modules

Let `X` be a finite-dimensional module of a Hopf algebra with bijective antipode, and `X∨` the dual
with evaluation `X ⊗ X∨ → k`.  The matrix coefficients of `X` are the numbers `Hopf.dualCoeff` of
the matrix representation of `X∨`, and every matrix representation arises in this way.

## Main results

* `Hopf.matrixCoeff_tmul_eq_dualCoeff`: the matrix coefficients of `X` in terms of `X∨`.
* `Hopf.exists_toMatrixRep_leftDual_eq`: every matrix representation is that of some `X∨`.
* `Hopf.isLyubashenkoValue_iff_of_coloured`: the number of a tangle from its coloured values.
-/

namespace Hopf

universe u v

open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra
open scoped Matrix

attribute [local instance] FDRep.rigidCategory

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {n : ℕ}

section Dual

variable [Fact (Function.Bijective (antipode k (A := A)))]

/-- The matrix coefficients of `X` are those of the dual of `X∨`: in terms of a basis `b` of `X∨`
and the vectors `x` of `X` dual to it they are `Hopf.dualCoeff`. -/
theorem matrixCoeff_tmul_eq_dualCoeff {X : FDRep k A}
    (b : Module.Basis (Fin n) k (ᘁX : FDRep k A).V) {x : Fin n → X.V}
    (hx : ∀ i (φ : Module.Dual k X.V), b.coord i φ = φ (x i)) (a c : Fin n) :
    matrixCoeff X.ρ (x a ⊗ₜ[k] (b c : Module.Dual k X.V)) =
      dualCoeff (toMatrixRep b) a c := by
  refine LinearMap.ext fun y => ?_
  refine Eq.trans ?_ (toMatrixRep_apply b (antipode k y) a c).symm
  exact (FDRep.inverseDualAction_antipode X y (b c) (x a)).symm.trans (hx a _).symm

/-- On the dual `X∨`, with the dual basis, `S a` has the transpose of the matrix of `a`. -/
theorem toMatrixRep_dualBasis_antipode {X : FDRep k A} (x : Module.Basis (Fin n) k X.V) (a : A)
    (i j : Fin n) :
    toMatrixRep (V := (ᘁX : FDRep k A)) x.dualBasis (antipode k a) i j =
      toMatrixRep x a j i := by
  have h1 : ∀ φ : Module.Dual k X.V, x.dualBasis.repr φ i = φ (x i) := fun φ =>
    x.dualBasis_repr φ i
  refine (toMatrixRep_apply (V := (ᘁX : FDRep k A)) x.dualBasis (antipode k a) i j).trans
    ((h1 _).trans ((FDRep.inverseDualAction_antipode X a (x.dualBasis j) (x i)).trans ?_))
  rw [x.dualBasis_apply, toMatrixRep_apply]

/-- Every matrix representation is that of the dual `X∨` of a module `X`. -/
theorem exists_toMatrixRep_leftDual_eq (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) :
    ∃ (X : FDRep k A) (b : Module.Basis (Fin n) k (ᘁX : FDRep k A).V) (x : Fin n → X.V),
      (∀ i (φ : Module.Dual k X.V), b.coord i φ = φ (x i)) ∧ toMatrixRep b = ρ := by
  let W : FDRep k A := { V := Fin n → k, ρ := Matrix.toLinAlgEquiv'.toAlgHom.comp ρ }
  let c := Pi.basisFun k (Fin n)
  have key : ∀ (X : FDRep k A) (x : Module.Basis (Fin n) k X.V),
      (∀ (a : A) (i j : Fin n), toMatrixRep x a j i = ρ (antipode k a) i j) →
      ∃ (b : Module.Basis (Fin n) k (ᘁX : FDRep k A).V) (x : Fin n → X.V),
      (∀ i (φ : Module.Dual k X.V), b.coord i φ = φ (x i)) ∧ toMatrixRep b = ρ := by
    intro X x h
    refine ⟨x.dualBasis, x, fun i φ => x.dualBasis_repr φ i,
      AlgHom.ext fun a => Matrix.ext fun i j => ?_⟩
    obtain ⟨a, rfl⟩ := (Fact.out : Function.Bijective (antipode k (A := A))).2 a
    exact (toMatrixRep_dualBasis_antipode x a i j).trans (h a i j)
  refine ⟨Wᘁ, key _ c.dualBasis fun a i j => ?_⟩
  have h1 : ∀ φ : Module.Dual k (Fin n → k), c.dualBasis.repr φ j = φ (c j) := fun φ =>
    c.dualBasis_repr φ j
  refine (toMatrixRep_apply (V := (Wᘁ : FDRep k A)) c.dualBasis a j i).trans ((h1 _).trans ?_)
  change c.dualBasis i (ρ (antipode k a) *ᵥ c j) = _
  rw [c.dualBasis_apply]
  simp [c]

end Dual

variable [Module.Finite k A]

/-- The number of a tangle whose coloured values are its state sums, in one colour `X` at a time: it
is the composite of the morphism `Φ : F^{⊗m} ⟶ 𝟙` that the tangle induces with `Λ^{⊗m}`. -/
theorem isLyubashenkoValue_iff_of_coloured {F : FDRep k A}
    {i : ∀ X : FDRep k A, X ⊗ (ᘁX : FDRep k A) ⟶ F} {e : F.V ≃ₗ[k] Module.Dual k A}
    {R : A ⊗[k] A} {κ : A} {T : List (List Diagram.Elementary)} {m : ℕ}
    (H : IsThreeModular k R κ) (he : ∀ X z, e ((i X).1 z) = matrixCoeff X.ρ z)
    {Λ : 𝟙_ (FDRep k A) ⟶ F}
    (hΛ : e (Λ.1 (1 : k)) ∘ₗ dualBraidedAntipode R = e (Λ.1 (1 : k)))
    (hT : Diagram.Sliced.IsBottomTangle T m) {Φ : BraidRep.tensorPow F m ⟶ 𝟙_ (FDRep k A)}
    (hΦ : ∀ (X : FDRep k A) (n : ℕ) (b : Module.Basis (Fin n) k (ᘁX : FDRep k A).V)
      (x : Fin n → X.V), (∀ i (φ : Module.Dual k X.V), b.coord i φ = φ (x i)) →
      ∀ a c : Fin m → Fin n, (Lyubashenko.powLegs (𝟭 (FDRep k A)) i m (fun _ => X) ≫ Φ).1
          (FDRep.cutTensor m (fun _ => X) fun j => x (a j) ⊗ₜ[k] (b (c j) : Module.Dual k X.V)) =
        tangleForm (toMatrixRep b) R κ T
          ((List.finRange m).flatMap fun j => [(false, a j), (true, c j)])) (z : k) :
    IsLyubashenkoValue k R κ (e (Λ.1 (1 : k))) T m z ↔
      Lyubashenko.powPoint Λ m ≫ Φ = z • 𝟙 (𝟙_ (FDRep k A)) := by
  refine isLyubashenkoValue_iff_powPoint_comp H he hΛ hT (fun n ρ a c => ?_) z
  obtain ⟨X, b, x, hx, rfl⟩ := exists_toMatrixRep_leftDual_eq ρ
  exact ⟨fun _ => X, fun j => x (a j) ⊗ₜ[k] (b (c j) : Module.Dual k X.V),
    fun j => matrixCoeff_tmul_eq_dualCoeff b hx (a j) (c j), hΦ X n b x hx a c⟩

end Hopf
