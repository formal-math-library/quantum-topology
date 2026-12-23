/-
The eigenforms of extremal weight on the lattices of representations.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Weights

/-!
# Extremal eigenforms

Let `(h, e, f)` be a principal triple with `h` in the Lie algebra of a torus `T`, and let `n x` be
points of the lower unipotent group that carry the Kostant slice to `e + x`, for `x` in `Lie T`.
A linear form on a representation gives a form on its lattice, with values in the functions on
`Lie T`: translate by `n x` and apply the linear form.  If this has the weight `m` and vanishes on
the images of the elements of positive degree, the result is an eigenform for the character of `m`.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.torusFamily hF hehf`: the points `n x`.
* `FurtherTheory.GinzburgKazhdan.extremalForm hF hehf hS ψ`: the form on the lattice.

## Main results

* `FurtherTheory.GinzburgKazhdan.extremalForm_mem_eigenforms`: it is an eigenform.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module SatakeCategory WithConv

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {ι Y : Type*} [AddCommGroup Y]
  [Finite ι] {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation ℂ (AddMonoidAlgebra ℂ X)} {e f : G.LieAlg} (hF : IsPrincipalFrame F b y e)
  (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f)

/-- The points that carry the slice to the translate of the torus. -/
def torusFamily : PointDerivation ℂ (AddMonoidAlgebra ℂ X) → WithConv (G.functions →ₐ[ℂ] ℂ) :=
  (exists_torusFamily hF hehf).choose

/-- They depend polynomially on the vector of the torus. -/
theorem isPolynomialFamily_torusFamily : IsPolynomialFamily (torusFamily hF hehf) :=
  (exists_torusFamily hF hehf).choose_spec.1

/-- They fix the vectors that the elements of negative degree kill. -/
theorem pointAct_torusFamily {M : FDComod ℂ G.functions} {v : M}
    (hv : ∀ u ∈ lowerPart (k := ℂ) (halfNeutral ℂ (PointDerivation.map φ y)) (-1),
      M.lieAction u v = 0) (x : PointDerivation ℂ (AddMonoidAlgebra ℂ X)) :
    pointAct M (torusFamily hF hehf x) v = v :=
  (exists_torusFamily hF hehf).choose_spec.2.1 M v hv x

/-- They carry the slice to the translate of the torus. -/
theorem adjoint_torusFamily (x : PointDerivation ℂ (AddMonoidAlgebra ℂ X)) :
    lieAdjointRepresentation ℂ _ (torusFamily hF hehf x) (killingVector
      (slicePoint hehf (PointDerivation.map φ x)).1) = e + PointDerivation.map φ x :=
  (exists_torusFamily hF hehf).choose_spec.2.2 x

variable {V : FDComod ℂ G.functions}

/-- The values of a linear form on the translates of a vector are polynomial. -/
theorem apply_pointAct_torusFamily_mem (ψ : V →ₗ[ℂ] ℂ) (v : V) :
    (fun x ↦ ψ (pointAct V (torusFamily hF hehf x) v)) ∈ polynomialFunctions ℂ _ := by
  convert isPolynomialFamily_torusFamily hF hehf (FDComod.coeffMap V ψ v) using 1
  exact funext fun x ↦ FDComod.apply_act V ψ _ v

variable (hS : HasAbelianCentralisers (kostantSlice hehf))

/-- The form on the lattice of a representation given by a linear form on the representation: its
value at a vector of the torus is that of the linear form after the translation by a point that
carries the slice to the translate of the torus. -/
def extremalForm (ψ : V →ₗ[ℂ] ℂ) :
    Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ :=
  Lattice.lift hS
    { toFun := fun v ↦ ⟨_, apply_pointAct_torusFamily_mem hF hehf ψ v⟩
      map_add' := fun v w ↦ Subtype.ext <| funext fun _ ↦
        (congrArg ψ (map_add _ v w)).trans (map_add ψ _ _)
      map_smul' := fun c v ↦ Subtype.ext <| funext fun _ ↦
        (congrArg ψ (map_smul _ c v)).trans (map_smul ψ c _) }

/-- The values of the form. -/
theorem eval_extremalForm (ψ : V →ₗ[ℂ] ℂ) (x : PointDerivation ℂ (AddMonoidAlgebra ℂ X))
    (c : Lattice hS V) : CartanRing.eval x (extremalForm hF hehf hS ψ c) =
      ψ (pointAct V (torusFamily hF hehf x)
        (Lattice.value hS V (slicePoint hehf (PointDerivation.map φ x)) c)) := by
  rw [← eval_apply_const_value, extremalForm, Lattice.lift_const]
  rfl

/-- **The extremal eigenforms.**  A linear form of weight `m` that vanishes on the images of the
elements of positive degree gives an eigenform for the character of `m`. -/
theorem extremalForm_mem_eigenforms {ψ : V →ₗ[ℂ] ℂ}
    (hψ : ∀ u ∈ lowerPart (k := ℂ) (halfNeutral ℂ (-PointDerivation.map φ y)) (-1), ∀ v,
      ψ (V.lieAction u v) = 0) {m : X}
    (hm : ∀ z v, ψ (V.lieAction (PointDerivation.map φ z) v) = characterDifferential m z * ψ v) :
    extremalForm hF hehf hS ψ ∈
      eigenforms (Lattice hS V) (character hehf φ (weightVector F m)) := fun ξ c ↦ by
  refine CartanRing.ext_eval fun x ↦ ?_
  rw [map_mul, eval_extremalForm, eval_extremalForm]
  refine apply_pointAct_value_smul hehf hS (fun P u ↦ ?_) ξ c
  rw [adjoint_torusFamily, hF.apply_lieAction_gradient hehf.1 P.2 x hψ hm
    (w := weightVector F m) (fun z ↦ by rw [← torusKilling_apply, torusKilling_weightVector])]
  congr 1
  exact (CartanRing.eval_derivative (CartanRing.restrict hehf φ P) x _).symm

/-- The value at a vector that the elements of negative degree kill. -/
theorem extremalForm_const {ψ : V →ₗ[ℂ] ℂ} {v : V}
    (hv : ∀ u ∈ lowerPart (k := ℂ) (halfNeutral ℂ (PointDerivation.map φ y)) (-1),
      V.lieAction u v = 0) :
    extremalForm hF hehf hS ψ (Lattice.const hS V v) = algebraMap ℂ _ (ψ v) := by
  refine CartanRing.ext_eval fun x ↦ ?_
  rw [eval_extremalForm, Lattice.value_const, pointAct_torusFamily hF hehf hv, AlgHom.commutes]
  rfl

end FurtherTheory.GinzburgKazhdan
