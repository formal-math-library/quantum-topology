/-
The action of the centraliser sections on the fibres of the lattices of representations.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Characters.Character
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive

/-!
# Eigenvalues on the fibres of the lattices

Let `x` be a vector in the Lie algebra of a torus and `s` the point of the Kostant slice at which
the invariant functions have the same values.  If a point `g` of the group carries `s` to `z`, a
linear form on a representation that is an eigenvector of the gradients at `z` of the invariant
functions gives, after translation by `g`, an eigenvector of the symmetric algebra of the sections
of the centralisers on the fibre at `s`.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.slicePoint hehf x`: the point `s`.

## Main results

* `FurtherTheory.GinzburgKazhdan.apply_pointAct_value_smul`: the eigenvalues.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module SatakeCategory WithConv

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The points of a group act on the Lie algebra and on its action on a representation. -/
theorem pointAct_lieAction {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (M : FDComod k H)
    (g : WithConv (H →ₐ[k] k)) (ξ : PointDerivation k H) (v : M) :
    pointAct M g (M.lieAction ξ v) =
      M.lieAction (lieAdjointRepresentation k H g ξ) (pointAct M g v) := by
  have h : pointAct M g⁻¹ (pointAct M g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have h1 : M.lieAction (lieAdjointRepresentation k H g ξ) =
      pointAct M g * M.lieAction ξ * pointAct M g⁻¹ := by
    change M.toRightComodule.convAction
      (toConv (PointDerivation.toForm k H (PointDerivation.adjoint g.ofConv ξ))) = _
    rw [PointDerivation.toConv_toForm_adjoint, map_mul, map_mul]
    rfl
  rw [h1, Module.End.mul_apply, Module.End.mul_apply, h]

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {e h f : G.LieAlg}
  (hehf : IsPrincipalSl2Triple e h f)

/-- The slice meets every fibre of the invariant functions. -/
theorem exists_slicePoint (x : G.LieAlg) :
    ∃ s : kostantSlice hehf, ∀ P : InvariantRing G, P.1 (killingVector s.1) = P.1 x := by
  obtain ⟨v, ⟨hv, h⟩, -⟩ := existsUnique_slice hehf.1 hehf.2 x
  refine ⟨⟨_, (GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff hehf).2 ⟨v, hv, rfl⟩⟩, fun P ↦ ?_⟩
  have hk : killingVector (killingForm ℂ G.LieAlg (e + v)) = e + v :=
    LinearEquiv.symm_apply_apply _ _
  rw [hk, h _ P.2]

/-- The point of the slice at which the invariant functions have the values at `x`. -/
def slicePoint (x : G.LieAlg) : kostantSlice hehf := (exists_slicePoint hehf x).choose

/-- The values of the invariant functions. -/
theorem apply_killingVector_slicePoint (x : G.LieAlg) (P : InvariantRing G) :
    P.1 (killingVector (slicePoint hehf x).1) = P.1 x :=
  (exists_slicePoint hehf x).choose_spec P

variable {X : Type} [AddCommGroup X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X}

/-- The value at a vector of a torus of a function on the slice. -/
theorem CartanRing.eval_algebraMap (x : PointDerivation ℂ (AddMonoidAlgebra ℂ X))
    (r : SliceRing (kostantSlice hehf)) :
    CartanRing.eval x (algebraMap _ (CartanRing hehf φ) r) =
      sliceEval (slicePoint hehf (PointDerivation.map φ x)) r := by
  obtain ⟨P, rfl⟩ := (restrictSlice_bijective hehf).2 r
  rw [algebraMap_restrictSlice, eval_restrict, sliceEval_restrictSlice,
    apply_killingVector_slicePoint]

/-- The value of a multiple by a function on the slice. -/
theorem CartanRing.eval_smul_slice (x : PointDerivation ℂ (AddMonoidAlgebra ℂ X))
    (r : SliceRing (kostantSlice hehf)) (a : CartanRing hehf φ) :
    CartanRing.eval x (r • a) =
      sliceEval (slicePoint hehf (PointDerivation.map φ x)) r * CartanRing.eval x a := by
  rw [Algebra.smul_def, map_mul, eval_algebraMap]

/-- **Eigenvalues on a fibre.**  Let a point of the group carry a point of the slice to `z`, and let
a linear form on a representation be an eigenvector of the gradients of the invariant functions at
`z` with the eigenvalues of a character at `x`.  Then its translate is an eigenvector of the
symmetric algebra of the sections of the centralisers. -/
theorem apply_pointAct_value_smul (hS : HasAbelianCentralisers (kostantSlice hehf))
    {V : FDComod ℂ G.functions} {ψ : V →ₗ[ℂ] ℂ} {v x : PointDerivation ℂ (AddMonoidAlgebra ℂ X)}
    [Module.Free ℤ X] [Module.Finite ℤ X] {g : WithConv (G.functions →ₐ[ℂ] ℂ)}
    (hψ : ∀ (P : InvariantRing G) u, ψ (V.lieAction (gradient P.1 (lieAdjointRepresentation ℂ _ g
      (killingVector (slicePoint hehf (PointDerivation.map φ x)).1))) u) =
        CartanRing.eval x (CartanRing.derivative hehf φ v (CartanRing.restrict hehf φ P)) * ψ u)
    (ξ : CentraliserAlgebra (kostantSlice hehf)) (c : Lattice hS V) :
    ψ (pointAct V g (Lattice.value hS V (slicePoint hehf (PointDerivation.map φ x)) (ξ • c))) =
      CartanRing.eval x (character hehf φ v ξ) *
        ψ (pointAct V g (Lattice.value hS V (slicePoint hehf (PointDerivation.map φ x)) c)) := by
  induction ξ using SymmetricAlgebra.induction generalizing c with
  | algebraMap r =>
    rw [algebraMap_smul, Lattice.value_smul, map_smul, map_smul, AlgHom.commutes,
      CartanRing.eval_algebraMap, smul_eq_mul]
  | ι y =>
    rw [Lattice.value_ι_smul]
    induction ((centraliserBasis hehf).span_eq ▸ Submodule.mem_top :
      y ∈ Submodule.span _ (Set.range (centraliserBasis hehf))) using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      have h := character_gradientSection hehf φ v (coordinateInvariant hehf j)
      have h' : centraliserBasis hehf j = gradientSection _ (coordinateInvariant hehf j).2 :=
        centraliserBasis_apply hehf j
      rw [h', h, valueAt_gradientSection, pointAct_lieAction, ← gradient_adjoint
        (coordinateInvariant hehf j).2, hψ]
    | zero => simp
    | add y y' _ _ hy hy' =>
      rw [Submodule.coe_add, map_add, map_add, LinearMap.add_apply, map_add, map_add, hy, hy',
        map_add, map_add, map_add, add_mul]
    | smul r y _ hy =>
      rw [Submodule.coe_smul, valueAt_smul, map_smul, LinearMap.smul_apply, map_smul, map_smul, hy,
        map_smul, map_smul, CartanRing.eval_smul_slice, smul_eq_mul, mul_assoc]
  | mul ξ η hξ hη => rw [mul_smul, hξ, hη, map_mul, map_mul, mul_assoc]
  | add ξ η hξ hη => rw [add_smul, map_add, map_add, map_add, hξ, hη, map_add, map_add, add_mul]

end FurtherTheory.GinzburgKazhdan
