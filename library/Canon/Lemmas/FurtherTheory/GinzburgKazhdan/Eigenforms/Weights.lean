/-
The weights of the linear forms on the lattice of a representation.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Regular
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Fibres

/-!
# The weights of the forms on a lattice

The linear forms on the lattice of a representation over a Kostant slice, with values in the
functions on the Lie algebra of a torus, have as weights the characters of the weights of the
representation.

## Main results

* `FurtherTheory.GinzburgKazhdan.CartanRing.eq_zero_of_forall_regular`: density of the regular
  vectors.
* `FurtherTheory.GinzburgKazhdan.mem_weightForms_lattice`: the weights.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module SatakeCategory WithConv

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

section Weights

variable {k H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} (M : FDComod k H)

/-- The torus acts on a weight space by the differential of the weight. -/
theorem lieAction_map_of_mem [Module.Free ℤ X] {m : X} {v : M} (hv : v ∈ FDComod.weightSpace φ M m)
    (z : PointDerivation k (AddMonoidAlgebra k X)) :
    M.lieAction (PointDerivation.map φ z) v = characterDifferential m z • v := by
  obtain ⟨l, rfl⟩ := exists_torusVector_eq z
  rw [map_torusVector, M.lieAction_torusLie_of_mem hv, characterDifferential_torusVector]

/-- The projection to a weight space and the action of the torus. -/
theorem act_weightFunctional_lieAction [Module.Free ℤ X] (m : X)
    (z : PointDerivation k (AddMonoidAlgebra k X)) (v : M) :
    FDComod.act (FDComod.weightFunctional φ m) M (M.lieAction (PointDerivation.map φ z) v) =
      characterDifferential m z • FDComod.act (FDComod.weightFunctional φ m) M v := by
  classical
  have hv : v ∈ ⨆ χ, FDComod.weightSpace φ M χ := FDComod.iSup_weightSpace φ M ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem χ v hv =>
    rw [lieAction_map_of_mem M hv, map_smul, FDComod.act_weightFunctional_eq φ M hv]
    split_ifs with h
    · rw [h]
    · rw [smul_zero, smul_zero]
  | zero => simp only [map_zero, smul_zero]
  | add v w _ _ hv hw => simp only [map_add, hv, hw, smul_add]

/-- Every vector is the sum of its projections to the weight spaces. -/
theorem sum_act_weightFunctional (v : M) :
    ∑ m ∈ (FDComod.finite_setOf_weightSpace_ne_bot φ M).toFinset,
      FDComod.act (FDComod.weightFunctional φ m) M v = v := by
  classical
  have hv : v ∈ ⨆ χ, FDComod.weightSpace φ M χ := FDComod.iSup_weightSpace φ M ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem χ v hv =>
    rw [Finset.sum_congr rfl fun m _ ↦ FDComod.act_weightFunctional_eq φ M hv m, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
      exact ((Submodule.mem_bot k).1 (h ▸ hv)).symm
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | add v w _ _ hv hw => simp only [map_add, Finset.sum_add_distrib, hv, hw]

end Weights

variable {G : ComplexAlgebraicGroup} {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {ι Y : Type*} [AddCommGroup Y]
  [Finite ι] {R : RootDatum ι X Y} {e h f : G.LieAlg}

/-- **The regular vectors of the torus are dense.** -/
theorem CartanRing.eq_zero_of_forall_regular (R : RootDatum ι X Y)
    {hehf : IsPrincipalSl2Triple e h f} {a : CartanRing hehf φ}
    (ha : ∀ x, (∀ i, characterDifferential (R.root i) x ≠ 0) → CartanRing.eval x a = 0) :
    a = 0 := by
  have := Fintype.ofFinite ι
  have h : a * ∏ i, CartanRing.linear hehf φ (characterDifferential (R.root i)) = 0 := by
    refine CartanRing.ext_eval fun x ↦ ?_
    rw [map_mul, map_zero, map_prod]
    by_cases hx : ∀ i, characterDifferential (R.root i) x ≠ 0
    · rw [ha x hx, zero_mul]
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
  refine (mul_eq_zero.1 h).resolve_right (Finset.prod_ne_zero_iff.2 fun i _ h0 ↦ ?_)
  have h1 := congrArg (CartanRing.eval (torusVector ℂ X (corootMap ℂ R i))) h0
  rw [CartanRing.eval_linear, characterDifferential_root_coroot, map_zero] at h1
  exact two_ne_zero h1

variable [IsSemisimple ℂ G.LieAlg] [ConnectedSpace (PrimeSpectrum G.functions)] [R.IsReduced]
  {F : RootDecomposition φ R} {b : R.Base} {y : PointDerivation ℂ (AddMonoidAlgebra ℂ X)}

/-- **The weights of the forms on the lattice of a representation** are the characters of the
weights of the representation. -/
theorem mem_weightForms_lattice (hF : IsPrincipalFrame F b y e)
    (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f)
    (hS : HasAbelianCentralisers (kostantSlice hehf)) {V : FDComod ℂ G.functions}
    {A : Finset (CentraliserAlgebra (kostantSlice hehf) →ₐ[SliceRing (kostantSlice hehf)]
      CartanRing hehf φ)} {ξ : CentraliserAlgebra (kostantSlice hehf)}
    (hξ : Set.InjOn (fun χ : CentraliserAlgebra (kostantSlice hehf) →ₐ[SliceRing (kostantSlice
      hehf)] CartanRing hehf φ ↦ χ ξ) A)
    (hV : ∀ m, FDComod.weightSpace φ V m ≠ ⊥ → character hehf φ (weightVector F m) ∈ A)
    (z : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ) :
    z ∈ weightForms (Lattice hS V) A := by
  classical
  let T := {x : PointDerivation ℂ (AddMonoidAlgebra ℂ X) //
    ∀ i, characterDifferential (R.root i) x ≠ 0}
  choose g hg using fun x : T ↦ exists_adjoint_slicePoint_eq hF hehf x.2
  let ψ (x : T) (m : X) : V →ₗ[ℂ] ℂ := (CartanRing.eval x.1).toLinearMap ∘ₗ
    z.restrictScalars ℂ ∘ₗ Lattice.const hS V ∘ₗ pointAct V (g x)⁻¹ ∘ₗ
      FDComod.act (FDComod.weightFunctional φ m) V
  let u (x : T) (c : Lattice hS V) : V :=
    pointAct V (g x) (Lattice.value hS V (slicePoint hehf (PointDerivation.map φ x.1)) c)
  let M := (FDComod.finite_setOf_weightSpace_ne_bot φ V).toFinset
  refine mem_weightForms_of_forall_eval (ev := fun x : T ↦ (CartanRing.eval x.1).toRingHom)
    (fun a ha ↦ CartanRing.eq_zero_of_forall_regular R fun x hx ↦ ha ⟨x, hx⟩) hξ
    (y := fun x χ c ↦ ∑ m ∈ M with character hehf φ (weightVector F m) = χ, ψ x m (u x c))
    (fun x χ ξ c ↦ ?_) fun x c ↦ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← (Finset.mem_filter.1 hm).2]
    refine apply_pointAct_value_smul_of_weight hehf F hS x.2 (hg x) (fun z v ↦ ?_) ξ c
    simp only [ψ, LinearMap.comp_apply, act_weightFunctional_lieAction, map_smul, smul_eq_mul]
  · rw [Finset.sum_fiberwise_of_maps_to fun m hm ↦ hV m (by simpa [M] using hm)]
    have h1 : ∑ m ∈ M, ψ x m (u x c) = CartanRing.eval x.1 (z (Lattice.const hS V
        (pointAct V (g x)⁻¹ (∑ m ∈ M, FDComod.act (FDComod.weightFunctional φ m) V (u x c))))) := by
      simp only [map_sum]
      rfl
    rw [h1, sum_act_weightFunctional, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply, eval_apply_const_value]
    rfl

end FurtherTheory.GinzburgKazhdan
