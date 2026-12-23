/-
Modules of the restricted quantum group that come from lattices over the integral Laurent
polynomials.
-/
import Canon.Lemmas.FurtherTheory.TiltingRibbon.TensorBaseChange
import Canon.Lemmas.FurtherTheory.TiltingRibbon.TypeOneTensor
import Canon.Lemmas.Tilting.Ribbon.LatticeClass

/-!
# Modules that come from integral lattices

Let `k` be any field, `s` a unit of `k` and `C` a Cartan datum of finite type.  A module of the
restricted quantum group at `q = s ^ D` *comes from an integral lattice*
(`FurtherTheory.TiltingRibbon.IsIntegralBaseChange`) when it is the base change along `T ↦ s` of a
module of type 1 over `ℤ[T, T⁻¹]` at `T ^ D`, on a free module of finite rank.

* `parameterUnit_index_pow_ne_one`: in finite type `T ^ D` is not a root of unity of `ℤ[T, T⁻¹]`.
* `isIntegralBaseChange_of_basis`: the lattice may be any free module with a finite basis.
* `IsIntegralBaseChange.isTypeOne`: these modules are of type 1.
* `IsIntegralBaseChange.tensorRep`, `IsIntegralBaseChange.prodRep`,
  `isIntegralBaseChange_of_subsingleton`, `IsIntegralBaseChange.of_linearEquiv`: they are closed
  under tensor products, finite direct sums and isomorphisms.
-/

universe u

namespace FurtherTheory.TiltingRibbon

open QuantumGroup QuantumGroup.RestrictedUq TensorProduct Module

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

omit [Fintype I] [DecidableEq I] in
/-- The powers of the variable of `ℤ[T, T⁻¹]` with nonzero exponent are not `1`. -/
theorem parameterUnit_zpow_ne_one {z : ℤ} (hz : z ≠ 0) : parameterUnit ^ z ≠ 1 := by
  intro h
  have h2 := congrArg (Units.map (specializationHom ℚ (Units.mk0 (2 : ℚ) two_ne_zero) :
    laurentSubalgebra ℤ ℚ →* ℚ)) h
  rw [map_zpow, map_parameterUnit, map_one] at h2
  have h3 := congrArg Units.val h2
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one] at h3
  exact hz ((zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2) (by norm_num)).1 h3)

/-- `T ^ D` is not a root of unity in `ℤ[T, T⁻¹]`, for a Cartan datum of finite type
(`D = C.index ≠ 0`). -/
theorem parameterUnit_index_pow_ne_one (hC : C.IsFiniteType) (n : ℕ) (hn : n ≠ 0) :
    (parameterUnit ^ C.index) ^ n ≠ 1 := by
  rw [← zpow_natCast, ← zpow_mul]
  exact parameterUnit_zpow_ne_one
    (mul_ne_zero (hC.det_cartan_pos.ne') (by exact_mod_cast hn))

variable {k : Type*} [Field k] (s : kˣ) {U V : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]

/-- The module `ρ` of the restricted quantum group at `q = s ^ D` comes from an integral lattice:
there are a module `ρ₀` of type 1 of the restricted quantum group over `ℤ[T, T⁻¹]` at `T ^ D`, on
the coordinate vectors of length `n`, and a basis `b` of `ρ` in which every `1 ⊗ u`, `u` in
Lusztig's integral form, has the matrix that is the image under `T ↦ s` of its matrix on `ρ₀`. -/
def IsIntegralBaseChange
    (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U) : Prop :=
  ∃ (n : ℕ) (ρ₀ : RestrictedUq (RootDatum.rootLattice C) (laurentSubalgebra ℤ ℚ)
        (parameterUnit ^ C.index) →ₐ[laurentSubalgebra ℤ ℚ]
      Module.End (laurentSubalgebra ℤ ℚ) (Fin n → laurentSubalgebra ℤ ℚ))
    (b : Module.Basis (Fin n) k U),
    IsTypeOne ρ₀ ∧ ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ k (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv (Pi.basisFun (laurentSubalgebra ℤ ℚ) (Fin n))
          (ρ₀ (ofLusztigForm _ (laurentSubalgebra ℤ ℚ) (parameterUnit ^ C.index) u))).map
          (specializationHom k s)

omit [Fintype I] [DecidableEq I] in
/-- The specialisation `T ↦ s` sends the power `T ^ z` to `s ^ z`. -/
theorem map_parameterUnit_zpow (z : ℤ) :
    Units.map (specializationHom k s : laurentSubalgebra ℤ ℚ →* k) (parameterUnit ^ z) = s ^ z := by
  rw [map_zpow, map_parameterUnit]

variable {C s}
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}

/-- The lattice may be any free module with a basis indexed by a finite type. -/
theorem isIntegralBaseChange_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι] {U₀ : Type*}
    [AddCommGroup U₀] [Module (laurentSubalgebra ℤ ℚ) U₀]
    {ρ₀ : RestrictedUq (RootDatum.rootLattice C) (laurentSubalgebra ℤ ℚ) (parameterUnit ^ C.index)
      →ₐ[laurentSubalgebra ℤ ℚ] Module.End (laurentSubalgebra ℤ ℚ) U₀}
    (b₀ : Basis ι (laurentSubalgebra ℤ ℚ) U₀) (b : Basis ι k U) (hρ₀ : IsTypeOne ρ₀)
    (hb : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ k (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀
          (ρ₀ (ofLusztigForm _ (laurentSubalgebra ℤ ℚ) (parameterUnit ^ C.index) u))).map
          (specializationHom k s)) :
    IsIntegralBaseChange C s ρ := by
  have hid : Units.map ((RingHom.id (laurentSubalgebra ℤ ℚ) : laurentSubalgebra ℤ ℚ →+*
      laurentSubalgebra ℤ ℚ) : laurentSubalgebra ℤ ℚ →* laurentSubalgebra ℤ ℚ)
        (parameterUnit ^ C.index) = parameterUnit ^ C.index := Units.ext rfl
  have h1 := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C)
    (RingHom.id (laurentSubalgebra ℤ ℚ)) hid ρ₀ (b₀.reindex (Fintype.equivFin ι))
  refine ⟨Fintype.card ι, baseChangeRep (RootDatum.rootLattice C)
    (RingHom.id (laurentSubalgebra ℤ ℚ)) hid ρ₀ (b₀.reindex (Fintype.equivFin ι)),
    b.reindex (Fintype.equivFin ι), isTypeOne_of_baseChange hid h1 hρ₀, fun u => ?_⟩
  rw [h1, toMatrixAlgEquiv_reindex, toMatrixAlgEquiv_reindex, hb]
  rfl

/-- A module that comes from an integral lattice is of type 1. -/
theorem IsIntegralBaseChange.isTypeOne (h : IsIntegralBaseChange C s ρ) : IsTypeOne ρ := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := h
  exact isTypeOne_of_baseChange (map_parameterUnit_zpow s C.index) hb hρ₀

/-- Modules that come from integral lattices are closed under tensor products. -/
theorem IsIntegralBaseChange.tensorRep (hC : C.IsFiniteType) (hρ : IsIntegralBaseChange C s ρ)
    (hσ : IsIntegralBaseChange C s σ) :
    IsIntegralBaseChange C s (TiltingRibbon.tensorRep hC ρ σ) := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨m, σ₀, c, hσ₀, hc⟩ := hσ
  exact isIntegralBaseChange_of_basis
    ((Pi.basisFun (laurentSubalgebra ℤ ℚ) (Fin n)).tensorProduct
      (Pi.basisFun (laurentSubalgebra ℤ ℚ) (Fin m)))
    (b.tensorProduct c) (isTypeOne_tensorRep hC hρ₀ hσ₀)
    (toMatrixAlgEquiv_tensorRep_of_baseChange hC hb hc)

/-- Modules that come from integral lattices are closed under direct sums. -/
theorem IsIntegralBaseChange.prodRep (hρ : IsIntegralBaseChange C s ρ)
    (hσ : IsIntegralBaseChange C s σ) : IsIntegralBaseChange C s (Hopf.prodRep ρ σ) := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨m, σ₀, c, hσ₀, hc⟩ := hσ
  refine isIntegralBaseChange_of_basis
    ((Pi.basisFun (laurentSubalgebra ℤ ℚ) (Fin n)).prod
      (Pi.basisFun (laurentSubalgebra ℤ ℚ) (Fin m)))
    (b.prod c) (hρ₀.prod hσ₀) fun u => ?_
  rw [Hopf.prodRep_apply, Hopf.prodRep_apply, toMatrixAlgEquiv_prodMap,
    toMatrixAlgEquiv_prodMap, Matrix.fromBlocks_map, hb, hc,
    Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]

/-- A module on a space with one point comes from an integral lattice, of rank `0`. -/
theorem isIntegralBaseChange_of_subsingleton [Subsingleton U] : IsIntegralBaseChange C s ρ := by
  have : Subsingleton (Module.End (laurentSubalgebra ℤ ℚ) (Fin 0 → laurentSubalgebra ℤ ℚ)) :=
    ⟨fun f g => LinearMap.ext fun x => Subsingleton.elim _ _⟩
  exact ⟨0, AlgHom.ofLinearMap 0 (Subsingleton.elim _ _) fun _ _ => Subsingleton.elim _ _,
    Basis.empty U, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

/-- A module isomorphic to one that comes from an integral lattice comes from one. -/
theorem IsIntegralBaseChange.of_linearEquiv (hρ : IsIntegralBaseChange C s ρ) (e : U ≃ₗ[k] V)
    (he : Hopf.IsRepHom ρ σ e.toLinearMap) : IsIntegralBaseChange C s σ := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  refine ⟨n, ρ₀, b.map e, hρ₀, fun u => ?_⟩
  rw [toMatrixAlgEquiv_map b e (he _), hb]

end FurtherTheory.TiltingRibbon
