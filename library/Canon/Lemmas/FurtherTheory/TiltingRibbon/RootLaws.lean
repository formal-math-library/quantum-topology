/-
The laws of the braiding of the R-matrix at every root of the parameter for which the invariant
form has integral exponents.
-/
import Canon.Lemmas.FurtherTheory.TiltingRibbon.Braiding
import Canon.Lemmas.Tilting.Ribbon.RootBraiding

/-!
# The braiding of the R-matrix at a root of the parameter

Let `C` be a Cartan datum of finite type, `D` the determinant of its Cartan matrix, `L` an integer
such that `L (x, y)` is an integer for all weights `x`, `y`, and `s` a unit of a field `k` of any
characteristic.  On finite-dimensional modules of type 1 of the restricted quantum group at
`q = s ^ L` the product formula of the R-matrix has the scalars `q^(x, y) = s ^ (L (x, y))`.

* `rootBraiding`: the R-matrix of two modules followed by the exchange of the factors.
* `isRepHom_rootBraiding`, `bijective_rootBraiding`, `rootBraiding_naturality`: it is a natural
  isomorphism of modules.
* `rootBraiding_tensorRep_left`, `rootBraiding_tensorRep_right`: the hexagon identities.
* `rootBraiding_eq_of_isLongestWord`: it does not depend on the reduced word.
* `rootTwist`, `rootTwist_dualRep`: the action of the inverse of the ribbon element; on the dual of
  a module it is the transpose.

The field `k` need not contain a root of `q` of order `D`, but its algebraic closure does.  There
the formula is `QuantumGroup.RestrictedUq.braiding`, for which the laws are known
(`Canon.Lemmas.FurtherTheory.TiltingRibbon.Braiding`).  As identities of matrices they hold over
`k`.
-/

namespace LinearMap

open Module

variable {B₀ B : Type*} [CommRing B₀] [CommRing B] {φ : B₀ →+* B}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {M₀ N₀ M N : Type*} [AddCommGroup M₀] [Module B₀ M₀] [AddCommGroup N₀] [Module B₀ N₀]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
  {b₀ : Basis ι B₀ M₀} {c₀ : Basis κ B₀ N₀} {b : Basis ι B M} {c : Basis κ B N}

/-- A linear map with an injective base change along an injective homomorphism is injective. -/
theorem IsBaseChangeAlong.injective (hφ : Function.Injective φ) {f₀ : M₀ →ₗ[B₀] N₀}
    {f : M →ₗ[B] N} (h : IsBaseChangeAlong φ b₀ c₀ b c f₀ f) (hf : Function.Injective f) :
    Function.Injective f₀ := by
  refine (injective_iff_map_eq_zero f₀).2 fun v hv => b₀.equivFun.map_eq_zero_iff.1 ?_
  have h0 : b.equivFun.symm (φ ∘ b₀.equivFun v) = 0 := by
    refine hf ((c.equivFun.injective (funext fun j => ?_)).trans (map_zero f).symm)
    have e := LinearMap.toMatrix_mulVec_repr b c f (b.equivFun.symm (φ ∘ b₀.equivFun v))
    rw [show LinearMap.toMatrix b c f = _ from h, ← Basis.equivFun_apply, ← Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply] at e
    rw [← e, ← RingHom.map_mulVec, Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr, hv]
    simp
  exact funext fun i => hφ <| (congrFun (b.equivFun.symm.map_eq_zero_iff.1 h0) i).trans
    (map_zero φ).symm

end LinearMap

namespace FurtherTheory.TiltingRibbon

open QuantumGroup QuantumGroup.RestrictedUq TensorProduct Module
open Tilting.IsRibbonStructure (map_zpow_eq exists_zpow_index_eq)

section Contraction

variable {k K ι U X : Type*} [Field k] [Field K] {φ : k →+* K} [Fintype ι] [DecidableEq ι]
  [AddCommGroup U] [Module k U] [AddCommGroup X] [Module K X] {b : Basis ι k U} {b' : Basis ι K X}

/-- In a basis, the operator `∑ β g α` of an operator `g` and a two-tensor `Z = ∑ α ⊗ β` of
operators is a partial trace of the matrix of `Z`. -/
theorem toMatrixAlgEquiv_mul'_comm (b : Basis ι k U) (g : Module.End k U)
    (Z : Module.End k U ⊗[k] Module.End k U) :
    LinearMap.toMatrixAlgEquiv b
        (LinearMap.mul' k (Module.End k U)
          (TensorProduct.comm k (Module.End k U) (Module.End k U) ((g ⊗ₜ[k] 1) * Z))) =
      twistedTrace (LinearMap.toMatrixAlgEquiv b g)
        (((LinearMap.toMatrixAlgEquiv (b.tensorProduct b)
          (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Z)).submatrix id
            Prod.swap).submatrix Prod.swap Prod.swap) := by
  rw [toMatrixAlgEquiv_endTensorEndAlgHom]
  refine Eq.trans ?_ (mul'_comm_tmul_one_mul _ _)
  rw [← map_mul'_comm (LinearMap.toMatrixAlgEquiv b), map_mul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, map_one]
  rfl

/-- For an operator `g` and a two-tensor `∑ α ⊗ β` of operators, the operator `∑ β g α` commutes
with base change. -/
theorem isBaseChangeAlong_mul'_comm {g : Module.End k U} {g' : Module.End K X}
    {Z : Module.End k U ⊗[k] Module.End k U} {Z' : Module.End K X ⊗[K] Module.End K X}
    (hg : LinearMap.IsBaseChangeAlong φ b b b' b' g g')
    (hZ : LinearMap.IsBaseChangeAlong φ (b.tensorProduct b) (b.tensorProduct b)
      (b'.tensorProduct b') (b'.tensorProduct b')
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Z)
      (Module.endTensorEndAlgHom (R := K) (S := K) (A := K) Z')) :
    LinearMap.IsBaseChangeAlong φ b b b' b'
      (LinearMap.mul' k (Module.End k U)
        (TensorProduct.comm k (Module.End k U) (Module.End k U) ((g ⊗ₜ[k] 1) * Z)))
      (LinearMap.mul' K (Module.End K X)
        (TensorProduct.comm K (Module.End K X) (Module.End K X) ((g' ⊗ₜ[K] 1) * Z'))) := by
  refine (toMatrixAlgEquiv_mul'_comm b' g' Z').trans ?_
  refine Eq.trans ?_ (congrArg (Matrix.map · φ) (toMatrixAlgEquiv_mul'_comm b g Z)).symm
  rw [← twistedTrace_map, show LinearMap.toMatrixAlgEquiv b' g' = _ from hg,
    show LinearMap.toMatrixAlgEquiv (b'.tensorProduct b') _ = _ from hZ]
  rfl

end Contraction

section Braiding

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] (s : kˣ)
  {L : ℤ} {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The R-matrix of two modules at `q = s ^ L`, with the scalars `q^(x, y) = s ^ (L (x, y))`,
followed by the exchange of the factors. -/
noncomputable abbrev rootBraiding
    (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k U)
    (σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k V) (w : List I) :
    U ⊗[k] V →ₗ[k] V ⊗[k] U :=
  Export.crossingMap (fun x y => ((s ^ (L * C.scaledWeightForm x y / C.index) : kˣ) : k))
    (fun i => (s ^ L) ^ C.d i) ρ σ w

/-- The twist of a module at `q = s ^ L`, the action of the inverse of the ribbon element: the
operator `∑ β K_{2ρ} α`, where `∑ α ⊗ β` is the R-matrix with the scalars
`q^(x, y) = s ^ (L (x, y))`. -/
noncomputable def rootTwist
    (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k U) (w : List I) :
    Module.End k U :=
  LinearMap.mul' k (Module.End k U) (TensorProduct.comm k (Module.End k U) (Module.End k U)
    ((ρ (K (RootDatum.rootLattice C) k (s ^ L) C.twoRho) ⊗ₜ[k] 1) *
      rMatrixFormula (fun x y => ((s ^ (L * C.scaledWeightForm x y / C.index) : kˣ) : k))
        (fun i => (s ^ L) ^ C.d i)
        (fun i n => ρ (E (RootDatum.rootLattice C) k (s ^ L) i n))
        (fun i n => ρ (F (RootDatum.rootLattice C) k (s ^ L) i n)) (weightProj ρ)
        (fun i n => ρ (E (RootDatum.rootLattice C) k (s ^ L) i n))
        (fun i n => ρ (F (RootDatum.rootLattice C) k (s ^ L) i n)) (weightProj ρ) w))

variable {s} {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k V}
  {τ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k W}

section Naturality

variable {U' V' : Type*} [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V']
  {ρ' : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k U'}
  {σ' : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k V'}

/-- The braiding commutes with the tensor products of homomorphisms of modules. -/
theorem rootBraiding_naturality [Module.Finite k U] [Module.Finite k V] [Module.Finite k U']
    [Module.Finite k V'] (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (hρ' : IsTypeOne ρ')
    (hσ' : IsTypeOne σ') (w : List I) {f : U →ₗ[k] U'} {g : V →ₗ[k] V'}
    (hf : Hopf.IsRepHom ρ ρ' f) (hg : Hopf.IsRepHom σ σ' g) :
    rootBraiding s ρ' σ' w ∘ₗ TensorProduct.map f g =
      TensorProduct.map g f ∘ₗ rootBraiding s ρ σ w := by
  have hR := mem_intertwiningPairs.1 (endTensorEnd_mem_intertwiningPairs
    (rMatrixFormula_mem_range_pairTensor (isRelatedData_intertwiningPairs hρ hρ' hf)
      (isRelatedData_intertwiningPairs hσ hσ' hg)
      (fun x y => ((s ^ (L * C.scaledWeightForm x y / C.index) : kˣ) : k))
      (fun i => (s ^ L) ^ C.d i) w))
  rw [rootBraiding, rootBraiding, Export.crossingMap, Export.crossingMap, LinearMap.comp_assoc,
    ← hR, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  congr 1
  exact TensorProduct.ext' fun u v => rfl

end Naturality

section BaseChange

variable {K : Type*} [Field K] {φ : k →+* K} {t : Kˣ}
  (hq : Units.map (φ : k →* K) (s ^ L) = t ^ C.index)
  (hχ : ∀ x y, Units.map (φ : k →* K) (s ^ (L * C.scaledWeightForm x y / C.index)) =
    t ^ C.scaledWeightForm x y)
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {ξ : RestrictedUq (RootDatum.rootLattice C) K (t ^ C.index) →ₐ[K] Module.End K X}
  {υ : RestrictedUq (RootDatum.rootLattice C) K (t ^ C.index) →ₐ[K] Module.End K Y}
  {b : Basis ι k U} {b' : Basis ι K X} {c : Basis ι' k V} {c' : Basis ι' K Y}
  (hb : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
    LinearMap.toMatrixAlgEquiv b' (ξ (ofLusztigForm _ K (t ^ C.index) u)) =
      (LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ k (s ^ L) u))).map φ)
  (hc : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
    LinearMap.toMatrixAlgEquiv c' (υ (ofLusztigForm _ K (t ^ C.index) u)) =
      (LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ k (s ^ L) u))).map φ)
  {w : List I} (hw : C.IsLongestWord w)
include hq hχ hb hw

include hc in
/-- Over a larger field with a root of `q` of the order of the determinant the product formula is
the braiding of the restricted quantum group. -/
theorem isBaseChangeAlong_rootBraiding [Module.Finite k U] [Module.Finite k V] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) :
    LinearMap.IsBaseChangeAlong φ (b.tensorProduct c) (c.tensorProduct b) (b'.tensorProduct c')
      (c'.tensorProduct b') (rootBraiding s ρ σ w) (braiding C t ξ υ w) := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero_of_fintype
  obtain ⟨M, hM⟩ := hσ.exists_forall_E_F_eq_zero_of_fintype
  rw [← Export.crossingMap_eq_braiding t ξ υ hw]
  exact Export.isBaseChangeAlong_crossingMap hq hb hc hρ hσ
    (fun i n hn => hN i n ((le_max_left N M).trans hn))
    (fun i n hn => hM i n ((le_max_right N M).trans hn)) finite_support_weightProj
    finite_support_weightProj (fun x y => congrArg Units.val (hχ x y))
    (fun i => by rw [map_pow, hq]) w

/-- Over a larger field with a root of `q` of the order of the determinant the twist is the twist
of the restricted quantum group. -/
theorem isBaseChangeAlong_rootTwist [Module.Finite k U] (hρ : IsTypeOne ρ) :
    LinearMap.IsBaseChangeAlong φ b b b' b' (rootTwist s ρ w) (twist C t ξ w) := by
  have h := (LinearMap.isBaseChangeAlong_comm φ b b b' b').comp
    (isBaseChangeAlong_rootBraiding hq hχ hb hb hw hρ hρ)
  refine isBaseChangeAlong_mul'_comm (hb ⟨_, Algebra.subset_adjoin (Or.inr ⟨C.twoRho, rfl⟩)⟩) ?_
  convert h using 1
  · exact LinearMap.ext fun x => ((TensorProduct.comm k U U).symm_apply_apply _).symm
  · exact LinearMap.ext fun x => ((TensorProduct.comm K X X).symm_apply_apply _).symm

end BaseChange

section Laws

variable [Module.Finite k U] [Module.Finite k V] [Module.Finite k W] (hC : C.IsFiniteType)
  (hL : ∀ x y, C.index ∣ L * C.scaledWeightForm x y) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
  (hτ : IsTypeOne τ) {w : List I} (hw : C.IsLongestWord w)

include hC hL in
/-- The algebraic closure contains a root `t` of `q` of the order of the determinant `D` whose
powers `t ^ (D (x, y))` are the scalars of the R-matrix. -/
theorem exists_root : ∃ t : (AlgebraicClosure k)ˣ,
    Units.map (algebraMap k (AlgebraicClosure k) : k →* AlgebraicClosure k) (s ^ L) = t ^ C.index ∧
      ∀ x y, Units.map (algebraMap k (AlgebraicClosure k) : k →* AlgebraicClosure k)
        (s ^ (L * C.scaledWeightForm x y / C.index)) = t ^ C.scaledWeightForm x y := by
  obtain ⟨t, ht⟩ := exists_zpow_index_eq (C := C) hC
    (Units.map (algebraMap k (AlgebraicClosure k) : k →* AlgebraicClosure k) s)
  refine ⟨t ^ L, map_zpow_eq ht L, fun x y => ?_⟩
  rw [map_zpow, ← ht, ← zpow_mul, ← zpow_mul, Int.mul_ediv_cancel' (hL x y)]

include hL hρ hσ hw

/-- The braiding is a homomorphism of modules. -/
theorem isRepHom_rootBraiding :
    Hopf.IsRepHom (tensorRep hC ρ σ) (tensorRep hC σ ρ) (rootBraiding s ρ σ w) := by
  obtain ⟨t, hq, hχ⟩ := exists_root (s := s) hC hL
  have hb := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq ρ (finBasis k U)
  have hc := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq σ (finBasis k V)
  have h1 := isBaseChangeAlong_rootBraiding hq hχ hb hc hw hρ hσ
  have hR := isRepHom_braiding C hC t (isTypeOne_of_baseChange hq hb hρ)
    (isTypeOne_of_baseChange hq hc hσ) hw
  have key : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      rootBraiding s ρ σ w ∘ₗ tensorRep hC ρ σ (ofLusztigForm _ k (s ^ L) u) =
        tensorRep hC σ ρ (ofLusztigForm _ k (s ^ L) u) ∘ₗ rootBraiding s ρ σ w := by
    intro u
    have h2 : LinearMap.IsBaseChangeAlong (algebraMap k (AlgebraicClosure k)) _ _ _ _ _ _ :=
      toMatrixAlgEquiv_tensorRep_of_baseChange hC hb hc u
    have h3 : LinearMap.IsBaseChangeAlong (algebraMap k (AlgebraicClosure k)) _ _ _ _ _ _ :=
      toMatrixAlgEquiv_tensorRep_of_baseChange hC hc hb u
    have h4 := h1.comp h2
    rw [hR] at h4
    exact h4.eq_of_injective (algebraMap k (AlgebraicClosure k)).injective (h3.comp h1)
  refine Hopf.isRepHom_of_adjoin_eq_top (adjoin_generators (RootDatum.rootLattice C) k (s ^ L)) ?_
  rintro x ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
  · exact key ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  · exact key ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  · exact key ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩

include hC in
/-- The braiding is bijective. -/
theorem bijective_rootBraiding : Function.Bijective (rootBraiding s ρ σ w) := by
  obtain ⟨t, hq, hχ⟩ := exists_root (s := s) hC hL
  have hb := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq ρ (finBasis k U)
  have hc := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq σ (finBasis k V)
  have h := (isBaseChangeAlong_rootBraiding hq hχ hb hc hw hρ hσ).injective
    (algebraMap k (AlgebraicClosure k)).injective
    (bijective_braiding C hC t (isTypeOne_of_baseChange hq hb hρ)
      (isTypeOne_of_baseChange hq hc hσ) hw).1
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_tensorProduct, finrank_tensorProduct, mul_comm])).1 h⟩

include hC in
/-- The braiding does not depend on the reduced word of the longest element. -/
theorem rootBraiding_eq_of_isLongestWord {w' : List I} (hw' : C.IsLongestWord w') :
    rootBraiding s ρ σ w = rootBraiding s ρ σ w' := by
  obtain ⟨t, hq, hχ⟩ := exists_root (s := s) hC hL
  have hb := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq ρ (finBasis k U)
  have hc := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq σ (finBasis k V)
  have h := isBaseChangeAlong_rootBraiding hq hχ hb hc hw hρ hσ
  rw [braiding_eq_of_isLongestWord C hC t (isTypeOne_of_baseChange hq hb hρ)
    (isTypeOne_of_baseChange hq hc hσ) hw hw'] at h
  exact h.eq_of_injective (algebraMap k (AlgebraicClosure k)).injective
    (isBaseChangeAlong_rootBraiding hq hχ hb hc hw' hρ hσ)

omit hσ in
/-- The twist of the dual of a module is the transpose of the twist of the module. -/
theorem rootTwist_dualRep :
    rootTwist s (dualRep hC ρ) w = Module.Dual.transpose (R := k) (rootTwist s ρ w) := by
  obtain ⟨t, hq, hχ⟩ := exists_root (s := s) hC hL
  set b := finBasis k U
  have hb := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq ρ b
  refine (LinearMap.toMatrixAlgEquiv b.dualBasis).injective (Matrix.map_injective
    (algebraMap k (AlgebraicClosure k)).injective ((isBaseChangeAlong_rootTwist hq hχ
      (toMatrixAlgEquiv_dualRep_of_baseChange hC hb) hw (isTypeOne_dualRep hC hρ)).symm.trans ?_))
  rw [twist_dualRep C hC t (isTypeOne_of_baseChange hq hb hρ) hw]
  refine (LinearMap.toMatrix_transpose (B₁ := Pi.basisFun (AlgebraicClosure k) _)
    (B₂ := Pi.basisFun (AlgebraicClosure k) _) _).trans ?_
  refine (congrArg Matrix.transpose (isBaseChangeAlong_rootTwist hq hχ hb hw hρ)).trans ?_
  exact congrArg (Matrix.map · (algebraMap k (AlgebraicClosure k)))
    (LinearMap.toMatrix_transpose (B₁ := b) (B₂ := b) (rootTwist s ρ w)).symm

include hτ

/-- The first hexagon identity. -/
theorem rootBraiding_tensorRep_left :
    rootBraiding s (tensorRep hC ρ σ) τ w =
      (TensorProduct.assoc k W U V).toLinearMap ∘ₗ
        (rootBraiding s ρ τ w).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ
        (rootBraiding s σ τ w).lTensor U ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap := by
  obtain ⟨t, hq, hχ⟩ := exists_root (s := s) hC hL
  have hb := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq ρ (finBasis k U)
  have hc := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq σ (finBasis k V)
  have hd := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq τ (finBasis k W)
  have h := isBaseChangeAlong_rootBraiding hq hχ (toMatrixAlgEquiv_tensorRep_of_baseChange hC hb hc)
    hd hw (isTypeOne_tensorRep hC hρ hσ) hτ
  rw [braiding_tensorRep_left C hC t (isTypeOne_of_baseChange hq hb hρ)
    (isTypeOne_of_baseChange hq hc hσ) (isTypeOne_of_baseChange hq hd hτ) hw] at h
  exact h.eq_of_injective (algebraMap k (AlgebraicClosure k)).injective
    ((LinearMap.isBaseChangeAlong_assoc _ _ _ _ _ _ _).comp
      (((isBaseChangeAlong_rootBraiding hq hχ hb hd hw hρ hτ).tensorMap
          (LinearMap.isBaseChangeAlong_id _ _ _)).comp
        ((LinearMap.isBaseChangeAlong_assoc_symm _ _ _ _ _ _ _).comp
          (((LinearMap.isBaseChangeAlong_id _ _ _).tensorMap
              (isBaseChangeAlong_rootBraiding hq hχ hc hd hw hσ hτ)).comp
            (LinearMap.isBaseChangeAlong_assoc _ _ _ _ _ _ _)))))

/-- The second hexagon identity. -/
theorem rootBraiding_tensorRep_right :
    rootBraiding s ρ (tensorRep hC σ τ) w =
      (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ
        (rootBraiding s ρ τ w).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ
        (rootBraiding s ρ σ w).rTensor W ∘ₗ
        (TensorProduct.assoc k U V W).symm.toLinearMap := by
  obtain ⟨t, hq, hχ⟩ := exists_root (s := s) hC hL
  have hb := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq ρ (finBasis k U)
  have hc := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq σ (finBasis k V)
  have hd := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) _ hq τ (finBasis k W)
  have h := isBaseChangeAlong_rootBraiding hq hχ hb
    (toMatrixAlgEquiv_tensorRep_of_baseChange hC hc hd) hw hρ (isTypeOne_tensorRep hC hσ hτ)
  rw [braiding_tensorRep_right C hC t (isTypeOne_of_baseChange hq hb hρ)
    (isTypeOne_of_baseChange hq hc hσ) (isTypeOne_of_baseChange hq hd hτ) hw] at h
  exact h.eq_of_injective (algebraMap k (AlgebraicClosure k)).injective
    ((LinearMap.isBaseChangeAlong_assoc_symm _ _ _ _ _ _ _).comp
      (((LinearMap.isBaseChangeAlong_id _ _ _).tensorMap
          (isBaseChangeAlong_rootBraiding hq hχ hb hd hw hρ hτ)).comp
        ((LinearMap.isBaseChangeAlong_assoc _ _ _ _ _ _ _).comp
          (((isBaseChangeAlong_rootBraiding hq hχ hb hc hw hρ hσ).tensorMap
              (LinearMap.isBaseChangeAlong_id _ _ _)).comp
            (LinearMap.isBaseChangeAlong_assoc_symm _ _ _ _ _ _ _)))))

end Laws

/-- When `L` is the determinant of the Cartan matrix the twist is the twist of the restricted
quantum group. -/
theorem rootTwist_index (hC : C.IsFiniteType)
    (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U) {w : List I}
    (hw : C.IsLongestWord w) : rootTwist s ρ w = twist C s ρ w := by
  simp only [rootTwist, Int.mul_ediv_cancel_left _ (C.index_pos hC).ne']
  rw [twist, rMatrix_eq_rMatrixAlong s ρ ρ hw]
  rfl

end Braiding

end FurtherTheory.TiltingRibbon
