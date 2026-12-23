/-
Every finite-dimensional module of type 1 over any field is a quotient of a module that comes
from an integral lattice.
-/
import Canon.Lemmas.FurtherTheory.TiltingRibbon.IntegralLattice
import Canon.Lemmas.FurtherTheory.TiltingRibbon.WeylUniversal
import Canon.Lemmas.Tilting.Ribbon.QuotientPresentation

/-!
# Modules of type 1 over any field are quotients of modules that come from integral lattices

Let `k` be any field, `s` a unit of `k` and `C` a Cartan datum of finite type.  Every
finite-dimensional module of type 1 of the restricted quantum group at `s ^ D` is the image of a
homomorphism from a module that comes from an integral lattice
(`FurtherTheory.TiltingRibbon.exists_isIntegralBaseChange_surjective`): from a finite direct sum of
modules `W(b) ⊗ X(a)`, where `W(b)` is the Weyl module of the dominant weight `b` and `X(a)` the
twist of the Weyl module `W(a)` by the Chevalley involution.

The argument is the one over a field of characteristic zero
(`Canon.Lemmas.Tilting.Ribbon.QuotientPresentation`), with the universal property of Weyl modules
over any commutative ring (`Canon.Lemmas.FurtherTheory.TiltingRibbon.WeylUniversal`).
-/

universe u

namespace Hopf

/-- The map out of a direct sum given by two homomorphisms of representations is a homomorphism of
representations. -/
theorem IsRepHom.coprod {R A V W X : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid X] [Module R X]
    {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W} {τ : A →ₐ[R] Module.End R X}
    {f : V →ₗ[R] X} {g : W →ₗ[R] X} (hf : IsRepHom ρ τ f) (hg : IsRepHom σ τ g) :
    IsRepHom (prodRep ρ σ) τ (f.coprod g) := fun a => LinearMap.ext fun v => by
  simp only [prodRep_apply, LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prodMap_apply,
    map_add, hf.apply, hg.apply]

end Hopf

namespace FurtherTheory.TiltingRibbon

open QuantumGroup TensorProduct Finset

section Antipode

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  (R : LatticeDatum C Λ) (hC : C.IsFiniteType) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The antipode of `K_i^s E_i^(t)` is a multiple of `E_i^(t) K_i^(-(t + s))`, over any
commutative ring. -/
theorem antipode_K_pow_mul_E (i : I) (s t : ℕ) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC
    HopfAlgebra.antipode B (RestrictedUq.K R B ζ (R.root i) ^ s * RestrictedUq.E R B ζ i t) =
      ((-1 : B) ^ t * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (t * (t - 1))) •
        (RestrictedUq.E R B ζ i t * RestrictedUq.K R B ζ (-R.root i) ^ (t + s)) := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC
  rw [HopfAlgebra.antipode_mul_antidistrib, Hopf.antipode_pow,
    RestrictedUq.antipode_K_ofIsFiniteType, RestrictedUq.antipode_E_ofIsFiniteType,
    smul_mul_assoc, mul_assoc, ← pow_add]

include hC in
/-- The antipode axiom for the divided power `E_i^(r)`, `r ≠ 0`, with the powers of `K_i`
removed, over any commutative ring. -/
theorem sum_smul_E_mul_E_eq_zero (i : I) {r : ℕ} (hr : r ≠ 0) :
    ∑ s ∈ range (r + 1),
      ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (r - s)) *
        ((-1 : B) ^ (r - s) * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ ((r - s) * (r - s - 1)))) •
        (RestrictedUq.E R B ζ i s * RestrictedUq.E R B ζ i (r - s)) = 0 := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC
  have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := B) (RestrictedUq.E R B ζ i r)
  rw [RestrictedUq.comul_E_ofIsFiniteType, RestrictedUq.counit_E_ofIsFiniteType, if_neg hr,
    map_zero, map_sum, map_sum] at h
  have h3 : (∑ s ∈ range (r + 1),
      ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (r - s)) *
        ((-1 : B) ^ (r - s) * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ ((r - s) * (r - s - 1)))) •
        (RestrictedUq.E R B ζ i s * RestrictedUq.E R B ζ i (r - s))) *
          RestrictedUq.K R B ζ (-R.root i) ^ r = 0 := by
    refine (sum_mul _ _ _).trans ((sum_congr rfl fun s hs => ?_).trans h)
    have hsr : r - s + s = r := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hs))
    rw [map_smul, map_smul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      antipode_K_pow_mul_E R hC B ζ,
      hsr, mul_smul_comm, smul_smul, smul_mul_assoc, mul_assoc]
  have hK : RestrictedUq.K R B ζ (-R.root i) ^ r * RestrictedUq.K R B ζ (R.root i) ^ r = 1 := by
    have hc : Commute (RestrictedUq.K R B ζ (-R.root i)) (RestrictedUq.K R B ζ (R.root i)) := by
      rw [Commute, SemiconjBy, RestrictedUq.K_neg_mul_K, RestrictedUq.K_mul_K_neg]
    rw [← hc.mul_pow, RestrictedUq.K_neg_mul_K, one_pow]
  have h2 := congrArg (· * RestrictedUq.K R B ζ (R.root i) ^ r) h3
  simp only [zero_mul, mul_assoc] at h2
  rwa [hK, mul_one] at h2

end Antipode

section HighestWeight

variable {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType) {k : Type*} [Field k]
  {ζ : kˣ}

/-- The coordinate functionals of a basis of weight vectors are weight vectors of the dual
representation, of the opposite weights, over any field. -/
theorem coord_mem_weightSpace_dualRep {X : Type*} [AddCommGroup X] [Module k X]
    {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X}
    (hσ : RestrictedUq.IsTypeOne σ) {ι : Type*} (b : Module.Basis ι k X) (y : ι → I → ℤ)
    (hb : ∀ j, b j ∈ RestrictedUq.weightSpace σ (y j)) (j : ι) :
    b.coord j ∈ RestrictedUq.weightSpace (dualRep hC σ) (-(y j)) := by
  classical
  have h : b.coord j = b.coord j ∘ₗ RestrictedUq.weightProj σ (y j) := by
    refine b.ext fun l => ?_
    rw [LinearMap.comp_apply, hσ.weightProj_apply_eq_ite (hb l)]
    split_ifs with hl
    · rfl
    · rw [map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne fun h => hl (by rw [h])]
  rw [h]
  exact comp_weightProj_mem_weightSpace_dualRep hC hσ _ _

/-- Let `ρ` on `M` and `σ` on `X` be modules of the restricted quantum group over any field, `σ`
finite-dimensional of type 1, and `h : X → M` a linear map that commutes with the divided powers
`E_i^(r)` and sends vectors of weight `y` to vectors of weight `y + b`.  Then there is a vector
`v` of weight `b` of `M ⊗ X*`, killed by the `E_i^(r)`, `r ≠ 0`, whose contraction with `x` is
`h x`. -/
theorem exists_highestWeight_tensorRep_dualRep {M X : Type*} [AddCommGroup M]
    [Module k M] [AddCommGroup X] [Module k X] [Module.Finite k X]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M}
    {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X}
    (hσ : RestrictedUq.IsTypeOne σ) (h : X →ₗ[k] M) (b : I → ℤ)
    (hwt : ∀ y, ∀ x ∈ RestrictedUq.weightSpace σ y, h x ∈ RestrictedUq.weightSpace ρ (y + b))
    (hE : ∀ i (r : ℕ) (x : X), h (σ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) x) =
      ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) (h x)) :
    ∃ v : M ⊗[k] Module.Dual k X,
      v ∈ RestrictedUq.weightSpace (tensorRep hC ρ (dualRep hC σ)) b ∧
      (∀ i (r : ℕ), r ≠ 0 → tensorRep hC ρ (dualRep hC σ)
        (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) v = 0) ∧
      ∀ x : X, (TensorProduct.rid k M).toLinearMap
        ((contractLeft k X).lTensor M (TensorProduct.assoc k M (Module.Dual k X) X (v ⊗ₜ x))) =
          h x := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
  obtain ⟨n, bas, y, hbas⟩ := hσ.exists_basis_mem_weightSpace
  obtain ⟨v, hv⟩ : ∃ v : M ⊗[k] Module.Dual k X, v = ∑ j, h (bas j) ⊗ₜ[k] bas.coord j := ⟨_, rfl⟩
  have hvh : Hopf.tensorDualHom v = h := by
    ext x
    rw [hv, map_sum, LinearMap.sum_apply]
    simp only [Hopf.tensorDualHom_tmul, Module.Basis.coord_apply, ← map_smul]
    rw [← map_sum, bas.sum_repr]
  refine ⟨v, ?_, fun i r hr => ?_, fun x => ?_⟩
  · rw [hv]
    refine Submodule.sum_mem _ fun j _ => ?_
    have h1 := tmul_mem_weightSpace hC (hwt _ _ (hbas j))
      (coord_mem_weightSpace_dualRep hC hσ bas y hbas j)
    rwa [add_neg_cancel_comm] at h1
  · refine Hopf.tensorDualHom_injective ?_
    rw [map_zero, Hopf.tensorRep_eq_extTensorRep, RestrictedUq.comul_E_ofIsFiniteType, map_sum,
      LinearMap.sum_apply, map_sum]
    ext x
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    have hterm : ∀ s ∈ range (r + 1),
        Hopf.tensorDualHom ((Hopf.extTensorRep ρ (Hopf.dualRep σ)
          (((((ζ ^ C.d i)⁻¹ : kˣ) : k) ^ (s * (r - s))) •
            (RestrictedUq.E (RootDatum.rootLattice C) k ζ i s ⊗ₜ[k]
              (RestrictedUq.K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i) ^ s *
                RestrictedUq.E (RootDatum.rootLattice C) k ζ i (r - s))))) v) x =
        ρ (((((ζ ^ C.d i)⁻¹ : kˣ) : k) ^ (s * (r - s)) *
          ((-1 : k) ^ (r - s) * (((ζ ^ C.d i)⁻¹ : kˣ) : k) ^ ((r - s) * (r - s - 1)))) •
          (RestrictedUq.E (RootDatum.rootLattice C) k ζ i s *
            RestrictedUq.E (RootDatum.rootLattice C) k ζ i (r - s)))
          (h (σ (RestrictedUq.K (RootDatum.rootLattice C) k ζ
            (-(RootDatum.rootLattice C).root i) ^ r) x)) := by
      intro s hs
      have hsr : r - s + s = r := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hs))
      rw [map_smul, LinearMap.smul_apply, Hopf.extTensorRep_tmul, map_smul, LinearMap.smul_apply,
        Hopf.tensorDualHom_map_dualRep, hvh, antipode_K_pow_mul_E _ hC k ζ, hsr,
        LinearMap.comp_apply, LinearMap.comp_apply, map_smul, LinearMap.smul_apply, map_mul,
        Module.End.mul_apply]
      simp only [map_smul, LinearMap.smul_apply, hE, map_mul, Module.End.mul_apply, smul_smul]
    rw [sum_congr rfl hterm, ← LinearMap.sum_apply, ← map_sum,
      sum_smul_E_mul_E_eq_zero _ hC k ζ i hr, map_zero, LinearMap.zero_apply]
  · rw [LinearEquiv.coe_coe, Hopf.rid_lTensor_contractLeft_assoc, hvh]

end HighestWeight

section Quotient

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (hC : C.IsFiniteType)
  {k : Type*} [Field k] (ζ : kˣ)

/-- Let `m` be a vector of weight `μ` of a finite-dimensional module `ρ` of type 1 over any field
and `a` a dominant weight with `a + μ` dominant and `E_i^(r) m = 0` for `r > a i`.  There is a
homomorphism of modules from `W(a + μ) ⊗ X(a)`, `X(a)` the twist of the Weyl module `W(a)` by the
Chevalley involution, that sends the tensor of the two generators to `m`. -/
theorem exists_isRepHom_tensorRep_weylModule_of_E_apply_eq_zero
    {M : Type*} [AddCommGroup M] [Module k M] [Module.Finite k M]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M}
    (hρ : RestrictedUq.IsTypeOne ρ) {μ a : I → ℤ} {m : M}
    (hm : m ∈ RestrictedUq.weightSpace ρ μ) (ha : C.IsDominant a) (hb : C.IsDominant (a + μ))
    (hE : ∀ i (r : ℕ), a i < r → ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) m = 0) :
    ∃ φ : Tilting.WeylModule C k ζ (a + μ) ⊗[k] Tilting.WeylModule C k ζ a →ₗ[k] M,
      Hopf.IsRepHom (tensorRep hC (Tilting.WeylModule.action C k ζ (a + μ))
        ((Tilting.WeylModule.action C k ζ a).comp
          (RestrictedUq.chevalley (RootDatum.rootLattice C) k ζ))) ρ φ ∧
      φ (Tilting.WeylModule.highestWeightVector C k ζ (a + μ) ⊗ₜ
        Tilting.WeylModule.highestWeightVector C k ζ a) = m := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
  -- the `U⁺`-linear map out of the twisted Weyl module
  obtain ⟨h, hη, hF⟩ := exists_linearMap_weylModule_of_E_apply_eq_zero C hC ζ ha ρ (m := m) hE
  have hσ : RestrictedUq.IsTypeOne ((Tilting.WeylModule.action C k ζ a).comp
      (RestrictedUq.chevalley (RootDatum.rootLattice C) k ζ)) :=
    (Tilting.WeylModule.isTypeOne C k ζ a).comp_chevalley
  have hfin : Module.Finite k (Tilting.WeylModule C k ζ a) := Tilting.finite_weylModule C hC ζ ha
  -- the highest weight vector of `M ⊗ X*`
  obtain ⟨v, hvb, hvE, hvc⟩ := exists_highestWeight_tensorRep_dualRep hC hσ h (a + μ)
    (fun y x hx => Tilting.apply_mem_weightSpace_of_comp_chevalley C ζ (hη ▸ hm) hF y hx)
    (fun i r x => by
      rw [AlgHom.comp_apply, RestrictedUq.chevalley_E]
      exact hF i r x)
  obtain ⟨N', hN'⟩ := Tilting.exists_forall_E_F_apply_eq_zero C ζ
    (isTypeOne_tensorRep hC hρ (isTypeOne_dualRep hC hσ)) v
  -- the universal property of `W(a + μ)` and the evaluation
  obtain ⟨g, hg, hgη⟩ := exists_isRepHom_weylModule C hC ζ hb _ hvb hvE fun i r hr =>
    Tilting.F_apply_eq_zero_of_highestWeight hvb i (fun r hr => hvE i r hr)
      ⟨N', fun s hs => (hN' i s hs).2⟩ hr
  refine ⟨(TensorProduct.rid k M).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (contractLeft k (Tilting.WeylModule C k ζ a)) ∘ₗ
      (TensorProduct.assoc k M (Module.Dual k (Tilting.WeylModule C k ζ a))
        (Tilting.WeylModule C k ζ a)).toLinearMap ∘ₗ
      TensorProduct.map g LinearMap.id, ?_, ?_⟩
  · exact (Hopf.isRepHom_rid ρ).comp
      (((Hopf.IsRepHom.id ρ).tensor (Hopf.isRepHom_contractLeft _)).comp
        ((Hopf.isRepHom_assoc ρ _ _).comp (hg.tensor (Hopf.IsRepHom.id _))))
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
      hgη, LinearMap.id_apply]
    exact (hvc _).trans hη

/-- Let `m` be a weight vector of a finite-dimensional module `ρ` of type 1 over any field.  There
are dominant weights `a`, `b` and a homomorphism of modules from `W(b) ⊗ X(a)`, `X(a)` the twist
of the Weyl module `W(a)` by the Chevalley involution, whose image contains `m`. -/
theorem exists_isRepHom_tensorRep_weylModule {M : Type*}
    [AddCommGroup M] [Module k M] [Module.Finite k M]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M}
    (hρ : RestrictedUq.IsTypeOne ρ) {μ : I → ℤ} {m : M}
    (hm : m ∈ RestrictedUq.weightSpace ρ μ) :
    ∃ (a b : I → ℤ) (_ : C.IsDominant a) (_ : C.IsDominant b)
      (φ : Tilting.WeylModule C k ζ b ⊗[k] Tilting.WeylModule C k ζ a →ₗ[k] M),
      Hopf.IsRepHom (tensorRep hC (Tilting.WeylModule.action C k ζ b)
        ((Tilting.WeylModule.action C k ζ a).comp
          (RestrictedUq.chevalley (RootDatum.rootLattice C) k ζ))) ρ φ ∧
      φ (Tilting.WeylModule.highestWeightVector C k ζ b ⊗ₜ
        Tilting.WeylModule.highestWeightVector C k ζ a) = m := by
  obtain ⟨N, hN⟩ := Tilting.exists_forall_E_F_apply_eq_zero C ζ hρ m
  obtain ⟨a, haN, haμ⟩ : ∃ a : I → ℤ, (∀ i, (N : ℤ) ≤ a i) ∧ ∀ i, 0 ≤ a i + μ i :=
    ⟨fun i => max (N : ℤ) (-μ i), fun i => le_max_left _ _, fun i => by
      have := le_max_right (N : ℤ) (-μ i)
      change 0 ≤ max (N : ℤ) (-μ i) + μ i
      omega⟩
  have ha : C.IsDominant a := fun i => (Int.natCast_nonneg N).trans (haN i)
  have hb : C.IsDominant (a + μ) := fun i => haμ i
  obtain ⟨φ, hφ, hφm⟩ := exists_isRepHom_tensorRep_weylModule_of_E_apply_eq_zero C hC ζ hρ hm
    ha hb fun i r hr => (hN i r (by have := haN i; omega)).1
  exact ⟨a, a + μ, ha, hb, φ, hφ, hφm⟩

end Quotient

section Presentation

open RestrictedUq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
  {k : Type*} [Field k] {s : kˣ} {U : Type*} [AddCommGroup U] [Module k U]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}

include hC in
/-- For a Cartan datum of finite type, the Weyl module of a dominant highest weight at `q = s ^ D`
over any field comes from an integral lattice. -/
theorem isIntegralBaseChange_weylModule (s : kˣ) {x : I → ℤ} (hx : C.IsDominant x) :
    IsIntegralBaseChange C s (Tilting.WeylModule.action C k (s ^ C.index) x) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, x = fun i => (n i : ℤ) :=
    ⟨fun i => (x i).toNat, funext fun i => (Int.toNat_of_nonneg (hx i)).symm⟩
  have := Tilting.WeylModule.IntegralForm.free C n hC
  have := Tilting.WeylModule.IntegralForm.finite C n hC
  let b := Module.Free.chooseBasis (laurentSubalgebra ℤ ℚ)
    (Tilting.WeylModule.IntegralForm C (fun i => (n i : ℤ)))
  refine isIntegralBaseChange_of_basis
    (Tilting.WeylModule.latticeBasis C (laurentSubalgebra ℤ ℚ) (parameterUnit ^ C.index) _ b)
    (Tilting.WeylModule.latticeBasis C k (s ^ C.index) _ b)
    (Tilting.WeylModule.isTypeOne C _ _ _) fun u => ?_
  rw [Tilting.WeylModule.toMatrixAlgEquiv_latticeBasis,
    Tilting.WeylModule.toMatrixAlgEquiv_latticeBasis, Matrix.map_map]
  congr 1
  rw [← map_parameterUnit_zpow s C.index, ← comp_specializationHom]
  rfl

/-- The twist by the Chevalley involution of a module that comes from an integral lattice comes
from an integral lattice. -/
theorem IsIntegralBaseChange.comp_chevalley (h : IsIntegralBaseChange C s ρ) :
    IsIntegralBaseChange C s
      (ρ.comp (chevalley (RootDatum.rootLattice C) k (s ^ C.index))) := by
  obtain ⟨n, ρ₀, b, h1, h2⟩ := h
  refine ⟨n, ρ₀.comp (chevalley _ _ _), b, h1.comp_chevalley, fun u => ?_⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, chevalley_ofLusztigForm, chevalley_ofLusztigForm]
  exact h2 _

/-- A module that comes from an integral lattice is isomorphic to one on a space of coordinate
vectors. -/
theorem IsIntegralBaseChange.exists_linearEquiv_fin (hρ : IsIntegralBaseChange C s ρ) :
    ∃ (n : ℕ) (π : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k]
        Module.End k (Fin n → k)) (e : (Fin n → k) ≃ₗ[k] U),
      IsIntegralBaseChange C s π ∧ Hopf.IsRepHom π ρ e.toLinearMap := by
  obtain ⟨n, -, b, -, -⟩ := id hρ
  refine ⟨n, ((b.equivFun.conjAlgEquiv k : Module.End k U ≃ₐ[k] _) : _ →ₐ[k] _).comp ρ,
    b.equivFun.symm, hρ.of_linearEquiv b.equivFun fun a => ?_, fun a => ?_⟩
  · ext v
    simp [LinearEquiv.conjAlgEquiv_apply]
  · ext v
    simp [LinearEquiv.conjAlgEquiv_apply]

include hC in
/-- Finitely many weight vectors of a finite-dimensional module of type 1 are in the image of one
homomorphism from a module that comes from an integral lattice. -/
theorem exists_isIntegralBaseChange_forall_mem_range [Module.Finite k U]
    (hρ : IsTypeOne ρ) (l : List U) (hl : ∀ m ∈ l, ∃ μ : I → ℤ, m ∈ weightSpace ρ μ) :
    ∃ (n : ℕ) (π : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k]
        Module.End k (Fin n → k)) (f : (Fin n → k) →ₗ[k] U),
      IsIntegralBaseChange C s π ∧ Hopf.IsRepHom π ρ f ∧ ∀ m ∈ l, m ∈ LinearMap.range f := by
  induction l with
  | nil =>
    have : Subsingleton (Module.End k (Fin 0 → k)) :=
      ⟨fun f g => LinearMap.ext fun x => Subsingleton.elim _ _⟩
    exact ⟨0, AlgHom.ofLinearMap 0 (Subsingleton.elim _ _) fun _ _ => Subsingleton.elim _ _, 0,
      isIntegralBaseChange_of_subsingleton, fun a => Subsingleton.elim _ _, by simp⟩
  | cons m l ih =>
    obtain ⟨n₁, π₁, f₁, hπ₁, hf₁, h₁⟩ := ih fun m' hm' => hl m' (List.mem_cons_of_mem _ hm')
    obtain ⟨μ, hμ⟩ := hl m List.mem_cons_self
    obtain ⟨a, b, ha, hb, f₂, hf₂, hf₂m⟩ :=
      exists_isRepHom_tensorRep_weylModule C hC (s ^ C.index) hρ hμ
    obtain ⟨n, π, e, hπ, he⟩ := (((isIntegralBaseChange_weylModule hC s hb).tensorRep hC
      (isIntegralBaseChange_weylModule hC s ha).comp_chevalley).prodRep hπ₁).exists_linearEquiv_fin
    refine ⟨n, π, f₂.coprod f₁ ∘ₗ e.toLinearMap, hπ, (hf₂.coprod hf₁).comp he,
      fun m' hm' => ?_⟩
    have hrange : LinearMap.range (f₂.coprod f₁ ∘ₗ e.toLinearMap) =
        LinearMap.range f₂ ⊔ LinearMap.range f₁ := by
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e), LinearMap.range_coprod]
    rw [hrange]
    rcases List.mem_cons.1 hm' with rfl | hm'
    · exact Submodule.mem_sup_left ⟨_, hf₂m⟩
    · exact Submodule.mem_sup_right (h₁ m' hm')

include hC in
/-- Every finite-dimensional module of type 1 of the restricted quantum group of finite type, at
every unit of any field, is a quotient of a module that comes from an integral lattice: of a finite
direct sum of modules `W(b) ⊗ X(a)`, `X(a)` the twist of a Weyl module by the Chevalley
involution. -/
theorem exists_isIntegralBaseChange_surjective [Module.Finite k U] (hρ : IsTypeOne ρ) :
    ∃ (n : ℕ) (π : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k]
        Module.End k (Fin n → k)) (f : (Fin n → k) →ₗ[k] U),
      IsIntegralBaseChange C s π ∧ Hopf.IsRepHom π ρ f ∧ Function.Surjective f := by
  obtain ⟨N, b, y, hb⟩ := hρ.exists_basis_mem_weightSpace
  obtain ⟨n, π, f, hπ, hf, h⟩ := exists_isIntegralBaseChange_forall_mem_range (s := s) hC hρ
    (List.ofFn b) fun m hm => by
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hm
      exact ⟨y j, hb j⟩
  refine ⟨n, π, f, hπ, hf, LinearMap.range_eq_top.1 (top_le_iff.1 ?_)⟩
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact h _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩)

end Presentation

end FurtherTheory.TiltingRibbon
