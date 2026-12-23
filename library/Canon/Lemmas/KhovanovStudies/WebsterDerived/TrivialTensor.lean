/-
The derived tensor product of the trivial module with itself over the dual numbers.
-/
import Canon.FoamCategories.Webster.DerivedTensor
import Canon.Lemmas.FoamCategories.Webster.FundamentalCupValue
import Canon.Lemmas.FoamCategories.Webster.ScalarTensor
import Canon.Lemmas.KhovanovStudies.WebsterDerived.DualNumbers

/-!
# A derived tensor product that is not the termwise one

Over the block `k[y]/(y²)` the derived tensor product with the trivial bimodule `k` takes the
trivial module to a complex with cohomology in every homological degree `n ≤ 0`, in the internal
degree `-2 d_i n`: the groups `Tor_(-n)(k, k)`. Tensoring termwise gives cohomology in degree `0`
only.

## Main results

* `KhovanovStudies.WebsterDerived.nonempty_iso_of_isProjectiveCplx`: derived tensor products are
  termwise on complexes of projectives.
* `KhovanovStudies.WebsterDerived.exists_isDerivedTensor_trivial`: the derived tensor product exists.
* `KhovanovStudies.WebsterDerived.not_isZero_cohomology_derivedTensor`: its value on `k`.
* `KhovanovStudies.WebsterDerived.isZero_cohomology_termwiseTensor`: the termwise value.
-/

universe u v

open CategoryTheory Limits MulOpposite

noncomputable section

namespace KhovanovStudies.WebsterDerived

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (IsProjectiveCplx HasUpperResolutions)
open TensorProductAlgebra (oneDot dualTrace trivialOne flipHom)
open RightGradedModuleCat.GradedBimodule (tmulHom_smul balanced_ext)

section General

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

/-- **On complexes of projectives the derived tensor product is the termwise one.** -/
theorem nonempty_iso_of_isProjectiveCplx (h : HasUpperResolutions C Q D ls ν)
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsDerivedTensor P K) {R : Cplx C Q D ls ν} (hR : IsProjectiveCplx R) :
    Nonempty (K.obj ((scaledQuasiIso C Q D ls ν).Q.obj R) ≅
      (scaledQuasiIso C Q D ls' ν').Q.obj
        ((termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj R)) := by
  obtain ⟨_, α, hα⟩ := hK
  have := FloerLinks.Webster.isIso_counit_app h α R hR
  exact ⟨asIso (α.app R)⟩

end General

section Balanced

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ)

/-- A map into multiples of an element that kills the bimodule dies in the tensor product. -/
theorem bimoduleFunctor_map_eq_zero {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) (a : A)
    (hf : ∀ m, ∃ g : N, f.1 m = unop (φ a) • g) (hP : ∀ p : P.carrier, a • p = 0)
    (x : (bimoduleFunctor φ hφ ψ hψ P).obj M) :
    ((bimoduleFunctor φ hφ ψ hψ P).map f).1 x = 0 := by
  refine DFunLike.congr_fun (balanced_ext
    (f := LinearMap.toAddMonoidHom ((bimoduleFunctor φ hφ ψ hψ P).map f).1) (g := 0)
    fun m p => ?_) x
  obtain ⟨g, hg⟩ := hf m
  refine (congrArg (fun z => tensorOf φ hφ ψ hψ P N z p) hg).trans ?_
  refine (tmulHom_smul (asRight φ hφ N g) a p).trans ?_
  exact (congrArg (tensorOf φ hφ ψ hψ P N g) (hP p)).trans (map_zero _)

/-- The pairing of a tensor product with the ground field given by compatible functionals. -/
def tensorPairing (M : GradedModuleCatB 𝒜) (ε : A → k) (l : M →+ k) (θ : P.carrier →+ k)
    (hl : ∀ a m, l (unop (φ a) • m) = ε a * l m) (hθ : ∀ a p, θ (a • p) = ε a * θ p) :
    (bimoduleFunctor φ hφ ψ hψ P).obj M →+ k :=
  BalancedTensorProduct.lift (R := A) (M := ((toRight φ hφ).obj M : Type u)) (N := P.carrier)
    (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun p : P.carrier => l (show M from m) * θ p)
        fun p q => by rw [map_add, mul_add])
      fun m n => AddMonoidHom.ext fun p =>
        (congrArg (· * θ p) (map_add l (show M from m) (show M from n))).trans (add_mul _ _ _))
    fun m a p => by
      show l (unop (φ a) • (show M from m)) * θ p = l (show M from m) * θ (a • p)
      rw [hl, hθ]
      ring

/-- Its value on a tensor. -/
theorem tensorPairing_tensorOf (M : GradedModuleCatB 𝒜) (ε : A → k) (l : M →+ k)
    (θ : P.carrier →+ k) (hl : ∀ a m, l (unop (φ a) • m) = ε a * l m)
    (hθ : ∀ a p, θ (a • p) = ε a * θ p) (m : M) (p : P.carrier) :
    tensorPairing φ hφ ψ hψ P M ε l θ hl hθ (tensorOf φ hφ ψ hψ P M m p) = l m * θ p :=
  rfl

end Balanced

variable {I : Type u} (C : CartanDatum I) {k : Type u} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  (lam : Fin 1 → I → ℕ) (i : I) (hlam : lam 0 i = 2)

omit [Fact (IsParameterPolynomials C Q)] in
/-- The reflection keeps the constant term. -/
theorem dualTrace_flipHom (a : DualBlock Q lam i) :
    dualTrace Q lam i hlam (unop (flipHom Q lam a)) = dualTrace Q lam i hlam a := by
  obtain ⟨c, hc⟩ := exists_eq_add Q lam i hlam a
  conv_lhs => rw [hc, map_add, map_smul, AlgHom.commutes]
  simp [flipHom_dot Q lam i, map_add, dualTrace_algebraMap Q lam i hlam, Algebra.smul_def,
    dualTrace_dot Q lam i hlam]

/-- The trivial bimodule `k` of the block, in degree `0`, both sides acting by the constant
term. -/
def trivialBimodule :
    RightGradedModuleCat.GradedBimodule (grading C Q D lam ({i} : Multiset I))
      (grading C Q D lam ({i} : Multiset I)) ℤ where
  carrier := k
  isLeftModule := Module.compHom k (dualTrace Q lam i hlam)
  isRightModule :=
    Module.compHom k ((RingEquiv.toOpposite k).symm.toRingHom.comp
      (RingHom.op (dualTrace Q lam i hlam)))
  smulComm :=
    letI := Module.compHom k (dualTrace Q lam i hlam)
    letI := Module.compHom k ((RingEquiv.toOpposite k).symm.toRingHom.comp
      (RingHom.op (dualTrace Q lam i hlam)))
    ⟨fun a b p => mul_left_comm (dualTrace Q lam i hlam a) (dualTrace Q lam i hlam b.unop) p⟩
  central _ _ := rfl
  deg := GradedModule.concentratedAt k 0
  isInternal := GradedModule.isInternal_concentratedAt 0
  smul_mem {n z a p} ha hp :=
    (trivialOne (form C D) (symmetrizer C D) Q lam i hlam).obj.smul_mem ha hp
  op_smul_mem {n z b p} hb hp := by
    have h := (trivialOne (form C D) (symmetrizer C D) Q lam i hlam).obj.smul_mem hb hp
    rw [add_comm] at h
    exact h
  algebraMap_smul_mem r z p hp := by
    have h := (trivialOne (form C D) (symmetrizer C D) Q lam i hlam).obj.smul_mem
      (SetLike.algebraMap_mem_graded (grading C Q D lam ({i} : Multiset I)) r) hp
    rw [zero_add] at h
    exact h

/-- The trivial bimodule is one-dimensional. -/
instance finite_trivialBimodule :
    Module.Finite k (RestrictScalars k (DualBlock Q lam i)
      (trivialBimodule C Q D lam i hlam).carrier) :=
  Module.Finite.equiv
    (TensorProductAlgebra.trivialModuleEquiv (form C D) (symmetrizer C D) Q lam i hlam).symm

/-- The derived tensor product with the trivial bimodule exists. -/
theorem exists_isDerivedTensor_trivial [NeZero D] :
    ∃ K, IsDerivedTensor (trivialBimodule C Q D lam i hlam) K := by
  obtain ⟨K, hK⟩ := FloerLinks.Webster.exists_isLeftDerived C Q D
    (hasUpperResolutions_dual C Q D lam i hlam)
    (tensorWith (trivialBimodule C Q D lam i hlam)) (isDegreeBounded_tensorWith C Q D _)
  exact ⟨K, inferInstance, hK⟩

/-- The functor `M ↦ M ⊗ k` on a complex, term by term. -/
abbrev termwiseTensor : Cplx C Q D lam ({i} : Multiset I) ⥤ Cplx C Q D lam ({i} : Multiset I) :=
  termwise (tensorWith (trivialBimodule C Q D lam i hlam)) (isDegreeBounded_tensorWith C Q D _)

/-- Tensored with the trivial bimodule the periodic resolution has no differentials. -/
theorem termwiseTensor_periodic_d (p q : ℤ) :
    ((termwiseTensor C Q D lam i hlam).obj (periodicCplx C Q D lam i hlam)).obj.d p q = 0 := by
  by_cases h : p + 1 = q
  swap
  · exact HomologicalComplex.shape _ p q (show ¬ p + 1 = q from h)
  refine ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun x => ?_)
  refine bimoduleFunctor_map_eq_zero (flipHom Q lam) (unop_flipHom_mem C Q D) (flipHom Q lam)
    (unop_flipHom_mem C Q D) (trivialBimodule C Q D lam i hlam)
    ((periodicComplex C Q D lam i hlam).d p q).hom (oneDot Q lam i)
    (fun f => ⟨(fun _ => ∑ c, (show Fin (generatorCount p) → (DualBlock Q lam i) from f) c :
      Fin (generatorCount q) → DualBlock Q lam i), ?_⟩) (fun a => ?_) x
  · refine (periodicComplex_d C Q D lam i hlam h f).trans (funext fun _ => ?_)
    rw [flipHom_dot Q lam i]
    exact mul_dot_comm Q lam i hlam _
  · exact (congrArg (· * (show k from a)) (dualTrace_dot Q lam i hlam)).trans (zero_mul _)

/-- The constant term of the sum of the coordinates. -/
def coordTrace (n : ℤ) : (periodicTerm C Q D lam i n).obj →+ k :=
  (dualTrace Q lam i hlam).toAddMonoidHom.comp (coordSum Q lam i (generatorCount n)).toAddMonoidHom

/-- The identity of `k` as a functional on the trivial bimodule. -/
def bimoduleCoord : (trivialBimodule C Q D lam i hlam).carrier →+ k :=
  AddMonoidHom.id k

/-- Tensored with the trivial bimodule the periodic resolution has cohomology in every
homological degree `n ≤ 0`, in the internal degree `-2 d_i n`. -/
theorem not_isZero_cohomology_termwiseTensor_periodic {n : ℤ} (hn : n ≤ 0) :
    ¬ IsZero ((cohomology C Q D lam (StendhalTriple.oneRight lam i) n
        (-(dotDegree C D i * n))).obj ((scaledQuasiIso C Q D lam ({i} : Multiset I)).Q.obj
          ((termwiseTensor C Q D lam i hlam).obj (periodicCplx C Q D lam i hlam)))) := by
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (termwiseTensor_periodic_d C Q D lam i hlam),
    ModuleCat.isZero_iff_subsingleton]
  intro h
  let φ := flipHom Q lam (ν := ({i} : Multiset I))
  let N := (tensorWith (trivialBimodule C Q D lam i hlam)).obj (periodicTerm C Q D lam i n)
  let x : N.obj := tensorOf φ (unop_flipHom_mem C Q D) φ (unop_flipHom_mem C Q D)
    (trivialBimodule C Q D lam i hlam) (periodicTerm C Q D lam i n).obj
    (constTerm C Q D lam i n 1) (1 : k)
  have hx : x ∈ N.obj.deg (-(dotDegree C D i * n)) := by
    refine AddSubgroup.subset_closure ⟨-(dotDegree C D i * n), 0, constTerm C Q D lam i n 1,
      fun _ => ?_, (1 : k), GradedModule.mem_concentratedAt_self (G := k) 0 1, add_zero _, rfl⟩
    rw [sub_self]
    exact SetLike.one_mem_graded _
  have hs : TensorProductAlgebra.idem Q lam (StendhalTriple.oneRight lam i) • x = x := by
    rw [TensorProductAlgebra.idem_oneRight, one_smul]
  let Φ : N.obj →+ k := tensorPairing φ (unop_flipHom_mem C Q D) φ (unop_flipHom_mem C Q D)
    (trivialBimodule C Q D lam i hlam) (periodicTerm C Q D lam i n).obj (dualTrace Q lam i hlam)
    (coordTrace C Q D lam i hlam n) (bimoduleCoord C Q D lam i hlam)
    (fun a m => by
      show dualTrace Q lam i hlam (coordSum Q lam i (generatorCount n)
        (unop (φ a) • (show Fin (generatorCount n) → (DualBlock Q lam i) from m))) = _
      rw [map_smul, smul_eq_mul, map_mul, dualTrace_flipHom Q lam i hlam]
      rfl)
    (fun _ _ => rfl)
  have hval : Φ x = 1 := by
    show dualTrace Q lam i hlam (∑ _c : Fin (generatorCount n), (1 : DualBlock Q lam i)) * 1 = 1
    rw [mul_one, Finset.sum_const, Finset.card_fin, generatorCount, if_pos hn, one_smul, map_one]
  have hzero : x = 0 := congrArg Subtype.val (h.elim
    (⟨x, hx, hs⟩ : pieceSubspace C Q D lam (StendhalTriple.oneRight lam i) _ N) 0)
  rw [hzero, map_zero] at hval
  exact zero_ne_one hval

/-- **The derived tensor product of `k` with `k`.** Every derived tensor product with the trivial
bimodule takes the trivial module to an object with cohomology in every homological degree
`n ≤ 0`, in the internal degree `-2 d_i n`. -/
theorem not_isZero_cohomology_derivedTensor [NeZero D]
    {K : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D lam ({i} : Multiset I)}
    (hK : IsDerivedTensor (trivialBimodule C Q D lam i hlam) K)
    (h : scaledComplexes C Q D lam ({i} : Multiset I) (trivialComplex C Q D lam i hlam))
    {n : ℤ} (hn : n ≤ 0) :
    ¬ IsZero ((cohomology C Q D lam (StendhalTriple.oneRight lam i) n
        (-(dotDegree C D i * n))).obj (K.obj ((scaledQuasiIso C Q D lam ({i} : Multiset I)).Q.obj
          ⟨trivialComplex C Q D lam i hlam, h⟩))) := by
  obtain ⟨e⟩ := nonempty_iso_of_isProjectiveCplx (hasUpperResolutions_dual C Q D lam i hlam) hK
    (isProjectiveCplx_periodic C Q D lam i hlam)
  let q := Localization.Construction.wIso _ (scaledQuasiIso_augmentation C Q D lam i hlam h)
  intro hz
  refine not_isZero_cohomology_termwiseTensor_periodic C Q D lam i hlam hn (hz.of_iso ?_)
  exact ((cohomology C Q D lam (StendhalTriple.oneRight lam i) n
    (-(dotDegree C D i * n))).mapIso (e.symm ≪≫ K.mapIso q))

/-- Termwise tensoring takes the trivial module to one with no cohomology outside homological
degree `0`. -/
theorem isZero_cohomology_termwiseTensor
    (h : scaledComplexes C Q D lam ({i} : Multiset I) (trivialComplex C Q D lam i hlam))
    {n : ℤ} (hn : n ≠ 0) (s : StendhalTriple lam ({i} : Multiset I)) (j : ℤ) :
    IsZero ((cohomology C Q D lam s n j).obj ((scaledQuasiIso C Q D lam ({i} : Multiset I)).Q.obj
      ((termwiseTensor C Q D lam i hlam).obj ⟨trivialComplex C Q D lam i hlam, h⟩))) := by
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (fun p q =>
    (tensorWith (trivialBimodule C Q D lam i hlam)).map_zero _ _)]
  refine ((piece C Q D lam s j).map_isZero
    ((tensorWith (trivialBimodule C Q D lam i hlam)).map_isZero ?_))
  show IsZero (if n = 0 then trivialOne (form C D) (symmetrizer C D) Q lam i hlam
    else GradedModuleCatB.fdZero k _)
  rw [if_neg hn, IsZero.iff_id_eq_zero]
  exact ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun _ => rfl)

end KhovanovStudies.WebsterDerived

end
