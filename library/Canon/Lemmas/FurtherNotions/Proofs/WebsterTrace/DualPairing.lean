import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferTorTensor
import Canon.Lemmas.FurtherTheory.Webster.CapAdjunction

/-!
# Bimodules in duality

Let `P` be an `A`-`B`-bimodule and `P'` a `B`-`A`-bimodule with a pairing `P' × P → B` that has dual
bases. Then tensoring with `P'` is the functor of maps out of `P`, so it is right adjoint to
tensoring with `P`.

## Main definitions

* `FurtherNotions.WebsterTrace.DualPairing`: such a pairing.
* `FurtherNotions.WebsterTrace.DualPairing.adjunction`: the adjunction.
-/

noncomputable section

universe u v

open CategoryTheory Limits MulOpposite
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

namespace FurtherNotions.WebsterTrace

open FoamCat.Webster FloerLinks.Webster

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (P : GradedBimodule 𝒜 ℬ ℤ) (P' : GradedBimodule ℬ 𝒜 ℤ)

/-- A pairing of an `ℬ`-`𝒜`-bimodule and an `𝒜`-`ℬ`-bimodule with values in `B` that has dual
bases. -/
structure DualPairing where
  /-- The pairing. -/
  form : P'.carrier →+ P.carrier →+ B
  form_smul_left : ∀ (b : B) x y, form (b • x) y = b * form x y
  form_smul_right : ∀ (b : B) x y, form x (op b • y) = form x y * b
  form_smul_mid : ∀ (a : A) x y, form (op a • x) y = form x (a • y)
  /-- The index of the dual bases. -/
  ι : Type
  [fintype : Fintype ι]
  /-- Their degrees. -/
  d : ι → ℤ
  /-- The basis on one side. -/
  e : ι → P'.carrier
  /-- The basis on the other side. -/
  e' : ι → P.carrier
  e_mem : ∀ i, e i ∈ P'.deg (d i)
  e'_mem : ∀ i, e' i ∈ P.deg (-d i)
  sum_e : ∀ x, ∑ i, form x (e' i) • e i = x
  sum_e' : ∀ y, ∑ i, op (form (e i) y) • e' i = y

attribute [local instance] DualPairing.fintype

variable {P P'} (h : DualPairing P P')

/-- The sum `∑ F(e'ᵢ) ⊗ eᵢ` as an additive map. -/
def DualPairing.sumTmul (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory) :
    (P.carrier →ₗ[Bᵐᵒᵖ] ((FoamCat.Webster.toRight ψ hψ).obj N.obj : Type u)) →+
      BalancedTensorProduct B ((FoamCat.Webster.toRight ψ hψ).obj N.obj : Type u) P'.carrier :=
  AddMonoidHom.mk' (fun F => ∑ i, tmulHom (F (h.e' i)) (h.e i)) fun F F' => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.add_apply, map_add, AddMonoidHom.add_apply]

omit [GradedAlgebra 𝒜] in
/-- An element of `A` moves from the maps to the tensors. -/
theorem DualPairing.sumTmul_smul
    (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory) (a : A)
    (F : P.carrier →ₗ[Bᵐᵒᵖ] ((FoamCat.Webster.toRight ψ hψ).obj N.obj : Type u)) :
    h.sumTmul ψ hψ N (F.comp (DistribSMul.toLinearMap Bᵐᵒᵖ P.carrier a)) =
      rightAct (op a) (h.sumTmul ψ hψ N F) := by
  show ∑ i, tmulHom (F (a • h.e' i)) (h.e i) = rightAct (op a) (∑ i, tmulHom (F (h.e' i)) (h.e i))
  rw [map_sum]
  have hF : ∀ i, (tmulHom (F (a • h.e' i)) (h.e i) :
      BalancedTensorProduct B ((FoamCat.Webster.toRight ψ hψ).obj N.obj : Type u) P'.carrier) =
      ∑ j, tmulHom (F (h.e' j)) (h.form (op a • h.e j) (h.e' i) • h.e i) := fun i => by
    conv_lhs => rw [← h.sum_e' (a • h.e' i), map_sum, map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, tmulHom_smul, h.form_smul_mid]
  simp only [hF]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sum, h.sum_e, rightAct_tmul]

variable [Module.Finite k (RestrictScalars k A P.carrier)]
  [Module.Finite k (RestrictScalars k B P'.carrier)]

/-- The natural map `F ↦ ∑ F(e'ᵢ) ⊗ eᵢ`. -/
def DualPairing.toTensor :
    bimoduleHomFunctor φ hφ ψ hψ P ⟶ finiteBimoduleFunctor ψ hψ φ hφ P' where
  app N := ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
    { toFun := fun F => h.sumTmul ψ hψ N F
      map_add' := fun F F' => map_add (h.sumTmul ψ hψ N) F F'
      map_smul' := fun a F => h.sumTmul_smul ψ hψ N (unop (φ a)) F }
    fun t F hF => by
      show ∑ i, tmulHom (asHomMap F (h.e' i)) (h.e i) ∈
        tensorDeg P' ((FoamCat.Webster.toRight ψ hψ).obj N.obj) t
      exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨-h.d i + t, h.d i, _,
        hF _ _ (h.e'_mem i), _, h.e_mem i, by ring, rfl⟩)
  naturality N N' g := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun F =>
    (map_sum (tensorMap P' ((FoamCat.Webster.toRight ψ hψ).map g.hom))
      (fun i => tmulHom (asHomMap F (h.e' i)) (h.e i)) Finset.univ).symm)

/-- An element of `P` turns the tensors into elements of the module. -/
def DualPairing.evalTensor (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory)
    (y : P.carrier) :
    BalancedTensorProduct B ((FoamCat.Webster.toRight ψ hψ).obj N.obj : Type u) P'.carrier →+
      ((FoamCat.Webster.toRight ψ hψ).obj N.obj : Type u) :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun x => op (h.form x y) • m) fun x x' => by
        rw [map_add, AddMonoidHom.add_apply, MulOpposite.op_add, add_smul])
      fun m m' => AddMonoidHom.ext fun x => smul_add _ _ _)
    fun m b x => by
      show op (h.form x y) • op b • m = op (h.form (b • x) y) • m
      rw [h.form_smul_left, MulOpposite.op_mul, mul_smul]

/-- A bijective map of graded modules is an isomorphism. -/
theorem isIso_of_bijective {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) (hf : Function.Bijective f.1) :
    IsIso f := by
  have h : ∀ n x, x ∈ M.deg n ↔ f.1 x ∈ N.deg n := fun n x => ⟨f.2 n x, fun hx => by
    have h1 := GradedModuleCatB.map_component f n x
    rw [GradedModule.component_of_mem _ hx] at h1
    rw [← hf.1 h1]
    exact GradedModule.component_mem _ n x⟩
  exact (GradedModuleCatB.isoOfLinearEquiv (LinearEquiv.ofBijective f.1 hf) h).isIso_hom

/-- **Tensoring with one bimodule is the functor of maps out of the other.** -/
instance DualPairing.isIso_toTensor : IsIso (h.toTensor φ hφ ψ hψ) := by
  suffices hN : ∀ N, IsIso ((h.toTensor φ hφ ψ hψ).app N) from NatIso.isIso_of_isIso_app _
  intro N
  have : IsIso (ObjectProperty.ι _ |>.map ((h.toTensor φ hφ ψ hψ).app N)) := by
    refine isIso_of_bijective _ ⟨?_, ?_⟩
    · refine (injective_iff_map_eq_zero (h.sumTmul ψ hψ N)).2 fun F hF => LinearMap.ext fun y => ?_
      have h1 := congrArg (h.evalTensor ψ hψ N y) hF
      rw [map_zero] at h1
      refine Eq.trans ?_ h1
      rw [show h.sumTmul ψ hψ N F = ∑ i, tmulHom (F (h.e' i)) (h.e i) from rfl, map_sum]
      conv_lhs => rw [← h.sum_e' y, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul F _ _
    · show Function.Surjective (h.sumTmul ψ hψ N)
      intro t
      induction t using BalancedTensorProduct.tmul_induction with
      | zero => exact ⟨0, map_zero _⟩
      | add t t' ht ht' =>
        obtain ⟨⟨F, rfl⟩, ⟨F', rfl⟩⟩ := And.intro ht ht'
        exact ⟨F + F', map_add _ _ _⟩
      | tmul m x =>
        refine ⟨{ toFun := fun y => op (h.form x y) • m
                  map_add' := fun y y' => by rw [map_add, MulOpposite.op_add, add_smul]
                  map_smul' := fun b y => by
                    rw [← MulOpposite.op_unop b, h.form_smul_right, MulOpposite.op_mul, mul_smul]
                    rfl }, ?_⟩
        show ∑ i, tmulHom (op (h.form x (h.e' i)) • m) (h.e i) = tmulHom m x
        conv_rhs => rw [← h.sum_e x, map_sum]
        exact Finset.sum_congr rfl fun i _ => tmulHom_smul _ _ _
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

/-- **Tensoring with one bimodule is left adjoint to tensoring with the other.** -/
def DualPairing.adjunction (hφinv : ∀ a, unop (φ (unop (φ a))) = a)
    (hψinv : ∀ b, unop (ψ (unop (ψ b))) = b) :
    finiteBimoduleFunctor φ hφ ψ hψ P ⊣ finiteBimoduleFunctor ψ hψ φ hφ P' :=
  (FurtherTheory.WebsterCups.bimoduleAdjunction φ hφ ψ hψ P hφinv hψinv).ofNatIsoRight
    (asIso (h.toTensor φ hφ ψ hψ))

end FurtherNotions.WebsterTrace

end
