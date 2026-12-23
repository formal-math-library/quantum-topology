import Canon.FoamCategories.Webster.DerivedTensor
import Canon.Lemmas.FoamCategories.Webster.ScalarTensor

/-!
# Tensoring with a bimodule free on one central generator

If `u` is a vector of degree `0` of a bimodule over an algebra on both sides, `a ↦ a • u` is
bijective and the algebra acts alike on `u` from both sides, then tensoring with the bimodule is
the identity when one involution reads both sides.

## Main results

* `FoamCat.Webster.freeTensorIso`: tensoring with such a bimodule is the identity.
-/

universe u v

open CategoryTheory MulOpposite

namespace FoamCat.Webster

open RightGradedModuleCat.GradedBimodule (balanced_ext tmulHom_smul rightAct rightAct_tmul)

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (hinv : ∀ a, unop (φ (unop (φ a))) = a)
  (P : RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ) {u₀ : P.carrier} (hu : u₀ ∈ P.deg 0)
  (g : P.carrier →ₗ[A] A) (hg : ∀ p, g p • u₀ = p) (hgu : g u₀ = 1)
  (hcomm : ∀ a : A, op a • u₀ = a • u₀)

include hu hg hgu in
/-- The coordinate keeps the degree. -/
theorem coord_mem {z : ℤ} {p : P.carrier} (hp : p ∈ P.deg z) : g p ∈ 𝒜 z := by
  classical
  let R := GradedModuleCatB.regular 𝒜
  let _ : DirectSum.Decomposition 𝒜 := inferInstance
  have hdec := DirectSum.sum_support_decompose 𝒜 (g p)
  have hsmul : ∀ n, (DirectSum.decompose 𝒜 (g p) n : A) • u₀ ∈ P.deg n := fun n => by
    simpa using P.smul_mem (SetLike.coe_mem (DirectSum.decompose 𝒜 (g p) n)) hu
  have hne : ∀ n, n ≠ z → (DirectSum.decompose 𝒜 (g p) n : A) = 0 := fun n hn => by
    have h1 : GradedModule.component P.isInternal n p =
        ∑ m ∈ (DirectSum.decompose 𝒜 (g p)).support,
          GradedModule.component P.isInternal n ((DirectSum.decompose 𝒜 (g p) m : A) • u₀) := by
      rw [← map_sum, ← Finset.sum_smul, hdec, hg]
    rw [Finset.sum_eq_single n
      (fun m _ hm => GradedModule.component_of_mem_ne P.isInternal (hsmul m) hm)
      (fun h => by rw [DFinsupp.notMem_support_iff.1 h, ZeroMemClass.coe_zero, zero_smul, map_zero]),
      GradedModule.component_of_mem P.isInternal (hsmul n),
      GradedModule.component_of_mem_ne P.isInternal hp hn.symm] at h1
    have h2 := congrArg g h1
    rw [map_zero, map_smul, hgu, smul_eq_mul, mul_one] at h2
    exact h2.symm
  rw [← hdec]
  refine Submodule.sum_mem _ fun n _ => ?_
  by_cases hn : n = z
  · exact hn ▸ SetLike.coe_mem _
  · rw [hne n hn]; exact (𝒜 z).zero_mem

/-- The map `m ⊗ p ↦ φ (g p) m`. -/
noncomputable def freeAct (M : GradedModuleCatB 𝒜) :
    (bimoduleFunctor φ hφ φ hφ P).obj M →+ M :=
  BalancedTensorProduct.lift (R := A) (M := ((toRight φ hφ).obj M : Type u)) (N := P.carrier)
    (AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
        (fun p : P.carrier => unop (φ (g p)) • (show M from m))
        fun p q => (congrArg (· • (show M from m))
          ((congrArg unop ((congrArg φ (map_add g p q)).trans (map_add φ _ _))).trans
            (unop_add _ _))).trans (add_smul _ _ _))
      fun _ _ => AddMonoidHom.ext fun _ => smul_add (A := M) _ _ _)
    fun m a p => by
      show unop (φ (g p)) • unop (φ a) • (show M from m) = unop (φ (g (a • p))) • (show M from m)
      rw [map_smul, smul_eq_mul, map_mul, unop_mul, mul_smul]

/-- Its value on a tensor. -/
theorem freeAct_tensorOf (M : GradedModuleCatB 𝒜) (m : M) (p : P.carrier) :
    freeAct φ hφ P g M (tensorOf φ hφ φ hφ P M m p) = unop (φ (g p)) • m :=
  rfl

include hg in
/-- A tensor is a tensor with the generator. -/
theorem tensorOf_eq (M : GradedModuleCatB 𝒜) (m : M) (p : P.carrier) :
    tensorOf φ hφ φ hφ P M m p = tensorOf φ hφ φ hφ P M (unop (φ (g p)) • m) u₀ := by
  refine Eq.trans (congrArg (tensorOf φ hφ φ hφ P M m) (hg p).symm) ?_
  exact (tmulHom_smul (asRight φ hφ M m) (g p) u₀).symm

include hinv hg hgu hcomm in
/-- It commutes with the left action. -/
theorem freeAct_smul (M : GradedModuleCatB 𝒜) (b : A)
    (x : (bimoduleFunctor φ hφ φ hφ P).obj M) :
    freeAct φ hφ P g M (b • x) = b • freeAct φ hφ P g M x := by
  refine DFunLike.congr_fun (balanced_ext
    (f := (freeAct φ hφ P g M).comp (rightAct (A := A) (φ b)))
    (g := (DistribSMul.toAddMonoidHom M.carrier b).comp (freeAct φ hφ P g M)) fun m p => ?_) x
  refine (congrArg (freeAct φ hφ P g M) (rightAct_tmul _ _ _)).trans ?_
  refine (freeAct_tensorOf φ hφ P g M (show M from m) _).trans ?_
  have h : g (φ b • p) = g p * unop (φ b) := by
    conv_lhs => rw [← hg p, ← op_unop (φ b), ← smul_comm (g p) (op (unop (φ b))) u₀, hcomm,
      map_smul, map_smul, hgu]
    rw [smul_eq_mul, smul_eq_mul, mul_one]
  show unop (φ (g (φ b • p))) • (show M from m) = b • unop (φ (g p)) • (show M from m)
  rw [h, map_mul, unop_mul, hinv, mul_smul]

include hinv hu hg hgu hcomm in
/-- Tensoring with such a bimodule is the identity. -/
noncomputable def freeTensorIso :
    bimoduleFunctor φ hφ φ hφ P ≅ 𝟭 (GradedModuleCatB 𝒜) :=
  NatIso.ofComponents (fun M =>
    { hom := ⟨{ toFun := freeAct φ hφ P g M, map_add' := map_add _
                map_smul' := freeAct_smul φ hφ hinv P g hg hgu hcomm M }, fun z x hx => by
          induction hx using AddSubgroup.closure_induction with
          | mem x h =>
            obtain ⟨a, b, m, hm, p, hp, rfl, rfl⟩ := h
            have h := M.smul_mem (hφ b _ (coord_mem P hu g hg hgu hp)) hm
            rw [add_comm] at h
            exact h
          | zero => exact (map_zero (freeAct φ hφ P g M)).symm ▸ (M.deg z).zero_mem
          | add x y _ _ hx hy =>
            exact (map_add (freeAct φ hφ P g M) x y).symm ▸ (M.deg z).add_mem hx hy
          | neg x _ hx => exact (map_neg (freeAct φ hφ P g M) x).symm ▸ (M.deg z).neg_mem hx⟩
      inv := ⟨{ toFun := fun m => tensorOf φ hφ φ hφ P M m u₀
                map_add' := fun m m' => tensorOf_add φ hφ φ hφ P M m m' u₀
                map_smul' := fun b m => by
                  show tensorOf φ hφ φ hφ P M (b • m) u₀ = rightAct (A := A) (φ b) _
                  refine Eq.trans ?_ (rightAct_tmul _ _ _).symm
                  show _ = tensorOf φ hφ φ hφ P M m (φ b • u₀)
                  have h : g (φ b • u₀) = unop (φ b) := by
                    conv_lhs => rw [← op_unop (φ b), hcomm, map_smul, hgu, smul_eq_mul, mul_one]
                  rw [tensorOf_eq φ hφ P g hg M m (φ b • u₀), h, hinv] },
        fun z m hm => by
          have h : tensorOf φ hφ φ hφ P M m u₀ ∈
              ((bimoduleFunctor φ hφ φ hφ P).obj M).deg (z + 0) :=
            AddSubgroup.subset_closure ⟨z, 0, m, hm, u₀, hu, rfl, rfl⟩
          rwa [add_zero] at h⟩
      hom_inv_id := Subtype.ext (LinearMap.ext fun x => by
        refine DFunLike.congr_fun (balanced_ext
          (f := ((tensorOf φ hφ φ hφ P M).flip u₀).comp (freeAct φ hφ P g M))
          (g := AddMonoidHom.id _) fun m p => ?_) x
        exact (tensorOf_eq φ hφ P g hg M (show M from m) p).symm)
      inv_hom_id := Subtype.ext (LinearMap.ext fun m => by
        show unop (φ (g u₀)) • m = m
        rw [hgu, map_one, unop_one, one_smul]) })
    fun {M N} f => Subtype.ext (LinearMap.ext fun x => DFunLike.congr_fun (balanced_ext
      (f := (freeAct φ hφ P g N).comp
        (LinearMap.toAddMonoidHom ((bimoduleFunctor φ hφ φ hφ P).map f).1))
      (g := (LinearMap.toAddMonoidHom f.1).comp (freeAct φ hφ P g M))
      fun m p => (map_smul f.1 _ (show M from m)).symm) x)

include hinv hu hg hgu hcomm in
/-- On finite-dimensional modules it is the identity as well. -/
noncomputable def finiteFreeTensorIso [Module.Finite k (RestrictScalars k A P.carrier)] :
    finiteBimoduleFunctor φ hφ φ hφ P ≅
      𝟭 (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _ ((freeTensorIso φ hφ hinv P hu g hg hgu hcomm).app M.obj))
    fun f => ObjectProperty.hom_ext _
      ((freeTensorIso φ hφ hinv P hu g hg hgu hcomm).hom.naturality f.hom)

end FoamCat.Webster
