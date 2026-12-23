/-
Vacuum modules in tensor products of vacuum modules.
-/
import Canon.Lemmas.ConformalBlock.Integrable.VacuumUniversal
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TensorLevel
import Canon.Lemmas.FurtherProofs.LaszloLoops.Words

/-!
# The vacuum module of the sum of two levels

The tensor product of the vacuum modules of two levels contains that of the sum of the levels, and
the words of root loops act on it factor by factor.  So the vector of a word at the sum of the
levels is the tensor product of its vectors at the two levels.

## Main definitions

* `LaszloLoops.tensorRep`, `LaszloLoops.tensorHom`: the tensor product and the map to it.
* `LaszloLoops.formProduct`: the product of linear forms.

## Main results

* `LaszloLoops.tensorHom_seriesOperator`: words act factor by factor.
* `LaszloLoops.formProduct_loopOrbitVector`, `LaszloLoops.formProduct_mem_vacuaFibre`: products of
  vacua are vacua, with the products of the values at the vectors of words.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear
  QuantumRep.SUn FarTopology.ConformalBlocks Module.End

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloLoops

variable {N : ℕ} (hN : 2 ≤ N) (K K' : ℕ)

/-- The tensor product of two vacuum modules, a module of the sum of the levels. -/
abbrev tensorRep : LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N)
    ((K + K' : ℕ) : ℂ) (vacuumModule hN K ⊗[ℂ] vacuumModule hN K') :=
  (vacuumRep hN K).tensor (vacuumRep hN K') (Nat.cast_add K K').symm

/-- **The vacuum module of the sum of two levels** maps to the tensor product of the vacuum
modules, the vacuum vector to the product of the vacuum vectors. -/
theorem exists_hom_tensor :
    ∃ G : vacuumModule hN (K + K') →ₗ[ℂ] vacuumModule hN K ⊗[ℂ] vacuumModule hN K',
      G (slHighestVector hN (vacuumWeight hN (K + K'))) =
        slHighestVector hN (vacuumWeight hN K) ⊗ₜ slHighestVector hN (vacuumWeight hN K') ∧
      ∀ f x u, G (op (vacuumRep hN (K + K')) f x u) = op (tensorRep hN K K') f x (G u) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hone : VanishesBelow 0 (1 : LaurentSeries ℂ) := fun k hk => by
    rw [HahnSeries.coeff_one, if_neg hk.ne]
  have hv : ∀ (L : ℕ) f, VanishesBelow 0 f → ∀ x,
      op (vacuumRep hN L) f x (slHighestVector hN (vacuumWeight hN L)) = 0 := fun L f hf x =>
    slRep_apply_eq_zero_of_weight_zero hN _ rfl f hf x
  have hw : ∀ f, VanishesBelow 0 f → ∀ x, op (tensorRep hN K K') f x
      (slHighestVector hN (vacuumWeight hN K) ⊗ₜ slHighestVector hN (vacuumWeight hN K')) = 0 := by
    intro f hf x
    refine (tensor_apply_tmul _ _ _ _ _ _).trans ?_
    have h1 := hv K f hf x
    have h2 := hv K' f hf x
    rw [op] at h1 h2
    rw [h1, h2, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  have hnil := fun (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) =>
    exists_pow_tensor (vacuumRep hN K) (vacuumRep hN K') (Nat.cast_add K K').symm
      (slRep_rootLoop_pow_apply_eq_zero hN (vacuumWeight hN K) i j h m)
      (slRep_rootLoop_pow_apply_eq_zero hN (vacuumWeight hN K') i j h m)
  refine exists_hom_of_integrable (fun _ _ => rfl) 0
    (isIntegrableHighestWeight_slRep hN (vacuumWeight hN (K + K'))).2.1
    (fun f x hf => hv _ f (fun k hk => hf k hk.le) x) (fun i j h _ => hv _ 1 hone _)
    (fun i => (hv _ 1 hone _).trans (zero_smul ℂ _).symm) (slRep_eq_top_of_mem hN _)
    (slRep_rootLoop_pow_apply_eq_zero hN _) (tensorRep hN K K')
    (fun f x hf => hw f (fun k hk => hf k hk.le) x) (fun i j h _ => hw 1 hone _)
    (fun i => (hw 1 hone _).trans (zero_smul ℂ _).symm) (fun i => hnil _ _ _ _ _) (hnil _ _ _ _ _)

/-- The map of the vacuum module of the sum of two levels to the tensor product. -/
def tensorHom : vacuumModule hN (K + K') →ₗ[ℂ] vacuumModule hN K ⊗[ℂ] vacuumModule hN K' :=
  (exists_hom_tensor hN K K').choose

/-- The vacuum vector goes to the product of the vacuum vectors. -/
theorem tensorHom_slHighestVector :
    tensorHom hN K K' (slHighestVector hN (vacuumWeight hN (K + K'))) =
      slHighestVector hN (vacuumWeight hN K) ⊗ₜ slHighestVector hN (vacuumWeight hN K') :=
  (exists_hom_tensor hN K K').choose_spec.1

/-- The map respects the loops. -/
theorem tensorHom_op (f : LaurentSeries ℂ) (x : sl (Fin N) ℂ) (u : vacuumModule hN (K + K')) :
    tensorHom hN K K' (op (vacuumRep hN (K + K')) f x u) =
      op (tensorRep hN K K') f x (tensorHom hN K K' u) :=
  (exists_hom_tensor hN K K').choose_spec.2 f x u

/-- **Words act factor by factor.** -/
theorem tensorHom_seriesOperator (w : List (SeriesFactor N)) (u : vacuumModule hN (K + K')) :
    tensorHom hN K K' (seriesOperator hN (K + K') w u) = TensorProduct.map
      (seriesOperator hN K w).toLinearMap (seriesOperator hN K' w).toLinearMap
        (tensorHom hN K K' u) := by
  induction w with
  | nil => simp [seriesOperator]
  | cons f w ih =>
    have h := exists_pow_tensor (vacuumRep hN K) (vacuumRep hN K') (Nat.cast_add K K').symm
      (exists_vacuumRep_pow_eq_zero hN K f.1.2 f.2) (exists_vacuumRep_pow_eq_zero hN K' f.1.2 f.2)
    refine (map_locExp _ (tensorHom_op hN K K' f.2 (single f.1.1.1 f.1.1.2 f.1.2 (1 : ℂ)))
      (exists_vacuumRep_pow_eq_zero hN (K + K') f.1.2 f.2) h
      (seriesOperator hN (K + K') w u)).trans ?_
    rw [ih]
    generalize tensorHom hN K K' u = t
    induction t with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul a b =>
      exact locExp_bilin (TensorProduct.mk ℂ _ _) (fun a b => tensor_apply_tmul _ _ _ _ a b)
        (exists_vacuumRep_pow_eq_zero hN K f.1.2 f.2)
        (exists_vacuumRep_pow_eq_zero hN K' f.1.2 f.2) h _ _

/-- **The product of forms** on the vacuum modules of two levels, a form at the sum of the
levels. -/
def formProduct : Module.Dual ℂ (vacuumModule hN K) →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K') →ₗ[ℂ]
    Module.Dual ℂ (vacuumModule hN (K + K')) :=
  (TensorProduct.mk ℂ _ _).compr₂
    ((tensorHom hN K K').lcomp ℂ ℂ ∘ₗ TensorProduct.dualDistrib ℂ _ _)

variable {K K'}

/-- The product of two forms at a vector. -/
theorem formProduct_apply (φ : Module.Dual ℂ (vacuumModule hN K))
    (φ' : Module.Dual ℂ (vacuumModule hN K')) (u : vacuumModule hN (K + K')) :
    formProduct hN K K' φ φ' u = TensorProduct.dualDistrib ℂ _ _ (φ ⊗ₜ φ') (tensorHom hN K K' u) :=
  rfl

/-- **The rule of Leibniz** for loops on products of forms. -/
theorem formProduct_comp_op (φ : Module.Dual ℂ (vacuumModule hN K))
    (φ' : Module.Dual ℂ (vacuumModule hN K')) (f : LaurentSeries ℂ) (x : sl (Fin N) ℂ) :
    formProduct hN K K' φ φ' ∘ₗ op (vacuumRep hN (K + K')) f x =
      formProduct hN K K' (φ ∘ₗ op (vacuumRep hN K) f x) φ' +
        formProduct hN K K' φ (φ' ∘ₗ op (vacuumRep hN K') f x) := by
  ext u
  simp only [LinearMap.comp_apply, LinearMap.add_apply, formProduct_apply, tensorHom_op]
  generalize tensorHom hN K K' u = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a b =>
    rw [show op (tensorRep hN K K') f x (a ⊗ₜ b) = _ from tensor_apply_tmul _ _ _ _ a b, map_add]
    rfl

/-- **At the vector of a word** the product of two forms is the product of their values. -/
theorem formProduct_loopOrbitVector (φ : Module.Dual ℂ (vacuumModule hN K))
    (φ' : Module.Dual ℂ (vacuumModule hN K')) (w : List (RootFactor N)) :
    formProduct hN K K' φ φ' (loopOrbitVector hN (K + K') w) =
      φ (loopOrbitVector hN K w) * φ' (loopOrbitVector hN K' w) := by
  rw [formProduct_apply, loopOrbitVector_eq, loopOrbitVector_eq, loopOrbitVector_eq,
    tensorHom_seriesOperator, tensorHom_slHighestVector]
  rfl

/-- **Products of vacua are vacua.** -/
theorem formProduct_mem_vacuaFibre {g : ℕ}
    {h : FlatConnection.SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K h)
    {φ' : Module.Dual ℂ (vacuumModule hN K')} (hφ' : φ' ∈ vacuaFibre hN K' h) :
    formProduct hN K K' φ φ' ∈ vacuaFibre hN (K + K') h := by
  rw [vacuaFibre, Submodule.mem_dualAnnihilator] at hφ hφ' ⊢
  refine Submodule.span_le (p := LinearMap.ker (formProduct hN K K' φ φ')) |>.2 ?_
  rintro _ ⟨x, f, c, u, hf, hc, rfl⟩
  have h1 : φ ∘ₗ op (vacuumRep hN K) c x = 0 := LinearMap.ext fun v =>
    hφ _ (Submodule.subset_span ⟨x, f, c, v, hf, hc, rfl⟩)
  have h2 : φ' ∘ₗ op (vacuumRep hN K') c x = 0 := LinearMap.ext fun v =>
    hφ' _ (Submodule.subset_span ⟨x, f, c, v, hf, hc, rfl⟩)
  have h3 := LinearMap.congr_fun (formProduct_comp_op hN φ φ' c x) u
  rwa [h1, h2, map_zero, map_zero, LinearMap.zero_apply, add_zero] at h3

end LaszloLoops
