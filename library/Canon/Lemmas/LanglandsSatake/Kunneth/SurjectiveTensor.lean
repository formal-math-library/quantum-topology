import Canon.Lemmas.LanglandsSatake.Kunneth.SurjectiveKernels
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Divisibility passes to tensor products with free modules

Let elements `a` of a ring act linearly on a module `M` over a commutative ring `k`, and let `C`
be a free `k`-module. If each of the `a` is surjective on the common kernel of those before it in
`M`, the same holds in `M ⊗ C`, whose common kernels are the tensor products with `C` of those of
`M`.

## Main results

* `LanglandsSatake.surjectiveBelow_tensorProduct`
* `LanglandsSatake.killedBelow_tensorProduct_iff`
* `LanglandsSatake.surjectiveBelow_of_tensorEquiv`
-/

namespace LanglandsSatake

open scoped TensorProduct

variable {k : Type*} [CommRing k] {S : Type*} [Ring S] {d : ℕ} {a : Fin d → S}
  {M : Type*} [AddCommGroup M] [Module k M] [Module S M] [SMulCommClass k S M]
  {C : Type*} [AddCommGroup C] [Module k C]

/-- In a basis of the second factor an element of the ring acts on each coordinate. -/
theorem equivFinsuppOfBasisRight_smul {ι : Type*} [DecidableEq ι] (b : Module.Basis ι k C) (r : S)
    (x : M ⊗[k] C) (i : ι) :
    TensorProduct.equivFinsuppOfBasisRight b (r • x) i =
      r • TensorProduct.equivFinsuppOfBasisRight b x i := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m c =>
    simp only [TensorProduct.smul_tmul', TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    exact smul_comm _ _ _
  | add x y hx hy => simp [hx, hy]

/-- An element is killed if and only if its coordinates are. -/
theorem killedBelow_tensorProduct_iff_coord {ι : Type*} [DecidableEq ι] (b : Module.Basis ι k C)
    (j : ℕ) (x : M ⊗[k] C) : KilledBelow a j x ↔
      ∀ i, KilledBelow a j (TensorProduct.equivFinsuppOfBasisRight b x i) := by
  refine ⟨fun h i l hl => ?_, fun h l hl => ?_⟩
  · rw [← equivFinsuppOfBasisRight_smul b (a l) x i, h l hl, map_zero, Finsupp.zero_apply]
  · refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)
    rw [equivFinsuppOfBasisRight_smul, h i l hl, map_zero, Finsupp.zero_apply]

variable [Module.Free k C]

/-- **Divisibility in a tensor product.** -/
theorem surjectiveBelow_tensorProduct (h : SurjectiveBelow a M) :
    SurjectiveBelow a (M ⊗[k] C) := by
  classical
  intro i x hx
  let b := Module.Free.chooseBasis k C
  let e := TensorProduct.equivFinsuppOfBasisRight (M := M) b
  choose y hy hky using fun t => h i (e x t) ((killedBelow_tensorProduct_iff_coord b _ x).1 hx t)
  let z := Finsupp.onFinset (e x).support (fun t => if e x t = 0 then 0 else y t) fun t ht =>
    Finsupp.mem_support_iff.2 fun h0 => ht (if_pos h0)
  refine ⟨e.symm z, e.injective (Finsupp.ext fun t => ?_),
    (killedBelow_tensorProduct_iff_coord b _ _).2 fun t => ?_⟩
  · rw [equivFinsuppOfBasisRight_smul, e.apply_symm_apply, Finsupp.onFinset_apply]
    split_ifs with h0
    · rw [smul_zero, h0]
    · exact hy t
  · change KilledBelow a i (e (e.symm z) t)
    rw [e.apply_symm_apply, Finsupp.onFinset_apply]
    split_ifs with h0
    · exact fun l _ => smul_zero _
    · exact hky t

/-- The common kernels of a tensor product are the tensor products of the common kernels. -/
theorem killedBelow_tensorProduct_iff {j : ℕ} (K : Submodule k M)
    (hK : ∀ m, m ∈ K ↔ KilledBelow a j m) (x : M ⊗[k] C) :
    KilledBelow a j x ↔ x ∈ LinearMap.range (K.subtype.rTensor C) := by
  classical
  constructor
  · intro hx
    let b := Module.Free.chooseBasis k C
    let e := TensorProduct.equivFinsuppOfBasisRight (M := M) b
    rw [← e.symm_apply_apply x, TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    refine Submodule.sum_mem _ fun t _ => ⟨⟨e x t, ?_⟩ ⊗ₜ b t, rfl⟩
    exact (hK _).2 ((killedBelow_tensorProduct_iff_coord b j x).1 hx t)
  · rintro ⟨y, rfl⟩ l hl
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul m c =>
      rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
      change (a l • (m : M)) ⊗ₜ[k] c = 0
      rw [(hK m).1 m.2 l hl, TensorProduct.zero_tmul]
    | add u v hu hv => rw [map_add, smul_add, hu, hv, add_zero]

/-- Divisibility in a module that is a tensor product, the actions corresponding. -/
theorem surjectiveBelow_of_tensorEquiv {S' : Type*} [Ring S'] {a' : Fin d → S'} {N : Type*}
    [AddCommGroup N] [Module S' N] (e : M ⊗[k] C ≃+ N)
    (he : ∀ l x, e (a l • x) = a' l • e x) (h : SurjectiveBelow a M) :
    SurjectiveBelow a' N := by
  intro i x hx
  obtain ⟨y, hy, hky⟩ := surjectiveBelow_tensorProduct (C := C) h i (e.symm x) fun l hl =>
    e.injective (by rw [he, e.apply_symm_apply, hx l hl, map_zero])
  exact ⟨e y, by rw [← he, hy, e.apply_symm_apply],
    fun l hl => by rw [← he, hky l hl, map_zero]⟩

end LanglandsSatake
