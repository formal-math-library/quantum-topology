/-
The pivotal structure of the weight representations of the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.HadicRankOne
import Canon.QuantumGroup.HadicWeightRepBraiding
import Canon.QuantumGroup.HadicWeightRepDual
import Mathlib.LinearAlgebra.Contraction

/-!
# The pivotal structure of the weight representations

The square of the antipode of the h-adic quantum group is the conjugation by the operator that
multiplies the vectors of weight `l` by `q ^ f l`, for every linear form `f` with
`f (α i) = (α i, α i)`. So there is a morphism from a weight representation to its double dual,
which is natural and compatible with tensor products.

## Main definitions

* `FurtherNotions.weightTwist f W`: the operator `q ^ f l` on the vectors of weight `l`.
* `FurtherNotions.pivot hf W`: the morphism from a representation to its double dual.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep

noncomputable section

namespace FurtherNotions

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
  (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥) [IsCartanForm B α]

/-- There is a linear form on the weights with the value `(α i, α i)` at each simple root. -/
theorem exists_rootNorm : ∃ f : Module.Dual ℂ (Module.Dual ℂ 𝔥), ∀ i, f (α i) = B (α i) (α i) := by
  have h : LinearIndependent ℂ α := IsCartanForm.linearIndependent B
  obtain ⟨f, hf⟩ := LinearMap.exists_extend
    ((Finsupp.linearCombination ℂ fun i => B (α i) (α i)) ∘ₗ h.repr)
  refine ⟨f, fun i => ?_⟩
  have := LinearMap.congr_fun hf ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    h.repr_eq_single i _ rfl] at this
  simpa using this

variable {B α} [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} [Fact (∀ i, α i ∈ Λ)]
  (f : Module.Dual ℂ (Module.Dual ℂ 𝔥)) {W W' : HadicWeightRep Λ B α}

/-- The operator that multiplies the vectors of weight `l` by `q ^ f l`. -/
def weightTwist (W : HadicWeightRep Λ B α) : Module.End ℂ⟦X⟧ W.M :=
  weightExtend W fun l => (hadicPow (f l) : ℂ⟦X⟧) • (weightSpace W.H l).subtype

theorem weightTwist_apply {l : Module.Dual ℂ 𝔥} {v : W.M} (hv : v ∈ weightSpace W.H l) :
    weightTwist f W v = (hadicPow (f l) : ℂ⟦X⟧) • v :=
  weightExtend_apply W _ hv

/-- The twist is natural. -/
theorem hom_weightTwist (g : W ⟶ W') (v : W.M) :
    g.hom (weightTwist f W v) = weightTwist f W' (g.hom v) := by
  refine LinearMap.congr_fun (f := g.hom ∘ₗ weightTwist f W) (g := weightTwist f W' ∘ₗ g.hom)
    (ext_of_iSup_weightSpace W.iSup_weightSpace fun l v hv => ?_) v
  have h : g.hom v ∈ weightSpace W'.H l := mem_weightSpace.2 fun x => by
    rw [← map_smul, ← mem_weightSpace.1 hv x]
    exact (LinearMap.congr_fun (g.comm_H x) v).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, weightTwist_apply f hv, weightTwist_apply f h,
    map_smul]

/-- The twist of a tensor product. -/
theorem weightTwist_tmul (v : W.M) (w : W'.M) :
    weightTwist f (W ⊗ W') (v ⊗ₜ[ℂ⟦X⟧] w) = weightTwist f W v ⊗ₜ[ℂ⟦X⟧] weightTwist f W' w := by
  refine LinearMap.congr_fun (f := (weightTwist f (W ⊗ W') : Module.End ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] W'.M)))
    (g := TensorProduct.map (weightTwist f W) (weightTwist f W'))
    (ext_tmul_weight W W' fun l m v w hv hw => ?_) (v ⊗ₜ w)
  have h : (hadicPow (f (l + m)) : ℂ⟦X⟧) • (v ⊗ₜ[ℂ⟦X⟧] w) =
      weightTwist f W v ⊗ₜ[ℂ⟦X⟧] weightTwist f W' w := by
    rw [weightTwist_apply f hv, weightTwist_apply f hw, TensorProduct.smul_tmul_smul,
      ← Units.val_mul, ← hadicPow_add, ← map_add]
  exact (weightTwist_apply f (W := W ⊗ W') (tmul_mem_weightSpace W W' hv hw)).trans h

/-- The trivial representation is not twisted. -/
theorem weightTwist_trivial (r : ℂ⟦X⟧) : weightTwist f (trivial Λ B α) r = r := by
  have h : (r : (trivial Λ B α).M) ∈ weightSpace (trivial Λ B α).H 0 :=
    (weightSpace_zero_zero (𝔥 := 𝔥) (V := ℂ⟦X⟧)).ge Submodule.mem_top
  refine (weightTwist_apply f (W := trivial Λ B α) h).trans ?_
  rw [map_zero, hadicPow_zero, Units.val_one]
  exact one_smul ℂ⟦X⟧ r

/-- The twists of a form and of a vector cancel. -/
theorem contractLeft_weightTwist (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    contractLeft ℂ⟦X⟧ W.M (weightTwist f (dual W) φ ⊗ₜ[ℂ⟦X⟧] weightTwist f W v) = φ v := by
  let L : Module.Dual ℂ⟦X⟧ W.M →ₗ[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ W.M := weightTwist f (dual W)
  have key {m : Module.Dual ℂ 𝔥} {φ : Module.Dual ℂ⟦X⟧ W.M} (hφ : φ ∈ weightSpace (dualH W) m) :
      L φ ∘ₗ weightTwist f W = φ := by
    refine ext_of_iSup_weightSpace W.iSup_weightSpace fun l v hv => ?_
    have hL : L φ = (hadicPow (f m) : ℂ⟦X⟧) • φ := weightTwist_apply f (W := dual W) hφ
    rw [LinearMap.comp_apply, hL, weightTwist_apply f hv, LinearMap.smul_apply, map_smul]
    by_cases h : l = -m
    · rw [smul_smul, h, map_neg, ← Units.val_mul, ← hadicPow_add, add_neg_cancel, hadicPow_zero,
        Units.val_one, one_smul]
    · rw [eq_zero_of_mem_weightSpace_dualH W hφ hv h, smul_zero, smul_zero]
  exact LinearMap.congr_fun (LinearMap.congr_fun (f := (LinearMap.lcomp ℂ⟦X⟧ ℂ⟦X⟧
    (weightTwist f W)) ∘ₗ L) (g := LinearMap.id)
    (ext_of_iSup_weightSpace (iSup_weightSpace_dualH W) fun m φ hφ => key hφ) φ) v

/-- The **pivotal structure**: the morphism from a weight representation to its double dual that
evaluates forms at the twisted vectors. -/
def pivot {f : Module.Dual ℂ (Module.Dual ℂ 𝔥)} (hf : ∀ i, f (α i) = B (α i) (α i))
    (W : HadicWeightRep Λ B α) : W ⟶ dual (dual W) where
  hom := Module.Dual.eval ℂ⟦X⟧ W.M ∘ₗ weightTwist f W
  comm_H x := by
    refine ext_of_iSup_weightSpace W.iSup_weightSpace fun l v hv => LinearMap.ext
      fun (φ : Module.Dual ℂ⟦X⟧ W.M) => ?_
    change φ (weightTwist f W (W.H x v)) = -(-φ (W.H x (weightTwist f W v)))
    simp only [neg_neg, weightTwist_apply f hv, mem_weightSpace.1 hv x, map_smul]
    exact smul_comm _ _ _
  comm_E i := by
    refine ext_of_iSup_weightSpace W.iSup_weightSpace fun l v hv => LinearMap.ext
      fun (φ : Module.Dual ℂ⟦X⟧ W.M) => ?_
    change φ (weightTwist f W (W.E i v)) =
      -(-φ (W.K (- -α i) (W.E i (W.K (-α i) (weightTwist f W v)))))
    have h := E_mem_weightSpace W i hv
    simp only [neg_neg, weightTwist_apply f hv, weightTwist_apply f h, map_smul, map_add, hf,
      W.K_apply _ _ _ hv, W.K_apply _ _ _ h, smul_smul, ← Units.val_mul, ← hadicPow_add,
      pairing_neg_right, pairing_add_left, pairing_self]
    congr 3
    ring
  comm_F i := by
    refine ext_of_iSup_weightSpace W.iSup_weightSpace fun l v hv => LinearMap.ext
      fun (φ : Module.Dual ℂ⟦X⟧ W.M) => ?_
    change φ (weightTwist f W (W.F i v)) =
      -(-φ (W.K (α i) (W.F i (W.K (-α i) (weightTwist f W v)))))
    have h := F_mem_weightSpace W i hv
    simp only [neg_neg, weightTwist_apply f hv, weightTwist_apply f h, map_smul, map_sub, hf,
      W.K_apply _ _ _ hv, W.K_apply _ _ _ h, smul_smul, ← Units.val_mul, ← hadicPow_add,
      pairing_neg_right, pairing_sub_left, pairing_self]
    congr 3
    ring

end FurtherNotions
