import Canon.Lemmas.KLR.StrandAdditionInduce

/-!
# The module induced from the regular module

For a degree-preserving homomorphism `φ : A → B` of graded rings that need not keep the unit:

* `GradedModuleCatB.subsingleton_induce_obj_of_map_one`: when `φ 1 = 0`, every induced module is
  zero;
* `GradedModuleCatB.nonempty_induce_regular_iso`: when `φ 1 = 1`, the module induced from the
  regular module of `A` is the regular module of `B`.
-/

universe u w w'

open CategoryTheory

namespace GradedModuleCatB

variable {A B : Type u} [Ring A] [Ring B] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {τ : Type w'} [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜]
  {ℬ : ℤ → τ} [GradedRing ℬ] (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)

/-- Induction along a homomorphism with `φ 1 = 0` kills every module. -/
theorem subsingleton_induce_obj_of_map_one (h : φ 1 = 0) (M : GradedModuleCatB 𝒜) :
    Subsingleton ((induce φ hφ).obj M) := by
  have h0 : ∀ y : (induce φ hφ).obj M, y = 0 := by
    intro y
    refine induce_induction φ M (motive := fun y => y = 0) rfl (fun y z hy hz => ?_)
      (fun b m => ?_) y
    · rw [hy, hz, add_zero]
    · rw [← one_smul A m, ← induceMk_mul_map, h, mul_zero]
      have h1 := induceMk_add_left φ M (0 : B) 0 m
      rwa [add_zero, left_eq_add] at h1
  exact ⟨fun y z => (h0 y).trans (h0 z).symm⟩

/-- When `φ 1 = 1`, the module induced from the regular module is the regular module: the class
of `b ⊗ a` goes to `b φ(a)`. -/
theorem nonempty_induce_regular_iso (h : φ 1 = 1) :
    Nonempty ((induce φ hφ).obj (regular 𝒜) ≅ regular ℬ) := by
  let f : (induce φ hφ).obj (regular 𝒜) ⟶ regular ℬ :=
    ⟨induceRegularMul φ, fun n y hy => by
      show induceRegularMul φ y ∈ ℬ n
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨i, j, b, m, hb, hm, hij, rfl⟩ := hy
        subst hij
        have hm' : φ m ∈ ℬ j := hφ j m hm
        show (b * φ m : B) ∈ ℬ (i + j)
        exact SetLike.GradedMul.mul_mem (A := ℬ) hb hm'
      | zero => exact (map_zero (induceRegularMul φ (𝒜 := 𝒜))).symm ▸ zero_mem (ℬ n)
      | add y z _ _ hy hz => exact (map_add (induceRegularMul φ (𝒜 := 𝒜)) y z).symm ▸ add_mem hy hz
      | neg y _ hy => exact (map_neg (induceRegularMul φ (𝒜 := 𝒜)) y).symm ▸ neg_mem hy⟩
  let g : regular ℬ ⟶ (induce φ hφ).obj (regular 𝒜) :=
    ⟨LinearMap.toSpanSingleton B _ (induceMk φ (regular 𝒜) (1 : B) (1 : A)), fun n (b : B) hb => by
      have h1 : induceMk φ (regular 𝒜) (b : B) (1 : A) ∈
          ((induce φ hφ).obj (regular 𝒜)).deg (n + 0) :=
        GradedModule.mk_tmul_mem_quotientTensorDeg ℬ (induceRel φ (regular 𝒜)) hb
          (show (1 : A) ∈ 𝒜 0 from SetLike.GradedOne.one_mem)
      rw [add_zero] at h1
      show b • induceMk φ (regular 𝒜) (1 : B) (1 : A) ∈
        ((induce φ hφ).obj (regular 𝒜)).deg n
      exact (induceMk_eq_smul φ (regular 𝒜) b (1 : A)) ▸ h1⟩
  refine ⟨⟨f, g, hom_ext_apply fun y => ?_, hom_ext_apply fun (b : B) => ?_⟩⟩
  · show g.1 (f.1 y) = y
    refine induce_induction φ (regular 𝒜)
      (motive := fun y : (induce φ hφ).obj (regular 𝒜) => g.1 (f.1 y) = y) ?_
      (fun y z hy hz => ?_) (fun b m => ?_) y
    · show g.1 (f.1 (0 : (induce φ hφ).obj (regular 𝒜))) = 0
      rw [map_zero, map_zero]
    · exact ((congrArg g.1 (map_add (induceRegularMul φ) y z)).trans
        (map_add g.1 (f.1 y) (f.1 z))).trans (congrArg₂ (· + ·) hy hz)
    · show (b * φ m) • induceMk φ (regular 𝒜) (1 : B) (1 : A) = induceMk φ (regular 𝒜) b m
      refine (smul_induceMk φ (regular 𝒜) (b * φ m) (1 : B) (1 : A)).trans ?_
      rw [mul_one]
      refine (induceMk_mul_map φ (regular 𝒜) b (m : A) (1 : A)).trans ?_
      exact congrArg (induceMk φ (regular 𝒜) b) (@mul_one A _ m)
  · show f.1 (g.1 b) = b
    show induceRegularMul φ (b • induceMk φ (regular 𝒜) (1 : B) (1 : A)) = b
    rw [map_smul]
    show (b : B) * (1 * φ 1) = b
    rw [one_mul, h, mul_one]

end GradedModuleCatB
