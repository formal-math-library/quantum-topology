/-
Commutative algebras as modules over the category with one object.
-/
import Canon.Lemmas.ChainFactorization.OnePointModules
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Commutative algebras as functors to complexes

A commutative `ℚ`-algebra, placed in degree zero, is a symmetric monoidal functor from the category
with one object and morphisms `ℚ` to complexes.  It is split up to homology exactly when the
multiplication `S ⊗ S ⟶ S` is bijective.
-/

noncomputable section

namespace ChainFactorization.OnePoint

open CategoryTheory DGSymmetricMonoidalCategory
open scoped TensorProduct

variable (S : Type) [CommRing S] [Algebra ℚ S]

/-- The algebra in degree zero. -/
def algebraDeg (n : ℤ) : Submodule ℚ S := if n = 0 then ⊤ else ⊥

variable {S} in
theorem mem_algebraDeg {n : ℤ} {x : S} : x ∈ algebraDeg S n ↔ n = 0 ∨ x = 0 := by
  unfold algebraDeg
  split_ifs with h <;> simp [h]

/-- The decomposition of the algebra into its graded pieces. -/
@[instance_reducible]
def algebraDecomposition : DirectSum.Decomposition (algebraDeg S) :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.lof ℚ ℤ (fun n => algebraDeg S n) 0 ∘ₗ
      LinearMap.id.codRestrict (algebraDeg S 0) fun _ => mem_algebraDeg.2 (.inl rfl))
    (by ext; simp)
    (by
      refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
      obtain ⟨x, hx⟩ := x
      rcases mem_algebraDeg.1 hx with rfl | rfl
      · simp; rfl
      · rw [show (⟨0, hx⟩ : algebraDeg S i) = 0 from rfl, map_zero, map_zero])

variable {S} in
theorem mul_mem_algebraDeg {p q : ℤ} {x y : S} (hx : x ∈ algebraDeg S p) (hy : y ∈ algebraDeg S q) :
    x * y ∈ algebraDeg S (p + q) := by
  rcases mem_algebraDeg.1 hx with rfl | rfl
  · rcases mem_algebraDeg.1 hy with rfl | rfl <;> simp [mem_algebraDeg]
  · simp

variable {S} in
theorem sign_smul_algebra {p : ℤ} {x : S} (hx : x ∈ algebraDeg S p) (q : ℤ) (y : S) :
    (p * q).negOnePow • (x * y) = x * y := by
  rcases mem_algebraDeg.1 hx with rfl | rfl <;> simp

/-- The algebra as a functor to complexes. -/
def ofAlgebra : LeftModule.{0, 0, 0, 0} ℚ OnePoint where
  obj _ := ModuleCat.of ℚ S
  deg _ := algebraDeg S
  decomposition _ := algebraDecomposition S
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  act := LinearMap.lsmul ℚ S
  act_mem := by
    intro _ _ p q f m hf hm
    refine (show ∀ (f : ℚ) (m : S), f ∈ deg p → m ∈ algebraDeg S q → f • m ∈ algebraDeg S (q + p)
      from fun f m hf hm => ?_) f m hf hm
    rcases mem_deg.1 hf with rfl | rfl
    · rw [add_zero]; exact Submodule.smul_mem _ _ hm
    · rw [zero_smul]; exact zero_mem _
  d_act := by
    intro _ _ p f m _
    exact (show ∀ (f : ℚ) (m : S), (0 : S) = (0 : ℚ) • m + p.negOnePow • (f • (0 : S)) from
      fun f m => by simp) f m
  act_id m := one_smul ℚ (m : S)
  act_comp f g m :=
    (show ∀ (f g : ℚ) (m : S), (f * g) • m = g • f • m from
      fun f g m => by rw [smul_smul, mul_comm]) f g m
  μ _ _ := LinearMap.mul' ℚ S
  μ_mem := fun hm hm' => by
    rw [LinearMap.mul'_apply]; exact mul_mem_algebraDeg hm hm'
  d_μ := by
    intro _ _ p m m' _
    simp only [LinearMap.zero_apply, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero,
      add_zero, smul_zero]
  μ_act := by
    intro _ _ _ _ p q f g m m' hm _
    exact (show ∀ (f g : ℚ) (m m' : S), m ∈ algebraDeg S p → f • m * g • m' =
      (p * q).negOnePow • ((f * g) • (m * m')) from fun f g m m' h => by
        rw [← smul_mul_assoc, sign_smul_algebra (Submodule.smul_mem _ _ h), smul_mul_smul_comm,
          smul_mul_assoc]) f g m m' hm
  μ_assoc m m' m'' :=
    (show ∀ a b c : S, (1 : ℚ) • (a * b * c) = a * (b * c) from
      fun a b c => by rw [one_smul, mul_assoc]) m m' m''
  μ_braiding := by
    intro _ _ p q m m' hm _
    exact (show ∀ a b : S, a ∈ algebraDeg S p → (1 : ℚ) • (a * b) = (p * q).negOnePow • (b * a) from
      fun a b h => by rw [one_smul, mul_comm b, sign_smul_algebra h]) m m' hm

/-- The functor of an algebra is h-split exactly when its multiplication is bijective. -/
theorem isHSplit_ofAlgebra :
    IsHSplit (ofAlgebra S) ↔ Function.Bijective (LinearMap.mul' ℚ S) := by
  have hd : tensorD (ofAlgebra S).toComplexFamily (ofAlgebra S).toComplexFamily pt pt = 0 := by
    show TensorProduct.map 0 LinearMap.id + TensorProduct.map _ 0 = 0
    rw [TensorProduct.map_zero_left, TensorProduct.map_zero_right, add_zero]
  have key : IsHSplit (ofAlgebra S) ↔
      IsHomologyIso (0 : S ⊗[ℚ] S →ₗ[ℚ] S ⊗[ℚ] S) (0 : S →ₗ[ℚ] S) (LinearMap.mul' ℚ S) :=
    ⟨fun h => hd ▸ h pt pt, fun h a a' => hd.symm ▸ h⟩
  rw [key]
  refine ⟨fun ⟨_, hi, hs⟩ => ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun z => ?_⟩,
    fun h => ⟨by rw [LinearMap.comp_zero, LinearMap.zero_comp], fun x _ hx => ⟨0, ?_⟩,
      fun z _ => ?_⟩⟩
  · obtain ⟨w, hw⟩ := hi x rfl ⟨0, hx.symm⟩
    exact hw.symm
  · obtain ⟨x, -, w, hw⟩ := hs z rfl
    exact ⟨x, (sub_eq_zero.1 hw.symm).symm⟩
  · obtain ⟨w, hw⟩ := hx
    exact (h.1 (hw.symm.trans (map_zero _).symm)).symm
  · obtain ⟨x, hx⟩ := h.2 z
    exact ⟨x, rfl, 0, (sub_eq_zero.2 hx.symm).symm⟩

end ChainFactorization.OnePoint

end
