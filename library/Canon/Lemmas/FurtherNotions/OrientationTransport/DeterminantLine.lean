/-
Generators of determinant lines.
-/
import Canon.FurtherNotions.Agreement.OrientationTransport

/-!
# Generators of determinant lines

A basis of a space of finite dimension gives a generator of its determinant line and one of the dual
line.  Here is how these generators, and those of the determinant line of an operator, depend on the
bases.

## Main results

* `FurtherNotions.OrientationTransport.exists_smul_wedge_eq`: the determinant line is a line.
* `FurtherNotions.OrientationTransport.gen_eq_smul`: change of the bases.
-/

open Module Set
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.OrientationTransport

section Lines

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] {m n : ℕ}

/-- The value of the dual generator of one basis on the generator of another is the
determinant. -/
theorem wedgeDual_wedge (a a' : Basis (Fin m) ℝ A) : wedgeDual a (wedge a') = a.det a' := by
  refine (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
    (a.reindex (finCongr (finrank_eq_of_basis a).symm)).det
    (a' ∘ Fin.cast (finrank_eq_of_basis a'))).trans ?_
  rw [Basis.det_reindex]
  congr 1

/-- The generator of a basis is not zero. -/
theorem wedge_ne_zero (a : Basis (Fin m) ℝ A) : wedge a ≠ 0 := fun h => by
  have h1 := wedgeDual_wedge a a
  rw [h, map_zero, Basis.det_self] at h1
  exact zero_ne_one h1

/-- Every element of the determinant line is a multiple of the generator of a basis. -/
theorem exists_smul_wedge_eq (a : Basis (Fin m) ℝ A) (x : detLine ℝ A) :
    ∃ c : ℝ, c • wedge a = x := by
  have := Module.Finite.of_basis a
  have h1 : finrank ℝ (detLine ℝ A) = 1 := by
    show finrank ℝ (⋀[ℝ]^(finrank ℝ A) A) = 1
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  exact (finrank_eq_one_iff_of_nonzero' _ (wedge_ne_zero a)).1 h1 x

/-- The generators of two bases differ by the determinant. -/
theorem wedge_eq_smul (a a' : Basis (Fin m) ℝ A) : wedge a' = a.det a' • wedge a := by
  obtain ⟨c, hc⟩ := exists_smul_wedge_eq a (wedge a')
  rw [← wedgeDual_wedge a a', ← hc, map_smul, wedgeDual_wedge, Basis.det_self, smul_eq_mul, mul_one]

/-- The dual generators of two bases differ by the inverse determinant. -/
theorem wedgeDual_eq_smul (a a' : Basis (Fin m) ℝ A) : wedgeDual a' = a'.det a • wedgeDual a := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, rfl⟩ := exists_smul_wedge_eq a x
  rw [map_smul, LinearMap.smul_apply, map_smul, wedgeDual_wedge, wedgeDual_wedge, Basis.det_self]
  simp only [smul_eq_mul]
  ring

/-- Change of the bases in a generator of `det A ⊗ (det B)^*`. -/
theorem gen_eq_smul (a a' : Basis (Fin m) ℝ A) (b b' : Basis (Fin n) ℝ B) :
    gen a' b' = (a.det a' * b'.det b) • gen a b := by
  rw [gen, wedge_eq_smul a a', wedgeDual_eq_smul b b', TensorProduct.smul_tmul_smul, gen]

/-- A generator of the line `det A ⊗ (det B)^*` determines its coefficient. -/
theorem smul_gen_inj (a : Basis (Fin m) ℝ A) (b : Basis (Fin n) ℝ B) {c c' : ℝ} :
    c • gen a b = c' • gen a b ↔ c = c' := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 := congrArg (wedgeDual a ∘ₗ (TensorProduct.rid ℝ (detLine ℝ A)).toLinearMap ∘ₗ
    LinearMap.lTensor (detLine ℝ A) (LinearMap.applyₗ (R := ℝ) (wedge b))) h
  rw [map_smul, map_smul] at h1
  simpa only [gen, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.applyₗ_apply_apply,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, wedgeDual_wedge, Basis.det_self, one_smul,
    smul_eq_mul, mul_one] using h1

/-- Every element of the line `det A ⊗ (det B)^*` is a multiple of the generator of two bases. -/
theorem exists_smul_gen_eq (a : Basis (Fin m) ℝ A) (b : Basis (Fin n) ℝ B)
    (x : detLine ℝ A ⊗[ℝ] Dual ℝ (detLine ℝ B)) : ∃ c : ℝ, c • gen a b = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_smul _ _⟩
  | tmul y l =>
    obtain ⟨c, rfl⟩ := exists_smul_wedge_eq a y
    have h1 : l = l (wedge b) • wedgeDual b := by
      refine LinearMap.ext fun z => ?_
      obtain ⟨d, rfl⟩ := exists_smul_wedge_eq b z
      rw [map_smul, LinearMap.smul_apply, map_smul, wedgeDual_wedge, Basis.det_self]
      simp only [smul_eq_mul]
      ring
    exact ⟨c * l (wedge b), by rw [gen, ← TensorProduct.smul_tmul_smul, ← h1]⟩
  | add x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, add_smul _ _ _⟩

/-- Renumbering a basis along an equality of numbers does not change the generator. -/
theorem gen_reindex {m' n' : ℕ} (hm : m = m') (hn : n = n') (a : Basis (Fin m) ℝ A)
    (b : Basis (Fin n) ℝ B) :
    gen (a.reindex (finCongr hm)) (b.reindex (finCongr hn)) = gen a b := by
  subst hm hn
  congr 1 <;> exact Basis.eq_of_apply_eq fun i => by simp

end Lines

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- A pair lies in the kernel of the stabilised operator when its second part is `-T x`. -/
theorem mem_stabilisedKer {T : X →L[ℝ] 𝓗} {V : Submodule ℝ 𝓗} {a : X × V} :
    a ∈ stabilisedKer T V ↔ T a.1 + a.2 = 0 := by
  simp [stabilisedKer, stabilised]

end FurtherNotions.OrientationTransport
