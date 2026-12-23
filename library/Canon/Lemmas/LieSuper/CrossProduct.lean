import Canon.Lemmas.LieSuper.Kac.EvenPart
import Canon.LieSuper.Metrized
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# A simple metrized Lie superalgebra of infinite dimension

Let `F` be an extension field of `K`.  The vectors of length three over `F` form a simple Lie
algebra under the cross product, also when only the scalars of `K` are kept.  For a linear
functional `λ : F → K` that is not zero, `λ (v ⬝ᵥ w)` is a nondegenerate invariant symmetric form.
When the degree of `F` over `K` is infinite, this is a simple metrized Lie superalgebra with
reductive even part that is not finite-dimensional.

## Main definitions

* `ComparisonTheorems.BasicClassical.CrossProduct.algebra K F`: the Lie superalgebra, without odd part.

## Main results

* `ComparisonTheorems.BasicClassical.CrossProduct.isSimple`
* `ComparisonTheorems.BasicClassical.CrossProduct.isMetrized`
* `ComparisonTheorems.BasicClassical.CrossProduct.hasCentralRadical`
* `ComparisonTheorems.BasicClassical.CrossProduct.not_finite`
-/

namespace ComparisonTheorems.BasicClassical.CrossProduct

open Matrix

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- The vectors of length three over an extension field `F` of `K` under the cross product, as a
Lie superalgebra over `K` with zero odd part. -/
def algebra : LieSuperalgebraB K (Fin 3 → F) where
  part i := if i = 0 then ⊤ else ⊥
  isCompl := by simpa using isCompl_top_bot
  bracket := (crossProduct (R := F)).restrictScalars₁₂ K K
  bracket_mem i j x y hx hy := by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp_all
  bracket_skew i j x y hx hy := by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp_all
  jacobi i j k x y z hx hy hz := by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;> simp_all
    rw [← jacobi_cross x y z]
    abel

/-- The bracket is the cross product. -/
theorem bracket_apply (v w : Fin 3 → F) : (algebra K F).bracket v w = v ⨯₃ w :=
  rfl

/-- The even part is everything. -/
theorem part_zero : (algebra K F).part 0 = ⊤ := by
  simp [algebra]

/-- The odd part is zero. -/
theorem part_one : (algebra K F).part 1 = ⊥ := by
  simp [algebra]

variable {K F}

/-- A subspace over `K` that absorbs the cross product and holds a vector with nonzero `i`-th
entry holds every multiple over `F` of the other two basis vectors. -/
theorem single_mem {I : Submodule K (Fin 3 → F)} (hI : ∀ v, ∀ w ∈ I, v ⨯₃ w ∈ I) {v : Fin 3 → F}
    (hv : v ∈ I) {i j : Fin 3} (hi : v i ≠ 0) (hij : i ≠ j) (f : F) : Pi.single j f ∈ I := by
  have h := hI (Pi.single i (f / v i)) _ (hI (Pi.single j 1) v hv)
  rw [cross_cross_eq_smul_sub_smul'] at h
  simpa [hij, hi, ← Pi.single_smul'] using h

/-- The only subspaces over `K` that absorb the cross product are zero and everything. -/
theorem eq_bot_or_eq_top {I : Submodule K (Fin 3 → F)} (hI : ∀ v, ∀ w ∈ I, v ⨯₃ w ∈ I) :
    I = ⊥ ∨ I = ⊤ := by
  refine or_iff_not_imp_left.2 fun h ↦ eq_top_iff.2 fun w _ ↦ ?_
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff I).1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  have key (j : Fin 3) (f : F) : Pi.single j f ∈ I := by
    by_cases hij : i = j
    · obtain ⟨k, hk⟩ : ∃ k, k ≠ i := exists_ne i
      exact single_mem hI (single_mem hI hv hi hk.symm 1) (i := k) (by simp) (hij ▸ hk) f
    · exact single_mem hI hv hi hij f
  rw [← Finset.univ_sum_single w]
  exact Submodule.sum_mem _ fun j _ ↦ key j _

variable (K F)

/-- The Lie superalgebra is simple. -/
theorem isSimple : (algebra K F).IsSimple := by
  refine ⟨⟨![1, 0, 0], ![0, 1, 0], fun h ↦ ?_⟩, fun I hI ↦ eq_bot_or_eq_top hI.2⟩
  have := congrFun h 2
  simp [bracket_apply, cross_apply] at this

/-- The even part of the Lie superalgebra is a simple Lie algebra. -/
theorem isSimple_part_zero [CharZero K] : LieAlgebra.IsSimple K ((algebra K F).part 0) where
  eq_bot_or_eq_top I := by
    have h := eq_bot_or_eq_top (I := I.toSubmodule.map ((algebra K F).part 0).subtype)
      fun v w hw ↦ by
        obtain ⟨w, hw, rfl⟩ := hw
        exact ⟨_, I.lie_mem (x := ⟨v, by simp [part_zero]⟩) hw, rfl⟩
    refine h.imp (fun h ↦ ?_) fun h ↦ ?_
    · exact (LieSubmodule.toSubmodule_eq_bot I).1 (Submodule.map_injective_of_injective
        (Submodule.subtype_injective _) (h.trans (Submodule.map_bot _).symm))
    · refine eq_top_iff.2 fun v _ ↦ ?_
      obtain ⟨w, hw, hwv⟩ := h.ge (Submodule.mem_top (x := (v : Fin 3 → F)))
      exact Subtype.ext hwv ▸ hw
  non_abelian h := by
    have h := congrFun (congrArg Subtype.val (h.trivial (⟨![1, 0, 0], by simp [part_zero]⟩ :
      (algebra K F).part 0) ⟨![0, 1, 0], by simp [part_zero]⟩)) 2
    simp [bracket_apply, cross_apply] at h

/-- The radical of the even part is its centre. -/
theorem hasCentralRadical [CharZero K] :
    LieAlgebra.HasCentralRadical K ((algebra K F).part 0) := by
  have := isSimple_part_zero K F
  exact LieAlgebra.hasCentralRadical_of_radical_le K _ (by simp)

variable {K F}

/-- The bilinear form over `K` that a linear functional `φ` on `F` makes of the dot product. -/
def form (φ : F →ₗ[K] K) : LinearMap.BilinForm K (Fin 3 → F) :=
  (dotProductBilin K K).compr₂ φ

/-- The value of the form. -/
theorem form_apply (φ : F →ₗ[K] K) (v w : Fin 3 → F) : form φ v w = φ (v ⬝ᵥ w) :=
  rfl

/-- The form is symmetric. -/
theorem form_comm (φ : F →ₗ[K] K) (v w : Fin 3 → F) : form φ v w = form φ w v := by
  rw [form_apply, form_apply, dotProduct_comm]

/-- A functional that is not zero gives a form that makes the Lie superalgebra metrized. -/
theorem isMetrized {φ : F →ₗ[K] K} (hφ : φ ≠ 0) : (algebra K F).IsMetrized (form φ) where
  nondegenerate := by
    have h (v : Fin 3 → F) (hv : ∀ w, form φ v w = 0) : v = 0 := by
      refine funext fun i ↦ by_contra fun hi : v i ≠ 0 ↦ hφ (LinearMap.ext fun f ↦ ?_)
      have := hv (Pi.single i (f / v i))
      rwa [form_apply, dotProduct_single, mul_div_cancel₀ _ hi] at this
    exact ⟨h, fun v hv ↦ h v fun w ↦ form_comm φ v w ▸ hv w⟩
  even v _ w hw := by
    rw [part_one, Submodule.mem_bot] at hw
    simp [hw]
  supersymmetric i j v w hv hw := by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · simpa using form_comm φ v w
    · rw [part_one, Submodule.mem_bot] at hv
      simp [hv]
  invariant u v w := by
    rw [bracket_apply, bracket_apply, form_apply, form_apply, ← triple_product_permutation,
      dotProduct_comm, triple_product_permutation]

/-- The Lie superalgebra has infinite dimension if the field extension has. -/
theorem not_finite (h : ¬ Module.Finite K F) : ¬ Module.Finite K (Fin 3 → F) := fun _ ↦
  h (Module.Finite.of_surjective (LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ F) 0)
    (LinearMap.proj_surjective 0))

end ComparisonTheorems.BasicClassical.CrossProduct
