/-
The determinant of the identity plus an endomorphism of finite rank.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Determinants of finite rank perturbations of the identity

For an endomorphism `A` of finite rank of a vector space, `1 + A` preserves the range of `A` and is
the identity on the quotient, so it has a determinant.

## Main definitions and results

* `FurtherProofs.PropertyP.detOneAdd A`: the determinant of `1 + A`.
* `FurtherProofs.PropertyP.detOneAdd_mul`: it is multiplicative.
* `FurtherProofs.PropertyP.detOneAdd_comp_comm`: `1 + A B` and `1 + B A` have one determinant.
* `FurtherProofs.PropertyP.detOneAdd_nonneg`: it is not negative if `A` commutes with a complex
  structure.
-/

open Module

namespace FurtherProofs.PropertyP

section Algebra

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- The determinant of `1 + A` for an endomorphism `A` of finite rank: the determinant of
`1 + A` on the range of `A`. -/
noncomputable def detOneAdd (A : E →ₗ[K] E) : K :=
  LinearMap.det ((LinearMap.id + A).restrict (p := A.range) (q := A.range)
    fun x hx => add_mem hx (A.mem_range_self x))

/-- The determinant of `1 + A` may be computed on every subspace of finite dimension that contains
the range of `A`. -/
theorem det_restrict_eq_detOneAdd (A : E →ₗ[K] E) {W : Submodule K E} [FiniteDimensional K W]
    (hW : A.range ≤ W) (h : ∀ x ∈ W, (LinearMap.id + A : E →ₗ[K] E) x ∈ W) :
    LinearMap.det ((LinearMap.id + A).restrict h) = detOneAdd A := by
  set V : Submodule K W := A.range.comap W.subtype with hV
  set e : W →ₗ[K] W := (LinearMap.id + A).restrict h with he
  have hVe : V ≤ V.comap e := fun x hx => add_mem (show (x : E) ∈ A.range from hx)
    (A.mem_range_self x)
  have hq : V.mapQ V e hVe = LinearMap.id := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      LinearMap.id_coe, id_eq]
    refine (Submodule.Quotient.eq _).2 ?_
    change ((e x - x : W) : E) ∈ A.range
    simp [he]
  rw [LinearMap.det_eq_det_mul_det V e hVe, hq, LinearMap.det_id, mul_one,
    ← LinearMap.det_conj _ (Submodule.comapSubtypeEquivOfLe hW)]
  rfl

/-- **Sylvester's identity** for a map that factors through a space of finite dimension. -/
theorem detOneAdd_comp [FiniteDimensional K F] (B : F →ₗ[K] E) (C : E →ₗ[K] F) :
    detOneAdd (B ∘ₗ C) = LinearMap.det (LinearMap.id + C ∘ₗ B) := by
  classical
  have hW : (B ∘ₗ C).range ≤ B.range := LinearMap.range_comp_le_range C B
  have hmaps : ∀ x ∈ B.range, (LinearMap.id + B ∘ₗ C : E →ₗ[K] E) x ∈ B.range :=
    fun x hx => add_mem hx (hW (LinearMap.mem_range_self _ x))
  set b := Module.finBasis K B.range
  set c := Module.finBasis K F
  set B' : F →ₗ[K] B.range := B.rangeRestrict
  set C' : B.range →ₗ[K] F := C ∘ₗ B.range.subtype
  have h1 : (LinearMap.id + B ∘ₗ C).restrict hmaps = LinearMap.id + B' ∘ₗ C' := by
    ext x
    simp [B', C']
  have h2 : LinearMap.id + C ∘ₗ B = LinearMap.id + C' ∘ₗ B' := by
    ext x
    simp [B', C']
  rw [← det_restrict_eq_detOneAdd (B ∘ₗ C) hW hmaps, h1, h2, ← LinearMap.det_toMatrix b,
    ← LinearMap.det_toMatrix c, map_add, map_add, LinearMap.toMatrix_id, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b c b, LinearMap.toMatrix_comp c b c, Matrix.det_one_add_mul_comm]

/-- The determinants of `1 + A B` and `1 + B A` agree. -/
theorem detOneAdd_comp_comm (A : E →ₗ[K] F) (B : F →ₗ[K] E) [FiniteDimensional K A.range] :
    detOneAdd (A ∘ₗ B) = detOneAdd (B ∘ₗ A) := by
  have h1 : A ∘ₗ B = A.range.subtype ∘ₗ (A.rangeRestrict ∘ₗ B) := rfl
  have h2 : B ∘ₗ A = (B ∘ₗ A.range.subtype) ∘ₗ A.rangeRestrict := rfl
  rw [h1, h2, detOneAdd_comp, detOneAdd_comp]
  rfl

@[simp]
theorem detOneAdd_zero : detOneAdd (0 : E →ₗ[K] E) = 1 := by
  have : (0 : E →ₗ[K] E) = (0 : (Fin 0 → K) →ₗ[K] E) ∘ₗ (0 : E →ₗ[K] (Fin 0 → K)) := by simp
  rw [this, detOneAdd_comp]
  simp

/-- The determinant is multiplicative. -/
theorem detOneAdd_mul (A B : E →ₗ[K] E) [FiniteDimensional K A.range]
    [FiniteDimensional K B.range] :
    detOneAdd (A + B + A ∘ₗ B) = detOneAdd A * detOneAdd B := by
  have hA : A.range ≤ A.range ⊔ B.range := le_sup_left
  have hB : B.range ≤ A.range ⊔ B.range := le_sup_right
  have hAB : (A + B + A ∘ₗ B).range ≤ A.range ⊔ B.range := by
    rintro _ ⟨x, rfl⟩
    exact add_mem (add_mem (hA (A.mem_range_self x)) (hB (B.mem_range_self x)))
      (hA (A.mem_range_self _))
  rw [← det_restrict_eq_detOneAdd A hA fun x hx => add_mem hx (hA (A.mem_range_self x)),
    ← det_restrict_eq_detOneAdd B hB fun x hx => add_mem hx (hB (B.mem_range_self x)),
    ← det_restrict_eq_detOneAdd _ hAB fun x hx => add_mem hx (hAB (LinearMap.mem_range_self _ x)),
    ← LinearMap.det_comp]
  congr 1
  ext x
  simp
  abel

/-- The determinant is different from zero exactly when `1 + A` is injective. -/
theorem detOneAdd_ne_zero_iff {A : E →ₗ[K] E} [FiniteDimensional K A.range] :
    detOneAdd A ≠ 0 ↔ ∀ x, x + A x = 0 → x = 0 := by
  rw [detOneAdd, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  refine ⟨fun h x hx => ?_, fun h x hx => Subtype.ext (h x (congrArg Subtype.val hx))⟩
  have hx' : x ∈ A.range := by
    rw [eq_neg_of_add_eq_zero_left hx]
    exact neg_mem (A.mem_range_self x)
  exact congrArg Subtype.val (h ⟨x, hx'⟩ (Subtype.ext hx))

/-- The determinant of a direct sum. -/
theorem detOneAdd_prodMap (A : E →ₗ[K] E) (B : F →ₗ[K] F) [FiniteDimensional K A.range]
    [FiniteDimensional K B.range] :
    detOneAdd (A.prodMap B) = detOneAdd A * detOneAdd B := by
  have h1 : A = (A ∘ₗ LinearMap.fst K E F) ∘ₗ LinearMap.inl K E F := by ext; simp
  have h2 : B = (B ∘ₗ LinearMap.snd K E F) ∘ₗ LinearMap.inr K E F := by ext; simp
  have f1 : FiniteDimensional K (A ∘ₗ LinearMap.fst K E F).range :=
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ A)
  have f2 : FiniteDimensional K (B ∘ₗ LinearMap.snd K E F).range :=
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ B)
  have g1 : FiniteDimensional K (LinearMap.inl K E F ∘ₗ A ∘ₗ LinearMap.fst K E F).range := by
    rw [LinearMap.range_comp]
    infer_instance
  have g2 : FiniteDimensional K (LinearMap.inr K E F ∘ₗ B ∘ₗ LinearMap.snd K E F).range := by
    rw [LinearMap.range_comp]
    infer_instance
  conv_rhs => rw [h1, h2]
  rw [detOneAdd_comp_comm, detOneAdd_comp_comm (B ∘ₗ LinearMap.snd K E F), ← detOneAdd_mul]
  congr 1
  ext <;> simp

end Algebra

section Complex

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A real endomorphism that commutes with a complex structure has no negative determinant. -/
theorem det_nonneg_of_comp_eq {J f : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -LinearMap.id)
    (hf : f ∘ₗ J = J ∘ₗ f) : 0 ≤ LinearMap.det f := by
  let φ : ℂ →ₐ[ℝ] Module.End ℝ V := Complex.lift ⟨J, hJ⟩
  let _ : Module ℂ V := Module.compHom V φ.toRingHom
  have hφ : ∀ (z : ℂ) (x : V), z • x = z.re • x + z.im • J x := fun z x => by
    change φ z x = _
    simp [φ, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]
  have : IsScalarTower ℝ ℂ V := ⟨fun r z x => by simp [hφ, smul_smul]⟩
  let g : V →ₗ[ℂ] V :=
    { f with
      map_smul' := fun z x => by
        have := LinearMap.congr_fun hf x
        simp only [LinearMap.comp_apply] at this
        simp [hφ, this] }
  have hg : f = g.restrictScalars ℝ := rfl
  rw [hg, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

/-- The determinant of `1 + A` is not negative when `A` commutes with a complex structure. -/
theorem detOneAdd_nonneg {J A : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -LinearMap.id)
    (hA : A ∘ₗ J = J ∘ₗ A) : 0 ≤ detOneAdd A := by
  have hJA : ∀ x ∈ A.range, J x ∈ A.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨J x, LinearMap.congr_fun hA x⟩
  refine det_nonneg_of_comp_eq (J := J.restrict hJA) ?_ ?_
  · ext x
    simpa using LinearMap.congr_fun hJ (x : V)
  · ext x
    simpa using LinearMap.congr_fun hA (x : V)

end Complex

end FurtherProofs.PropertyP
