import Canon.Lemmas.GarsideBaxter.Artin.Euler
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Coxeter matrices of finite type

For a finite Coxeter group the form of the geometric Cartan matrix is positive definite: the sum
over the group of the translates of the standard inner product is an invariant form, and the
matrix is a diagonal multiple of it. (The converse is in `Artin/FiniteType.lean`.)

* `GarsideBaxter.finite_setOf_isRoot`: there are finitely many roots.
* `GarsideBaxter.cartanForm_self_pos`, `GarsideBaxter.posDef_geometricCartanMatrix`: positivity.
* `GarsideBaxter.finrank_ker_cartanForm_le_one`: the form has no radical.
* `GarsideBaxter.eulerForm_self_pos`: the Euler form is positive.
* `GarsideBaxter.eq_zero_of_coxeter_eq_self`: a Coxeter element fixes only zero.
-/

namespace GarsideBaxter

open Matrix

variable {B : Type*} (M : CoxeterMatrix B) [Fintype B] [DecidableEq B] [Finite M.Group]

/-- A finite Coxeter group has finitely many roots. -/
theorem finite_setOf_isRoot : {α : B → ℝ | IsRoot M α}.Finite := by
  refine (Set.finite_range fun p : M.Group × B =>
    M.titsRepresentation p.1 (Pi.single p.2 1)).subset ?_
  rintro α ⟨w, s, rfl⟩
  exact ⟨(w, s), rfl⟩

/-- **The form of a finite Coxeter group is positive definite.** -/
theorem cartanForm_self_pos {x : B → ℝ} (hx : x ≠ 0) : 0 < cartanForm M x x := by
  classical
  let := Fintype.ofFinite M.Group
  let q : (B → ℝ) → (B → ℝ) → ℝ := fun u v =>
    ∑ w : M.Group, M.titsRepresentation w u ⬝ᵥ M.titsRepresentation w v
  have hpos : ∀ v, v ≠ 0 → 0 < q v v := fun v hv => by
    refine Finset.sum_pos' (fun w _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      ⟨1, Finset.mem_univ _, ?_⟩
    rw [map_one]
    exact (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)).lt_of_ne'
      (mt dotProduct_self_eq_zero.1 hv)
  have hinv : ∀ g u v, q (M.titsRepresentation g u) (M.titsRepresentation g v) = q u v :=
    fun g u v => Fintype.sum_equiv (Equiv.mulRight g) _ _ fun w => by simp
  let G : B → B → ℝ := fun s t => q (Pi.single s 1) (Pi.single t 1)
  let d : B → ℝ := fun s => 2 / G s s
  have hdiag : ∀ s, 0 < G s s := fun s => hpos _ (by simp)
  have hd : ∀ s t, M.geometricCartanMatrix s t = d s * G s t := fun s t => by
    have h := hinv (M.simple s) (Pi.single s 1) (Pi.single t 1)
    simp only [q, titsRepresentation_simple, rootReflection_apply, cartanForm_single,
      M.geometricCartanMatrix_self, map_sub, map_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at h
    rw [show d s * G s t = 2 * G s t / G s s by ring, eq_div_iff (hdiag s).ne']
    simp only [G, q]
    linarith
  have hsymm : ∀ s t, G s t = G t s := fun s t => by simp [G, q, dotProduct_comm]
  have hroot : ∀ s t, M.geometricCartanMatrix s t = Real.sqrt (d s) * Real.sqrt (d t) * G s t := by
    intro s t
    rcases eq_or_ne (G s t) 0 with h | h
    · simp [hd, h]
    · have := hd t s
      rw [M.geometricCartanMatrix_comm s t, hd, hsymm t s] at this
      rw [hd, ← mul_right_cancel₀ h this, Real.mul_self_sqrt (div_pos two_pos (hdiag s)).le]
  let y : B → ℝ := fun s => Real.sqrt (d s) * x s
  have hy : y ≠ 0 := fun h => hx <| funext fun s => by
    exact (mul_eq_zero.1 (congrFun h s)).resolve_left
      (Real.sqrt_pos.2 (div_pos two_pos (hdiag s))).ne'
  have hexp : q y y = ∑ s, ∑ t, y s * y t * G s t := by
    have e : ∀ w, M.titsRepresentation w y =
        ∑ s, y s • M.titsRepresentation w (Pi.single s 1) := fun w => by
      conv_lhs => rw [pi_eq_sum_univ' y, map_sum]
      simp
    simp only [q, G, e, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => by
      rw [dotProduct_comm]; ring
  calc (0 : ℝ) < q y y := hpos y hy
    _ = cartanForm M x x := by
      rw [hexp, cartanForm, Matrix.toBilin'_apply]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [hroot]
      ring

/-- The geometric Cartan matrix of a finite Coxeter group is positive definite. -/
theorem posDef_geometricCartanMatrix : M.geometricCartanMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · exact Matrix.IsHermitian.ext fun s t => by simpa using M.geometricCartanMatrix_comm s t
  · simpa [cartanForm, Matrix.toBilin'_apply'] using cartanForm_self_pos M hx

/-- The form of a finite Coxeter group is nondegenerate. -/
theorem eq_zero_of_cartanForm_eq_zero {x : B → ℝ} (h : ∀ y, cartanForm M y x = 0) : x = 0 :=
  of_not_not fun hx => (cartanForm_self_pos M hx).ne' (h x)

variable {M} in
/-- The form of a finite Coxeter group has no radical. -/
theorem finrank_ker_cartanForm_le_one :
    Module.finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1 := by
  have h : LinearMap.ker (cartanForm M) = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx ↦
    eq_zero_of_cartanForm_eq_zero M fun y ↦ by
      rw [cartanForm_comm, LinearMap.mem_ker.1 hx, LinearMap.zero_apply]
  rw [h, finrank_bot]
  exact zero_le_one

variable {l : List B}

/-- The Euler form of a finite Coxeter group is positive. -/
theorem eulerForm_self_pos (hmem : ∀ b, b ∈ l) {x : B → ℝ} (hx : x ≠ 0) :
    0 < eulerForm M l x x := by
  linarith [eulerForm_add_flip M hmem x x, cartanForm_self_pos M hx]

/-- A Coxeter element of a finite Coxeter group fixes only the zero vector. -/
theorem eq_zero_of_coxeter_eq_self (hl : l.Nodup) (hmem : ∀ b, b ∈ l) {x : B → ℝ}
    (h : M.titsRepresentation (M.toCoxeterSystem.wordProd l) x = x) : x = 0 :=
  eq_zero_of_cartanForm_eq_zero M fun y => by
    simpa [h] using eulerForm_coxeter_sub M hl hmem y x

end GarsideBaxter
