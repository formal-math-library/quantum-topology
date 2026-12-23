/-
The squares of two isometries that commute with one and the same element of a free, properly
discontinuous group.
-/
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Knot.TorusKnotNoFiniteVolume

/-!
# Centralisers are abelian up to squares

In the group of a complete hyperbolic structure the squares of two elements that commute with one
element `a ≠ 1` commute with each other: the square of `a` is conjugate to a translation or to a
dilation, and the Möbius transformations that commute with it form an abelian group.

* `Hyperbolic.CompleteStructure.mul_self_comm_of_commute`: the statement in the group.
* `Hyperbolic.CompleteStructure.fundamentalGroup_mul_self_comm`: the statement in the fundamental
  group of a space with a complete hyperbolic structure.
-/

open Matrix

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- A matrix whose Möbius transformation commutes with `z ↦ z + 1` is upper triangular with
equal diagonal entries. -/
theorem apply_eq_of_commute_translation (K : SpecialLinearGroup (Fin 2) ℂ)
    (hK : moebius (affineMatrix 0 1) * moebius K = moebius K * moebius (affineMatrix 0 1)) :
    K 1 0 = 0 ∧ K 0 0 = K 1 1 := by
  have hdet := Geodesic.det_eq K
  have key := eq_or_eq_neg_of_forall_smul_eq (affineMatrix 0 1 * K) (K * affineMatrix 0 1)
    fun p => congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p)
      (show moebius (affineMatrix 0 1 * K) = moebius (K * affineMatrix 0 1) by
        rw [map_mul, map_mul, hK])
  rw [affineMatrix_mul_coe, mul_affineMatrix_coe] at key
  rcases key with key | key <;>
    have h00 := congrFun (congrFun key 0) 0 <;>
    have h01 := congrFun (congrFun key 0) 1 <;>
    have h10 := congrFun (congrFun key 1) 0 <;>
    simp at h00 h01 h10
  · exact ⟨h00, by linear_combination -h01⟩
  · have e10 : K 1 0 = 0 := by linear_combination h10 / 2
    have e00 : K 0 0 = 0 := by linear_combination (h00 - e10) / 2
    rw [e10, e00] at hdet
    simp at hdet

/-- The Möbius transformations that commute with a Möbius transformation `A` of infinite order
without fixed point commute with each other. -/
theorem moebius_comm_of_commute {A B C : SpecialLinearGroup (Fin 2) ℂ}
    (hfix : ¬∃ p : UpperHalfSpace, A • p = p) (hne : moebius A ≠ 1)
    (hB : moebius A * moebius B = moebius B * moebius A)
    (hC : moebius A * moebius C = moebius C * moebius A) :
    moebius B * moebius C = moebius C * moebius B := by
  rw [exists_smul_eq_self_iff] at hfix
  push Not at hfix
  obtain ⟨-, -, hell⟩ := hfix
  have conj : ∀ {P T K : SpecialLinearGroup (Fin 2) ℂ},
      moebius A = moebius P * moebius T * (moebius P)⁻¹ →
      moebius A * moebius K = moebius K * moebius A →
      moebius T * moebius (P⁻¹ * K * P) = moebius (P⁻¹ * K * P) * moebius T := by
    intro P T K hA hK
    rw [map_mul, map_mul, map_inv]
    calc moebius T * ((moebius P)⁻¹ * moebius K * moebius P)
        = (moebius P)⁻¹ * (moebius A * moebius K) * moebius P := by rw [hA]; group
      _ = (moebius P)⁻¹ * (moebius K * moebius A) * moebius P := by rw [hK]
      _ = (moebius P)⁻¹ * moebius K * moebius P * moebius T := by rw [hA]; group
  have back : ∀ {P : SpecialLinearGroup (Fin 2) ℂ},
      P⁻¹ * B * P * (P⁻¹ * C * P) = P⁻¹ * C * P * (P⁻¹ * B * P) →
      moebius B * moebius C = moebius C * moebius B := by
    intro P h
    rw [← map_mul, ← map_mul]
    congr 1
    calc B * C = P * (P⁻¹ * B * P * (P⁻¹ * C * P)) * P⁻¹ := by group
      _ = P * (P⁻¹ * C * P * (P⁻¹ * B * P)) * P⁻¹ := by rw [h]
      _ = C * B := by group
  by_cases htr : (A : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 ∧
      |(A : Matrix (Fin 2) (Fin 2) ℂ).trace.re| ≤ 2
  · have h2 : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∨
        (A : Matrix (Fin 2) (Fin 2) ℂ).trace = -2 := by
      obtain ⟨him, hre⟩ := htr
      rw [Matrix.trace_fin_two] at him hre ⊢
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 (le_antisymm hre (hell him)) with h | h
      · exact Or.inl (Complex.ext (by simpa using h) (by simpa using him))
      · exact Or.inr (Complex.ext (by simpa using h) (by simpa using him))
    obtain ⟨P, hP⟩ := (exists_moebius_eq_conj_translation_iff A).2 ⟨hne, h2⟩
    obtain ⟨b10, bd⟩ := apply_eq_of_commute_translation _ (conj hP hB)
    obtain ⟨c10, cd⟩ := apply_eq_of_commute_translation _ (conj hP hC)
    refine back (P := P) ?_
    generalize P⁻¹ * B * P = K at b10 bd ⊢
    generalize P⁻¹ * C * P = L at c10 cd ⊢
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, b10, bd, c10, cd] <;> ring
  · obtain ⟨u, hu, P, hP⟩ := (exists_moebius_eq_conj_dilation_iff A).2 htr
    obtain ⟨v, hv⟩ := exists_eq_affineMatrix_of_commute hu _ (conj hP hB)
    obtain ⟨w, hw⟩ := exists_eq_affineMatrix_of_commute hu _ (conj hP hC)
    refine back (P := P) ?_
    rw [hv, hw, affineMatrix_mul, affineMatrix_mul, add_comm v w]
    simp

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- In the group of a complete hyperbolic structure the squares of two elements that commute with
the same element other than the identity commute with each other. -/
theorem mul_self_comm_of_commute (S : CompleteStructure X)
    {a x y : UpperHalfSpace ≃ᵢ UpperHalfSpace} (ha : a ∈ S.Γ) (ha1 : a ≠ 1)
    (hx : Commute a x) (hy : Commute a y) : Commute (x * x) (y * y) := by
  have ha2 : a * a ≠ 1 := fun h => by
    obtain ⟨p, hp⟩ := exists_apply_eq_self_of_mul_self_eq_one h
    exact ha1 (S.free a ha p hp)
  obtain ⟨A, hA⟩ := exists_moebius_eq_mul_self a
  obtain ⟨B, hB⟩ := exists_moebius_eq_mul_self x
  obtain ⟨C, hC⟩ := exists_moebius_eq_mul_self y
  have hfix : ¬∃ p : UpperHalfSpace, A • p = p := by
    rintro ⟨p, hp⟩
    exact ha2 (S.free _ (S.Γ.mul_mem ha ha) p (by rw [hA]; exact hp))
  rw [hB, hC]
  refine moebius_comm_of_commute hfix (hA ▸ ha2) ?_ ?_ <;> rw [← hA]
  · rw [← hB]
    exact ((hx.mul_left hx).mul_right (hx.mul_left hx)).eq
  · rw [← hC]
    exact ((hy.mul_left hy).mul_right (hy.mul_left hy)).eq

/-- In the fundamental group of a space with a complete hyperbolic structure the squares of two
elements that commute with the same element other than the identity commute with each other. -/
theorem fundamentalGroup_mul_self_comm (S : CompleteStructure X) {q : X}
    {a x y : FundamentalGroup X q} (ha : a ≠ 1) (hx : Commute a x) (hy : Commute a y) :
    Commute (x * x) (y * y) := by
  obtain ⟨p, rfl⟩ := S.proj_isQuotientCoveringMap.surjective q
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  have e : FundamentalGroup X (S.proj p) ≃* (S.Γ)ᵐᵒᵖ :=
    S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨p, rfl⟩
  set f : FundamentalGroup X (S.proj p) → UpperHalfSpace ≃ᵢ UpperHalfSpace :=
    fun g => ((e g).unop : S.Γ) with hf
  have fmul : ∀ g g', f (g * g') = f g' * f g := fun g g' => by
    simp only [hf, map_mul, MulOpposite.unop_mul, Subgroup.coe_mul]
  have finj : Function.Injective f := fun g g' h =>
    e.injective (MulOpposite.unop_injective (Subtype.ext h))
  have fone : f 1 = 1 := by simp only [hf, map_one, MulOpposite.unop_one, Subgroup.coe_one]
  have f1 : f a ≠ 1 := fun h => ha (finj (h.trans fone.symm))
  have fc : ∀ {g}, Commute a g → Commute (f a) (f g) := fun {g} h => by
    show f a * f g = f g * f a
    rw [← fmul, ← fmul, h.eq]
  have key := mul_self_comm_of_commute S (e a).unop.2 f1 (fc hx) (fc hy)
  show x * x * (y * y) = y * y * (x * x)
  apply finj
  simp only [fmul]
  exact key.symm.eq

end CompleteStructure

end Hyperbolic

end
