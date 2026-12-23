import Canon.Analysis.CStarAlgebra.Representation
import Canon.Lemmas.QuantumGroup.FinitePoints
import Canon.Published.CompactQuantumGroup.Slice

/-!
# GNS maps

The GNS representation of a GNS map, and the square summable functions on a finite set.

## Main results

* `exists_isGNSTriple`: a map with dense range and `⟪Λ a, Λ b⟫ = φ (a* b)` is `a ↦ π a Ω`.
* `inner_toL2`: the inner product of two functions on a finite set is the average of their product.
-/

noncomputable section

open scoped InnerProductSpace CStarAlgebra
open CStarMinTensor Published.CompactQuantumGroup

universe u

namespace Published.Links.GNSMap

variable {A : Type u} [CStarAlgebra A]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A map `Λ` with dense range and `⟪Λ a, Λ b⟫ = φ (a* b)` is `a ↦ π a (Λ 1)` for a GNS triple of
the state `φ`. -/
theorem exists_isGNSTriple {φ : A →ₗ[ℂ] ℂ} (hφ : CStarAlgebra.IsState φ) {Λ : A →L[ℂ] H}
    (hin : ∀ a b, ⟪Λ a, Λ b⟫_ℂ = φ (star a * b)) (hd : DenseRange Λ) :
    ∃ π : A →⋆ₐ[ℂ] (H →L[ℂ] H), π.IsGNSTriple φ (Λ 1) ∧ ∀ a, Λ a = π a (Λ 1) := by
  have hb : ∀ a b, ‖Λ (a * b)‖ ≤ ‖a‖ * ‖Λ b‖ := by
    obtain ⟨K, _, _, _, ρ, Θ, -, hK⟩ := hφ.exists_gns
    have hn : ∀ a, ‖Λ a‖ = ‖ρ a Θ‖ := fun a => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      refine Complex.ofReal_injective ?_
      rw [Complex.ofReal_pow, Complex.ofReal_pow]
      change ((‖Λ a‖ : ℂ)) ^ 2 = (‖ρ a Θ‖ : ℂ) ^ 2
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Λ a)
      have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ρ a Θ)
      refine h1.symm.trans (Eq.trans ?_ h2)
      rw [hin, hK, map_mul, StarHomClass.map_star ρ, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    intro a b
    rw [hn, hn, map_mul]
    exact ContinuousLinearMap.le_of_opNorm_le _ (NonUnitalStarAlgHom.norm_apply_le ρ a) _
  have hext : ∀ {S T : H →L[ℂ] H}, (∀ a, S (Λ a) = T (Λ a)) → S = T := fun hST =>
    DFunLike.ext' (hd.equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) (funext hST))
  let π₀ : A → H →L[ℂ] H := fun a =>
    (Λ.toLinearMap ∘ₗ LinearMap.mulLeft ℂ a).extendOfNorm Λ.toLinearMap
  have hπ : ∀ a b, π₀ a (Λ b) = Λ (a * b) := fun a b =>
    LinearMap.extendOfNorm_eq (f := Λ.toLinearMap ∘ₗ LinearMap.mulLeft ℂ a) hd ⟨‖a‖, hb a⟩ b
  let π : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := π₀
      map_one' := hext fun b => by simp [hπ]
      map_mul' := fun a a' => hext fun b => by simp [hπ, mul_assoc]
      map_zero' := hext fun b => by simp [hπ]
      map_add' := fun a a' => hext fun b => by simp [hπ, add_mul]
      commutes' := fun c => hext fun b => by
        simp [hπ, Algebra.algebraMap_eq_smul_one]
      map_star' := fun a => by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
        refine fun x y => hd.induction_on₂ (p := fun x y => ⟪π₀ (star a) x, y⟫_ℂ = ⟪x, π₀ a y⟫_ℂ)
          ?_ (fun b c => ?_) x y
        · exact isClosed_eq (by fun_prop) (by fun_prop)
        · simp [hπ, hin, mul_assoc] }
  have h1 : ∀ a, π a (Λ 1) = Λ a := fun a => (hπ a 1).trans (by rw [mul_one])
  refine ⟨π, ⟨fun a => ?_, ?_⟩, fun a => (h1 a).symm⟩
  · rw [h1, hin, star_one, one_mul]
  · simpa only [h1] using hd

/-! ### Functions on a finite set -/

section Points

open FinitePoints

variable {M : Type} [Fintype M] [DecidableEq M]

/-- A slice of the comultiplication of an operation. -/
theorem sliceLeft_comul_apply (op : M → M → M) (φ : StrongDual ℂ (M → ℂ)) (f : M → ℂ) (z : M) :
    sliceLeft φ (comul op f) z = ∑ x, f (op x z) * φ (e x) := by
  change sliceLeft φ (∑ x, ∑ y, f (op x y) • tmul (e x) (e y)) z = _
  simp [e, Pi.single_apply]

/-- The other slice of the comultiplication of an operation. -/
theorem sliceRight_comul_apply (op : M → M → M) (φ : StrongDual ℂ (M → ℂ)) (f : M → ℂ) (z : M) :
    sliceRight φ (comul op f) z = ∑ y, f (op z y) * φ (e y) := by
  change sliceRight φ (∑ x, ∑ y, f (op x y) • tmul (e x) (e y)) z = _
  simp [e, Pi.single_apply]

end Points

section Functions

variable {M : Type} [Fintype M]

variable (M) in
/-- The average of a function on a finite set. -/
def average : StrongDual ℂ (M → ℂ) := (Fintype.card M : ℂ)⁻¹ • ∑ x, ContinuousLinearMap.proj x

variable (M) in
/-- The functions on a finite set as vectors, scaled so that the function one is a unit vector. -/
def toL2 : (M → ℂ) →L[ℂ] EuclideanSpace ℂ M :=
  ((√(Fintype.card M) : ℝ) : ℂ)⁻¹ • (EuclideanSpace.equiv M ℂ).symm.toContinuousLinearMap

theorem average_apply (f : M → ℂ) : average M f = (Fintype.card M : ℂ)⁻¹ * ∑ x, f x := by
  simp [average]

theorem toL2_apply (f : M → ℂ) (x : M) : toL2 M f x = ((√(Fintype.card M) : ℝ) : ℂ)⁻¹ * f x := by
  simp [toL2]

/-- The inner product of two functions is the average of their product. -/
theorem inner_toL2 (f g : M → ℂ) : ⟪toL2 M f, toL2 M g⟫_ℂ = average M (star f * g) := by
  have h : (((√(Fintype.card M) : ℝ) : ℂ)⁻¹) * ((√(Fintype.card M) : ℝ) : ℂ)⁻¹ =
      (Fintype.card M : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  rw [PiLp.inner_apply, average_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [toL2_apply, toL2_apply, ← h, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal]
  simp only [Pi.mul_apply, Pi.star_apply, RCLike.star_def]
  ring

variable (M) in
/-- The vector of a function determines it, linearly and continuously. -/
theorem exists_toL2_inverse [Nonempty M] :
    ∃ g : EuclideanSpace ℂ M →L[ℂ] (M → ℂ), (∀ f, g (toL2 M f) = f) ∧ ∀ v, toL2 M (g v) = v := by
  have h : ((√(Fintype.card M) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast Fintype.card_pos))
  refine ⟨((√(Fintype.card M) : ℝ) : ℂ) • (EuclideanSpace.equiv M ℂ).toContinuousLinearMap,
    fun f => funext fun x => ?_, fun v => PiLp.ext fun x => ?_⟩
  · exact (congrArg _ (toL2_apply f x)).trans (mul_inv_cancel_left₀ h (f x))
  · exact (toL2_apply _ x).trans (inv_mul_cancel_left₀ h (v x))

end Functions

end Published.Links.GNSMap

end
