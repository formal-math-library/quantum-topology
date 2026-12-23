/-
Terms which make a static operator complex linear and invertible.
-/
import Canon.Lemmas.Analysis.CompactPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticTerms
import Canon.Lemmas.SpectralFlow.CompactResolvent.Basic

/-!
# Complex linear terms

Let a complex structure commute with a static operator up to a bounded term, and let the static
operator have a compact inverse `G`.  Then a bounded symmetric change makes it complex linear and
invertible.

## Main result

* `FurtherProofs.InstantonKnot.exists_isInvertible_linear`: **complex linear terms.**
-/

open Function
open ContinuousLinearMap (adjoint adjoint_inner_right)
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {G J C : H →L[ℝ] H}

/-- Bounded operators which are equal between two copies of an injective symmetric one. -/
private theorem eq_of_forall_apply_eq (hG : G.toLinearMap.IsSymmetric) (hGi : Injective G)
    {A B : H →L[ℝ] H} (h : ∀ x, G (A (G x)) = G (B (G x))) : A = B := by
  have h1 : adjoint A = adjoint B := ContinuousLinearMap.ext fun z => hGi <|
    ext_inner_left ℝ fun x => by
      have h2 (D : H →L[ℝ] H) : ⟪x, G (adjoint D z)⟫ = ⟪D (G x), z⟫ := by
        rw [← adjoint_inner_right]
        exact (hG _ _).symm
      rw [h2, h2, hGi (h x)]
  exact (adjoint (𝕜 := ℝ) (E := H) (F := H)).injective h1

/-- **Complex linear terms.** If a complex structure commutes with a static operator up to a bounded
term, then the operator becomes complex linear and invertible after a symmetric bounded change. -/
theorem exists_isInvertible_linear (hG : G.toLinearMap.IsSymmetric) (hGc : IsCompactOperator G)
    (hGi : Injective G) (hJ : J ∘L J = -.id ℝ H) (hJ' : adjoint J = -J)
    (hC : J ∘L G - G ∘L J = G ∘L C ∘L G) :
    ∃ γ : H →L[ℝ] H, γ.toLinearMap.IsSymmetric ∧ conjugateTerm J C γ = γ ∧
      (greenOperator (timeGreen G) (.const ℝ γ)).IsInvertible := by
  have hJJ (x : H) : J (J x) = -x := DFunLike.congr_fun hJ x
  have hJs (x y : H) : ⟪J x, y⟫ = -⟪x, J y⟫ := by
    rw [← adjoint_inner_right, hJ', neg_apply, inner_neg_right]
  have hGs (x y : H) : ⟪G x, y⟫ = ⟪x, G y⟫ := hG x y
  have hCG (x : H) : G (C (G x)) = J (G x) - G (J x) := (DFunLike.congr_fun hC x).symm
  -- the term is symmetric and anticommutes with the complex structure
  have hCs (x y : H) : ⟪C x, y⟫ = ⟪x, C y⟫ := by
    have h1 : adjoint C = C := eq_of_forall_apply_eq hG hGi fun x => ext_inner_left ℝ fun y => by
      have h1 : ⟪y, G (adjoint C (G x))⟫ = ⟪G (C (G y)), x⟫ := by
        rw [← hGs, adjoint_inner_right, ← hGs]
      rw [h1, hCG, hCG, inner_sub_left, inner_sub_right, hJs, hGs, hGs, hJs]
      ring
    rw [← adjoint_inner_right, h1]
  have hCJ (x : H) : C (J x) = -J (C x) :=
    DFunLike.congr_fun (eq_of_forall_apply_eq (A := C ∘L J) (B := -(J ∘L C)) hG hGi fun x => by
      have h1 : J (G x) = G (J x + C (G x)) := by
        rw [map_add, hCG, add_sub_cancel]
      change G (C (J (G x))) = G (-J (C (G x)))
      rw [h1, hCG, ← h1, hJJ, map_add, hJJ, map_add, map_neg, map_neg]
      abel) x
  -- a complex linear term, up to multiples of the identity
  let γ₀ : H →L[ℝ] H := -(1 / 2 : ℝ) • (J ∘L C)
  have hγ₀ (x : H) : γ₀ x = -(1 / 2 : ℝ) • J (C x) := rfl
  have hγs (x y : H) : ⟪γ₀ x, y⟫ = ⟪x, γ₀ y⟫ := by
    rw [hγ₀, hγ₀, real_inner_smul_left, real_inner_smul_right, hJs, hCs, hCJ, inner_neg_right,
      neg_neg]
  have h1 := SpectralFlow.CompactResolvent.finite_setOf_eigenvalue (T := .id ℝ H + γ₀ ∘L G) hGc hGi
    (fun a b => by
      change ⟪a + γ₀ (G a), G b⟫ = ⟪G a, b + γ₀ (G b)⟫
      rw [inner_add_left, inner_add_right, hGs, hγs])
    (C := 1 + ‖γ₀‖) (by positivity) (fun a => by
      change ‖a‖ ≤ (1 + ‖γ₀‖) * (‖a + γ₀ (G a)‖ + ‖G a‖)
      have h1 : ‖a‖ ≤ ‖a + γ₀ (G a)‖ + ‖γ₀ (G a)‖ := by
        simpa using norm_sub_le (a + γ₀ (G a)) (γ₀ (G a))
      nlinarith [γ₀.le_opNorm (G a), norm_nonneg γ₀, norm_nonneg (a + γ₀ (G a)), norm_nonneg (G a),
        mul_nonneg (norm_nonneg γ₀) (norm_nonneg (a + γ₀ (G a)))]) 0 1
  obtain ⟨μ, hμ, hμ'⟩ := (Set.Icc_infinite (zero_lt_one' ℝ)).exists_notMem_finite h1
  let γ : H →L[ℝ] H := γ₀ - μ • .id ℝ H
  have hγ (x : H) : γ x = γ₀ x - μ • x := rfl
  have h2 : γ.toLinearMap.IsSymmetric := fun x y => by
    change ⟪γ x, y⟫ = ⟪x, γ y⟫
    rw [hγ, hγ, inner_sub_left, inner_sub_right, hγs, real_inner_smul_left, real_inner_smul_right]
  have h3 := ContinuousLinearMap.bijective_add_of_isCompactOperator (.refl ℝ H) (K := γ ∘L G)
    (hGc.clm_comp γ) <| (injective_iff_map_eq_zero _).2 fun a ha => by_contra fun h3 =>
      hμ' ⟨hμ, a, h3, by
        change a + (γ₀ (G a) - μ • G a) = 0 at ha
        rwa [← add_sub_assoc, sub_eq_zero] at ha⟩
  refine ⟨γ, h2, ContinuousLinearMap.ext fun x => ?_, isInvertible_greenOperator_timeGreen hG h2
    ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h3.1) (LinearMap.range_eq_top.2 h3.2), rfl⟩⟩
  change -(J (γ (J x)) + J (C x)) = γ x
  rw [hγ, hγ, hγ₀, hγ₀, map_sub, map_smul, map_smul, hJJ, hJJ, hCJ]
  module

end FurtherProofs.InstantonKnot
