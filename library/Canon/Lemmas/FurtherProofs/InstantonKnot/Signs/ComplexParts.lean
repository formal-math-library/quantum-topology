/-
Complex linear operators near a complex linear isomorphism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComparableClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LinearPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSigns

/-!
# Complex linear parts of operators

Let an operator be complex linear up to limits of operators of finite rank.  Then its complex linear
part differs from it by such a limit.  If the operator is near a complex linear isomorphism, then
its complex linear part is one, too, and has the complex sign one.

## Main result

* `FurtherProofs.InstantonKnot.exists_complexSigns_eq_one`: **complex linear parts.**
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section Part

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {T Z : E →L[ℝ] F}

/-- The complex linear part of the operator `T`. -/
private def complexPart (J : E →L[ℝ] E) (J' : F →L[ℝ] F) (T : E →L[ℝ] F) : E →L[ℝ] F :=
  (2⁻¹ : ℝ) • (T - J' ∘L T ∘L J)

private theorem complexPart_comp (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F) :
    complexPart J J' T ∘L J = J' ∘L complexPart J J' T := by
  have h1 (x : E) : J (J x) = -x := DFunLike.congr_fun hJ x
  have h2 (x : F) : J' (J' x) = -x := DFunLike.congr_fun hJ' x
  refine ContinuousLinearMap.ext fun x => ?_
  show (2⁻¹ : ℝ) • (T (J x) - J' (T (J (J x)))) = J' ((2⁻¹ : ℝ) • (T x - J' (T (J x))))
  rw [map_smul, map_sub, h1, h2, map_neg, map_neg]
  congr 1
  abel

private theorem complexPart_sub_mem (hJ' : J' ∘L J' = -.id ℝ F) (hT : IsAlmostComplex J J' T) :
    complexPart J J' T - T ∈ approximable E F := by
  have h1 (x : F) : J' (J' x) = -x := DFunLike.congr_fun hJ' x
  refine (congrArg (· ∈ approximable E F) (ContinuousLinearMap.ext fun x => ?_)).mp
    (comp_mem_approximable ((-2⁻¹ : ℝ) • J') hT)
  show (-2⁻¹ : ℝ) • J' (T (J x) - J' (T x)) = (2⁻¹ : ℝ) • (T x - J' (T (J x))) - T x
  rw [map_sub, h1]
  module

/-- A complex linear operator is its own complex linear part. -/
private theorem complexPart_sub_eq (hJ' : J' ∘L J' = -.id ℝ F) (hZ : Z ∘L J = J' ∘L Z) :
    complexPart J J' T - Z = complexPart J J' (T - Z) := by
  have h1 (x : E) : Z (J x) = J' (Z x) := DFunLike.congr_fun hZ x
  have h2 (x : F) : J' (J' x) = -x := DFunLike.congr_fun hJ' x
  refine ContinuousLinearMap.ext fun x => ?_
  show (2⁻¹ : ℝ) • (T x - J' (T (J x))) - Z x =
    (2⁻¹ : ℝ) • (T x - Z x - J' (T (J x) - Z (J x)))
  rw [map_sub, h1, h2]
  module

private theorem norm_complexPart_le : ‖complexPart J J' T‖ ≤ (1 + ‖J'‖ * ‖J‖) * ‖T‖ := by
  have h1 : ‖J' ∘L T ∘L J‖ ≤ ‖J'‖ * ‖J‖ * ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans_eq (by ring))
  have h2 := (norm_sub_le T (J' ∘L T ∘L J)).trans (add_le_add_right h1 _)
  rw [complexPart, norm_smul, norm_inv, Real.norm_ofNat]
  linarith [norm_nonneg (T - J' ∘L T ∘L J)]

end Part

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {J : E →L[ℝ] E} {J₁ : F →L[ℝ] F} {J' : E' →L[ℝ] E'} {J₁' : F' →L[ℝ] F'}
  {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'} {Z : E →L[ℝ] F} {T : E' →L[ℝ] F'} {𝒟 : Set (E' →L[ℝ] F')}

/-- **Complex linear parts** of operators near a complex linear isomorphism `Z` have the complex
sign one.  The isomorphisms `a` and `b` compare the spaces. -/
theorem exists_complexSigns_eq_one [CompleteSpace E'] [CompleteSpace F'] (h𝒟 : hull 𝒟 = 𝒟)
    (hT : T ∈ 𝒟) (hJ : J₁ ∘L J₁ = -.id ℝ F) (hJ' : J' ∘L J' = -.id ℝ E')
    (hJ₁' : J₁' ∘L J₁' = -.id ℝ F') (hT' : IsAlmostComplex J' J₁' T) (ha : ∀ u, J' (a u) = a (J u))
    (hb : ∀ f, J₁ (b.symm f) = b.symm (J₁' f)) (hZ : Z ∘L J = J₁ ∘L Z) {c : ℝ}
    (hc : ∀ X, ‖X - Z‖ ≤ c → X.IsInvertible)
    (h : (1 + ‖J₁‖ * ‖J‖) *
      ‖b.symm.toContinuousLinearMap ∘L T ∘L a.toContinuousLinearMap - Z‖ ≤ c) :
    ∃ K ∈ 𝒟, ‖b.symm.toContinuousLinearMap ∘L K ∘L a.toContinuousLinearMap - Z‖ ≤
        (1 + ‖J₁‖ * ‖J‖) *
          ‖b.symm.toContinuousLinearMap ∘L T ∘L a.toContinuousLinearMap - Z‖ ∧
      complexSigns J' J₁' (withoutBorder K) = 1 := by
  have h1 : b.symm.toContinuousLinearMap ∘L complexPart J' J₁' T ∘L a.toContinuousLinearMap =
      complexPart J J₁ (b.symm.toContinuousLinearMap ∘L T ∘L a.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun u => by simp [complexPart, ha, hb]
  have h2 := norm_complexPart_le (J := J) (J' := J₁)
    (T := b.symm.toContinuousLinearMap ∘L T ∘L a.toContinuousLinearMap - Z)
  rw [← complexPart_sub_eq hJ hZ, ← h1] at h2
  have h3 := hc _ (h2.trans h)
  rw [ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv] at h3
  refine ⟨complexPart J' J₁' T, h𝒟 ▸ ⟨T, hT, complexPart_sub_mem hJ₁' hT'⟩, h2, ?_⟩
  exact complexSigns_eq_one hJ' hJ₁' .zero .zero (ContinuousLinearMap.ext fun x => Prod.ext
    (DFunLike.congr_fun (complexPart_comp hJ' hJ₁') x.1) (Subsingleton.elim _ _))
      (isInvertible_withoutBorder h3)

end FurtherProofs.InstantonKnot
