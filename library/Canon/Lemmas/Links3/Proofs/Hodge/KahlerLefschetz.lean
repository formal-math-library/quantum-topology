/-
The Lefschetz operators and the inverse star of a form of degree two at a point.
-/
import Canon.Lemmas.Links3.Proofs.Hodge.Lefschetz
import Canon.Lemmas.Links3.Proofs.Manifold.KahlerHodgeStar

/-!
# The operators of a form of degree two at a point

The proof of the Hodge-Riemann relations attaches to a form of degree two on `ℂ^d` a contraction, a
reflection, a star and its inverse, all through the matrix of the form.  The contraction is the
official dual Lefschetz operator, with the bivector inverse to the form; the reflection is the Weyl
element of the two Lefschetz operators; and the inverse star of a Kähler form is the official Hodge
star up to sign.

## Main results

* `Published3.Links.KahlerLefschetz.symm_lambda`: the dual Lefschetz operator.
* `Published3.Links.KahlerLefschetz.exists_contraction_eq`: the bivector is inverse to the form.
* `Published3.Links.KahlerLefschetz.symm_reflection`: the Weyl element.
* `Published3.Links.KahlerLefschetz.alternating_starInv`: the inverse star.
-/

open ExteriorAlgebra HodgeRiemann HodgeRiemann.Form Module
open scoped Manifold ContDiff Bundle

noncomputable section

namespace Published3.Links.KahlerLefschetz

open CoordinateForms

variable {d : ℕ}

/-- The bivector inverse to a form of degree two: its matrix is a quarter of the inverse of the
matrix of the form. -/
def inverseBivector (w : Form d) : ExteriorAlgebra ℝ (Dual ℝ (Coord d → ℝ)) :=
  ∑ a, ∑ c, inverseCoeff w a c • (ι ℝ (LinearMap.proj a : Dual ℝ (Coord d → ℝ)) *
    ι ℝ (LinearMap.proj c : Dual ℝ (Coord d → ℝ)))

/-- The contraction of the bivector of an antisymmetric matrix with a vector. -/
theorem contraction_sum {M : Type*} [AddCommGroup M] [Module ℝ M] {A : Coord d → Coord d → ℝ}
    (hA : ∀ a c, A c a = -A a c) (e : Coord d → M) (u : Dual ℝ M) :
    Hodge.contraction ℝ M (ι ℝ u) (∑ a, ∑ c, A a c • (ι ℝ (e a) * ι ℝ (e c))) =
      ι ℝ (∑ a, ∑ c, (2 * A a c * u (e a)) • e c) := by
  have hι : Hodge.contraction ℝ M (ι ℝ u) = CliffordAlgebra.contractLeft u := lift_ι_apply ℝ _ _ _
  have h : ∀ a c, CliffordAlgebra.contractLeft u (ι ℝ (e a) * ι ℝ (e c)) =
      u (e a) • ι ℝ (e c) - u (e c) • ι ℝ (e a) := fun a c => by
    refine (CliffordAlgebra.contractLeft_ι_mul _ _ _).trans (congrArg₂ (· - ·) rfl ?_)
    rw [Algebra.smul_def, Algebra.commutes]
    exact congrArg (ι ℝ (e a) * ·) (CliffordAlgebra.contractLeft_ι _ _ _)
  rw [hι]
  simp only [map_sum, map_smul, h, smul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a c => A a c • u (e c) • ι ℝ (e a)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hA a c]
  module

/-- The bivector is inverse to the form: the contraction of the bivector with a covector is a vector
whose contraction with the form gives the covector back. -/
theorem exists_contraction_eq {w : Form d} (hw : w ∈ gr d 2) (hu : IsUnit (twoMatrix w))
    (m : Coord d → ℝ) : ∃ u : Dual ℝ (Coord d → ℝ),
      Hodge.contraction ℝ _ (ι ℝ (Dual.eval ℝ _ m)) (inverseBivector w) = ι ℝ u ∧
        Hodge.contraction ℝ _ (ι ℝ u) ((exteriorAlgEquiv d).symm w) = ι ℝ m := by
  have h1 : (exteriorAlgEquiv d).symm w =
      ∑ a, ∑ c, twoCoeff w a c • (ι ℝ (Pi.single a (1 : ℝ)) * ι ℝ (Pi.single c 1)) := by
    rw [AlgEquiv.symm_apply_eq]
    simp only [map_sum, map_smul, map_mul, ← coordForm_eq]
    exact (sum_twoCoeff hw).symm
  refine ⟨_, contraction_sum (inverseCoeff_antisymm w) _ _, ?_⟩
  rw [h1, contraction_sum (twoCoeff_antisymm w)]
  congr 1
  ext c
  have h2 : ∀ b, 4 * m b * ∑ a, inverseCoeff w b a * twoCoeff w a c = if b = c then m b else 0 :=
    fun b => by
      rw [inverseCoeff_mul_twoCoeff hu]
      split_ifs <;> ring
  refine Eq.trans ?_ ((Finset.sum_congr rfl fun b _ => h2 b).trans (Fintype.sum_ite_eq' c m))
  simp only [Dual.eval_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_sum,
    LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum,
    Finset.sum_ite_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- **The dual Lefschetz operator.** The double contraction of a form `w` of degree two is the
official contraction with the bivector inverse to `w`. -/
theorem symm_lambda (w f : Form d) : (exteriorAlgEquiv d).symm (lambda w f) =
    Hodge.contraction ℝ (Coord d → ℝ) (inverseBivector w) ((exteriorAlgEquiv d).symm f) :=
  Lefschetz.form_quadContract (Pi.basisFun ℝ (Coord d)) (inverseCoeff w) f

/-- **The Weyl element.** The reflection of a form `w` of degree two is the official Weyl element of
the Lefschetz operator of `w` and its dual. -/
theorem symm_reflection [Module ℚ (End ℝ (ExteriorAlgebra ℝ (Coord d → ℝ)))] {w : Form d}
    (hw : w ∈ gr d 2) (f : Form d) : (exteriorAlgEquiv d).symm (reflection w f) =
      weylElement (Hodge.lefschetzOperator ((exteriorAlgEquiv d).symm w))
        (Hodge.contraction ℝ (Coord d → ℝ) (inverseBivector w)) ((exteriorAlgEquiv d).symm f) := by
  let e : End ℝ (Finset (Coord d) → ℝ) ≃+* End ℝ (ExteriorAlgebra ℝ (Coord d → ℝ)) :=
    (exteriorEquiv d).symm.conjRingEquiv
  have he : ∀ T f, e T ((exteriorAlgEquiv d).symm f) = (exteriorAlgEquiv d).symm (T f) :=
    fun T f =>
      congrArg (fun f => (exteriorEquiv d).symm (T f)) ((exteriorEquiv d).apply_symm_apply f)
  have h1 : e (Coord.quadWedge (twoCoeff w)) =
      Hodge.lefschetzOperator ((exteriorAlgEquiv d).symm w) := LinearMap.ext fun x => by
    obtain ⟨f, rfl⟩ := (exteriorAlgEquiv d).symm.surjective x
    rw [he, Hodge.lefschetzOperator, LinearMap.mulLeft_apply, ← map_mul]
    exact congrArg _ (quadWedge_twoCoeff hw f)
  have h2 : e (Coord.quadContract (inverseCoeff w)) =
      Hodge.contraction ℝ (Coord d → ℝ) (inverseBivector w) := LinearMap.ext fun x => by
    obtain ⟨f, rfl⟩ := (exteriorAlgEquiv d).symm.surjective x
    rw [he]
    exact symm_lambda w f
  refine (he (Coord.reflection _ _) f).symm.trans (LinearMap.congr_fun ?_ _)
  have hL := Coord.isNilpotent_quadWedge (twoCoeff w)
  have hΛ := Coord.isNilpotent_quadContract (inverseCoeff w)
  rw [← h1, ← h2, Lefschetz.reflection_eq_weylElement, weylElement, weylElement, map_mul, map_mul,
    IsNilpotent.map_exp hL, IsNilpotent.map_exp hΛ.neg, map_neg]

/-- **The inverse star.** In every chart and in the degree `k`, the inverse of the star of a Kähler
form is the official Hodge star of its metric, times `(-1) ^ (d + k (k + 1) / 2)`. -/
theorem alternating_starInv {J : Type} [Fintype J] {X : ChartAtlas J d}
    {w : J → (Fin d → ℂ) → Form d} (hw : X.IsKahler w) (σ : J) :
    ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z),
      (∀ z u v : Fin d → ℂ, g.inner z u v = alternating 2 (w σ z) ![u, Complex.I • v]) ∧
      ∀ {k l : ℕ} (_ : k + l = 2 * d) (f : (Fin d → ℂ) → Form d) (z : Fin d → ℂ),
        alternating l (starInv (w σ z) (f z)) = ((-1) ^ d * hodgeSign k) •
          Manifold.hodgeStar g (KahlerHodgeStar.complexOrientation d) l
            (fun z => alternating k (f z)) z := by
  obtain ⟨g, hg, h⟩ := KahlerHodgeStar.alternating_starField hw σ
  refine ⟨g, hg, fun hkl f z => ?_⟩
  have h1 : starInv (w σ z) (f z) = (-1 : ℝ) ^ d • star (w σ z) (f z) := by
    have h2 := congrArg (starInv (w σ z)) ((hw.isStarAt σ z).apply_apply (f z))
    rw [starInv_star, map_smul] at h2
    rw [h2, smul_smul, ← mul_pow]
    simp
  rw [h1, map_smul, mul_smul, ← h hkl f z]
  rfl

end Published3.Links.KahlerLefschetz
