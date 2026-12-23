/-
Embeddings along slopes with the same first column differ by a twist isotopic to the identity.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusPlacement
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.Embedding
import Canon.Skein.FramedSkeinModule
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Independence of the embedding along a slope of the matrix

The matrices with first column `x₀` are `γ Tⁿ`, and `Tⁿ` acts on the axis annulus as the twist
`(z, y) ↦ (z exp (i n arctan y), y)` of the annulus, which is isotopic to the identity.

## Main results

* `Homfly.TorusPlacement.mk_slopeEmbedding_eq`: matrices with the same first column carry a link
  of the thickened annulus to isotopic links.
-/

noncomputable section

namespace Homfly.TorusPlacement

open scoped Manifold ContDiff
open Matrix Skein Set Function

/-- The twist of the thickened annulus by the angle `c arctan y`. -/
def annulusShear (c : ℝ) (q : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((q.1.1 * Circle.exp (c * Real.arctan q.1.2), q.1.2), q.2)

/-- Twists compose by adding their angles. -/
theorem annulusShear_annulusShear (c c' : ℝ) (q : (Circle × ℝ) × ℝ) :
    annulusShear c (annulusShear c' q) = annulusShear (c + c') q := by
  simp only [annulusShear, mul_assoc, ← Circle.exp_add]
  rw [show c' * Real.arctan q.1.2 + c * Real.arctan q.1.2 = (c + c') * Real.arctan q.1.2 by ring]

/-- The twist by zero is the identity. -/
theorem annulusShear_zero (q : (Circle × ℝ) × ℝ) : annulusShear 0 q = q := by
  simp [annulusShear]

/-- The twists are smooth, jointly in the angle and the point. -/
theorem contMDiff_annulusShear :
    ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun x : ℝ × ((Circle × ℝ) × ℝ) => annulusShear x.1 x.2 := by
  have hy : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun x : ℝ × ((Circle × ℝ) × ℝ) => x.2.1.2 :=
    contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd)
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun x : ℝ × ((Circle × ℝ) × ℝ) => x.1 * Real.arctan x.2.1.2 :=
    contMDiff_fst.mul (Real.contDiff_arctan.contMDiff.comp hy)
  exact ((((contMDiff_fst.comp (contMDiff_fst.comp contMDiff_snd)).mul
    (contMDiff_circleExp.comp ha))).prodMk hy).prodMk (contMDiff_snd.comp contMDiff_snd)

/-- A twist carries a family of bands to a family of bands. -/
theorem isBandFamily_annulusShear (c : ℝ) {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => annulusShear c (b i p) := by
  have hs : ∀ c : ℝ, ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (annulusShear c) := fun c =>
    contMDiff_annulusShear.comp (contMDiff_const.prodMk contMDiff_id)
  have hinv : annulusShear (-c) ∘ annulusShear c = id := by
    funext q
    rw [Function.comp_apply, annulusShear_annulusShear, neg_add_cancel, annulusShear_zero, id]
  refine hb.comp_of_injOn (hs c) (LeftInverse.injective (g := annulusShear (-c)) (congrFun hinv)).injOn (fun x _ => ?_)
    fun x _ => BoundarylessManifold.isInteriorPoint
  have h := mfderiv_comp x ((hs (-c)).mdifferentiableAt (by simp))
    ((hs c).mdifferentiableAt (x := x) (by simp))
  rw [hinv, mfderiv_id] at h
  intro v w hvw
  exact (DFunLike.congr_fun h v).trans
    ((congrArg (mfderiv _ _ (annulusShear (-c)) _) hvw).trans (DFunLike.congr_fun h w).symm)

/-- Matrices with the same first column differ on the axis annulus by a twist. -/
theorem slopeEmbedding_eq_comp_annulusShear {γ γ' : SpecialLinearGroup (Fin 2) ℤ}
    (h₀ : γ' 0 0 = γ 0 0) (h₁ : γ' 1 0 = γ 1 0) :
    ∃ n : ℤ, ∀ q, slopeEmbedding γ' q = slopeEmbedding γ (annulusShear n q) := by
  have d : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.det_coe
  have d' : γ 0 0 * γ' 1 1 - γ' 0 1 * γ 1 0 = 1 := by
    rw [← h₀, ← h₁, ← Matrix.det_fin_two]; exact γ'.det_coe
  refine ⟨γ' 0 1 * γ 1 1 - γ' 1 1 * γ 0 1, fun q => ?_⟩
  have e₀ : γ' 0 1 = γ 0 0 * (γ' 0 1 * γ 1 1 - γ' 1 1 * γ 0 1) + γ 0 1 := by
    linear_combination -γ' 0 1 * d + γ 0 1 * d'
  have e₁ : γ' 1 1 = γ 1 0 * (γ' 0 1 * γ 1 1 - γ' 1 1 * γ 0 1) + γ 1 1 := by
    linear_combination -γ' 1 1 * d + γ 1 1 * d'
  generalize γ' 0 1 * γ 1 1 - γ' 1 1 * γ 0 1 = n at e₀ e₁
  simp only [slopeEmbedding, Function.comp_apply, Prod.map, id, axisAnnulus, annulusShear,
    thickMatrix, h₀, h₁, e₀, e₁, _root_.zpow_add, _root_.zpow_mul, mul_zpow,
    Circle.exp_intCast_mul]
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;>
    rw [← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm (_ : ℤ) n, mul_assoc]

/-- Matrices with the same first column carry a link of the thickened annulus to isotopic
links. -/
theorem mk_slopeEmbedding_eq {γ γ' : SpecialLinearGroup (Fin 2) ℤ}
    (h₀ : γ' 0 0 = γ 0 0) (h₁ : γ' 1 0 = γ 1 0) {n : ℕ}
    {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    OrientedLinkClass.mk (fun i p => slopeEmbedding γ (b i p))
        (hb.comp_of_preserves (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ)
          (preserves_slopeEmbedding γ)) =
      OrientedLinkClass.mk (fun i p => slopeEmbedding γ' (b i p))
        (hb.comp_of_preserves (contMDiff_slopeEmbedding γ') (injective_slopeEmbedding γ')
          (preserves_slopeEmbedding γ')) := by
  obtain ⟨k, hk⟩ := slopeEmbedding_eq_comp_annulusShear h₀ h₁
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u i p => slopeEmbedding γ (annulusShear (u * k) (b i p)), Equiv.refl _, fun _ => 1,
      fun i => (contMDiff_slopeEmbedding γ).comp (contMDiff_annulusShear.comp
        ((((contDiff_fst.mul contDiff_const).contMDiff)).prodMk
          ((hb.1 i).comp contDiff_snd.contMDiff))),
      fun u _ => (isBandFamily_annulusShear (u * k) hb).comp_of_preserves
        (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ) (preserves_slopeEmbedding γ),
      fun _ => abs_one, ?_, fun i s t => ?_⟩)
  · funext i p
    simp [annulusShear_zero]
  · simp [hk]

end Homfly.TorusPlacement
