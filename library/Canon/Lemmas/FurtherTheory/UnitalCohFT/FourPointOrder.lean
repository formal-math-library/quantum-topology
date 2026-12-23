/-
The classes of a field theory depend on the places of the vectors.
-/
import Canon.Lemmas.FurtherTheory.UnitalCohFT.FourPointHomogeneity

/-!
# The classes of a field theory depend on the places of the vectors

On the spheres with five marked points the theory with a class of four points has, for a unit and
four hyperplane classes, the pullback of the class of a point by forgetting the place of the unit.
These pullbacks differ: two of them have the intersection number one, and each has square zero.

## Main results

* `integral_forgetAt_mul_forget`: the intersection number.
* `exists_omega_ne`: a theory whose classes differ at two places of the unit.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset

noncomputable section

namespace FurtherTheory.CohFT

open ProjectiveSpaceRing

variable {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
  {p : ComplexCohomology (M.space 0 4)} (hp : M.integral 0 4 p = 1)

include hM hp

/-- The pullbacks of the class of a point by forgetting the last point and another one. -/
theorem integral_forgetAt_mul_forget (h : 2 < 2 * 0 + 4) (i : Fin 4) :
    M.integral 0 5 (ComplexCohomology.pullback (forgetAt M h i.castSucc) p *
      ComplexCohomology.pullback (M.forget h) p) = 1 := by
  have h3 : 2 < 2 * 0 + 3 := by norm_num
  have hx : coeff 3 1 (root 3 0) = 1 := by
    simpa using coeff_root_pow (n := 3) (k := 1) (by norm_num) 1
  have h1 := isPushforward_fourPointClass hM hp h3 fun _ => root 3 0
  rw [fourPointClass_four, integral_prod_truncation, coeff_prod_three, Fin.prod_univ_castSucc]
    at h1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hx, prod_const_one, one_mul, one_smul] at h1
  refine (isPushforward_forgetAt hM h3 h i h1 p).symm.trans ?_
  rw [map_one, one_mul]
  exact hp

omit hp in
/-- **A theory whose classes depend on the place of the unit.** -/
theorem exists_omega_ne {F : UnitalCohFT M (ProjectiveSpaceRing 3 0)}
    (hη : ∀ a b, F.pairing a b = integral 3 0 (a * b)) (h1 : F.unit = 1)
    {χ : ProjectiveSpaceRing 3 0} {r : ℕ} (b : Module.Basis (Fin r) ℂ (ProjectiveSpaceRing 3 0))
    (hb : χ = ∑ i, b i * F.pairing.dualBasis F.pairing_nondegenerate b i)
    (hF : ∀ {g n : ℕ}, 2 < 2 * g + n → ∀ v : Fin n → ProjectiveSpaceRing 3 0,
      F.omega g n v = integral 3 0 (χ ^ g * ∏ i, v i) • 1) :
    ∃ (F' : UnitalCohFT M (ProjectiveSpaceRing 3 0)) (x : ProjectiveSpaceRing 3 0),
      F'.omega 0 5 ![x, x, x, x, F'.unit] ≠ F'.omega 0 5 ![F'.unit, x, x, x, x] := by
  obtain ⟨p, hs, hp0, hp, -⟩ := exists_pointClass hM
  have hχ := coeff_eulerClass hη b
  rw [← hb] at hχ
  refine ⟨fourPointTheory hM hη hs hp0 hχ.1 hχ.2 h1 hF, root 3 0, fun h => ?_⟩
  have h4 : 2 < 2 * 0 + 4 := by norm_num
  have hx : coeff 3 1 (root 3 0) = 1 := by
    simpa using coeff_root_pow (n := 3) (k := 1) (by norm_num) 1
  let A : Fin 5 → ProjectiveSpaceRing 3 0 := Fin.snoc (fun _ : Fin 4 => root 3 0) 1
  let σ := (Fin.cycleIcc (0 : Fin 5) (Fin.last 4))⁻¹
  have hA : ![root 3 0, root 3 0, root 3 0, root 3 0, F.unit] = A := by
    rw [h1]
    exact funext fun i => by fin_cases i <;> rfl
  have hB : ![F.unit, root 3 0, root 3 0, root 3 0, root 3 0] = A ∘ σ := by
    rw [h1]
    exact funext fun i => by fin_cases i <;> rfl
  have ho : ∀ w, (fourPointTheory hM hη hs hp0 hχ.1 hχ.2 h1 hF).omega 0 5 w =
      integral 3 0 (∏ i, w i) • 1 + fourPointClass M (coeff 3 0) (coeff 3 1) p 5 w := fun w => by
    rw [← one_mul (∏ i, w i), ← pow_zero χ, ← hF (by norm_num)]
    rfl
  have hf : fourPointClass M (coeff 3 0) (coeff 3 1) p 5 A =
      ComplexCohomology.pullback (M.forget h4) p := by
    refine (fourPointClass_snoc_one hM (coeff_one (by norm_num)) (coeff_one (by norm_num)) h4
      _).trans ?_
    rw [fourPointClass_four, hx, prod_const_one, one_smul]
  have h2 : (_ : ComplexCohomology (M.space 0 5)) = _ :=
    (ho _).symm.trans ((congrArg _ hA.symm).trans (h.trans ((congrArg _ hB).trans (ho _))))
  have hσ : ∏ i, (A ∘ σ) i = ∏ i, A i := Equiv.prod_comp σ A
  rw [hσ, ← pullback_relabel_fourPointClass hM hs, hf, singularCohomologyRingMap_map,
    add_right_inj] at h2
  have h5 := integral_forgetAt_mul_forget hM hp h4 0
  rw [show forgetAt M h4 (Fin.castSucc 0) = (M.forget h4).comp (M.relabel σ).hom from rfl, ← h2,
    ← map_mul, integral_pullback_forget hM] at h5
  exact zero_ne_one h5

end FurtherTheory.CohFT
