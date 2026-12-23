/-
The thickened one-holed torus is not Seifert fibred.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.FurtherTheory.Manifold3.HoledTorusPair
import Canon.Lemmas.FurtherTheory.Manifold3.HoledTorusRim
import Canon.Lemmas.Manifold3.SeifertVolume.ToroidalBoundary
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.TopManifold.EulerBoundary
import Canon.Lemmas.TopManifold.FinProd

/-!
# The Euler characteristic of the one-holed torus

The torus is the one-holed torus with a square filled in, so the one-holed torus has Euler
characteristic `-1`.  A Seifert fibred space has Euler characteristic zero, as its boundary is made
of tori.

## Main results

* `FurtherTheory.eulerCharacteristic_holedTorus`.
* `FurtherTheory.isEmpty_seifertFibration_holedTorus`.
-/

open Set Metric Topology AlgebraicTopology TopManifold Manifold3

namespace FurtherTheory

/-- The one-holed torus has Euler characteristic `-1`. -/
theorem eulerCharacteristic_holedTorus : (∃ N, IsHomologyFinite HoledTorus.Surface N) ∧
    eulerCharacteristic HoledTorus.Surface = -1 := by
  have hπ := Real.pi_pos
  obtain ⟨e, -, hle, hlt, -⟩ := exists_square_homeomorph_disc
  let cap : closedBall (0 : ℂ) 1 × Unit → Circle × Circle := fun p =>
    squarePoint ((Real.pi / 2 : ℝ) * e.symm p.1)
  have hcap : Continuous cap := continuous_squarePoint.comp (by fun_prop)
  have hsq : ∀ p : closedBall (0 : ℂ) 1 × Unit, |(e.symm p.1).re| ≤ 1 ∧ |(e.symm p.1).im| ≤ 1 :=
    fun p => (hle _).1 (by rw [e.apply_symm_apply]; exact mem_closedBall_zero_iff.1 p.1.2)
  have hπx : ∀ x : ℝ, |x| ≤ 1 → |Real.pi / 2 * x| ≤ Real.pi / 2 := fun x hx => by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hx
  have hre : ∀ p, (((Real.pi / 2 : ℝ) : ℂ) * e.symm p).re = Real.pi / 2 * (e.symm p).re := fun p =>
    Complex.re_ofReal_mul _ _
  have him : ∀ p, (((Real.pi / 2 : ℝ) : ℂ) * e.symm p).im = Real.pi / 2 * (e.symm p).im := fun p =>
    Complex.im_ofReal_mul _ _
  have hinj : Function.Injective cap := fun p q h => by
    have h1 : (((Real.pi / 2 : ℝ) : ℂ) * e.symm p.1) = ((Real.pi / 2 : ℝ) : ℂ) * e.symm q.1 := by
      refine Complex.ext ?_ ?_
      · refine eq_of_exp_eq ?_ ?_ (neg_injective (congrArg Prod.fst h)) <;> rw [hre] <;>
          exact (hπx _ (hsq _).1).trans_lt (by linarith)
      · refine eq_of_exp_eq ?_ ?_ (neg_injective (congrArg Prod.snd h)) <;> rw [him] <;>
          exact (hπx _ (hsq _).2).trans_lt (by linarith)
    have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) h1
    exact Prod.ext (Subtype.ext (e.symm.injective h2)) rfl
  have hcos : ∀ x : ℝ, |x| ≤ 1 → (0 ≤ -Real.cos (Real.pi / 2 * x) ↔ ¬ |x| < 1) := fun x hx => by
    rw [neg_nonneg]
    constructor
    · intro h hlt
      refine absurd h (not_le.2 (Real.cos_pos_of_mem_Ioo (abs_lt.1 ?_)))
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_lt_of_lt_one_right (by positivity) hlt
    · intro h
      rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity), hx.antisymm (not_lt.1 h), mul_one,
        Real.cos_pi_div_two]
  have h1 : Continuous fun q : Circle × Circle => (q.1 : ℂ).re := by fun_prop
  have h2 : Continuous fun q : Circle × Circle => (q.2 : ℂ).re := by fun_prop
  let A : Set (Circle × Circle) := {q | 0 ≤ (q.1 : ℂ).re ∨ 0 ≤ (q.2 : ℂ).re}
  have hA : IsClosed A := (isClosed_le continuous_const h1).union (isClosed_le continuous_const h2)
  have hbd : ∀ p : closedBall (0 : ℂ) 1 × Unit, cap p ∈ A ↔ ‖(p.1 : ℂ)‖ = 1 := fun p => by
    have h3 := mem_closedBall_zero_iff.1 p.1.2
    have h4 := hlt (e.symm p.1)
    rw [e.apply_symm_apply] at h4
    show 0 ≤ ((-Circle.exp _ : Circle) : ℂ).re ∨ 0 ≤ ((-Circle.exp _ : Circle) : ℂ).re ↔ _
    rw [re_neg_exp, re_neg_exp, hre, him, hcos _ (hsq p).1, hcos _ (hsq p).2, ← not_and_or, ← h4,
      not_lt]
    exact ⟨h3.antisymm, fun h => h.ge⟩
  have hcov : ∀ q : Circle × Circle, q ∈ A ∨ ∃ p, cap p = q := fun q => by
    by_cases hq : q ∈ A
    · exact Or.inl hq
    have harg : ∀ u : Circle, (u : ℂ).re < 0 → |Complex.arg ((-u : Circle) : ℂ)| < Real.pi / 2 :=
      fun u hu => Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by
        show 0 < (-(u : ℂ)).re
        rw [Complex.neg_re]
        linarith))
    have hq' := not_or.1 hq
    have ha := harg q.1 (not_le.1 hq'.1)
    have hb := harg q.2 (not_le.1 hq'.2)
    let w : ℂ := ⟨Complex.arg ((-q.1 : Circle) : ℂ) / (Real.pi / 2),
      Complex.arg ((-q.2 : Circle) : ℂ) / (Real.pi / 2)⟩
    have hw : ‖e w‖ ≤ 1 := (hle w).2 (by
      simp only [w, abs_div, abs_of_pos (show 0 < Real.pi / 2 by positivity)]
      exact ⟨(div_le_one (by positivity)).2 ha.le, (div_le_one (by positivity)).2 hb.le⟩)
    refine Or.inr ⟨(⟨e w, mem_closedBall_zero_iff.2 hw⟩, ()), ?_⟩
    have e1 : ((Real.pi / 2 : ℝ) : ℂ) * e.symm (e w) =
        ⟨Complex.arg ((-q.1 : Circle) : ℂ), Complex.arg ((-q.2 : Circle) : ℂ)⟩ := by
      rw [e.symm_apply_apply]
      refine Complex.ext ?_ ?_
      · rw [Complex.re_ofReal_mul]
        exact mul_div_cancel₀ _ (by positivity)
      · rw [Complex.im_ofReal_mul]
        exact mul_div_cancel₀ _ (by positivity)
    show squarePoint _ = q
    rw [e1]
    refine Prod.ext ?_ ?_
    · show -Circle.exp (Complex.arg _) = _
      rw [Circle.exp_arg, neg_neg]
    · show -Circle.exp (Complex.arg _) = _
      rw [Circle.exp_arg, neg_neg]
  obtain ⟨N, hN⟩ : ∃ N, IsHomologyFinite Circle N :=
    ⟨_, (isHomologyFinite_sphere 1).of_homotopyEquiv
      Circle.homeomorphEuclideanSphere.toHomotopyEquiv⟩
  obtain ⟨hT, hT0⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero hN
  have hU : IsHomologyFinite Unit 1 := isHomologyFinite_of_contractibleSpace
  obtain ⟨hiff, hχ⟩ := eulerCharacteristic_of_handles (m := 1) hA (fun _ => cap) (fun _ => hcap)
    (fun i j p q h => ⟨Subsingleton.elim i j, hinj h⟩)
    (fun q => (hcov q).imp_right fun ⟨p, h⟩ => ⟨0, p, h⟩)
    (fun _ p => hbd p) hU
  have h3 := hiff.2 ⟨_, hT⟩
  have h4 := hχ h3
  rw [hT0] at h4
  rw [BordismB.eulerCharacteristic_eq_one_of_contractibleSpace Unit] at h4
  refine ⟨h3, ?_⟩
  show eulerCharacteristic A = -1
  push_cast at h4
  linarith

/-- The thickened one-holed torus has Euler characteristic `-1`. -/
theorem eulerCharacteristic_thickHoledTorus :
    eulerCharacteristic (HoledTorus.Surface × unitInterval) = -1 := by
  obtain ⟨⟨N, hN⟩, hχ⟩ := eulerCharacteristic_holedTorus
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact (IsHomologyFinite.prod_of_contractibleSpace hN).2.trans hχ

/-- The thickened one-holed torus is not Seifert fibred. -/
theorem isEmpty_seifertFibration_holedTorus :
    IsEmpty (SeifertFibration (HoledTorus.Surface × unitInterval)) := by
  refine ⟨fun F => ?_⟩
  have := HoledTorus.compactSpace_surface
  obtain ⟨o⟩ := nonempty_orientation_holedTorus
  obtain ⟨μ⟩ := o.nonempty_rOrientation
  obtain ⟨k, ⟨e⟩⟩ := F.hasToroidalBoundary μ
  have h := eulerCharacteristic_boundary_eq_two_mul (d := 2) (by decide)
    (HoledTorus.isTopologicalManifold_surface.prod_one isTopologicalManifold_unitInterval) μ
  rw [eulerCharacteristic_eq_of_homeomorph e,
    eulerCharacteristic_fin_prod_circle_prod isTopologicalManifold_circle k,
    eulerCharacteristic_thickHoledTorus] at h
  norm_num at h

end FurtherTheory
