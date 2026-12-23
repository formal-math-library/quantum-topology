/-
The maps to the circle made of the angles about the holes and about the cores.
-/
import Canon.Lemmas.CassonGordon.Filling.Reglue
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.TorusLinkLift
import Canon.Lemmas.Surface.StandardCup
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Maps of the standard surface to the circle from the angles

Every map of the standard surface to the circle is, up to an exponential, a product of powers of
the angles along and about the cores of the holes, which are defined on the handlebody off the
cores.

## Main results

* `Knot.CassonGordon.Filling.contMDiffAt_handleMap`: these products are smooth off the cores and
  axes.
* `Knot.CassonGordon.Filling.exists_handleMap_mul_exp`: the decomposition, smooth for smooth maps.
-/

open Set Complex Surface.StandardModel
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon.Filling

open _root_.Knot.CassonGordon.Filling

variable {g : ℕ}

/-- The product of powers of the angles along and about the cores. -/
def handleMap (a b : Fin g → ℤ) (q : E3) : Circle :=
  ∏ i, angle i q ^ a i * meridian i q ^ b i

/-- An integral power of a smooth map to the circle is smooth. -/
theorem contMDiffAt_circle_zpow {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → Circle} {x : M} {n : WithTop ℕ∞} (hf : ContMDiffAt I (𝓡 1) n f x) (k : ℤ) :
    ContMDiffAt I (𝓡 1) n (fun y => f y ^ k) x := by
  rcases k with k | k
  · simpa using hf.pow k
  · simpa using (hf.pow (k + 1)).inv

/-- The products are smooth off the axes and the cores. -/
theorem contMDiffAt_handleMap (a b : Fin g → ℤ) {q : E3} (hax : ∀ i : Fin g, toAxis i q ≠ 0)
    (hco : ∀ i : Fin g, toCore i q ≠ 0) : ContMDiffAt 𝓘(ℝ, E3) (𝓡 1) ∞ (handleMap a b) q := by
  refine contMDiffAt_finsetProd fun i _ => ?_
  exact (contMDiffAt_circle_zpow ((contMDiffAt_circleArg (hax i)).comp q
      (contDiff_toAxis i).contDiffAt.contMDiffAt) (a i)).mul
    (contMDiffAt_circle_zpow ((contMDiffAt_circleArg (hco i)).comp q
      (contDiffAt_toCore i (hax i)).contMDiffAt) (b i))

/-- Points of the standard surface avoid the axes. -/
theorem toAxis_ne_zero_of_mem (i : Fin g) {q : E3} (hq : q ∈ Surface.standard g) :
    toAxis i q ≠ 0 :=
  toAxis_ne_zero_of_defect_nonpos i (sub_eq_zero.2 hq).le

/-- Points of the standard surface avoid the cores. -/
theorem toCore_ne_zero_of_mem (i : Fin g) {q : E3} (hq : q ∈ Surface.standard g) :
    toCore i q ≠ 0 := fun h =>
  (defect_neg_of_toCore_eq_zero h).ne (sub_eq_zero.2 hq)

/-- On the standard surface the height function of a hole is never opposite to the position in
the meridian half-plane. -/
theorem doubleHeight_div_toCore_mem_slitPlane (j : Fin g) {q : E3}
    (hq : q ∈ Surface.standard g) :
    ContinuousLog.doubleHeight centre (fun _ : Fin g => 1 / (3 * (g : ℝ))) j q / toCore j q ∈
      slitPlane := by
  set r : Fin g → ℝ := fun _ => 1 / (3 * (g : ℝ))
  have hρ := coreRadius_pos j
  have hhd : ContinuousLog.IsHoleData (centre (g := g)) r := Surface.isHoleData_standard g
  have hdh := ContinuousLog.doubleHeight_ne_zero hhd j (q := q) hq
  have hco := toCore_ne_zero_of_mem j hq
  rw [mem_slitPlane_iff_not_le_zero]
  intro hle
  set k := (ContinuousLog.doubleHeight centre r j q / toCore j q)
  obtain ⟨hre, him⟩ := Complex.le_def.1 hle
  have hk : ContinuousLog.doubleHeight centre r j q = (k.re : ℂ) * toCore j q := by
    rw [show (k.re : ℂ) = k from Complex.ext rfl (by simpa using him.symm),
      div_mul_cancel₀ _ hco]
  have hk0 : k.re < 0 := lt_of_le_of_ne (by simpa using hre) fun h => hdh (by simp [hk, h])
  have hz : q 2 = 0 := by
    have : q 2 = k.re * q 2 := by simpa [ContinuousLog.doubleHeight, toCore] using congrArg im hk
    nlinarith
  have hψ : ContinuousLog.holeHeight centre r j (ContinuousLog.planeProj q) =
      k.re * (‖toAxis j q‖ - coreRadius g) := by
    simpa [ContinuousLog.doubleHeight, toCore] using congrArg re hk
  have hprof : profile g (q 0) (q 1) = 0 := by
    have : q 2 ^ 2 = profile g (q 0) (q 1) := hq
    rw [← this, hz]; ring
  have hn : ‖toAxis j q‖ ^ 2 = hole g j (q 0) (q 1) + (1 / (3 * (g : ℝ))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hole, ← centre]; simp [toAxis]; ring
  obtain ⟨hdisc, hholes⟩ := profile_nonneg_iff.1 hprof.ge
  have hψ' : ContinuousLog.holeHeight centre r j (ContinuousLog.planeProj q) =
      hole g j (q 0) (q 1) - (1 - q 0 ^ 2 - q 1 ^ 2) *
        ∏ i ∈ Finset.univ.erase j, hole g i (q 0) (q 1) := rfl
  have h13 : 1 / (3 * (g : ℝ)) = 2 / 3 * coreRadius g := by unfold coreRadius; ring
  have hnn := norm_nonneg (toAxis j q)
  rcases eq_or_ne (hole g j (q 0) (q 1)) 0 with h0 | h0
  · have hd := disc_pos_of_hole_nonpos h0.le
    have hp : 0 < ∏ i ∈ Finset.univ.erase j, hole g i (q 0) (q 1) :=
      Finset.prod_pos fun i hi => hole_pos_of_hole_nonpos (Finset.ne_of_mem_erase hi).symm h0.le
    have hlt : ‖toAxis j q‖ < coreRadius g := by
      rw [h0, zero_add, h13] at hn
      nlinarith
    nlinarith [mul_pos hd hp, mul_pos (neg_pos.2 hk0) (sub_pos.2 hlt)]
  · have hpos : 0 < hole g j (q 0) (q 1) := (hholes j).lt_of_ne' h0
    have hrest : (1 - q 0 ^ 2 - q 1 ^ 2) *
        ∏ i ∈ Finset.univ.erase j, hole g i (q 0) (q 1) = 0 := by
      refine (mul_eq_zero.1 (?_ : hole g j (q 0) (q 1) * _ = 0)).resolve_left h0
      rw [mul_left_comm, Finset.mul_prod_erase _ (fun i => hole g i (q 0) (q 1))
        (Finset.mem_univ j), ← profile_eq]
      exact hprof
    have hgt : coreRadius g < ‖toAxis j q‖ := by
      rcases mul_eq_zero.1 hrest with h1 | h1
      · have h2 : ‖((centre j : ℝ) : ℂ) + toAxis j q‖ = 1 := by
          rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
          simp [toAxis]
          linarith
        have h3 := norm_add_le ((centre j : ℝ) : ℂ) (toAxis j q)
        rw [h2, Complex.norm_real, Real.norm_eq_abs] at h3
        linarith [abs_centre_add_le j]
      · obtain ⟨i, hi, hi0⟩ := Finset.prod_eq_zero_iff.1 h1
        have hij := (Finset.ne_of_mem_erase hi).symm
        have hn' : ‖toAxis i q‖ ^ 2 = hole g i (q 0) (q 1) + (1 / (3 * (g : ℝ))) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hole, ← centre]; simp [toAxis]; ring
        rw [hi0, zero_add, h13] at hn'
        have h4 : ‖toAxis i q‖ ≤ coreRadius g := by nlinarith [norm_nonneg (toAxis i q)]
        have h5 : |centre j - centre i| ≤ ‖toAxis i q‖ + ‖toAxis j q‖ := by
          have h6 : ((centre j - centre i : ℝ) : ℂ) = toAxis i q - toAxis j q := by
            apply Complex.ext <;> simp [toAxis]
          rw [← Real.norm_eq_abs, ← Complex.norm_real (centre j - centre i), h6]
          exact norm_sub_le _ _
        linarith [four_coreRadius_le hij]
    nlinarith [mul_pos (neg_pos.2 hk0) (sub_pos.2 hgt)]

/-- The exponential of a sum. -/
theorem circleExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, Circle.exp_add, ih]

/-- Every map of the standard surface to the circle is a product of powers of the angles times
an exponential. -/
theorem exists_handleMap_mul_exp (u : C(Surface.standard g, Circle)) :
    ∃ (a b : Fin g → ℤ) (θ : C(Surface.standard g, ℝ)),
      ∀ x, u x = handleMap a b x * Circle.exp (θ x) := by
  set r : Fin g → ℝ := fun _ => 1 / (3 * (g : ℝ))
  have hhd : ContinuousLog.IsHoleData (centre (g := g)) r := Surface.isHoleData_standard g
  obtain ⟨hVc, hV0, hgen, -⟩ := ContinuousLog.isLogBasis_double hhd
  obtain ⟨n, φ, hφ, hu⟩ := hgen (fun x => (u ⟨x.1, x.2⟩ : ℂ))
    (continuous_subtype_val.comp (u.continuous.comp (continuous_subtype_val.subtype_mk fun x =>
      x.2)))
    fun x => Circle.coe_ne_zero _
  let dh : Fin g → Surface.standard g → ℂ := fun j x =>
    ContinuousLog.doubleHeight centre r j x.1
  let c : Fin g → Surface.standard g → ℝ := fun j x => (dh j x / toCore j x.1).arg
  have hc : ∀ j, Continuous (c j) := fun j => continuous_iff_continuousAt.2 fun x => by
    have hq : ContinuousAt (fun x => dh j x / toCore j x.1) x :=
      (((ContinuousLog.continuous_doubleHeight _ _ j).comp continuous_subtype_val).continuousAt).div
        ((continuous_toCore j).comp continuous_subtype_val).continuousAt
        (toCore_ne_zero_of_mem j x.2)
    exact ContinuousAt.comp (g := arg)
      (continuousAt_arg (doubleHeight_div_toCore_mem_slitPlane j x.2)) hq
  refine ⟨fun i => n (Sum.inl i), fun j => n (Sum.inr j),
    ⟨fun x => (φ ⟨x.1, x.2⟩).im + ∑ j, (n (Sum.inr j) : ℝ) * c j x,
      (continuous_im.comp (hφ.comp (continuous_subtype_val.subtype_mk fun x => x.2))).add
        (continuous_finsetSum _ fun j _ => continuous_const.mul (hc j))⟩, fun x => ?_⟩
  have hne : ∀ j ∈ Finset.univ, toAxis j x.1 ^ n (Sum.inl j) ≠ 0 := fun j _ =>
    zpow_ne_zero _ (toAxis_ne_zero_of_mem j x.2)
  have hne' : ∀ j ∈ Finset.univ, dh j x ^ n (Sum.inr j) ≠ 0 := fun j _ =>
    zpow_ne_zero _ (ContinuousLog.doubleHeight_ne_zero hhd j x.2)
  have hux : (u x : ℂ) = ((∏ j, toAxis j x.1 ^ n (Sum.inl j)) *
      ∏ j, dh j x ^ n (Sum.inr j)) * exp (φ ⟨x.1, x.2⟩) := by
    have hta : ∀ j : Fin g, ContinuousLog.doubleAngle centre j x.1 = toAxis j x.1 := fun j => by
      apply Complex.ext <;> simp [ContinuousLog.doubleAngle, ContinuousLog.planeProj, toAxis]
    refine (hu ⟨x.1, x.2⟩).trans ?_
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hta, dh]
  have h1 := congrArg circleArg hux
  rw [circleArg_coe, circleArg_mul (mul_ne_zero (Finset.prod_ne_zero_iff.2 hne)
      (Finset.prod_ne_zero_iff.2 hne')) (exp_ne_zero _),
    circleArg_mul (Finset.prod_ne_zero_iff.2 hne) (Finset.prod_ne_zero_iff.2 hne'),
    circleArg_prod _ _ hne, circleArg_prod _ _ hne', circleArg_exp] at h1
  rw [h1]
  have hmer : ∀ j, circleArg (dh j x) = meridian j x.1 * Circle.exp (c j x) := fun j =>
    circleArg_eq_mul_exp (toCore_ne_zero_of_mem j x.2)
      (ContinuousLog.doubleHeight_ne_zero hhd j x.2)
  simp only [circleArg_zpow (toAxis_ne_zero_of_mem _ x.2),
    circleArg_zpow (ContinuousLog.doubleHeight_ne_zero hhd _ x.2), dh] at *
  simp only [hmer, mul_zpow, Finset.prod_mul_distrib, handleMap, angle,
    ← Circle.exp_zsmul, zsmul_eq_mul]
  show _ = _ * Circle.exp ((φ _).im + ∑ j, (n (Sum.inr j) : ℝ) * c j x)
  rw [Circle.exp_add, circleExp_sum]
  simp only [mul_comm, mul_assoc, mul_left_comm]

/-- For a smooth map the exponent is smooth. -/
theorem exists_handleMap_mul_exp_contMDiff {u : Surface.standard g → Circle}
    (hu : ContMDiff (𝓡 2) (𝓡 1) ∞ u) :
    ∃ (a b : Fin g → ℤ) (θ : Surface.standard g → ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ θ ∧
      ∀ x, u x = handleMap a b x * Circle.exp (θ x) := by
  obtain ⟨a, b, θ, h⟩ := exists_handleMap_mul_exp ⟨u, hu.continuous⟩
  refine ⟨a, b, θ, Manifold.contMDiff_of_circleExp_comp θ.continuous ?_, h⟩
  have heq : (fun x => Circle.exp (θ x)) =
      fun x : Surface.standard g => (handleMap a b x)⁻¹ * u x := funext fun x => by
    rw [show u x = handleMap a b x * Circle.exp (θ x) from h x, inv_mul_cancel_left]
  rw [heq]
  intro x
  exact ((contMDiffAt_handleMap a b (fun i => toAxis_ne_zero_of_mem i x.2)
    (fun i => toCore_ne_zero_of_mem i x.2)).comp x
      (Surface.contMDiff_standard_val g x)).inv.mul (hu x)

end FurtherProofs.RationalSurgery.Knot.CassonGordon.Filling
