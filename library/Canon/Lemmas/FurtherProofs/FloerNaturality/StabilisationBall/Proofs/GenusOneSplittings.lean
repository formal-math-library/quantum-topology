/-
Waldhausen's theorem for genus one.
-/
import Canon.Bridge.Proofs.Waldhausen.DiagonalPairs
import Canon.Bridge.Proofs.Waldhausen.GenusOne.DiagonalOne
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.Proofs.BendCap
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.Proofs.SideIsotopy

/-!
# Free splittings of genus one

Two free splittings of genus one of the three-sphere are isotopic.  Each has a pair of dual curves
which bound discs in the two sides, so the splittings correspond under a homeomorphism, and the cap
of the standard bend, turned off the pole, is a splitting invariant under a reflection.

## Main results

* `FurtherProofs.StabilisationBall.exists_isotopy_of_hasGenus_one`
-/

noncomputable section

open Set Metric Function Topology Canon Bridge.HeegaardStable WaldhausenSphere
  FurtherTheory.FloerNaturality
open Canon.BirthModel hiding scale Space
open scoped Manifold ContDiff

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {h k : S3 → ℝ}

/-- Two free splittings of genus one correspond under a homeomorphism. -/
theorem exists_homeomorph_of_hasGenus_one (hh : IsFreeSplitting h) (hhg : HasGenus h 1)
    (hk : IsFreeSplitting k) (hkg : HasGenus k 1) :
    ∃ F : S3 ≃ₜ S3, (∀ x, 0 < h x ↔ 0 < k (F x)) ∧ ∀ x, h x = 0 ↔ k (F x) = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace SphereThree := Canon.simplyConnectedSpace_sphere (by simp)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_diagonalSystem hh.contMDiff hh.regular hk.contMDiff
    hk.regular hhg hkg (nonempty_diagonalSystem_one (ManifoldOrientation.sphere 3) hh hhg).some
    (nonempty_diagonalSystem_one (ManifoldOrientation.sphere 3) hk hkg).some
  exact ⟨Φ.toHomeomorph, fun x => (hΦ x).1, fun x => (hΦ x).2⟩

/-- The function of the standard bend is even in the first coordinate. -/
theorem bendFun_eq_of_neg {x y : Space} (h0 : x 0 = -y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    bendFun x = bendFun y := by
  have hx : modelCoord.symm x =
      !₂[cubicRoot (x 2 / scale - x 1 ^ 2 + (x 0 / scale) ^ 2), x 1, x 0 / scale] := rfl
  have hy : modelCoord.symm y =
      !₂[cubicRoot (y 2 / scale - y 1 ^ 2 + (y 0 / scale) ^ 2), y 1, y 0 / scale] := rfl
  have e : x 0 / scale = -(y 0 / scale) := by rw [h0, neg_div]
  have hn : ‖modelCoord.symm x‖ ^ 2 = ‖modelCoord.symm y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, hx, hy, e, h1, h2]
    simp [Fin.sum_univ_three]
  rw [bendFun, bendFun, height, height, coeff, coeff, cutoff, cutoff, hn, hx, hy, e, h1, h2]
  simp

/-- On the axis the function of the standard bend is negative at height one. -/
theorem bendFun_ne_zero {x : Space} (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 1) :
    bendFun x ≠ 0 := by
  obtain ⟨hs, hs', -⟩ := scale_bounds
  have hx : modelCoord.symm x =
      !₂[cubicRoot (x 2 / scale - x 1 ^ 2 + (x 0 / scale) ^ 2), x 1, x 0 / scale] := rfl
  rw [h0, h1, h2] at hx
  set u := cubicRoot (1 / scale - 0 ^ 2 + (0 / scale) ^ 2) with hu
  have hu' : u ^ 3 / 3 + u = 1 / scale := by
    rw [hu, cubicRoot_spec]
    simp
  have hs1 : 1 / scale ≤ 5 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hs2 : 0 < 1 / scale := by positivity
  have hu0 : 0 < u := by
    by_contra! h
    have : u ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h
    linarith
  have hu1 : u ≤ 5 / 4 := by
    have : 0 < u ^ 3 := by positivity
    linarith
  have hn : ‖modelCoord.symm x‖ ^ 2 ≤ 1024 := by
    rw [EuclideanSpace.real_norm_sq_eq, hx]
    simp [Fin.sum_univ_three]
    nlinarith
  have hb : bendFun x = scale * (u ^ 3 / 3 - u) := by
    rw [bendFun, height, coeff, cutoff_eq_one hn, hx]
    congr 1
    simp
    ring
  rw [hb]
  refine mul_ne_zero (by linarith) (ne_of_lt ?_)
  nlinarith [mul_pos hu0 hu0]

/-- A free splitting of genus one which is invariant under the reflection and misses the pole. -/
theorem exists_reference_one :
    ∃ r : S3 → ℝ, IsFreeSplitting r ∧ HasGenus r 1 ∧ (∀ y, r (Braid.reflectDiffeomorph y) = r y) ∧
      ∀ y : S3, y.1 3 = 1 → r y ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨R, hR⟩ := exists_isFlatOutside_bendFun
  obtain ⟨hb, hg⟩ := isFreeSplitting_cap_bendFun
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    Manifold.swapZeroTwo.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 2 3))
  have hA : ∀ x, A x = !₂[x 2, x 1, x 3, x 0] := fun x => by
    ext i
    fin_cases i <;> simp [A, Manifold.swapZeroTwo_apply,
      LinearIsometryEquiv.piLpCongrLeft_apply] <;> rfl
  let Φ : S3 ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ S3 := Manifold.sphereDiffeomorph (n := 3) A
  have hΦ : ∀ y, (Φ y).1 = !₂[y.1 2, y.1 1, y.1 3, y.1 0] := fun y => hA y.1
  have hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => cap bendFun (Φ y) :=
    hR.contMDiff_cap.comp (Φ.contMDiff.of_le le_top)
  have hreg : ∀ y, cap bendFun (Φ y) = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => cap bendFun (Φ y)) y ≠ 0 := fun y hy h0 => by
    refine hR.mfderiv_cap_ne_zero hy ?_
    have h1 : cap bendFun = (fun y => cap bendFun (Φ y)) ∘ Φ.symm :=
      funext fun x => congrArg (cap bendFun) (Φ.apply_symm_apply x).symm
    have h2 : Φ.symm (Φ y) = y := Φ.symm_apply_apply y
    rw [h1, mfderiv_comp (Φ y) (hr.mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt (by simp)), h2, h0]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨h1, h2⟩ := isFreeSplitting_of_homeomorph hr hreg hb hg Φ.toHomeomorph
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  refine ⟨_, h1, h2, fun y => ?_, fun y hy => ?_⟩
  · have h3 : (Braid.reflectDiffeomorph y).1 = !₂[y.1 0, y.1 1, -y.1 2, y.1 3] :=
      Knot.reflectFour_apply y.1
    rw [cap, cap, hΦ, hΦ, h3]
    refine congrArg₂ _ (by simp) (bendFun_eq_of_neg ?_ ?_ ?_) <;> simp [Knot.stereoProj]
  · have h3 := Knot.norm_sq_eq_sum_four y.1
    rw [mem_sphere_zero_iff_norm.1 y.2, hy] at h3
    have h4 : ∀ i : Fin 4, y.1 i ^ 2 ≤ 0 → y.1 i = 0 := fun i hi =>
      (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hi (sq_nonneg _))
    have e0 := h4 0 (by nlinarith [sq_nonneg (y.1 1), sq_nonneg (y.1 2)])
    have e1 := h4 1 (by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 2)])
    have e2 := h4 2 (by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)])
    rw [cap, hΦ, e0, e1, e2, hy]
    refine mul_ne_zero (by simp) (bendFun_ne_zero ?_ ?_ ?_) <;> simp [Knot.stereoProj]

/-- **Waldhausen's theorem for genus one**: an isotopy of the three-sphere carries the sides of one
free splitting of genus one to those of another. -/
theorem exists_isotopy_of_hasGenus_one (hh : IsFreeSplitting h) (hhg : HasGenus h 1)
    (hk : IsFreeSplitting k) (hkg : HasGenus k 1) :
    ∃ Ψ : ℝ → S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, IsIsotopyOn univ ∅ Ψ ∧
      ∀ x, SignType.sign (k (Ψ 1 x)) = SignType.sign (h x) := by
  obtain ⟨r, hr, hrg, hrefl, hpole⟩ := exists_reference_one
  exact exists_isotopy_of_homeomorph hh.isCompactSide hk.isCompactSide hr.isCompactSide hrefl hpole
    (exists_homeomorph_of_hasGenus_one hh hhg hr hrg)
    (exists_homeomorph_of_hasGenus_one hk hkg hr hrg)

end FurtherProofs.StabilisationBall

end
