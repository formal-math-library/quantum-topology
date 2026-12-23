/-
The inside of the solid torus in the 3-sphere.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.CoreTwist
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.SolidTorus
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.SolidTurn
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear

/-!
# The inside of the solid torus in the 3-sphere

The open solid torus `(S¹ × ℝ) × ℝ` is the part of the 3-sphere around the great circle `w = 0`
cut off by the Clifford torus, and its full turn is the twist about this circle.

## Main results

* `FurtherTheory.TwistEigenvalue.exists_cover_eq`: the covering of the solid torus is onto.
* `FurtherTheory.TwistEigenvalue.exists_solidInside`: the inside of the solid torus and its turn.
-/

open scoped Manifold ContDiff
open Metric Set Function WRT WRT.Clifford Skein

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- The first complex coordinate of the covering of the solid torus. -/
theorem coord₁_cover (p : EuclideanSpace ℝ (Fin 3)) :
    coord₁ (cover p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      (√((coverScale p + 1) / (2 * coverScale p)) : ℝ) * (Circle.exp (p 0) : ℂ) := by
  rw [Circle.coe_exp]
  apply Complex.ext <;> simp [coord₁, coe_cover, coverFun, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The second complex coordinate of the covering of the solid torus. -/
theorem coord₂_cover (p : EuclideanSpace ℝ (Fin 3)) :
    coord₂ (cover p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ((√(2 * coverScale p * (coverScale p + 1)))⁻¹ : ℝ) * (⟨p 1, -p 2⟩ : ℂ) := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    exact div_eq_inv_mul _ _
  · rw [Complex.im_ofReal_mul]
    exact div_eq_inv_mul _ _

/-- The covering of the solid torus below the Clifford torus is onto. -/
theorem exists_cover_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < 1 / 2) :
    ∃ p, (cover p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x := by
  set n := normSq₂ (x : EuclideanSpace ℝ (Fin 4)) with hn
  set w := coord₂ (x : EuclideanSpace ℝ (Fin 4)) with hw
  set s := 1 / (1 - 2 * n) with hs
  have hn0 : 0 ≤ n := by rw [hn, ← norm_coord₂_sq]; positivity
  have hd : 0 < 1 - 2 * n := by linarith
  have hs1 : 0 < s := by positivity
  have hr : 0 < √(2 * s * (s + 1)) := Real.sqrt_pos.2 (by positivity)
  set p : EuclideanSpace ℝ (Fin 3) := !₂[Complex.arg (coord₁ (x : EuclideanSpace ℝ (Fin 4))),
    √(2 * s * (s + 1)) * w.re, -(√(2 * s * (s + 1)) * w.im)] with hp
  have hps : coverScale p = s := by
    have e : 1 + p 1 ^ 2 + p 2 ^ 2 = s ^ 2 := by
      have h1 : w.re ^ 2 + w.im ^ 2 = n := by
        rw [hn, ← norm_coord₂_sq, Complex.sq_norm, Complex.normSq_apply]
        ring
      have h2 : p 1 ^ 2 + p 2 ^ 2 = 2 * s * (s + 1) * n := by
        simp only [hp, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
        rw [neg_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_add, h1]
      rw [add_assoc, h2, hs]
      field_simp
      ring
    rw [coverScale, e, Real.sqrt_sq hs1.le]
  refine ⟨p, ext_coord ?_ ?_⟩
  · have h1 : (s + 1) / (2 * s) = ‖coord₁ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
      rw [norm_coord₁_sq, show normSq₁ (x : EuclideanSpace ℝ (Fin 4)) = 1 - n by
        have := normSq_add x; linarith, hs]
      field_simp
      ring
    rw [coord₁_cover, hps, h1, Real.sqrt_sq (norm_nonneg _), Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I _
  · rw [coord₂_cover, hps]
    apply Complex.ext <;> simp [hp, hr.ne', hw]

/-- **The inside of the solid torus.**  The open solid torus is the part of the 3-sphere below the
Clifford torus, and its full turn is the twist of the 3-sphere about the great circle. -/
theorem exists_solidInside :
    ∃ T : (Circle × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ T ∧ Injective T ∧
      (thickenedOrientation annulusOrientation).Preserves (Manifold.sphereOrientation 3) T ∧
      (∀ x, x ∈ range T ↔ normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < 1 / 2) ∧
      ∀ x, T (solidTurn x) = coreTwist 1 (T x) := by
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => !₂[2 * Real.pi * p 0, p 1, p 2]
        map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c p => by ext i; fin_cases i <;> simp [mul_left_comm]
        invFun := fun p => !₂[p 0 / (2 * Real.pi), p 1, p 2]
        left_inv := fun p => by ext i; fin_cases i <;> simp
        right_inv := fun p => by ext i; fin_cases i <;> simp; field_simp }
  have hL : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) L := by
    refine Manifold.Orientation.euclidean_preserves_of_det_pos L ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, L, Real.pi_pos]
  have hLs : ContMDiff (𝓡 3) (𝓡 3) ∞ L := L.contDiff.contMDiff
  let π : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    cover (L p)
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞
      (Subtype.val : lower → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := contMDiff_subtype_val
  have hπs : ContMDiff (𝓡 3) (𝓡 3) ∞ π :=
    hval.comp (contMDiff_cover.comp hLs)
  have hπo : (Manifold.Orientation.euclidean 3).Preserves (-Manifold.sphereOrientation 3) π :=
    fun p => Manifold.Orientation.PreservesAt.comp
      ((-Manifold.sphereOrientation 3).restrictOpens_preserves lower (cover (L p)))
      ((preserves_cover ((-Manifold.sphereOrientation 3).restrictOpens_preserves _)
        preserves_neg_bicollar (L p)).comp (hL p) (contMDiff_cover.mdifferentiableAt (by simp))
          (hLs.mdifferentiableAt (by simp)))
      (hval.mdifferentiableAt (by simp))
      ((contMDiff_cover.comp hLs).mdifferentiableAt (by simp))
  have hπ : IsLatticeCover (𝓡 3) π KCF.axisLattice := by
    refine ⟨hπs, fun p => injective_mfderiv_of_preserves hπo p,
      fun _ => BoundarylessManifold.isInteriorPoint, fun p q => ?_⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    rw [Subtype.val_inj, cover_eq_iff, mem_coverLattice, KCF.mem_axisLattice_iff]
    refine exists_congr fun k => and_congr ?_ Iff.rfl
    show 2 * Real.pi * p 0 - 2 * Real.pi * q 0 = _ ↔ p 0 - q 0 = _
    rw [← mul_sub, mul_right_inj' hpi]
  obtain ⟨T, hT, hTi, hTo, hTπ⟩ := Lens.exists_tubeCover_eq hπ hπo
  have hTe : ∀ θ u v : ℝ, T ((Circle.exp θ, u), v) = cover !₂[θ, u, v] := fun θ u v => by
    have h := congrFun hTπ !₂[θ / (2 * Real.pi), u, v]
    rw [Lens.tubeCover, Lens.solidCover_apply] at h
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
    simpa [π, L, e] using h
  refine ⟨T ∘ heightMirror, hT.comp contMDiff_heightMirror, hTi.comp injective_heightMirror, ?_,
    ?_, fun x => ?_⟩
  · exact fun x => (Manifold.Orientation.preservesAt_neg_left_iff.2 (hTo _)).comp
      (preserves_heightMirror _ x) (hT.mdifferentiableAt (by simp))
      (contMDiff_heightMirror.mdifferentiableAt (by simp))
  · refine fun x => ⟨?_, fun hx => ?_⟩
    · rintro ⟨⟨⟨l, u⟩, v⟩, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective l
      rw [comp_apply, heightMirror_apply, hTe]
      exact (mem_lower_iff _).1 (cover _).2
    · obtain ⟨p, rfl⟩ := exists_cover_eq hx
      refine ⟨((Circle.exp (p 0), p 1), -p 2), ?_⟩
      rw [comp_apply, heightMirror_apply, neg_neg, hTe]
      congr 2
      ext i
      fin_cases i <;> rfl
  · obtain ⟨⟨l, u⟩, v⟩ := x
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective l
    set w : ℂ := (Circle.exp θ : ℂ) * ⟨u, v⟩ with hw
    have hs : solidTurn ((Circle.exp θ, u), v) = ((Circle.exp θ, w.re), w.im) := by
      show solidTurnMap 1 _ = _
      simp only [solidTurnMap, zpow_one, hw]
    have hc : coverScale !₂[θ, w.re, -w.im] = coverScale !₂[θ, u, -v] := by
      have h1 : w.re ^ 2 + (-w.im) ^ 2 = u ^ 2 + (-v) ^ 2 := by
        have h := congrArg (fun z : ℝ => z ^ 2) ((norm_mul (Circle.exp θ : ℂ) ⟨u, v⟩).trans
          (by rw [Circle.norm_coe, one_mul]))
        simp only [← hw, Complex.sq_norm, Complex.normSq_apply] at h
        linarith
      simp only [coverScale, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      rw [add_assoc, h1, add_assoc]
    rw [hs, comp_apply, comp_apply, heightMirror_apply, heightMirror_apply, hTe, hTe]
    refine ext_coord ?_ ?_
    · rw [coord₁_coreTwist, coord₁_cover, coord₁_cover, hc]
      rfl
    · rw [coord₂_coreTwist, coord₁_cover, coord₂_cover, coord₂_cover, hc, PlanarDomain.dir_mul_coe,
        zpow_one]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, neg_neg]
        rw [Complex.eta, hw]
        exact (mul_left_comm _ _ _).trans (mul_comm _ _)
      · have := one_le_coverScale !₂[θ, u, -v]
        exact Real.sqrt_pos.2 (by positivity)

end FurtherTheory.TwistEigenvalue
