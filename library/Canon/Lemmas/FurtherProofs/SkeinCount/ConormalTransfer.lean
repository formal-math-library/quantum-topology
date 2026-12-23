/-
The conifold transition of a shifted conormal is not Lagrangian.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldTorus
import Canon.Lemmas.FurtherProofs.SkeinCount.TurnedConormal

/-!
# The transition of a shifted conormal

The conifold transition takes the directions of the covectors at a point of the three-sphere to the
points of the projective line.  So it takes each normal plane of a knot to a surface on which the
area form of the line does not vanish.

## Main result

* `SkeinCount.standardForm_circleConormal`: the transferred conormal of the great circle is not
  Lagrangian for the standard Kähler form.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Real Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SkeinCount

/-- The line over which a covector at the first unit vector is sent. -/
theorem fst_conifoldMap_single {p : EuclideanSpace ℝ (Fin 4)} (h0 : p 0 = 0) (hp : p ≠ 0) :
    (conifoldMap (EuclideanSpace.single 0 1, p)).1 = ![p 3 / ‖p‖, p 2 / ‖p‖, p 1 / ‖p‖] := by
  have hm : (EuclideanSpace.single 0 1, p) ∈ cotangentSphere :=
    ⟨by simp, by simp [EuclideanSpace.inner_single_left, h0]⟩
  obtain ⟨g, hg, hpg⟩ : ∃ g : ℝ, 0 < g ∧ ‖p‖ = g ^ 2 :=
    ⟨√‖p‖, sqrt_pos.2 (norm_pos_iff.2 hp), (sq_sqrt (norm_nonneg p)).symm⟩
  have hsq : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = (g ^ 2) ^ 2 := by
    rw [← hpg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, h0]
    ring
  rw [conifoldMap_eq hm hp, coneLift]
  have hT : ∑ i, ∑ j, Complex.normSq
      (quadricMatrix (conePoint (EuclideanSpace.single 0 1, p)) i j) = 4 * g ^ 2 := by
    simp [Fin.sum_univ_two, quadricMatrix, conePoint, hpg, sqrt_sq hg.le, h0, Complex.normSq_apply]
    field_simp
    nlinarith
  have hg0 : g ^ 2 ≠ 0 := (pow_pos hg 2).ne'
  funext k
  simp only [columnLine, hT]
  fin_cases k <;>
    simp [Fin.sum_univ_two, quadricMatrix, conePoint, hpg, sqrt_sq hg.le, h0,
      Complex.normSq_apply] <;>
    field_simp <;> ring

/-- The shifted conormal of the great circle. -/
def circleConormal (c : ℝ) : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  displacedTorus greatCircle (fun t => !₂[-sin t, cos t, 0, 0]) (fun _ => EuclideanSpace.single 2 1)
    (fun _ => EuclideanSpace.single 3 1) c

/-- **The transferred conormal** of the great circle is not Lagrangian for the standard form. -/
theorem standardForm_circleConormal {c : ℝ} (hc : 0 < c) :
    standardForm 1 (conifoldMap (circleConormal c (0, 0)))
      ![fderiv ℝ (fun x => conifoldMap (circleConormal c x)) (0, 0) (0, 1),
        fderiv ℝ (fun x => conifoldMap (circleConormal c x)) (0, 0) (0, Complex.I)] =
      -(c⁻¹ * c⁻¹) := by
  have hF := isKnotFrame_greatCircle
  obtain ⟨hs, hm, hL⟩ : IsProperSolidTorus (circleConormal c) ∧ (∀ x, circleConormal c x ∈
      cotangentSphere ∧ (circleConormal c x).2 ≠ 0) ∧ IsLagrangianImmersion cotangentSphereTangent
        (canonicalForm + (0 : ℝ) • conifoldDiscrepancy (standardForm 0)) (circleConormal c) :=
    covectorMap_displacedTorus_facts hF hc.ne' (.refl ℝ _) 0
  have hn (v : ℂ) : ‖(circleConormal c (0, v)).2‖ = √(c ^ 2 + ‖v‖ ^ 2) := by
    rw [← hF.norm_sq_displacedTorus_snd c (0, v), sqrt_sq (norm_nonneg _)]
    rfl
  have hG (v : ℂ) : (conifoldMap (circleConormal c (0, v))).1 =
      ![v.im / √(c ^ 2 + ‖v‖ ^ 2), v.re / √(c ^ 2 + ‖v‖ ^ 2), c / √(c ^ 2 + ‖v‖ ^ 2)] := by
    have h1 : circleConormal c (0, v) = (EuclideanSpace.single 0 1, (circleConormal c (0, v)).2) :=
      Prod.ext (by ext i; fin_cases i <;> simp [circleConormal, displacedTorus, greatCircle]) rfl
    rw [h1, fst_conifoldMap_single (by simp [circleConormal, displacedTorus]) (hm _).2, hn]
    simp [circleConormal, displacedTorus]
  have hD (z : ℂ) (k : Fin 3) : HasDerivAt
      (fun t : ℝ => (conifoldMap (circleConormal c (0, t • z))).1 k)
      ((fderiv ℝ (fun x => conifoldMap (circleConormal c x)) (0, 0) (0, z)).1 k) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ((0 : ℝ), t • z)) (0, z) 0 :=
      (hasDerivAt_const 0 0).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const z)
    have h2 := ((contDiff_conifoldMap_comp hs.1 hm).differentiable (by simp) (0, 0)).hasFDerivAt
    rw [← zero_smul ℝ z] at h2
    have h3 := ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
      (Fin 2 → Fin 2 → ℂ))).hasFDerivAt.comp_hasDerivAt 0 (h2.comp_hasDerivAt 0 h1)
    rwa [zero_smul] at h3
  have hq (z : ℂ) (b : ℝ) : HasDerivAt (fun t : ℝ => t * b / √(c ^ 2 + ‖t • z‖ ^ 2)) (b / c) 0 := by
    have h1 : (fun t : ℝ => t * b / √(c ^ 2 + ‖t • z‖ ^ 2)) =
        fun t : ℝ => t * b * (√(c ^ 2 + t ^ 2 * ‖z‖ ^ 2))⁻¹ := funext fun t => by
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, div_eq_mul_inv]
    have h2 : DifferentiableAt ℝ (fun t : ℝ => (√(c ^ 2 + t ^ 2 * ‖z‖ ^ 2))⁻¹) 0 := by
      have h3 : c ^ 2 + (0 : ℝ) ^ 2 * ‖z‖ ^ 2 ≠ 0 := by simpa using hc.ne'
      have h4 : DifferentiableAt ℝ (fun t : ℝ => c ^ 2 + t ^ 2 * ‖z‖ ^ 2) 0 := by fun_prop
      exact (h4.sqrt h3).inv (by simpa [sqrt_sq hc.le] using hc.ne')
    rw [h1]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const b).mul h2.hasDerivAt).congr_deriv (by
      simp [sqrt_sq hc.le, div_eq_mul_inv])
  have h0 (z : ℂ) : (fderiv ℝ (fun x => conifoldMap (circleConormal c x)) (0, 0) (0, z)).1 0 =
      z.im / c := (hD z 0).unique (by simpa [hG] using hq z z.im)
  have h1 (z : ℂ) : (fderiv ℝ (fun x => conifoldMap (circleConormal c x)) (0, 0) (0, z)).1 1 =
      z.re / c := (hD z 1).unique (by simpa [hG] using hq z z.re)
  have h2 : coneForm ![fderiv ℝ (fun x => conifoldMap (circleConormal c x)) (0, 0) (0, 1),
      fderiv ℝ (fun x => conifoldMap (circleConormal c x)) (0, 0) (0, Complex.I)] = 0 := by
    rw [fderiv_conifoldMap_comp hs.1 hm]
    refine (coneForm_conifoldMap _ _ _ (hm _).1 (hm _).2 (fderiv_mem_tangent hs.1 hm _ _)
      (fderiv_mem_tangent hs.1 hm _ _)).trans ?_
    simpa using hL.isotropic (0, 0) (0, 1) (0, Complex.I)
  rw [standardForm, ContinuousAlternatingMap.add_apply, h2, one_smul, areaForm_apply]
  simp [h0, h1, hG, sqrt_sq hc.le, hc.ne']

end SkeinCount
