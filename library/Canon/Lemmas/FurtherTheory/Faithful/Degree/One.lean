/-
The relator polygon of a point of Teichmüller space has degree one.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Degree.Character
import Canon.Lemmas.FurtherTheory.Faithful.Degree.Polygon
import Canon.Lemmas.FurtherTheory.Faithful.Degree.Torus
import Canon.Lemmas.FurtherTheory.Faithful.Degree.Winding
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Cover
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Harmonic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Degree

/-!
# The relator polygon has degree one

The sum over the cones of the relator polygon of an invariant density is an integral multiple of
its integral over the surface.  For the pull-back of a form of the torus by the map with the periods
dual to a handle the sum is one and the integral is an integer, so the factor is one.

## Main results

* `FurtherTheory.Faithful.sum_coneIntegral_eq_integral`: the sum over the cones is the integral.
* `FurtherTheory.Faithful.relatorArea_eq_integral`: the area of the relator polygon.
* `FurtherTheory.Faithful.sum_corner_eq_integral`: the pairing of the periods of two maps.
-/

open Complex FlatConnection LowDimensionalTopology.TwistedHodge MeasureTheory QuantumRep.SUn Set
open StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

section Density

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {B : V →L[ℝ] V →L[ℝ] ℝ} {P Q : ℂ → V} {R : Γ →* (V ≃ₗᵢ[ℂ] V)}
  {c c' : Γ → V}

/-- The density of `B(dP ∧ dQ)` is as smooth as the differentials. -/
theorem contDiffOn_crossDensity (hP : ContDiffOn ℝ 2 P upperHalfPlaneSet)
    (hQ : ContDiffOn ℝ 2 Q upperHalfPlaneSet) :
    ContDiffOn ℝ 1 (fun z => (crossDensity B P Q z : ℂ)) upperHalfPlaneSet := by
  have hd : ∀ {F : ℂ → V}, ContDiffOn ℝ 2 F upperHalfPlaneSet → ∀ v,
      ContDiffOn ℝ 1 (fun w => fderiv ℝ F w v) upperHalfPlaneSet := fun hF v =>
    (hF.fderiv_of_isOpen isOpen_upperHalfPlaneSet (by norm_num)).clm_apply contDiffOn_const
  exact ofRealCLM.contDiff.comp_contDiffOn
    ((B.isBoundedBilinearMap.contDiff.comp_contDiffOn ((hd hP 1).prodMk (hd hQ I))).sub
      (B.isBoundedBilinearMap.contDiff.comp_contDiffOn ((hd hP I).prodMk (hd hQ 1))))

/-- The density of `B(dP ∧ dQ)` is invariant. -/
theorem movedDensity_crossDensity (hP : IsAffineEquivariant ι R c P)
    (hQ : IsAffineEquivariant ι R c' Q) (hPd : ContDiffOn ℝ 1 P upperHalfPlaneSet)
    (hQd : ContDiffOn ℝ 1 Q upperHalfPlaneSet) (hB : ∀ γ x y, B (R γ x) (R γ y) = B x y) (γ : Γ)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    movedDensity (ι γ) (fun z => (crossDensity B P Q z : ℂ)) z = crossDensity B P Q z := by
  set l := deriv (moebius (ι γ)) z with hl
  have h1 : l * 1 = l.re • (1 : ℂ) + l.im • I := by apply Complex.ext <;> simp
  have h2 : l * I = (-l.im) • (1 : ℂ) + l.re • I := by apply Complex.ext <;> simp
  have e := fun v w => hB γ (fderiv ℝ P z v) (fderiv ℝ Q z w)
  simp only [← fderiv_moebius_apply hP hPd γ hz, ← fderiv_moebius_apply hQ hQd γ hz, ← hl] at e
  rw [movedDensity, ← ofReal_mul]
  congr 1
  rw [crossDensity, crossDensity, ← e 1 I, ← e I 1, h1, h2, ← hl, ← normSq_eq_norm_sq, normSq_apply]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

end Density

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {j : RelatorGroup g →* SL(2, ℝ)}
  {χ : ℂ → ℝ}

/-- The integral of the area over the surface. -/
theorem integral_cutoff_areaDensity (χ : ℂ → ℝ) :
    ∫ z, (χ z : ℂ) * areaDensity z = ((∫ z, χ z * (z.im ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [areaDensity])

/-- **The relator polygon of a point of Teichmüller space has degree one**: the sum over its cones
of an invariant density is the integral over the surface. -/
theorem sum_coneIntegral_eq_integral (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hj : ∀ x, j (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact j)
    (hχ : IsCutoff j χ) {η : ℂ → ℂ} (hη : ContDiffOn ℝ 1 η upperHalfPlaneSet)
    (hi : ∀ γ, ∀ z ∈ upperHalfPlaneSet, movedDensity (j γ) η z = η z) :
    ∑ l, coneIntegral I (relatorEdge h j l) (relatorEdgeDeriv h j l) η =
      ∫ z, (χ z : ℂ) * η z := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hU := isOpen_upperHalfPlaneSet
  obtain ⟨M, hM⟩ := exists_int_sum_cone_eq hj hp hχ
  suffices h1 : M = 1 by rw [hM η hη hi, h1, Int.cast_one, one_mul]
  -- the map to the torus
  obtain ⟨u, hu⟩ := exists_relatorCharacter (g := g)
    (Pi.mulSingle (⟨0, by omega⟩, 0) (Multiplicative.ofAdd (1 : ℤ)))
  obtain ⟨v, hv⟩ := exists_relatorCharacter (g := g)
    (Pi.mulSingle (⟨0, by omega⟩, 1) (Multiplicative.ofAdd (1 : ℤ)))
  obtain ⟨F, hF, hFs, -⟩ := exists_harmonic_equivariant (R := 1)
    (c := fun γ => ((u γ).toAdd + (v γ).toAdd * I : ℂ)) hp fun γ δ => by
      simp only [map_mul, toAdd_mul]
      push_cast
      simp
      ring
  obtain ⟨w₀, r, hr, hr1, N, hN⟩ := exists_int_integral_stairDensity hp hχ
    (fun γ z => eq_one_of_moebius_eq_self hp fun _ => isOfFinOrder_relatorGroup hg) hF
    (fun γ => ⟨⟨(u γ).toAdd, by simp⟩, ⟨(v γ).toAdd, by simp⟩⟩) (hFs.of_le (by norm_num))
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).bilinearComp reCLM reCLM
  let P : ℂ → ℂ := fun z => (stair r (F z - w₀).re : ℂ)
  let Q : ℂ → ℂ := fun z => (stair r (F z - w₀).im : ℂ)
  have hPe : IsAffineEquivariant j 1 (fun γ => ((u γ).toAdd : ℂ)) P := fun γ z hz => by
    simp only [P, hF γ z hz]
    rw [show ((u γ).toAdd + (v γ).toAdd * I + (1 : RelatorGroup g →* (ℂ ≃ₗᵢ[ℂ] ℂ)) γ (F z) -
      w₀ : ℂ).re = (F z - w₀).re + (u γ).toAdd by simp; ring, stair_add_intCast]
    simp [add_comm]
  have hQe : IsAffineEquivariant j 1 (fun γ => ((v γ).toAdd : ℂ)) Q := fun γ z hz => by
    simp only [Q, hF γ z hz]
    rw [show ((u γ).toAdd + (v γ).toAdd * I + (1 : RelatorGroup g →* (ℂ ≃ₗᵢ[ℂ] ℂ)) γ (F z) -
      w₀ : ℂ).im = (F z - w₀).im + (v γ).toAdd by simp; ring, stair_add_intCast]
    simp [add_comm]
  have hst := contDiff_stair hr (by linarith)
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hF2 : ContDiffOn ℝ 2 (fun z => F z - w₀) upperHalfPlaneSet :=
    (hFs.of_le h2).sub contDiffOn_const
  have hPd : ContDiffOn ℝ 2 P upperHalfPlaneSet := ofRealCLM.contDiff.comp_contDiffOn
    ((hst.of_le h2).comp_contDiffOn (reCLM.contDiff.comp_contDiffOn hF2))
  have hQd : ContDiffOn ℝ 2 Q upperHalfPlaneSet := ofRealCLM.contDiff.comp_contDiffOn
    ((hst.of_le h2).comp_contDiffOn (imCLM.contDiff.comp_contDiffOn hF2))
  have hcd : ∀ z ∈ upperHalfPlaneSet,
      crossDensity B P Q z = stairDensity r (F z - w₀) * (fderiv ℝ F z).det := fun z hz => by
    have hd := (hF2.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
    have hs := fun x => (hst.differentiable (by simp) x).hasDerivAt
    have ha := fderiv_ofReal_primitive_comp hs reCLM hd
    have hb := fderiv_ofReal_primitive_comp hs imCLM hd
    simp only [reCLM_apply, imCLM_apply, fderiv_sub_const] at ha hb
    rw [crossDensity, ha, ha, hb, hb, det_fderiv_eq_re_mul_im, stairDensity]
    simp only [B, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply',
      reCLM_apply, ofReal_re]
    ring
  have hcone := hM _ (contDiffOn_crossDensity (B := B) hPd hQd) fun γ z hz =>
    movedDensity_crossDensity hPe hQe (hPd.of_le (by norm_num)) (hQd.of_le (by norm_num))
      (fun _ _ _ => rfl) γ hz
  rw [integral_congr_ae (g := fun z => (χ z : ℂ) *
    ((stairDensity r (F z - w₀) * (fderiv ℝ F z).det : ℝ) : ℂ)) (Filter.Eventually.of_forall
      fun z => by
        by_cases hz : χ z = 0
        · simp [hz]
        · simp only [hcd z (hχ.tsupport_subset (subset_tsupport _ hz))]), hN] at hcone
  have hcorner := sum_corner_eq hj hPe hQe hPd hQd (B := B) fun _ _ _ => rfl
  have hval : ∀ (x : RelatorGroup g →* Multiplicative ℤ) (S : ℂ → ℂ),
      IsAffineEquivariant j 1 (fun γ => ((x γ).toAdd : ℂ)) S → ∀ l, (S (relatorCorner j l)).re =
        (S I).re + (((Int.castAddHom ℝ).toMultiplicative.comp (x.comp (PresentedGroup.mk _)))
          (FreeGroup.mk ((surfaceWord g).take l))).toAdd := fun x S hS l => by
    rw [relatorCorner, hS _ _ hI]
    simp [relatorPrefix, add_comm]
  have hword := sum_character_cross
    ((Int.castAddHom ℝ).toMultiplicative.comp (u.comp (PresentedGroup.mk _)))
    ((Int.castAddHom ℝ).toMultiplicative.comp (v.comp (PresentedGroup.mk _))) (P I).re (Q I).re
  simp only [← hval u P hPe, ← hval v Q hQe] at hword
  rw [Finset.sum_range] at hword
  have hone := hcorner.symm.trans hword
  rw [hcone] at hone
  have hx : ∀ (x : RelatorGroup g →* Multiplicative ℤ) (a : Fin g × Fin 2),
      ((Int.castAddHom ℝ).toMultiplicative.comp (x.comp (PresentedGroup.mk _)))
        (FreeGroup.of a) = Multiplicative.ofAdd ((x (PresentedGroup.of a)).toAdd : ℝ) :=
    fun x a => rfl
  simp only [handleA, handleB, hx, hu, hv] at hone
  rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => by simp [hi]) (by simp)] at hone
  have hMN : M * N = 1 := by
    simp only [Pi.mulSingle_eq_same, toAdd_ofAdd] at hone
    simp at hone
    exact_mod_cast hone
  refine Int.eq_one_of_mul_eq_one_right (le_of_not_gt fun hneg => ?_) hMN
  have hA := re_sum_coneIntegral_area hj
  rw [hM _ (contDiffOn_areaDensity.of_le (by simp)) fun γ z hz => movedDensity_areaDensity _ hz,
    integral_cutoff_areaDensity, re_mul_ofReal, intCast_re] at hA
  exact (hA ▸ hh.2.2.2 : (0 : ℝ) < _).not_ge (mul_nonpos_of_nonpos_of_nonneg
    (by exact_mod_cast hneg.le) (integral_nonneg fun z =>
      mul_nonneg (hχ.nonneg z) (inv_nonneg.2 (sq_nonneg _))))

/-- **The area of the surface** is the area of the relator polygon. -/
theorem relatorArea_eq_integral (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hj : ∀ x, j (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact j)
    (hχ : IsCutoff j χ) : relatorArea h UpperHalfPlane.I = ∫ z, χ z * (z.im ^ 2)⁻¹ := by
  rw [← re_sum_coneIntegral_area hj, sum_coneIntegral_eq_integral hg hh hj hp hχ
    (contDiffOn_areaDensity.of_le (by simp)) fun γ z hz => movedDensity_areaDensity _ hz,
    integral_cutoff_areaDensity, ofReal_re]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {B : V →L[ℝ] V →L[ℝ] ℝ}
  {P Q : ℂ → V} {R : RelatorGroup g →* (V ≃ₗᵢ[ℂ] V)} {c c' : RelatorGroup g → V}

/-- **The pairing of the periods of two maps** is an integral over the surface. -/
theorem sum_corner_eq_integral (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hj : ∀ x, j (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact j)
    (hχ : IsCutoff j χ) (hP : IsAffineEquivariant j R c P) (hQ : IsAffineEquivariant j R c' Q)
    (hPd : ContDiffOn ℝ 2 P upperHalfPlaneSet) (hQd : ContDiffOn ℝ 2 Q upperHalfPlaneSet)
    (hB : ∀ γ x y, B (R γ x) (R γ y) = B x y) :
    ∑ l : Fin (surfaceWord g).length,
      (B (P (relatorCorner j l)) (Q (relatorCorner j (l + 1))) -
        B (P (relatorCorner j (l + 1))) (Q (relatorCorner j l))) =
      2 * ∫ z, χ z * crossDensity B P Q z := by
  rw [sum_corner_eq hj hP hQ hPd hQd hB, sum_coneIntegral_eq_integral hg hh hj hp hχ
    (contDiffOn_crossDensity hPd hQd) fun γ z hz => movedDensity_crossDensity hP hQ
      (hPd.of_le (by norm_num)) (hQd.of_le (by norm_num)) hB γ hz]
  simp only [← ofReal_mul]
  rw [integral_complex_ofReal, ofReal_re]

end FurtherTheory.Faithful
