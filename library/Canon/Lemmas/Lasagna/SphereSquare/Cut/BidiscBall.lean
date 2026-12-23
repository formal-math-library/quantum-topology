/-
The rounded bidisc of the plain chart of the product of two spheres, as a ball.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Lasagna.SphereSquare.Cut.RoundedBidisc
import Canon.Lemmas.Lasagna.SphereSquare.NormalForm
import Canon.Lemmas.Lasagna.SphereSquare.Position.ChartInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The bidisc ball in the plain chart

The plain chart of `S² × S²` carries the complex orientation to the product orientation.  So the
rounded bidisc of any radius is a ball of `S² × S²`.

## Main results

* `Lasagna.SphereSquare.preservesAt_plainChart`: its orientation.
* `Lasagna.SphereSquare.bidiscBall`: the rounded bidisc of a given radius as a ball.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Function Filter Module

noncomputable section

namespace Lasagna.SphereSquare

/-- The plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The point `(u₀ - i u₁ : 1)`, which near the origin is a positive chart of the sphere. -/
private def southChart (u : E2) : S2 := spherePoint (⟨u 0, -u 1⟩, 1)

private theorem contMDiff_southChart : ContMDiff (𝓡 2) (𝓡 2) ∞ southChart := fun u => by
  refine ContMDiffAt.comp (f := fun u : E2 => ((⟨u 0, -u 1⟩ : ℂ), (1 : ℂ))) u
    (contMDiffAt_spherePoint fun h => one_ne_zero (congrArg Prod.snd h)) ?_
  refine (ContDiff.contMDiff (ContDiff.prodMk ?_ contDiff_const)).contMDiffAt
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).contDiff.prodMk
      (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).contDiff.neg)

private theorem preservesAt_southChart :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.sphereOrientation 2) southChart 0 := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine (Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (contMDiff_southChart.mdifferentiableAt (by simp))).2 ?_
  have hcoe : (fun u : E2 => (southChart u : E3)) = fun u =>
      (u 0 ^ 2 + u 1 ^ 2 + 1)⁻¹ • (!₂[2 * u 0, -(2 * u 1), u 0 ^ 2 + u 1 ^ 2 - 1] : E3) := by
    funext u
    rw [southChart, coe_spherePoint fun h => one_ne_zero (congrArg Prod.snd h)]
    simp [projectiveVec, Complex.normSq_apply, ← sq]
  set L : E2 →L[ℝ] E3 := ((2 : ℝ) • (EuclideanSpace.proj 0)).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    ((-2 : ℝ) • (EuclideanSpace.proj 1)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have hd : HasFDerivAt (fun u : E2 => (southChart u : E3)) L 0 := by
    rw [hcoe]
    have h0 : HasFDerivAt (fun u : E2 => u 0) (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt
    have h1 : HasFDerivAt (fun u : E2 => u 1) (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt
    have hq : HasFDerivAt (fun u : E2 => u 0 ^ 2 + u 1 ^ 2) (0 : E2 →L[ℝ] ℝ) 0 := by
      refine ((h0.pow 2).add (h1.pow 2)).congr_fderiv ?_
      simp
    have hc : HasFDerivAt (fun u : E2 => (u 0 ^ 2 + u 1 ^ 2 + 1)⁻¹) (0 : E2 →L[ℝ] ℝ) 0 := by
      refine ((hasDerivAt_inv (by simp)).comp_hasFDerivAt (0 : E2) (hq.add_const 1)).congr_fderiv ?_
      simp
    have hw : HasFDerivAt
        (fun u : E2 => (!₂[2 * u 0, -(2 * u 1), u 0 ^ 2 + u 1 ^ 2 - 1] : E3)) L 0 := by
      refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i =>
        hasFDerivWithinAt_univ.2 ?_)
      fin_cases i
      · exact (h0.const_mul 2).congr_fderiv (by ext v; simp [L])
      · exact (h1.const_mul 2).neg.congr_fderiv (by ext v; simp [L])
      · exact (hq.sub_const 1).congr_fderiv (by ext v; simp [L])
    refine (hc.smul hw).congr_fderiv ?_
    ext v
    simp
  rw [hd.fderiv, congrFun hcoe 0]
  rw [show ∀ (a : E3) (w : Fin 2 → E3), (Fin.cons a w : Fin 3 → E3) = ![a, w 0, w 1] from
    fun a w => funext fun i => by fin_cases i <;> rfl]
  simp [Basis.det_apply, Matrix.det_fin_three, L, Basis.toMatrix_apply]

/-- The coordinates `(p₀, p₁), (p₂, p₃)` as two vectors of the plane. -/
private def splitCoords : E4 →L[ℝ] E2 × E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (!₂[p 0, p 1], !₂[p 2, p 3])
      map_add' := fun p q => by simp [Prod.ext_iff]; constructor <;> ext i <;> fin_cases i <;> simp
      map_smul' := fun c p => by simp [Prod.ext_iff]; constructor <;> ext i <;> fin_cases i <;> simp }

private theorem preservesAt_splitCoords :
    (Manifold.Orientation.euclidean 4).PreservesAt
      ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.euclidean 2))
      splitCoords 0 := by
  let e : Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let e' : Basis (Fin 4) ℝ E4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h4 : finrank ℝ (E2 × E2) = 4 := by simp
  have hm : HasMFDerivAt (𝓡 4) ((𝓘(ℝ, E2)).prod 𝓘(ℝ, E2)) splitCoords (0 : E4) splitCoords := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact splitCoords.hasFDerivAt.hasMFDerivAt
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 4) finrank_euclideanSpace_fin h4
    e' ((e.prod e).reindex finSumFinEquiv) (Basis.orientation_reindex _ _).symm ?_ ?_
  · refine Eq.trans ?_ (Orientation.prod_reindex_orientation
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
      e e h4.symm)
    rw [Manifold.Orientation.prod_toFun]
    exact congrArg₂ _ (Basis.orientation_reindex _ _).symm (Basis.orientation_reindex _ _).symm
  · rw [hm.mfderiv]
    have hfam : (fun i => splitCoords (e' i)) = ⇑((e.prod e).reindex finSumFinEquiv) := by
      funext i
      fin_cases i <;> refine Prod.ext ?_ ?_ <;> ext j <;> fin_cases j <;>
        simp [splitCoords, e, e', finSumFinEquiv, Basis.prod_apply, Fin.addCases]
    refine lt_of_lt_of_eq one_pos ?_
    exact (((e.prod e).reindex finSumFinEquiv).det_self.symm.trans
      (congrArg ((e.prod e).reindex finSumFinEquiv).det hfam.symm))

private theorem complexCoords_eq (p : E4) :
    complexCoords p = ((⟨p 0, p 1⟩ : ℂ), (⟨p 2, p 3⟩ : ℂ)) :=
  rfl

private theorem complexCoords_symm_eq (z : ℂ × ℂ) :
    complexCoords.symm z = !₂[z.1.re, z.1.im, z.2.re, z.2.im] :=
  rfl

/-- The coordinates of the two spheres in terms of those of the plain chart, with both imaginary
parts reversed. -/
private def nearOrigin (p : E4) : E4 :=
  complexCoords.symm (conj (complexCoords p).1,
    conj (((complexCoords p).2 + (complexCoords p).1) *
      (1 - conj (complexCoords p).1 * (complexCoords p).2)⁻¹))

/-- Its differential at the origin. -/
private def nearOriginDeriv : E4 →L[ℝ] E4 :=
  (complexCoords.symm : ℂ × ℂ →L[ℝ] E4).comp
    ((((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ + ContinuousLinearMap.fst ℝ ℂ ℂ))).comp
      (complexCoords : E4 →L[ℝ] ℂ × ℂ))

private theorem hasFDerivAt_nearOrigin : HasFDerivAt nearOrigin nearOriginDeriv 0 := by
  have hz : HasFDerivAt (fun z : ℂ × ℂ => (conj z.1,
      conj ((z.2 + z.1) * (1 - conj z.1 * z.2)⁻¹)))
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
          (ContinuousLinearMap.snd ℝ ℂ ℂ + ContinuousLinearMap.fst ℝ ℂ ℂ))) (complexCoords 0) := by
    rw [map_zero]
    refine (Complex.conjCLE.hasFDerivAt.comp _ hasFDerivAt_fst).prodMk
      (Complex.conjCLE.hasFDerivAt.comp _ ?_)
    have hc : DifferentiableAt ℝ (fun z : ℂ × ℂ => (1 - conj z.1 * z.2)⁻¹) 0 :=
      DifferentiableAt.inv ((differentiableAt_const _).sub
        ((Complex.conjCLE.differentiableAt.comp _ differentiableAt_fst).mul differentiableAt_snd))
        (by simp)
    refine ((hasFDerivAt_snd.add hasFDerivAt_fst).mul hc.hasFDerivAt).congr_fderiv ?_
    ext v <;> simp
  exact complexCoords.symm.hasFDerivAt.comp (0 : E4) (hz.comp (0 : E4) complexCoords.hasFDerivAt)

private theorem preservesAt_nearOrigin :
    (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
      nearOrigin 0 := by
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (mfderiv_eq_fderiv.trans hasFDerivAt_nearOrigin.fderiv) ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (nearOriginDeriv : E4 →ₗ[ℝ] E4) =
      !![1, 0, 0, 0; 0, -1, 0, 0; 1, 0, 1, 0; 0, -1, 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, nearOriginDeriv, complexCoords_eq, complexCoords_symm_eq]
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- **The plain chart carries the complex orientation to the product orientation.** -/
theorem preservesAt_plainChart (p : E4) :
    (Manifold.Orientation.euclidean 4).PreservesAt productOrientation
      (plainChart ∘ complexCoords) p := by
  have hd : ∀ q : E4, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) complexCoords q := fun q =>
    complexCoords.differentiableAt.mdifferentiableAt
  have hbij : ∀ q : E4, Bijective
      (mfderiv (𝓡 4) ((𝓡 2).prod (𝓡 2)) (plainChart ∘ complexCoords) q) := fun q => by
    rw [mfderiv_comp q (contMDiff_plainChart.mdifferentiableAt (by simp)) (hd q)]
    refine ((isLocalDiffeomorph_plainChart _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp ?_
    rw [mfderiv_eq_fderiv, complexCoords.fderiv]
    exact complexCoords.bijective
  refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun q _ => ((contMDiff_plainChart.comp complexCoords.contDiff.contMDiff).of_le
      (by simp)).contMDiffAt) (fun q _ => hbij q) (mem_univ (0 : E4)) ?_ (mem_univ p)
  have h0 : nearOrigin 0 = 0 := by simp [nearOrigin]
  have hsm : MDifferentiableAt (𝓡 4) (𝓡 4) nearOrigin 0 :=
    hasFDerivAt_nearOrigin.differentiableAt.mdifferentiableAt
  have hsplit : MDifferentiableAt (𝓡 4) ((𝓡 2).prod (𝓡 2)) splitCoords (0 : E4) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact splitCoords.differentiableAt.mdifferentiableAt
  have hc := contMDiff_southChart.mdifferentiableAt (n := ∞) (x := (0 : E2)) (by simp)
  have hpair : Prod.map southChart southChart ∘ splitCoords = fun q : E4 =>
      (spherePoint (conj (complexCoords q).1, 1), spherePoint (conj (complexCoords q).2, 1)) :=
    funext fun q => by
      refine Prod.ext ?_ ?_ <;> simp [southChart, splitCoords, complexCoords_eq] <;> congr 2
  have hmap : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2))
      (Prod.map southChart southChart) (splitCoords (0 : E4)) := by
    rw [map_zero]
    exact hc.prodMap hc
  have hprod : ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      productOrientation (Prod.map southChart southChart) (splitCoords 0) := by
    rw [map_zero]
    exact preservesAt_southChart.prodMap preservesAt_southChart hc hc
  have h1 := hprod.comp preservesAt_splitCoords hmap hsplit
  have h2 := (h0.symm ▸ h1 : (Manifold.Orientation.euclidean 4).PreservesAt productOrientation
    (Prod.map southChart southChart ∘ splitCoords) (nearOrigin 0)).comp preservesAt_nearOrigin
      (h0.symm ▸ hmap.comp (0 : E4) hsplit) hsm
  refine h2.congr_of_eventuallyEq ?_
  have hne : ∀ᶠ q in 𝓝 (0 : E4), 1 - conj (complexCoords q).1 * (complexCoords q).2 ≠ 0 := by
    refine ContinuousAt.eventually_ne ?_ (by simp)
    exact continuousAt_const.sub (((Complex.continuous_conj.comp
      (continuous_fst.comp complexCoords.continuous)).mul
      (continuous_snd.comp complexCoords.continuous)).continuousAt)
  filter_upwards [hne] with q hq
  rw [comp_apply, congrFun hpair]
  refine Prod.ext ?_ ?_
  · simp [plainChart, nearOrigin]
  · simp only [plainChart, comp_apply, nearOrigin, ContinuousLinearEquiv.apply_symm_apply,
      Complex.conj_conj]
    rw [spherePoint_eq_one (z := ((complexCoords q).2 + (complexCoords q).1,
      1 - conj (complexCoords q).1 * (complexCoords q).2)) hq, div_eq_mul_inv]

/-- The point of `S² × S²` over a point of the unit ball in the bidisc of radius `R`. -/
def bidiscPoint (R : ℝ) (p : E4) : S2 × S2 :=
  plainChart (complexCoords (R • RoundedBidisc.bidiscMap p))

/-- The rounded bidisc of radius `R` of the plain chart as a ball of `S² × S²`. -/
def bidiscBall (R : ℝ) (hR : 0 < R) : Ball productOrientation where
  toFun := bidiscPoint R
  exists_open' := by
    have hs : ContDiff ℝ ∞ fun p : E4 => R • RoundedBidisc.bidiscMap p :=
      RoundedBidisc.contDiff_bidiscMap.const_smul R
    have hg : ContMDiff (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ (plainChart ∘ complexCoords) :=
      contMDiff_plainChart.comp complexCoords.contDiff.contMDiff
    refine ⟨univ, isOpen_univ, subset_univ _, (hg.comp hs.contMDiff).contMDiffOn,
      fun p _ q _ h => ?_, fun p _ => ?_, fun _ _ => BoundarylessManifold.isInteriorPoint⟩
    · exact RoundedBidisc.injective_bidiscMap (smul_right_injective E4 hR.ne'
        (complexCoords.injective (plainChart_injective h)))
    · have hsc : (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
          (fun q : E4 => R • q) (RoundedBidisc.bidiscMap p) :=
        Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
          (mfderiv_eq_fderiv.trans ((hasFDerivAt_id (𝕜 := ℝ) _).const_smul R).fderiv)
          (by simp; positivity)
      exact (preservesAt_plainChart _).comp (hsc.comp (RoundedBidisc.preservesAt_bidiscMap p)
        (differentiableAt_id.const_smul R).mdifferentiableAt
        (RoundedBidisc.contDiff_bidiscMap.contMDiff.mdifferentiableAt (by simp)))
        (hg.mdifferentiableAt (by simp)) (hs.contMDiff.mdifferentiableAt (by simp))

end Lasagna.SphereSquare

end
