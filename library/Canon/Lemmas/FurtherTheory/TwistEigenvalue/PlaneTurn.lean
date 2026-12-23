/-
The plane without its origin in polar coordinates and a full turn of the line over it.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.SolidTurn
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurveTransfer
import Canon.Lemmas.WRT.PointStateSpace.SolidTorusModel

/-!
# A full turn of the line over the plane without its origin

In polar coordinates the plane without its origin is an annulus, so the product with a line is the
open solid torus, and its full turn multiplies the coloured unit circle by the twist of the colour.

## Main results

* `FurtherTheory.TwistEigenvalue.polar`: polar coordinates.
* `FurtherTheory.TwistEigenvalue.exists_planeTurn`: the full turn and its eigenvalues.
-/

open scoped Manifold ContDiff
open Metric Set Function Polynomial WRT Skein

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- Polar coordinates on the plane without its origin, the radius on a logarithmic scale. -/
def polar : planeWithoutOrigin ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ) :=
  let e := Complex.orthonormalBasisOneI.repr
  have he : ∀ z : planeWithoutOrigin, e.symm z.1 ≠ 0 := fun z h =>
    z.2 (e.symm.injective (h.trans (map_zero e.symm).symm))
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun z : planeWithoutOrigin => e.symm z.1 :=
    (e.symm.toContinuousLinearEquiv.contDiff.contMDiff (n := ∞)).comp contMDiff_subtype_val
  { toFun := fun z => (PlanarDomain.dir (e.symm z.1), Real.log ‖e.symm z.1‖)
    invFun := fun x => ⟨e ((Real.exp x.2 : ℝ) * (x.1 : ℂ)), fun h =>
      mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos x.2).ne') x.1.coe_ne_zero
        (e.injective (h.trans (map_zero e).symm))⟩
    left_inv := fun z => Subtype.ext (by
      simp only [Real.exp_log (norm_pos_iff.2 (he z)), PlanarDomain.norm_mul_dir (he z),
        e.apply_symm_apply])
    right_inv := fun x => by
      simp only [e.symm_apply_apply, PlanarDomain.dir_mul_coe (Real.exp_pos x.2), norm_mul,
        Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, Real.abs_exp, Real.log_exp]
    contMDiff_toFun := fun z => ((PlanarDomain.contMDiffAt_dir (he z)).comp z (hs z)).prodMk
      ((((contDiffAt_norm ℝ (he z)).log (norm_ne_zero_iff.2 (he z))).contMDiffAt).comp z (hs z))
    contMDiff_invFun := fun x => by
      rw [← ContMDiffAt.subtypeVal_comp_iff]
      have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
          fun x : Circle × ℝ => ((Real.exp x.2 : ℝ) : ℂ) :=
        ((Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).contMDiff (n := ∞)).comp contMDiff_snd
      exact (((e.toContinuousLinearEquiv.contDiff.comp contDiff_mul).contMDiff (n := ∞)).comp
        (h1.prodMk_space (PlanarDomain.contMDiff_coe_circle.comp contMDiff_fst))) x }

/-- The unit circle is the core of the annulus. -/
theorem range_polar_symm :
    (range fun a : Circle => polar.symm (a, 0)) = {z : planeWithoutOrigin | ‖z.1‖ = 1} := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    show ‖Complex.orthonormalBasisOneI.repr ((Real.exp 0 : ℝ) * (a : ℂ))‖ = 1
    rw [LinearIsometryEquiv.norm_map, Real.exp_zero, Complex.ofReal_one, one_mul]
    exact Circle.norm_coe a
  · intro h
    refine ⟨(polar z).1, polar.injective ((polar.apply_symm_apply _).trans (Prod.ext rfl ?_))⟩
    show 0 = Real.log ‖Complex.orthonormalBasisOneI.repr.symm z.1‖
    rw [LinearIsometryEquiv.norm_map, show ‖z.1‖ = 1 from h, Real.log_one]

/-- A full turn of the line over the plane without its origin. -/
theorem exists_planeTurn :
    ∃ (o : Manifold.Orientation (𝓡 2) planeWithoutOrigin)
      (τ : planeWithoutOrigin × ℝ → planeWithoutOrigin × ℝ),
      o.Preserves annulusOrientation polar ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ τ ∧ Injective τ ∧
      (thickenedOrientation o).Preserves (thickenedOrientation o) τ ∧
      (∀ x, Prod.map polar id (τ x) = solidTurn (Prod.map polar id x)) ∧
      ∀ (A : ℂˣ) (n : ℕ),
        SkeinModule.map (thickenedOrientation o) (thickenedOrientation o) ℂ A τ
            (aeval (curveClass o ℂ A {z : planeWithoutOrigin | ‖z.1‖ = 1}) (Chebyshev.S ℂ n)) =
          ((twistFactor A n : ℂˣ) : ℂ) •
            aeval (curveClass o ℂ A {z : planeWithoutOrigin | ‖z.1‖ = 1}) (Chebyshev.S ℂ n) := by
  let o : Manifold.Orientation (𝓡 2) planeWithoutOrigin :=
    annulusOrientation.comap polar (polar.contMDiff.of_le (by norm_num)) fun x =>
      (polar.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by norm_num) x).bijective
  have ho : o.Preserves annulusOrientation polar := Manifold.Orientation.preserves_comap _ _ _ _
  have ho' : annulusOrientation.Preserves o polar.symm := ho.diffeomorph_symm
  have hQ := contMDiff_prodMap_id polar.contMDiff
  have hQ' := contMDiff_prodMap_id polar.symm.contMDiff
  have hQi := polar.injective.prodMap (injective_id (α := ℝ))
  have hQi' := polar.symm.injective.prodMap (injective_id (α := ℝ))
  have hQo := preserves_prodMap_id_of_contMDiff polar.contMDiff ho
  have hQo' := preserves_prodMap_id_of_contMDiff polar.symm.contMDiff ho'
  have hts := hQ'.comp (solidTurn.contMDiff.comp hQ)
  have hti := hQi'.comp (solidTurn.injective.comp hQi)
  have hto : (thickenedOrientation o).Preserves (thickenedOrientation o)
      (Prod.map polar.symm id ∘ solidTurn ∘ Prod.map polar id) := fun x =>
    (hQo' _).comp ((preserves_solidTurn _).comp (hQo x)
      (solidTurn.contMDiff.mdifferentiableAt (by simp)) (hQ.mdifferentiableAt (by simp)))
      (hQ'.mdifferentiableAt (by simp))
      ((solidTurn.contMDiff.comp hQ).mdifferentiableAt (by simp))
  refine ⟨o, Prod.map polar.symm id ∘ solidTurn ∘ Prod.map polar id, ho, hts, hti, hto,
    fun x => ?_, fun A n => ?_⟩
  · exact Prod.ext (polar.apply_symm_apply _) rfl
  -- the class of the unit circle comes from that of the core
  have hs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ fun t : ℝ => (Circle.exp t, (0 : ℝ)) :=
    contMDiff_circleExp.prodMk contMDiff_const
  have hc : SkeinAlgebra.mapAlgEquiv (R := ℂ) (A := A) polar.symm ho'
      (curveClass annulusOrientation ℂ A core) =
      curveClass o ℂ A {z : planeWithoutOrigin | ‖z.1‖ = 1} := by
    rw [← range_polar_symm]
    refine KCF.mapAlgEquiv_curveClass_range polar.symm ho'
      ⟨fun a : Circle => (a, (0 : ℝ)), by fun_prop⟩ (fun a b h => congrArg Prod.fst h) hs
      (fun t h => Manifold.mfderiv_circleExp_ne_zero t (ContinuousLinearMap.ext fun v => ?_))
      fun _ => BoundarylessManifold.isInteriorPoint
    have h := (mfderiv_prodMk (Manifold.mdifferentiableAt_circleExp t)
      (mdifferentiableAt_const (c := (0 : ℝ)))).symm.trans h
    exact congrArg Prod.fst (DFunLike.congr_fun h v)
  have hP := Polynomial.aeval_algHom_apply
    (SkeinAlgebra.mapAlgEquiv (R := ℂ) (A := A) polar.symm ho').toAlgHom
    (curveClass annulusOrientation ℂ A core) (Chebyshev.S ℂ n)
  have hP : aeval (curveClass o ℂ A {z : planeWithoutOrigin | ‖z.1‖ = 1}) (Chebyshev.S ℂ n) =
      SkeinModule.map (thickenedOrientation annulusOrientation) (thickenedOrientation o) ℂ A
        (Prod.map polar.symm id)
        (aeval (curveClass annulusOrientation ℂ A core) (Chebyshev.S ℂ n)) := by
    rw [← hc]
    exact hP
  rw [hP, ← LinearMap.comp_apply, ← SkeinModule.map_comp hts hti hto hQ' hQi' hQo', ← map_smul,
    ← map_solidTurn_aeval_S, ← LinearMap.comp_apply (g := SkeinModule.map _ _ ℂ A solidTurn),
    ← SkeinModule.map_comp hQ' hQi' hQo' solidTurn.contMDiff solidTurn.injective
      preserves_solidTurn]
  congr 2
  funext x
  exact congrArg (fun y => Prod.map polar.symm id (solidTurn y))
    (Prod.ext (polar.apply_symm_apply x.1) rfl)

end FurtherTheory.TwistEigenvalue
