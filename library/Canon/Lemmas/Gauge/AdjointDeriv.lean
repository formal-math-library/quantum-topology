/-
Smoothness and the derivative of the adjoint action of a Lie group over any model.
-/
import Canon.Lemmas.Gauge.MaurerCartanSmooth
import Canon.Lemmas.Goldman.LieGroup.LieAlgebraLink
import Canon.Lemmas.Manifold.LieGroupModel

/-!
# The adjoint action as a smooth map

For a Lie group over any model with corners the adjoint action is smooth in the group element and
the vector together, and its derivative at the identity along `g ↦ Ad g⁻¹ v` is minus the bracket.

## Main results

* `LieGroup.contMDiff_adjoint_apply`: `(g, v) ↦ Ad g v` is smooth.
* `LieGroup.mfderiv_adjoint_inv_apply`: the derivative of `g ↦ Ad g⁻¹ v` at the identity.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The vectors of one tangent space form a smooth curve in the tangent bundle. -/
theorem contMDiff_tangentBundle_mk_const (x : G) :
    ContMDiff 𝓘(ℝ, E) I.tangent ∞ fun v : E => (⟨x, v⟩ : TangentBundle I G) := by
  intro v₀
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_const, ?_⟩
  have he : ∀ v : E,
      (trivializationAt E (TangentSpace I) x (⟨x, v⟩ : TangentBundle I G)).2 = v := fun v => by
    rw [TangentBundle.trivializationAt_apply]
    exact tangentCoordChange_self (mem_extChartAt_source (I := I) x)
  exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall he)

/-- The adjoint action is smooth in the group element and the vector together. -/
theorem contMDiff_adjoint_apply :
    ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      fun z : G × E => @id E (adjoint I G z.1 z.2) := by
  have hμ : ContMDiff (I.prod I) I ∞ fun p : G × G => p.1 * p.2 * p.1⁻¹ :=
    (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv
  have S₁ : ContMDiff (I.prod 𝓘(ℝ, E)) (I.tangent.prod I.tangent) ∞
      fun z : G × E => ((⟨z.1, 0⟩ : TangentBundle I G), (⟨1, z.2⟩ : TangentBundle I G)) :=
    ((contMDiff_zeroSection ℝ (TangentSpace I (M := G))).comp contMDiff_fst).prodMk
      ((contMDiff_tangentBundle_mk_const I (1 : G)).comp contMDiff_snd)
  have S₂ : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞
      (equivTangentBundleProd I G I G).symm := contMDiff_equivTangentBundleProd_symm
  have S₃ : ContMDiff (I.prod I).tangent I.tangent ∞
      (tangentMap (I.prod I) I fun p : G × G => p.1 * p.2 * p.1⁻¹) :=
    hμ.contMDiff_tangentMap le_rfl
  have S := (S₃.comp S₂).comp S₁
  have h1 := S.snd_of_proj_eq 1 fun z => by
    show z.1 * 1 * z.1⁻¹ = 1
    rw [mul_one, mul_inv_cancel]
  refine h1.congr fun z => ?_
  have h2 := mfderiv_prod_eq_add_apply (I := I) (I' := I) (I'' := I) (p := (z.1, (1 : G)))
    (v := ((0 : E), z.2)) (hμ.mdifferentiableAt (by simp))
  show @id E (mfderiv I I (fun h : G => z.1 * h * z.1⁻¹) 1 z.2) =
    mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2 * p.1⁻¹) (z.1, 1) ((0 : E), z.2)
  rw [h2]
  exact ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm

open ChartCalculus in
/-- The derivative at the identity of `g ↦ Ad g⁻¹ v` is minus the bracket with `v`. -/
theorem mfderiv_adjoint_inv_apply [CompleteSpace E] (η v : GroupLieAlgebra I G) :
    (mfderiv I 𝓘(ℝ, E) (fun g : G => @id E (adjoint I G g⁻¹ v)) 1 η : E) =
      @id E (-⁅η, v⁆) := by
  let := modelChartedSpace I G
  have := isManifold_model I G
  have := lieGroup_model I G
  have hd : ContMDiff I 𝓘(ℝ, E) ∞ fun g : G => @id E (adjoint I G g⁻¹ v) :=
    (contMDiff_adjoint_apply I).comp ((contMDiff_id.inv).prodMk contMDiff_const)
  have hd' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun g : G => @id E (adjoint I G g⁻¹ v) :=
    (contMDiff_comp_model_iff I G).2 hd
  have hb : @id E (⁅η, v⁆ : GroupLieAlgebra I G) = Bracket.bracket (L := GroupLieAlgebra 𝓘(ℝ, E) G)
      (M := GroupLieAlgebra 𝓘(ℝ, E) G) (@id E η) (@id E v) := (bracket_model I G _ _).symm
  have hr : @id E (-⁅η, v⁆ : GroupLieAlgebra I G) =
      structureForm 𝓘(ℝ, E) G (@id E η) (@id E v) :=
    (congrArg (fun e : E => -e) (hb.trans (bracket_eq_neg_structureForm 𝓘(ℝ, E) _ _))).trans
      (neg_neg _)
  refine Eq.trans ?_ hr.symm
  refine (congrArg (fun T : E →L[ℝ] E => T (@id E η))
    (mfderiv_comp_model I G (J := 𝓘(ℝ, E)) (fun g : G => @id E (adjoint I G g⁻¹ v)) 1).symm).trans ?_
  have hf : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => @id E (adjoint I G g⁻¹ v)) 1 : E →L[ℝ] E) =
      fderiv ℝ (fun a => @id E (adjoint I G (param 𝓘(ℝ, E) G a)⁻¹ v)) (origin 𝓘(ℝ, E) G) := by
    simp [mfderiv, hd'.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0), writtenInExtChartAt,
      Function.comp_def]
    rfl
  refine (congrArg (fun T : E →L[ℝ] E => T (@id E η)) hf).trans ?_
  have hs := mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
  have hy : ∀ᶠ a in 𝓝 (origin 𝓘(ℝ, E) G), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (param 𝓘(ℝ, E) G) a :=
    ((isOpen_extChartAt_target (1 : G)).eventually_mem hs).mono fun a ha =>
      contMDiffAt_param 𝓘(ℝ, E) ha
  have hA : ∀ g : G, (adjoint I G g : E →L[ℝ] E) = chartAd 𝓘(ℝ, E) g := fun g =>
    (adjoint_model I G g).symm.trans (mfderiv_conj_eq_chartAd 𝓘(ℝ, E) g)
  have hdiff : DifferentiableAt ℝ (fun a => chartAd 𝓘(ℝ, E) (param 𝓘(ℝ, E) G a)⁻¹)
      (origin 𝓘(ℝ, E) G) :=
    (contDiffAt_chartAd 𝓘(ℝ, E) hy.self_of_nhds.inv).differentiableAt (by simp)
  have hfun : (fun a => @id E (adjoint I G (param 𝓘(ℝ, E) G a)⁻¹ v)) =
      fun a => chartAd 𝓘(ℝ, E) (param 𝓘(ℝ, E) G a)⁻¹ (@id E v) :=
    funext fun a => congrArg (fun T : E →L[ℝ] E => T (@id E v)) (hA _)
  rw [hfun]
  have key : ∀ e w : E, fderiv ℝ (fun a => chartAd 𝓘(ℝ, E) (param 𝓘(ℝ, E) G a)⁻¹ w)
      (origin 𝓘(ℝ, E) G) e = structureForm 𝓘(ℝ, E) G e w := fun e w => by
    rw [fderiv_clm_apply hdiff (differentiableAt_const w), fderiv_fun_const]
    simp only [Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    rw [fderiv_chartAd_inv 𝓘(ℝ, E) hy,
      show param 𝓘(ℝ, E) G (origin 𝓘(ℝ, E) G) = 1 from (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv
        (mem_extChartAt_source _), inv_one, chartAd_one,
      show logDeriv 𝓘(ℝ, E) (param 𝓘(ℝ, E) G) (origin 𝓘(ℝ, E) G) = ContinuousLinearMap.id ℝ E
        from chartLogDeriv_origin 𝓘(ℝ, E) G]
    rfl
  exact key _ _

end LieGroup
