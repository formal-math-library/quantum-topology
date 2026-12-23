/-
The flat three-torus with the empty link and the product bundle on it.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.InstantonFloer.OrbifoldCylinder
import Canon.Lemmas.InstantonFloer.TorusBundleSingular
import Canon.Lemmas.InstantonFloer.TorusManifold
import Canon.Lemmas.Manifold.TorusFrame

/-!
# The product bundle on the flat three-torus, for the empty link

* `InstantonFloer.torusPair`: the flat three-torus with the empty link.
* `InstantonFloer.torusTrivialData`: the product `SO(3)`-bundle as singular bundle data on it.
* `InstantonFloer.torusChart`: a chart of the torus round a point, defined on all of three-space,
  with the flat metric smooth in it and the section `InstantonFloer.torusSection` over it.
-/

open scoped Manifold ContDiff
open Set MulOpposite
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer

/-- The flat three-torus with the empty link. -/
@[reducible]
def torusPair : ThreeManifoldWithLink :=
  haveI := TorusAxis.connectedSpace
  { Y := FlatTorus 3
    orientation := TorusAxis.orientation
    link := ∅
    isSmoothLink := ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩ }

/-- The product `SO(3)`-bundle over a space, the group acting by right multiplication. -/
def productBundle (B : Type) [TopologicalSpace B] : SO3Bundle B :=
  letI : MulAction SO3ᵐᵒᵖ (B × SO3) :=
    { smul := fun k x => (x.1, x.2 * k.unop)
      one_smul := fun _ => Prod.ext rfl (mul_one _)
      mul_smul := fun _ _ _ => Prod.ext rfl (mul_assoc _ _ _).symm }
  { E := B × SO3
    continuousSMul :=
      ⟨continuous_snd.fst.prodMk (continuous_snd.snd.mul (continuous_unop.comp continuous_fst))⟩
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ =>
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (B × SO3)).toOpenPartialHomeomorph
         baseSet := Set.univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl⟩ }

/-- The product bundle on the flat torus as singular bundle data for the empty link. -/
@[reducible]
def torusTrivialData : SingularBundleData torusPair.Y torusPair.link :=
  SingularBundleData.ofBundle (productBundle (FlatTorus 3))

/-- The chart of the torus round a point: the unit ball, halved and projected. -/
def torusChart (y : FlatTorus 3) (q : EuclideanSpace ℝ (Fin 3)) : FlatTorus 3 :=
  FlatTorus.proj (OpenPartialHomeomorph.univBall (FlatTorus.lift y) (1 / 4) q)

theorem torusChart_zero (y : FlatTorus 3) : torusChart y 0 = y := by
  rw [torusChart, OpenPartialHomeomorph.univBall_apply_zero, FlatTorus.proj_lift]

theorem bijective_fderiv_univBall (c : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (fderiv ℝ (OpenPartialHomeomorph.univBall c (1 / 4)) q) := by
  set f := OpenPartialHomeomorph.univBall c (1 / 4) with hf
  have hq : q ∈ f.source := by rw [hf, OpenPartialHomeomorph.univBall_source]; trivial
  have hball : Metric.ball c (1 / 4) ∈ nhds (f q) := by
    refine Metric.isOpen_ball.mem_nhds ?_
    rw [← OpenPartialHomeomorph.univBall_target c (by norm_num : (0 : ℝ) < 1 / 4)]
    exact f.map_source hq
  have hs : DifferentiableAt ℝ f.symm (f q) :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt hball).differentiableAt
      (by norm_num)
  have hd : DifferentiableAt ℝ f q :=
    (OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by norm_num) q
  have hcomp : (fderiv ℝ f.symm (f q)).comp (fderiv ℝ f q) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← fderiv_comp q hs hd]
    have he : (f.symm ∘ f) =ᶠ[nhds q] id :=
      Filter.Eventually.of_forall fun p => f.left_inv (by
        rw [hf, OpenPartialHomeomorph.univBall_source]; trivial)
    rw [he.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ f q) := fun v w h => by
    simpa using congrArg (fderiv ℝ f.symm (f q)) h |> fun h' =>
      ((DFunLike.congr_fun hcomp v).symm.trans h').trans (DFunLike.congr_fun hcomp w)
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ f q).toLinearMap)).1 hinj⟩

theorem contMDiff_torusChart (y : FlatTorus 3) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (torusChart y) :=
  (FlatTorus.isLocalDiffeomorph_proj ∞).contMDiff.comp
    (contMDiff_iff_contDiff.2 OpenPartialHomeomorph.contDiff_univBall)

theorem mfderiv_torusChart (y : FlatTorus 3) (q : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (torusChart y) q =
      fderiv ℝ (OpenPartialHomeomorph.univBall (FlatTorus.lift y) (1 / 4)) q := by
  have h := mfderiv_comp q
    ((FlatTorus.isLocalDiffeomorph_proj (d := 3) ∞).contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_iff_contDiff.2
      (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞)))).mdifferentiableAt
        (x := q) (by simp) :
      MDifferentiableAt (𝓡 3) (𝓡 3)
        (OpenPartialHomeomorph.univBall (FlatTorus.lift y) (1 / 4)) q)
  refine h.trans ?_
  rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv]
  exact ContinuousLinearMap.id_comp _

theorem isOpenEmbedding_torusChart (y : FlatTorus 3) :
    Topology.IsOpenEmbedding (torusChart y) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (contMDiff_torusChart y).continuous ?_ ?_
  · intro p q h
    set c := FlatTorus.lift y
    have hb : ∀ p, OpenPartialHomeomorph.univBall c (1 / 4) p ∈ Metric.ball c (1 / 4) := fun p => by
      rw [← OpenPartialHomeomorph.univBall_target c (by norm_num : (0 : ℝ) < 1 / 4)]
      exact (OpenPartialHomeomorph.univBall c (1 / 4)).map_source
        (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    refine (OpenPartialHomeomorph.univBall c (1 / 4)).injOn
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial) ?_
    ext i
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 h i
    have hp := (PiLp.norm_apply_le (OpenPartialHomeomorph.univBall c (1 / 4) p - c) i).trans_lt
      (mem_ball_iff_norm.1 (hb p))
    have hq := (PiLp.norm_apply_le (OpenPartialHomeomorph.univBall c (1 / 4) q - c) i).trans_lt
      (mem_ball_iff_norm.1 (hb q))
    simp only [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hp hq
    have h1 : ((n : ℝ) < 1) ∧ (-1 : ℝ) < n := by constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
    have h2 : n < 1 ∧ -1 < n := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    have h3 : n = 0 := by omega
    rw [h3, Int.cast_zero] at hn
    linarith
  · exact (FlatTorus.isLocalDiffeomorph_proj (d := 3) ∞).isLocalHomeomorph.isOpenMap.comp
      ((OpenPartialHomeomorph.univBall _ _).isOpenEmbedding
        (OpenPartialHomeomorph.univBall_source _ _)).isOpenMap

theorem bijective_mfderiv_torusChart (y : FlatTorus 3) (q : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (torusChart y) q) := by
  rw [mfderiv_torusChart y q]
  exact bijective_fderiv_univBall _ q

/-- The flat inner product on the tangent spaces of the torus. -/
def torusMetric (q : FlatTorus 3) :
    TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ :=
  innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))

/-- The section `1` of the product bundle over the point `y`. -/
def torusSection (y : FlatTorus 3) : torusTrivialData.bundle.E :=
  (((), (y, 1)) : Unit × (FlatTorus 3 × SO3))

theorem continuous_torusSection : Continuous torusSection :=
  continuous_const.prodMk (continuous_id.prodMk continuous_const)

theorem proj_torusSection (y : FlatTorus 3) :
    (torusTrivialData.bundle.proj (torusSection y)).proj = y :=
  SingularBundleData.proj_proj_ofBundle (productBundle (FlatTorus 3)) ((), (y, 1))

theorem contDiff_pullbackForm_torusMetric (y : FlatTorus 3) :
    ContDiff ℝ ∞ (pullbackForm (𝓡 3) torusMetric (torusChart y)) := by
  have h : pullbackForm (𝓡 3) torusMetric (torusChart y) = fun q =>
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).bilinearComp
        (fderiv ℝ (OpenPartialHomeomorph.univBall (FlatTorus.lift y) (1 / 4)) q)
        (fderiv ℝ (OpenPartialHomeomorph.univBall (FlatTorus.lift y) (1 / 4)) q) := by
    funext q
    have h := mfderiv_torusChart y q
    unfold pullbackForm
    erw [h]
    rfl
  rw [h]
  have hd := (OpenPartialHomeomorph.contDiff_univBall
    (n := (⊤ : ℕ∞)) (c := FlatTorus.lift y) (r := 1 / 4)).fderiv_right
      (m := (∞ : WithTop ℕ∞)) le_rfl
  refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_
  exact (hd.clm_apply contDiff_const).inner ℝ (hd.clm_apply contDiff_const)

end InstantonFloer

end
