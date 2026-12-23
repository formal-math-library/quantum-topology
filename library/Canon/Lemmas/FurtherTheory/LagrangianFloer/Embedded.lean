/-
Charts of a pair of Lagrangians in an embedded symplectic manifold.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ManifoldDatum
import Canon.Lemmas.FurtherTheory.LagrangianFloer.InjectiveChart

/-!
# Pairs of Lagrangians in embedded symplectic manifolds
-/

open Topology Set Filter Bundle
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

open FarTopology.SkeinFloer (PairData ChartFamily zeroSection coordGradient projectionRatio)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}
  {A : LagrangianPair L.halfDim}

/-- The embedding `ι` of a symplectic manifold with two Lagrangians in a normed space identifies
them with a pair in the normed space, the squares of given sections of the spin structures with
its volume forms. -/
structure IsEmbeddedPair (ι : A.ambient → V) (s₀ : ∀ x, A.fst.spin.fibre x)
    (s₁ : ∀ x, A.snd.spin.fibre x) : Prop where
  isSmoothEmbedding : Manifold.IsSmoothEmbedding 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, V)
    ω ι
  range_eq : range ι = L.ambient
  form_eq : ∀ (x : A.ambient) (v w : TangentSpace 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) x),
    A.form x ![v, w] = L.form (ι x) (mfderiv 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, V) ι x v)
      (mfderiv 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, V) ι x w)
  mem_fst_iff : ∀ x, x ∈ A.fst.carrier ↔ ι x ∈ L.fst
  mem_snd_iff : ∀ x, x ∈ A.snd.carrier ↔ ι x ∈ L.snd
  isSection₀ : A.fst.IsSection s₀
  isSection₁ : A.snd.IsSection s₁
  square₀ : ∀ (x : A.fst.carrier) (v : Fin L.halfDim → TangentSpace 𝓘(ℂ, Coord L.halfDim) x),
    A.fst.spin.square x (s₀ x) v = L.fstVolume (ι x) fun i =>
      mfderiv 𝓘(ℂ, Coord L.halfDim) 𝓘(ℂ, V) (fun y : A.fst.carrier => ι y) x (v i)
  square₁ : ∀ (x : A.snd.carrier) (v : Fin L.halfDim → TangentSpace 𝓘(ℂ, Coord L.halfDim) x),
    A.snd.spin.square x (s₁ x) v = L.sndVolume (ι x) fun i =>
      mfderiv 𝓘(ℂ, Coord L.halfDim) 𝓘(ℂ, V) (fun y : A.snd.carrier => ι y) x (v i)

namespace LZeroChartFamily

variable {d : ℕ} (F : LZeroChartFamily A d)

/-- The point of the manifold with given parameter and coordinates. -/
def point (x : Coord d × Coord L.halfDim × Coord L.halfDim) : A.ambient :=
  (F.chart x.1).toChart.symm x.2

variable {F} {x : Coord d × Coord L.halfDim × Coord L.halfDim}
  (hx : x.2 ∈ (F.chart x.1).toChart.target)
include hx

theorem contMDiffAt_point : ContMDiffAt 𝓘(ℂ, Coord d × Coord L.halfDim × Coord L.halfDim)
    𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) ω F.point x :=
  (F.contMDiffOn_symm x hx).contMDiffAt (F.isOpen_target.mem_nhds hx)

/-- A chart inverts the derivative in the directions of its coordinates. -/
theorem mfderiv_toChart_point (a : Coord L.halfDim × Coord L.halfDim) :
    mfderiv 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim)
      (F.chart x.1).toChart (F.point x)
      (mfderiv 𝓘(ℂ, Coord d × Coord L.halfDim × Coord L.halfDim)
        𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) F.point x (0, a)) = a := by
  have hp : HasMFDerivAt 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim)
      𝓘(ℂ, Coord d × Coord L.halfDim × Coord L.halfDim) (fun b => (x.1, b)) x.2
      (ContinuousLinearMap.inr ℂ (Coord d) (Coord L.halfDim × Coord L.halfDim)) :=
    (hasFDerivAt_prodMk_right x.1 x.2).hasMFDerivAt
  have h₁ := ((contMDiffAt_point hx).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (f := fun b => (x.1, b)) x.2 hp
  have hs : F.point x ∈ (F.chart x.1).toChart.source := (F.chart x.1).toChart.map_target hx
  have h₂ := ((contMDiffAt_of_mem_maximalAtlas (F.chart x.1).mem_maximalAtlas hs).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h₃ := HasMFDerivAt.comp (f := F.point ∘ fun b => (x.1, b)) x.2 h₂ h₁
  have h₄ : HasMFDerivAt 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim)
      𝓘(ℂ, Coord L.halfDim × Coord L.halfDim)
      ((F.chart x.1).toChart ∘ F.point ∘ fun b => (x.1, b)) x.2
      (ContinuousLinearMap.id ℂ (Coord L.halfDim × Coord L.halfDim)) := by
    refine (hasMFDerivAt_id x.2).congr_of_eventuallyEq ?_
    filter_upwards [(F.chart x.1).toChart.open_target.mem_nhds hx] with b hb
    exact (F.chart x.1).toChart.right_inv hb
  exact congrArg (fun f : (Coord L.halfDim × Coord L.halfDim) →L[ℂ]
    (Coord L.halfDim × Coord L.halfDim) => f a) (hasMFDerivAt_unique h₃ h₄)

variable {ι : A.ambient → V}
  (hι : Manifold.IsSmoothEmbedding 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, V) ω ι)
include hι

theorem fderiv_comp_point (w : Coord d × Coord L.halfDim × Coord L.halfDim) :
    fderiv ℂ (ι ∘ F.point) x w =
      mfderiv 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, V) ι (F.point x)
        (mfderiv 𝓘(ℂ, Coord d × Coord L.halfDim × Coord L.halfDim)
          𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) F.point x w) := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp x (hι.contMDiff.mdifferentiable (by simp) _)
    ((contMDiffAt_point hx).mdifferentiableAt (by simp))]
  rfl

theorem analyticAt_comp_point : AnalyticAt ℂ (ι ∘ F.point) x :=
  (((hι.contMDiff (F.point x)).comp x (contMDiffAt_point hx)).contDiffAt).analyticAt

omit hx in
/-- The derivative of the points of a Lagrangian in the coordinate directions, in the normed
space. -/
theorem mfderiv_pointDeriv {L' : SpinLagrangian A.isSymplectic} (g : F.base → L'.carrier)
    (z : F.base)
    (hg : ContMDiffAt 𝓘(ℂ, Coord d × Coord L.halfDim) 𝓘(ℂ, Coord L.halfDim) ω (F.extend g z) z)
    {p : Coord d × Coord L.halfDim → Coord d × Coord L.halfDim × Coord L.halfDim}
    {p' : (Coord d × Coord L.halfDim) →L[ℂ] (Coord d × Coord L.halfDim × Coord L.halfDim)}
    (hp : HasFDerivAt p p' z) (hpz : (p z).2 ∈ (F.chart (p z).1).toChart.target)
    (hpg : ∀ w : F.base, F.point (p w) = g w) (u : Coord L.halfDim) :
    mfderiv 𝓘(ℂ, Coord L.halfDim) 𝓘(ℂ, V) (fun y : L'.carrier => ι y) (g z) (F.pointDeriv g z u) =
      fderiv ℂ (ι ∘ F.point) (p z) (p' (0, u)) := by
  have h₁ := ((hι.contMDiff.comp L'.isSmoothEmbedding.contMDiff).mdifferentiable (by simp)
    (F.extend g z z)).hasMFDerivAt.comp z.1 (hg.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ : HasFDerivAt ((ι ∘ F.point) ∘ p) _ z.1 :=
    (analyticAt_comp_point hpz hι).differentiableAt.hasFDerivAt.comp z.1 hp
  have e : (fun y : L'.carrier => ι y) ∘ F.extend g z =ᶠ[𝓝 z.1] (ι ∘ F.point) ∘ p := by
    filter_upwards [F.base.isOpen.mem_nhds z.2] with w hw
    show ι (F.extend g z w : L'.carrier) = ι (F.point (p w))
    rw [F.extend_apply g z ⟨w, hw⟩, hpg ⟨w, hw⟩]
  have h₃ := hasMFDerivAt_unique h₁ (h₂.hasMFDerivAt.congr_of_eventuallyEq e)
  have h₄ := congrArg (fun f : (Coord d × Coord L.halfDim) →L[ℂ] V => f (0, u)) h₃
  rw [F.extend_apply g z z] at h₄
  exact h₄

end LZeroChartFamily

namespace LZeroChartFamily

variable {d : ℕ} (F : LZeroChartFamily A d)

/-- The two descriptions of the differential of the potential. -/
theorem coordGradient_eq {z : Coord d × Coord L.halfDim} (hz : z ∈ F.base) :
    coordGradient F.potential z = differential (F.chart z.1).potential z.2 :=
  funext fun i => (F.differential_potential hz i).symm

theorem differentiableAt_coordGradient {z : Coord d × Coord L.halfDim} (hz : z ∈ F.base) :
    DifferentiableAt ℂ (coordGradient F.potential) z :=
  (F.analyticOnNhd_differential z hz).differentiableAt.congr_of_eventuallyEq
    (eventually_of_mem (F.base.isOpen.mem_nhds hz) fun _ hw => F.coordGradient_eq hw)

variable {ι : A.ambient → V} {s₀ : ∀ x, A.fst.spin.fibre x} {s₁ : ∀ x, A.snd.spin.fibre x}
  (H : IsEmbeddedPair (L := L) ι s₀ s₁)
include H

/-- The two functions whose square roots twist the vanishing cycles agree. -/
theorem ratio_eq (z : F.base) :
    F.ratio s₀ s₁ z = projectionRatio L (ι ∘ F.point) F.potential z := by
  refine congrArg₂ (· / ·) ((H.square₀ _ _).trans ?_) ((H.square₁ _ _).trans ?_)
  · refine congrArg (L.fstVolume _) (funext fun i => ?_)
    exact mfderiv_pointDeriv (F := F) H.isSmoothEmbedding F.zeroPoint z
      (F.contMDiffAt_zeroPoint z z.2)
      (p := fun w => (w.1, w.2, 0)) (p' := (ContinuousLinearMap.fst ℂ _ _).prod
        ((ContinuousLinearMap.snd ℂ _ _).prod 0))
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))) z.2
      (fun _ => rfl) _
  · have hp : ∀ w : F.base, F.point (w.1.1, w.1.2, coordGradient F.potential w) = F.graphPoint w :=
      fun w => by rw [F.coordGradient_eq w.2]; rfl
    refine congrArg₂ (fun a b => L.sndVolume a b) (congrArg ι (hp z).symm) (funext fun i => ?_)
    exact mfderiv_pointDeriv (F := F) H.isSmoothEmbedding F.graphPoint z
      (F.contMDiffAt_graphPoint z z.2) (p := fun w => (w.1, w.2, coordGradient F.potential w))
      (p' := (ContinuousLinearMap.fst ℂ _ _).prod
        ((ContinuousLinearMap.snd ℂ _ _).prod (fderiv ℂ (coordGradient F.potential) z)))
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk
        (F.differentiableAt_coordGradient z.2).hasFDerivAt))
      (by rw [F.coordGradient_eq z.2]; exact (F.chart z.1.1).graph_mem _ z.2) hp _

/-- The symplectic form on the coordinate directions of a chart, in the normed space. -/
theorem form_fderiv {x : Coord d × Coord L.halfDim × Coord L.halfDim}
    (hx : x.2 ∈ (F.chart x.1).toChart.target) (a b : Coord L.halfDim × Coord L.halfDim) :
    L.form ((ι ∘ F.point) x) (fderiv ℂ (ι ∘ F.point) x (0, a)) (fderiv ℂ (ι ∘ F.point) x (0, b)) =
      ∑ i, (a.2 i * b.1 i - b.2 i * a.1 i) := by
  rw [fderiv_comp_point hx H.isSmoothEmbedding, fderiv_comp_point hx H.isSmoothEmbedding]
  refine (H.form_eq (F.point x) _ _).symm.trans
    (((F.chart x.1).form_eq _ ((F.chart x.1).toChart.map_target hx) _ _).trans ?_)
  have h := fun a => mfderiv_toChart_point hx a
  exact congrArg₂ canonicalForm (h a) (h b)

/-- A family of charts of the pair in the normed space. -/
def toChartFamily : ChartFamily L where
  paramDim := d
  domain := {x | x.2 ∈ (F.chart x.1).toChart.target}
  map := ι ∘ F.point
  gen := F.potential
  isOpen_domain := F.isOpen_target
  analyticOn_map x hx := analyticAt_comp_point hx H.isSmoothEmbedding
  analyticOn_gen := F.analyticOn_potential
  graph_mem z hz := by
    show (z.2, coordGradient F.potential z) ∈ (F.chart z.1).toChart.target
    rw [F.coordGradient_eq hz]
    exact (F.chart z.1).graph_mem _ hz
  mem_ambient x _ := H.range_eq ▸ mem_range_self _
  injective t a b ha hb hab := (F.chart t).toChart.symm.injOn ha hb
    (H.isSmoothEmbedding.isEmbedding.injective hab)
  isOpen_image t := by
    obtain ⟨O, hO, hOt⟩ := H.isSmoothEmbedding.isEmbedding.isOpen_iff.1
      (F.chart t).toChart.open_source
    refine ⟨O, hO, ?_⟩
    rw [← H.range_eq, ← image_preimage_eq_inter_range, hOt,
      ← (F.chart t).toChart.symm_image_target_eq_source, image_image]
    rfl
  form_eq x hx a b := F.form_fderiv H hx a b
  mem_fst_iff t q p hx := by
    refine ((H.mem_fst_iff _).symm.trans ((F.chart t).mem_fst_iff _
      ((F.chart t).toChart.map_target hx))).trans ?_
    rw [(F.chart t).toChart.right_inv hx]
  mem_snd_iff t q p hx := by
    have hq : (t, q) ∈ F.base := (F.chart t).zero_mem _ hx
    refine ((H.mem_snd_iff _).symm.trans ((F.chart t).mem_snd_iff _
      ((F.chart t).toChart.map_target hx))).trans ?_
    rw [(F.chart t).toChart.right_inv hx, F.coordGradient_eq hq]
    exact (and_iff_right hq).symm
  gen_eq_zero z hz h := (F.chart z.1).potential_eq_zero _ hz (F.coordGradient_eq hz ▸ h)
  ratio_ne_zero z hz := F.ratio_eq H ⟨z, hz⟩ ▸
    (F.isFrame H.isSection₀ H.isSection₁).squareRatio_ne_zero trivial

/-- The map of families of charts in the normed space of a map of families. -/
def Hom.toEmbedded {d' : ℕ} {F' : LZeroChartFamily A d'}
    {F : LZeroChartFamily A d} (g : F'.Hom F) :
    ChartFamily.Hom (F'.toChartFamily H) (F.toChartFamily H) where
  param := g.param
  analyticOn_param x hx := (g.analyticAt_param x.1 ⟨_, (F'.chart x.1).toChart.map_target hx⟩).comp
    analyticAt_fst
  mem_domain x hx := (g.isRestriction x.1).mem_target hx
  map_eq x hx := congrArg ι ((g.isRestriction x.1).symm_eq hx)
  gen_eq z hz := (g.isRestriction z.1).potential_eqOn hz

variable {j : L.intersection → A.ambient} (hj : IsIntersection A j) (hι : ∀ x, ι (j x) = x.1)

include hι in
/-- The functions of a family of charts do not change. -/
theorem manifoldDatum_eq : manifoldDatum hj s₀ s₁ ⟨d, F⟩ = embeddedDatum L (F.toChartFamily H) := by
  refine Datum.mk_eq rfl (fun z h h' => ?_) (fun z h h' => rfl) (fun z h h' => F.ratio_eq H ⟨z, h⟩)
    fun z h h' k k' => ?_
  · exact (congrArg (· = 0) (F.coordGradient_eq h)).symm.to_iff
  · exact Subtype.ext ((hι _).symm.trans (congrArg ι (F.apply_toIntersection hj ⟨⟨z, h⟩, k⟩)))

end LZeroChartFamily

end FurtherTheory.LagrangianFloer

end
