import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The flat three-torus as a bifold

* `InstantonFloer.Admissible.TorusModel.Torus`: the torus.
* `InstantonFloer.Admissible.TorusModel.eq_of_proj_eq`: the projection onto the torus is injective
  on a ball of radius one half.
* `InstantonFloer.Admissible.TorusModel.atlas`: the balls of radius one half make the torus a
  bifold without singular points.
* `InstantonFloer.Admissible.TorusModel.self_mem_domain`: the centre of a chart lies in its domain.
* `InstantonFloer.Admissible.TorusModel.jacobian_lift`: the changes of charts have the
  differential one.
* `InstantonFloer.Admissible.TorusModel.metric`: the flat metric.
* `InstantonFloer.Admissible.TorusModel.gram_metric`: the matrix of the flat metric is the identity.
* `InstantonFloer.Admissible.TorusModel.raised_metric`: the flat metric raises indices without a
  change.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace InstantonFloer.Admissible.TorusModel

/-- The element of `so(3)` of the vector `(a, b, c)`. -/
def so3 (a b c : ℝ) : End3 := ofMatrix !![0, -c, b; c, 0, -a; -b, a, 0]

theorem so3_zero : so3 0 0 0 = 0 := by
  rw [so3, ofMatrix, ← map_zero (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ))]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The torus. -/
abbrev Torus : Type := Manifold.FlatTorus 3

/-- The projection onto the torus is injective on a ball of radius one half. -/
theorem eq_of_proj_eq {c x y : Coord 3} (hx : x ∈ Metric.ball c (1 / 2))
    (hy : y ∈ Metric.ball c (1 / 2))
    (h : Manifold.FlatTorus.proj x = Manifold.FlatTorus.proj y) : x = y := by
  refine coord_ext fun k => ?_
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h k
  have hk : |y k - x k| ≤ ‖y - x‖ := by
    simpa using PiLp.norm_apply_le (y - x) k
  have hd : ‖y - x‖ < 1 := by
    have := dist_triangle_right y x c
    rw [← dist_eq_norm]
    rw [Metric.mem_ball] at hx hy
    linarith
  rw [hn] at hk
  have : |(n : ℝ)| < 1 := lt_of_le_of_lt hk hd
  have hz : n = 0 := by
    have : |n| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.1 this
  subst hz
  simp at hn
  linarith

/-- The balls of radius one half make the torus a bifold without singular points. -/
def atlas : BifoldAtlas 3 (𝓡 3) Torus (∅ : Set Torus) where
  Index := Coord 3
  axes _ := ∅
  card_axes _ := by simp
  domain c := Metric.ball c (1 / 2)
  isOpen_domain _ := Metric.isOpen_ball
  stable_domain _ _ hs _ hx := by simpa [mem_signGroup_empty.1 hs] using hx
  chart _ := Manifold.FlatTorus.proj
  continuousOn_chart _ := Manifold.FlatTorus.continuous_proj.continuousOn
  isOpen_image _ U hU _ := Manifold.FlatTorus.isOpenMap_proj U hU
  chart_eq_iff c x hx y hy := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using (eq_of_proj_eq hx hy h).symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨Manifold.FlatTorus.lift p, Manifold.FlatTorus.lift p,
    Metric.mem_ball_self (by norm_num), Manifold.FlatTorus.proj_lift p⟩
  contMDiffAt_chart _ x _ _ := (Manifold.FlatTorus.contMDiff_proj ∞) x
  bijective_mfderiv _ x _ _ := by
    rw [Manifold.FlatTorus.mfderiv_proj]
    exact Function.bijective_id
  exists_lift c c' x hx y hy h := by
    refine ⟨Metric.ball c (1 / 2) ∩ (fun z => z + (y - x)) ⁻¹' Metric.ball c' (1 / 2),
      fun z => z + (y - x), Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (by fun_prop)),
      ⟨hx, by simpa using hy⟩, inter_subset_left, by simp, fun z hz => hz.2, by fun_prop,
      fun r _ => ?_⟩
    exact Manifold.FlatTorus.exists_translation h r

theorem self_mem_domain (c : Coord 3) : c ∈ atlas.domain c := Metric.mem_ball_self (by norm_num)

/-- The changes of charts have the differential one. -/
theorem jacobian_lift {i j : atlas.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : atlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) : jacobian ψ r = 1 := by
  obtain ⟨hU, -, -, hs, hc⟩ := hl
  have hψ : DifferentiableAt ℝ ψ r :=
    (hs.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
  have hp : ∀ z : Coord 3, MDifferentiableAt (𝓡 3) (𝓡 3)
      (Manifold.FlatTorus.proj : Coord 3 → Torus) z :=
    fun z => (Manifold.FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero
  have he : (Manifold.FlatTorus.proj ∘ ψ : Coord 3 → Torus) =ᶠ[𝓝 r] Manifold.FlatTorus.proj := by
    filter_upwards [hU.mem_nhds hr] with q hq
    exact hc q hq
  have h := mfderiv_comp r (hp (ψ r)) hψ.mdifferentiableAt
  rw [he.mfderiv_eq, Manifold.FlatTorus.mfderiv_proj, Manifold.FlatTorus.mfderiv_proj,
    mfderiv_eq_fderiv] at h
  have hf : fderiv ℝ ψ r = ContinuousLinearMap.id ℝ (Coord 3) :=
    ContinuousLinearMap.ext fun v => (DFunLike.congr_fun h v).symm
  ext a b
  simp [jacobian, hf, Matrix.one_apply]

/-- The flat metric. -/
def metric : BifoldMetric atlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by simp [jacobian_lift hl hr]

variable {i : atlas.Index} {x : Coord 3}

theorem gram_metric (i : atlas.Index) (x : Coord 3) : metric.gram i x = 1 := rfl

theorem raised_metric (b : FrameOneForm atlas) (i : atlas.Index) (μ : Fin 3) (x : Coord 3) :
    raised metric b i μ x = b i x μ := by
  simp [raised, gram_metric, Matrix.one_apply, ite_smul, zero_smul_end]

end InstantonFloer.Admissible.TorusModel
