/-
The torus with its two coordinate circles as a target of strips.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusTangent
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram

/-!
# The torus as a target of strips

The torus of two angles, embedded in the plane of two complex numbers, with its two coordinate
circles as boundary sets: at every point of a coordinate circle the angle coordinates make it a
line, and the two circles cross at one point.

## Main definitions

* `FurtherProofs.FloerNaturality.torusEmbedding`: the two angles as complex numbers.

## Main results

* `FurtherProofs.FloerNaturality.isStripTarget_torus`: the hypotheses of compactness.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The two angles of a point of the torus, as complex numbers. -/
def torusEmbedding (p : AngleTorus) : ℂ × ℂ := ((p.1 : Circle), (p.2 : Circle))

/-- The embedding in the coordinate at a point. -/
def torusEmbeddingAt (p : AngleTorus) (z : ℂ) : ℂ × ℂ :=
  ((p.1 : ℂ) * Complex.exp (z.re * Complex.I), (p.2 : ℂ) * Complex.exp (z.im * Complex.I))

/-- Near a point the embedding is a function of the coordinate. -/
theorem torusEmbedding_eq {p q : AngleTorus} (hq : q ∈ (chartAt ℂ p).source) :
    torusEmbedding q = torusEmbeddingAt p (chartAt ℂ p q) := by
  have h : (AngleTorus.chart p).symm (AngleTorus.chart p q) = q := (AngleTorus.chart p).left_inv hq
  rw [AngleTorus.chart_symm_apply] at h
  conv_lhs => rw [← h]
  exact Prod.ext (by simp [torusEmbedding, AngleTorus.mk, torusEmbeddingAt]; rfl)
    (by simp [torusEmbedding, AngleTorus.mk, torusEmbeddingAt]; rfl)

/-- The embedding in a coordinate is smooth. -/
theorem contDiff_torusEmbeddingAt (p : AngleTorus) : ContDiff ℝ ∞ (torusEmbeddingAt p) :=
  (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).mul
    contDiff_const).cexp).prodMk (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const).cexp)

/-- The embedding is smooth. -/
theorem contMDiff_torusEmbedding : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ torusEmbedding := fun p =>
  ((contDiff_torusEmbeddingAt p).contMDiff.contMDiffAt.comp p
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
      (mem_chart_source ℂ p))).congr_of_eventuallyEq
    (Filter.mem_of_superset ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
      fun _ hq => torusEmbedding_eq hq)

/-- The point of a coordinate circle whose angle coordinate vanishes. -/
theorem angleChart_eq_zero_iff {u₀ u : Circle} : AngleTorus.angleChart u₀ u = 0 ↔ u = u₀ := by
  rw [AngleTorus.angleChart_apply]
  constructor
  · intro h
    have h1 := Circle.exp_arg (u / u₀)
    rw [h, Circle.exp_zero] at h1
    exact (div_eq_one.1 h1.symm)
  · rintro rfl
    simp

/-- The coordinate at a point vanishes there. -/
theorem chartAt_torus_self (p : AngleTorus) : chartAt ℂ p p = 0 := by
  show AngleTorus.chart p p = 0
  rw [AngleTorus.chart_apply, angleChart_eq_zero_iff.2 rfl, angleChart_eq_zero_iff.2 rfl]
  simp

/-- The derivative of a coordinate of the torus is the identity. -/
theorem mfderiv_chartAt_torus {p q : AngleTorus} (hq : q ∈ (chartAt ℂ p).source) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) q v = v := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) q :=
    (mdifferentiable_chart p).mdifferentiableAt hq
  rw [hd.mfderiv]
  have h := trivializationAt_torus_apply (p := p) ⟨q, v⟩ hq
  rw [TangentBundle.trivializationAt_apply] at h
  exact h

/-- The derivative of the embedding. -/
theorem mfderiv_torusEmbedding (p : AngleTorus) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) torusEmbedding p v =
      ((p.1 : ℂ) * (v.re * Complex.I), (p.2 : ℂ) * (v.im * Complex.I)) := by
  have hline : ∀ (u : Circle) (l : ℂ →L[ℝ] ℝ), HasFDerivAt
      (fun z : ℂ => (u : ℂ) * Complex.exp (l z * Complex.I)) ((u : ℂ) •
        (Complex.exp ((l 0 : ℝ) * Complex.I) • (Complex.ofRealCLM.comp l).smulRight Complex.I)) 0 :=
    fun u l => (((Complex.ofRealCLM.comp l).hasFDerivAt.mul_const Complex.I).cexp.const_mul
      (u : ℂ)).congr_fderiv (by ext v; simp [mul_comm])
  obtain ⟨L, hL, hLv⟩ : ∃ L : ℂ →L[ℝ] ℂ × ℂ, HasFDerivAt (torusEmbeddingAt p) L (chartAt ℂ p p) ∧
      L v = ((p.1 : ℂ) * (v.re * Complex.I), (p.2 : ℂ) * (v.im * Complex.I)) :=
    ⟨_, (chartAt_torus_self p).symm ▸ (hline p.1 Complex.reCLM).prodMk (hline p.2 Complex.imCLM),
      by simp [chartAt_torus_self]⟩
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) torusEmbedding p = _ :=
    ((hL.hasMFDerivAt.comp p ((mdifferentiable_chart p).mdifferentiableAt
      (mem_chart_source ℂ p)).hasMFDerivAt).congr_of_eventuallyEq
    (Filter.mem_of_superset ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
      fun _ hq => torusEmbedding_eq hq)).mfderiv
  rw [h]
  exact (congrArg L (mfderiv_chartAt_torus (mem_chart_source ℂ p) v)).trans hLv

/-- The upper circle in the coordinate at one of its points. -/
theorem isStraightened_torusUpper {p : AngleTorus} (hp : p.1 = (1 : Circle)) :
    IsStraightened (chartAt ℂ p) (LinearMap.ker Complex.reLm) (range torusUpper) := by
  refine ⟨IsManifold.chart_mem_maximalAtlas p, fun y hy => ?_⟩
  have h : (chartAt ℂ p y).re = AngleTorus.angleChart p.1 y.1 := by
    show (AngleTorus.chart p y).re = _
    simp [AngleTorus.chart_apply]
  rw [LinearMap.mem_ker, Complex.reLm_coe, h, angleChart_eq_zero_iff, hp]
  exact ⟨fun ⟨t, ht⟩ => congrArg Prod.fst ht.symm, fun h => ⟨y.2, Prod.ext h.symm rfl⟩⟩

/-- The lower circle in the coordinate at one of its points. -/
theorem isStraightened_torusLower {p : AngleTorus} (hp : p.2 = (1 : Circle)) :
    IsStraightened (chartAt ℂ p) (LinearMap.ker Complex.imLm) (range torusLower) := by
  refine ⟨IsManifold.chart_mem_maximalAtlas p, fun y hy => ?_⟩
  have h : (chartAt ℂ p y).im = AngleTorus.angleChart p.2 y.2 := by
    show (AngleTorus.chart p y).im = _
    simp [AngleTorus.chart_apply]
  rw [LinearMap.mem_ker, Complex.imLm_coe, h, angleChart_eq_zero_iff, hp]
  exact ⟨fun ⟨t, ht⟩ => congrArg Prod.snd ht.symm, fun h => ⟨y.1, Prod.ext rfl h.symm⟩⟩

/-- The two coordinate circles cross at one point. -/
theorem torusUpper_inter_torusLower :
    range torusUpper ∩ range torusLower = {AngleTorus.mk 1 1} := by
  ext q
  constructor
  · rintro ⟨⟨t, rfl⟩, ⟨s, hs⟩⟩
    exact Prod.ext rfl (congrArg Prod.snd hs).symm
  · rintro rfl
    exact ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩

/-- **The torus of two angles with its coordinate circles as a target of strips.** -/
theorem isStripTarget_torus :
    IsStripTarget (E := ℂ) (range torusUpper) (range torusLower) torusEmbedding where
  contMDiff := contMDiff_torusEmbedding
  isClosedEmbedding := contMDiff_torusEmbedding.continuous.isClosedEmbedding fun p q h =>
    Prod.ext (Circle.ext (congrArg Prod.fst h)) (Circle.ext (congrArg Prod.snd h))
  injective_mfderiv p v w h := by
    replace h := (mfderiv_torusEmbedding p v).symm.trans (h.trans (mfderiv_torusEmbedding p w))
    have hI := fun {a b : ℝ} (u : Circle) (h : (u : ℂ) * (a * Complex.I) = u * (b * Complex.I)) =>
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero
        (mul_left_cancel₀ (Circle.coe_ne_zero u) h))
    exact Complex.ext (hI _ (congrArg Prod.fst h)) (hI _ (congrArg Prod.snd h))
  isClosed_zero := (isCompact_range (AngleTorus.continuous_mk continuous_const
    continuous_id)).isClosed
  isClosed_one := (isCompact_range (AngleTorus.continuous_mk continuous_id
    continuous_const)).isClosed
  finite_inter := torusUpper_inter_torusLower ▸ finite_singleton _
  straight_zero := forall_mem_range.2 fun t => ⟨_, _, mem_chart_source ℂ _, chartAt_torus_self _,
    isStraightened_torusUpper rfl⟩
  straight_one := forall_mem_range.2 fun t => ⟨_, _, mem_chart_source ℂ _, chartAt_torus_self _,
    isStraightened_torusLower rfl⟩
  straight_inter x hx := by
    obtain rfl : x = AngleTorus.mk 1 1 := torusUpper_inter_torusLower.subset hx
    refine ⟨_, _, _, mem_chart_source ℂ _, chartAt_torus_self _, ⟨Submodule.disjoint_def.2
      fun z h h' => Complex.ext h h', codisjoint_iff.2 (eq_top_iff.2 fun z _ =>
        Submodule.mem_sup.2 ⟨z.im * Complex.I, by simp, z.re, by simp, ?_⟩)⟩,
      isStraightened_torusUpper rfl, isStraightened_torusLower rfl⟩
    rw [add_comm, Complex.re_add_im]

end FurtherProofs.FloerNaturality
