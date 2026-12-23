import Canon.Lemmas.Links2.HolomorphicPolygon.DiskMeasure
import Canon.Lemmas.Links2.HolomorphicPolygon.EuclideanFrame
import Canon.Lemmas.Links2.HolomorphicPolygon.TriangleOnto

/-!
# The classes of right-hand sides along a triangle

A right-hand side `η` of the linearised equation on the disk gives one on the strip, in a frame
along the triangle.  Their norms of `L^p` are equivalent, for metrics with strip-like ends.

## Main definitions and results

* `Published2.Links.HolomorphicPolygon.sourceClass r K η`: the right-hand side on the strip.
* `Published2.Links.HolomorphicPolygon.fderiv_triangleEquation_ae_eq`: the linearised equation takes
  the coordinates of `ξ` to the class of `D_u ξ`.
* `Published2.Links.HolomorphicPolygon.exists_sourceClass_le`: the norms.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate ENNReal NNReal

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter MeasureTheory
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (scaleBy triangleStrip triangleWeight triangleSections
  triangleOperator IsOverTriangle IsTriangleLinearization frameStructure)
open FarFloer.Signs

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon Published2.WhitneyPolygon

section Class

variable {d N : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {w : ℂ → X}

/-- The right-hand side on the strip, in the frame and for scaled derivatives, of the equation with
the right-hand side `η` on the disk. -/
def sourceClass (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (w z)) (q : ℝ × ℝ) : Fin d → ℂ :=
  Punctured.scale {0} q •
    scaleBy (conj (stripRate q)) (frameStructure r K q) (r.coframe q (η (stripPoint q)))

variable {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- The class is additive. -/
theorem sourceClass_sub (η θ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (w z)) (q : ℝ × ℝ) :
    sourceClass r K (fun z => η z - θ z) q = sourceClass r K η q - sourceClass r K θ q := by
  refine Eq.trans ?_ (smul_sub _ _ _)
  exact congrArg _ ((congrArg _ (map_sub (r.coframe q) _ _)).trans (map_sub _ _ _))

/-- The class in terms of the right-hand side of the operator on the strip. -/
theorem triangleWeight_smul_sourceClass (η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (w z)) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) : triangleWeight q • sourceClass r K η q =
      Punctured.scale {0} q • stripSource r K η q := by
  rw [stripSource, indicator_of_mem hq, sourceClass, smul_comm]

end Class

variable {d N : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p} {u : C(closedBall (0 : ℂ) 1, X)}
  (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hu : IsSmoothTriangle Tα Tβ Tγ K x y v u) (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u)
  (hf : Punctured.rep ξ₀ ∈ triangleSections d)
include hS hp hp' hc hu hξ₀ hf

/-- **The linearised equation on the strip and on the disk.**  The derivative of the equation takes
the coordinates of a smooth vector field `ξ` to the class of `D_u ξ`. -/
theorem fderiv_triangleEquation_ae_eq {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)}
    {η : Punctured.PuncturedSections d isSpaced_zero p}
    (hη : ContDiffOn ℝ ∞ (Punctured.rep η) openStrip)
    (h : ∀ q ∈ openStrip, (show Fin d → ℂ from ξ (stripPoint q)) =
      (triangleRep Φ K (Punctured.rep ξ₀)).frame q (Punctured.rep η q)) :
    fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀ η =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
      sourceClass (triangleRep Φ K (Punctured.rep ξ₀)) K
        (linearization K (diskExtension u) ξ) := by
  obtain ⟨hr, hlin, hfld⟩ := triangleRep_spec hS hp hp' hc hu hξ₀ hf
  have hmap : ∀ q ∈ triangleStrip, (triangleRep Φ K (Punctured.rep ξ₀)).map q =
      diskExtension u (stripPoint q) := fun q hq => map_triangleRep_section hξ₀ hq
  have hmod : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K
      (Quot.mk _ ⟨u, hu.1⟩ : TriangleClass Tα Tβ Tγ x y v) :=
    ⟨hu.1, rfl, hu.2.1.mono ball_subset_puncturedTriangle, hu.2.2⟩
  filter_upwards [fderiv_triangleEquation_ae hS hp hp' hc
    (exists_norm_rep_le hξ₀ hf hc.radius_pos) hf η,
    Punctured.jet_ae_eq_fderiv η (hη.of_le (by exact_mod_cast le_top)), ae_mem_openStrip]
    with q h1 h2 hq
  set r := triangleRep Φ K (Punctured.rep ξ₀)
  have hqt := FarFloer.Signs.openStrip_subset_triangleStrip hq
  have h3 : triangleOperator r K (Punctured.rep η) q =
      stripSource r K (linearization K (diskExtension u) ξ) q :=
    (triangleOperator_eq_stripSource_iff hr hlin hmod hmap hS.sq hη h hq).2 rfl
  refine smul_right_injective _ (triangleWeight_pos hqt.2).ne' ?_
  refine Eq.trans ?_ (triangleWeight_smul_sourceClass _ hq).symm
  rw [← h3, triangleOperator, if_pos hqt, fderivWithin_of_mem_nhds (strip_mem_nhds hq), h1, h2]
  simp only [map_smul, smul_add, smul_comm (Punctured.scale {0} q) (triangleWeight q)]

section Bounds

omit hS hp hp' hc hu hξ₀ hf

/-- The norm of a scaling. -/
theorem norm_scaleBy_le (c : ℂ) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (w : Fin d → ℂ) :
    ‖scaleBy c A w‖ ≤ ‖c‖ * (1 + ‖A‖) * ‖w‖ := by
  have h₁ : ‖c.re • w‖ ≤ ‖c‖ * ‖w‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm c) (norm_nonneg _)
  have h₂ : ‖c.im • A w‖ ≤ ‖c‖ * (‖A‖ * ‖w‖) := by
    rw [norm_smul]
    exact mul_le_mul (Complex.abs_im_le_norm c) (A.le_opNorm w) (norm_nonneg _) (norm_nonneg _)
  refine (norm_add_le (c.re • w) (c.im • A w)).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
  ring

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A vector field along the triangle, seen in Euclidean space, in terms of its coordinates. -/
theorem euclideanField_stripPoint {r : StripRep d X} {w : ℂ → X} (e : X → EuclideanSpace ℝ (Fin N))
    {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (w z)} {q : ℝ × ℝ} {a : Fin d → ℂ}
    (hq : r.map q = w (stripPoint q))
    (h : (show Fin d → ℂ from ξ (stripPoint q)) = r.frame q a) :
    euclideanField e w ξ (stripPoint q) = euclideanFrame e r q a := by
  let D : X → (Fin d → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun y =>
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e y
  show D (w (stripPoint q)) (ξ (stripPoint q)) = D (r.map q) (r.frame q a)
  rw [hq]
  exact congrArg _ h

end Bounds

/-- **The norms on the strip and on the disk** of right-hand sides are equivalent. -/
theorem exists_sourceClass_le {e : X → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hinj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x)) :
    ∃ C : ℝ≥0, ∀ η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z), ∀ q ∈ openStrip,
      ‖sourceClass (triangleRep Φ K (Punctured.rep ξ₀)) K η q‖ ≤
        C * ‖(endScale triangleVertices (stripPoint q))⁻¹ •
          euclideanField e (diskExtension u) η (stripPoint q)‖ ∧
      ‖(endScale triangleVertices (stripPoint q))⁻¹ •
          euclideanField e (diskExtension u) η (stripPoint q)‖ ≤
        C * ‖sourceClass (triangleRep Φ K (Punctured.rep ξ₀)) K η q‖ := by
  obtain ⟨hr, -, hfld⟩ := triangleRep_spec hS hp hp' hc hu hξ₀ hf
  have hmap : ∀ q ∈ triangleStrip, (triangleRep Φ K (Punctured.rep ξ₀)).map q =
      diskExtension u (stripPoint q) := fun q hq => map_triangleRep_section hξ₀ hq
  have hfr := isFramedOn_triangle hr
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  obtain ⟨s, hs, hle⟩ := exists_norm_rep_le hξ₀ hf hc.radius_pos
  obtain ⟨B, hB⟩ := hab.bounded_lead {0} (subset_univ _) isCompact_singleton s hs 0
  have hA : ∀ q ∈ openStrip,
      ‖frameStructure (triangleRep Φ K (Punctured.rep ξ₀)) K q‖ ≤ max B 0 := fun q hq => by
    rw [frameStructure_triangleRep]
    refine le_trans ?_ (le_max_left _ _)
    have h := hB q (Punctured.interior_strip_subset (Punctured.interior_strip_eq_openStrip ▸ hq))
      (0, Punctured.rep ξ₀ q) ⟨rfl, mem_closedBall_zero_iff.2 (hle q)⟩
    rwa [norm_iteratedFDeriv_zero] at h
  obtain ⟨Cw, hCw, hw⟩ := exists_endScale_le
  obtain ⟨C₁, h₁⟩ := exists_le_euclideanFrame hr he hinj
  obtain ⟨C₂, h₂⟩ := exists_euclideanFrame_le hr he
  set r := triangleRep Φ K (Punctured.rep ξ₀)
  set M := 1 + max B 0
  have hM : 0 < M := by positivity
  refine ⟨Real.toNNReal (max (Cw * M * |C₁|) (Cw * M * |C₂|)), fun η q hq => ?_⟩
  have hqt := FarFloer.Signs.openStrip_subset_triangleStrip hq
  set a : Fin d → ℂ := r.coframe q (η (stripPoint q))
  have hη : (show Fin d → ℂ from η (stripPoint q)) = r.frame q a := (hfr.frame_coframe hqt _).symm
  rw [euclideanField_stripPoint e (hmap q hqt) hη, norm_smul, norm_inv, sourceClass, norm_smul]
  set c := conj (stripRate q)
  have hcn : ‖c‖ = ‖stripRate q‖ := Complex.norm_conj _
  have hc0 : 0 < ‖c‖ := hcn ▸ norm_pos_iff.2 (stripRate_ne_zero hq)
  obtain ⟨hw₁, hw₂⟩ := hw q hq
  obtain ⟨hs₀, -, hs₁⟩ := Punctured.scale_spec {0} q
  rw [← hcn] at hw₁ hw₂
  set l := endScale triangleVertices (stripPoint q)
  set σ := Punctured.scale {0} q
  set τ := Punctured.unscale {0} q
  set A := frameStructure r K q
  have hτ : 0 < τ := (pos_iff_pos_of_mul_pos (hs₁ ▸ one_pos)).1 hs₀
  have hl : 0 < l := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hc0.le
    nlinarith
  have hσ : σ = τ⁻¹ := eq_inv_of_mul_eq_one_left hs₁
  have hwa : σ * ‖c‖ ≤ Cw * l⁻¹ := by
    rw [hσ, inv_mul_eq_div, ← div_eq_mul_inv, div_le_div_iff₀ hτ hl]
    linarith
  have hwb : l⁻¹ * ‖c‖⁻¹ ≤ Cw * σ := by
    rw [hσ, ← mul_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) hτ]
    linarith
  have hAM : 1 + ‖A‖ ≤ M := add_le_add_right (hA q hq) 1
  have hA2 : A * A = -1 := ContinuousLinearMap.ext (hfld.sq q hqt)
  have ha : a = scaleBy c⁻¹ A (scaleBy c A a) := by
    have h := DFunLike.congr_fun (scaleBy_mul_scaleBy hA2 c⁻¹ c) a
    rw [inv_mul_cancel₀ (norm_pos_iff.1 hc0)] at h
    exact (h.trans (by simp [scaleBy])).symm
  have hG₁ : ‖a‖ ≤ |C₁| * ‖euclideanFrame e r q a‖ :=
    (h₁ q hq a).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have hG₂ : ‖euclideanFrame e r q a‖ ≤ |C₂| * ‖a‖ :=
    ((euclideanFrame e r q).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (((h₂ q hq).1).trans (le_abs_self _)) (norm_nonneg _))
  rw [Real.norm_of_nonneg hs₀.le, Real.norm_of_nonneg hl.le, Real.coe_toNNReal _ (by positivity)]
  constructor
  · calc σ * ‖scaleBy c A a‖ ≤ σ * (‖c‖ * (1 + ‖A‖) * ‖a‖) := by
          gcongr
          exact norm_scaleBy_le c A a
      _ = σ * ‖c‖ * ((1 + ‖A‖) * ‖a‖) := by ring
      _ ≤ Cw * l⁻¹ * (M * (|C₁| * ‖euclideanFrame e r q a‖)) := by gcongr
      _ = Cw * M * |C₁| * (l⁻¹ * ‖euclideanFrame e r q a‖) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_left _ _
  · have h₃ : ‖a‖ ≤ ‖c‖⁻¹ * M * ‖scaleBy c A a‖ := by
      conv_lhs => rw [ha]
      refine (norm_scaleBy_le _ _ _).trans ?_
      rw [norm_inv]
      gcongr
    calc l⁻¹ * ‖euclideanFrame e r q a‖ ≤ l⁻¹ * (|C₂| * (‖c‖⁻¹ * M * ‖scaleBy c A a‖)) := by
          gcongr
          exact hG₂.trans (by gcongr)
      _ = l⁻¹ * ‖c‖⁻¹ * (|C₂| * M * ‖scaleBy c A a‖) := by ring
      _ ≤ Cw * σ * (|C₂| * M * ‖scaleBy c A a‖) := by gcongr
      _ = Cw * M * |C₂| * (σ * ‖scaleBy c A a‖) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _

end Published2.Links.HolomorphicPolygon

end
