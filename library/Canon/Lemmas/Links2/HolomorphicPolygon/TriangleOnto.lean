import Canon.Lemmas.Links2.HolomorphicPolygon.ClosedRange
import Canon.Lemmas.Links2.HolomorphicPolygon.DeformationCoordinates
import Canon.Lemmas.Links2.HolomorphicPolygon.TriangleSolutions

/-!
# Solvability on the disk makes the equation of a triangle onto

Let the linearised equation of a holomorphic triangle be solvable on the disk for every smooth
right-hand side with compact support, by an infinitesimal deformation of the triangle, or be
so up to some vector fields along the triangle.  Then in a chart family the derivative of the
equation in the sections, together with the classes of these fields, is onto `L^p`: this is the
converse of `exists_deformation_of_surjective`.

## Main results

* `Published2.Links.HolomorphicPolygon.exists_field_of_testField`: right-hand sides on the disk.
* `Published2.Links.HolomorphicPolygon.surjective_of_exists_deformation`: the equation is onto.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate ENNReal

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter MeasureTheory
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (scaleBy triangleStrip triangleSections triangleOperator
  frameStructure)
open FarFloer.Signs

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon Published2.WhitneyPolygon

/-- The open disk lies in the closed disk without the vertices of the triangle. -/
theorem ball_subset_puncturedTriangle : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
  ⟨ball_subset_closedBall hz, by rintro (rfl | rfl | rfl) <;> simp at hz⟩

section Fields

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- Scaling in the frame. -/
theorem frame_scaleBy (hr : IsFramedOn r triangleStrip) {q : ℝ × ℝ} (hq : q ∈ triangleStrip) (c : ℂ)
    (w : Fin d → ℂ) : r.frame q (scaleBy c (frameStructure r K q) w) =
      scaleBy c (K (stripPoint q) (r.map q)) (r.frame q w) := by
  have h : ∀ w : Fin d → ℂ, r.frame q (r.coframe q w) = w := hr.frame_coframe hq
  set A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := K (stripPoint q) (r.map q)
  show r.frame q (c.re • w + c.im • r.coframe q (A (r.frame q w))) =
    c.re • r.frame q w + c.im • A (r.frame q w)
  rw [map_add, map_smul, map_smul, h]

/-- **Test fields.**  A smooth map with compact support in the open strip is, in the frame and up to
the factor of the coordinates, a smooth vector field with compact support in the open disk. -/
theorem exists_field_of_testField (hr : IsFramedOn r triangleStrip)
    (hmap : ∀ q ∈ triangleStrip, r.map q = diskExtension u (stripPoint q))
    (hA : ContDiffOn ℝ ∞ (frameStructure r K) triangleStrip)
    (hsq : ∀ q ∈ triangleStrip, ∀ w, frameStructure r K q (frameStructure r K q w) = -w)
    {g : ℝ × ℝ → Fin d → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ openStrip) :
    ∃ η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun z => (⟨diskExtension u z, η z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1) ∧
      (∃ R < 1, ∀ z, R < ‖z‖ → η z = 0) ∧
      ∀ q ∈ openStrip, scaleBy (conj (stripRate q))
        (K (stripPoint q) (diskExtension u (stripPoint q))) (η (stripPoint q)) =
          r.frame q (g q) := by
  set c : ℝ × ℝ → ℂ := fun q => conj (stripRate q)
  have hc0 : ∀ q ∈ openStrip, c q ≠ 0 := fun q hq => (map_ne_zero _).2 (stripRate_ne_zero hq)
  -- the map in the frame
  set ζ : ℝ × ℝ → Fin d → ℂ := fun q => scaleBy (c q)⁻¹ (frameStructure r K q) (g q)
  have hζ0 : ∀ q ∉ tsupport g, ζ q = 0 := fun q hq => by
    simp only [ζ, image_eq_zero_of_notMem_tsupport hq, map_zero]
  have hζ : ContDiff ℝ ∞ ζ := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : q ∈ tsupport g
    · have hqo := hgs hq
      have hrate := (Complex.conjCLE.contDiff.contDiffAt.comp q
        (contDiffAt_stripRate hqo)).inv (hc0 q hqo)
      refine ContDiffAt.clm_apply (ContDiffAt.add ?_ ?_) hg.contDiffAt
      · exact (Complex.reCLM.contDiff.contDiffAt.comp q hrate).smul contDiffAt_const
      · exact (Complex.imCLM.contDiff.contDiffAt.comp q hrate).smul
          ((hA.mono FarFloer.Signs.openStrip_subset_triangleStrip).contDiffAt
            (isOpen_openStrip.mem_nhds hqo))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hq] with y hy using hζ0 y hy
  -- the field, zero outside the disk
  obtain ⟨η, hη, hη0⟩ : ∃ η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z),
      (∀ z ∈ ball (0 : ℂ) 1, η z = frameField (diskExtension u) r ζ z) ∧
        ∀ z ∉ ball (0 : ℂ) 1, η z = 0 := by
    classical
    exact ⟨fun z => if z ∈ ball (0 : ℂ) 1 then frameField (diskExtension u) r ζ z else 0,
      fun z hz => if_pos hz, fun z hz => if_neg hz⟩
  refine ⟨η, ((contMDiffOn_frameField hr hmap hζ.contDiffOn).mono ?_).congr fun z hz =>
    Bundle.TotalSpace.ext rfl (heq_of_eq (hη z hz)), ?_, fun q hq => ?_⟩
  · rw [WhitneyPolygon.range_triangleVertices]
    exact ball_subset_puncturedTriangle
  · have hC : IsCompact (stripPoint '' tsupport g) := hgc.image_of_continuousOn
      (continuousOn_stripPoint_triangle.1.mono
        (hgs.trans FarFloer.Signs.openStrip_subset_triangleStrip))
    obtain ⟨R, hR, hCR⟩ := exists_lt_subset_ball hC.isClosed
      (image_subset_iff.2 fun q hq => stripPoint_mem_ball (hgs hq))
    refine ⟨R, hR, fun z hz => ?_⟩
    by_cases hzb : z ∈ ball (0 : ℂ) 1
    · have h0 : ζ (equivRealProdCLM (stripInv z)) = 0 := hζ0 _ fun h => by
        have := mem_ball_zero_iff.1 (hCR ⟨_, h, (exists_stripPoint_eq hzb).2⟩)
        linarith
      refine (hη z hzb).trans ?_
      show r.frame _ (ζ (equivRealProdCLM (stripInv z))) = 0
      rw [h0, map_zero]
    · exact hη0 z hzb
  · have hqt := FarFloer.Signs.openStrip_subset_triangleStrip hq
    have h1 := frameField_stripPoint (r := r) (diskExtension u) ζ hqt
    have h2 := frame_scaleBy (K := K) hr hqt (c q) (ζ q)
    rw [hmap q hqt] at h2
    have h3 := DFunLike.congr_fun (scaleBy_mul_scaleBy (A := frameStructure r K q)
      (ContinuousLinearMap.ext (hsq q hqt)) (c q) (c q)⁻¹) (g q)
    rw [mul_inv_cancel₀ (hc0 q hq)] at h3
    refine (congrArg _ ((hη _ (stripPoint_mem_ball hq)).trans h1)).trans
      (h2.symm.trans (congrArg _ (h3.trans ?_)))
    simp [scaleBy]

end Fields

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p} {u : C(closedBall (0 : ℂ) 1, X)}

/-- The derivative of the equation in the sections is `∂η/∂s + A ∂η/∂t + B η`, in scaled
derivatives, for the coefficient fields of the representative. -/
theorem fderiv_triangleEquation_ae (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ₀ q‖ ≤ r) (hf : Punctured.rep ξ₀ ∈ triangleSections d)
    (η : Punctured.PuncturedSections d isSpaced_zero p) :
    ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ), fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀ η q =
      ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).2.1 +
        frameStructure (triangleRep Φ K (Punctured.rep ξ₀)) K q
          ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).2.2 +
        Punctured.scale ({0} : Finset ℝ) q • (triangleRep Φ K (Punctured.rep ξ₀)).potential q
          ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).1 := by
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  have hsm : ContDiffOn ℝ 1 (Punctured.rep ξ₀) openStrip :=
    (hf.1.2.1.mono FarFloer.Signs.openStrip_subset_triangleStrip).of_le (by exact_mod_cast le_top)
  have hζ : (fun q => ((ξ₀ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).2.2)
      =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun q => Punctured.scale ({0} : Finset ℝ) q •
        fderiv ℝ (Punctured.rep ξ₀) q (0, 1) :=
    (Punctured.jet_ae_eq_fderiv ξ₀ hsm).mono fun q hq => by simp [hq]
  rw [(contDiffAt_triangleEquation hS hp hp' hc hξ).2]
  filter_upwards [Punctured.fderiv_puncturedMap_slice_ae hp hp' hab
    (show ((0 : EuclideanSpace ℝ (Fin 0)), ξ₀) ∈ Punctured.puncturedDomain univ ρ from
      ⟨mem_univ _, hξ⟩) hζ η, ae_mem_openStrip] with q hq hqo
  rw [hq, frameStructure_triangleRep, potential_triangleRep]
  simp only [Punctured.linLead, Punctured.linZero, Transverse.chartPotential, triangleLead,
    triangleZero, trianglePoint, ← Orientation.stripPoint_eq_stripMap,
    fderivWithin_of_mem_nhds (strip_mem_nhds hqo), map_smul, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_add]

/-- **Where the equation on the disk is solvable, the linearised equation is onto.**  The classes
`M e` are those of the vector fields `N e` along the triangle. -/
theorem surjective_of_exists_deformation (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hu : IsSmoothTriangle Tα Tβ Tγ K x y v u) (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u)
    (hf : Punctured.rep ξ₀ ∈ triangleSections d)
    (hF : (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀).IsFredholm)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    {N : E → ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)}
    (hM : ∀ e, M e =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun q => -(Punctured.scale {0} q •
      (triangleRep Φ K (Punctured.rep ξ₀)).coframe q (scaleBy (conj (stripRate q))
        (K (stripPoint q) (diskExtension u (stripPoint q))) (N e (stripPoint q)))))
    (h : ∀ η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun z => (⟨diskExtension u z, η z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1) →
      (∃ r < 1, ∀ z, r < ‖z‖ → η z = 0) →
      ∃ e, ∃ ξ ∈ deformations triangleVertices ![Tα, Tβ, Tγ] (diskExtension u),
        ∀ z ∈ ball (0 : ℂ) 1, linearization K (diskExtension u) ξ z - N e z = η z) :
    Function.Surjective fun z : E × Punctured.PuncturedSections d isSpaced_zero p =>
      M z.1 + fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀ z.2 := by
  obtain ⟨hr, hlin, hfld⟩ := triangleRep_spec hS hp hp' hc hu hξ₀ hf
  have hfr := isFramedOn_triangle hr
  have hmap : ∀ q ∈ triangleStrip, (triangleRep Φ K (Punctured.rep ξ₀)).map q =
      diskExtension u (stripPoint q) := fun q hq => map_triangleRep_section hξ₀ hq
  have hmod : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K
      (Quot.mk _ ⟨u, hu.1⟩ : TriangleClass Tα Tβ Tγ x y v) :=
    ⟨hu.1, rfl, hu.2.1.mono ball_subset_puncturedTriangle, hu.2.2⟩
  set r := triangleRep Φ K (Punctured.rep ξ₀)
  refine surjective_of_testFields hp' hF
    (fderiv_triangleEquation_ae hS hp hp' hc (exists_norm_rep_le hξ₀ hf hc.radius_pos) hf)
    (m := fun e q => -(r.coframe q (scaleBy (conj (stripRate q))
      (K (stripPoint q) (diskExtension u (stripPoint q))) (N e (stripPoint q)))))
    (fun e => (hM e).mono fun q hq => hq.trans (smul_neg _ _).symm) fun g hgc hgs hgo => ?_
  obtain ⟨η, hη, hη0, hηg⟩ := exists_field_of_testField hfr hmap hfld.contDiffOn_lead hfld.sq
    hgs hgc hgo
  obtain ⟨e, ξ, hξ, heq⟩ := h η hη hη0
  obtain ⟨K', k, hK', hk, hdec⟩ := exists_hasPuncturedDecay hr hu.1 hmap hξ
  refine ⟨e, fieldCoordinates r ξ, K', k, hK', hk, hdec, fun q hq => ?_⟩
  have hqt := FarFloer.Signs.openStrip_subset_triangleStrip hq
  have h1 := frame_triangleOperator hr hlin hmod hmap hS.sq
    ((contDiffOn_fieldCoordinates hfr hmap hξ.1.1).mono
      FarFloer.Signs.openStrip_subset_triangleStrip)
    (fun q hq => frame_fieldCoordinates hfr ξ (FarFloer.Signs.openStrip_subset_triangleStrip hq)) hq
  rw [triangleOperator, if_pos hqt, map_smul] at h1
  have h2 := smul_right_injective _ (triangleWeight_pos hqt.2).ne' h1
  set A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    scaleBy (conj (stripRate q)) (K (stripPoint q) (diskExtension u (stripPoint q)))
  have h3 : A (linearization K (diskExtension u) ξ (stripPoint q)) =
      r.frame q (g q) + A (N e (stripPoint q)) := by
    refine (congrArg A (sub_eq_iff_eq_add.1 (heq _ (stripPoint_mem_ball hq)))).trans ?_
    exact (map_add A _ _).trans (congrArg (· + A (N e (stripPoint q))) (hηg q hq))
  have h4 := congrArg (r.coframe q) (h2.trans h3)
  rw [hfr.coframe_frame hqt, map_add, hfr.coframe_frame hqt,
    fderivWithin_of_mem_nhds (strip_mem_nhds hq)] at h4
  rw [h4, add_neg_cancel_right]

end Published2.Links.HolomorphicPolygon
