import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.ModuliSpace
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.TriangleCoordinate
import Canon.Lemmas.Links2.HolomorphicPolygon.Deformations
import Canon.Lemmas.Links2.HolomorphicPolygon.FieldCoordinates

/-!
# Solutions of the linearised equation along a triangle

In a chart family along a holomorphic triangle let the derivative of the equation in the sections be
onto `L^p`, or be so together with some classes that belong to vector fields along the triangle.
Then on the disk the linearised equation is solvable for every smooth right-hand side with compact
support, up to these fields, by an infinitesimal deformation of the triangle.

## Main results

* `Published2.Links.HolomorphicPolygon.triangleRep_spec`: the representative of a section.
* `Published2.Links.HolomorphicPolygon.exists_deformation_of_surjective`: the solutions.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate ENNReal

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

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p}
  {u : C(closedBall (0 : ℂ) 1, X)}

omit [Fact (1 ≤ p)] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The map of the representative of the section of a triangle is the triangle. -/
theorem map_triangleRep_section {f : ℝ × ℝ → Fin d → ℂ} (hf : IsTriangleSection Φ ρ f u) {q : ℝ × ℝ}
    (hq : q ∈ triangleStrip) :
    (triangleRep Φ K f).map q = diskExtension u (stripPoint q) := by
  rw [Orientation.stripPoint_eq_stripMap]
  exact (hf.2 q hq).symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The right-hand side on the strip is additive. -/
theorem stripSource_add {w : ℂ → X} (r : StripRep d X)
    (η θ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (w z)) (q : ℝ × ℝ) :
    stripSource r K (fun z => η z + θ z) q = stripSource r K η q + stripSource r K θ q := by
  by_cases hq : q ∈ openStrip
  · simp only [stripSource, indicator_of_mem hq]
    exact (congrArg _ ((congrArg _ (map_add (r.coframe q) _ _)).trans (map_add _ _ _))).trans
      (smul_add _ _ _)
  · simp [stripSource, hq]

variable (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hu : IsSmoothTriangle Tα Tβ Tγ K x y v u)
  (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u)
  (hf : Punctured.rep ξ₀ ∈ triangleSections d)

include hξ₀ hf in
omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A good section of a triangle is small. -/
theorem exists_norm_rep_le (hρ : 0 < ρ) : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ₀ q‖ ≤ r := by
  obtain ⟨⟨r, hr, hle⟩, -⟩ := hξ₀
  refine ⟨max r 0, max_lt hr hρ, fun q => ?_⟩
  by_cases hq : q ∈ triangleStrip
  · exact (hle q hq).trans (le_max_left _ _)
  · rw [hf.1.1 q hq, norm_zero]
    exact le_max_right _ _

include hS hp hp' hc hu hξ₀ hf

/-- The representative of the section of a holomorphic triangle. -/
theorem triangleRep_spec :
    IsOverTriangle (triangleRep Φ K (Punctured.rep ξ₀)) K
        (Quot.mk _ ⟨u, hu.1⟩ : TriangleClass Tα Tβ Tγ x y v) ∧
      IsTriangleLinearization (triangleRep Φ K (Punctured.rep ξ₀)) K ∧
      IsTriangleField (frameStructure (triangleRep Φ K (Punctured.rep ξ₀)) K)
        (triangleRep Φ K (Punctured.rep ξ₀)).potential := by
  obtain ⟨r, hr, hle⟩ := exists_norm_rep_le hξ₀ hf hc.radius_pos
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  obtain ⟨T₀, hab', hac', hbc'⟩ := hS.late
  exact ⟨isOverTriangle_of_section hS hp hp' hc hu.1 hξ₀ hf hr fun q _ => hle q,
    isTriangleLinearization_of_zero hc hS hp hp' hf ⟨r, hr, hle⟩
      (triangleEquation_eq_zero_of_solution hc hS.sq hu hξ₀),
    isTriangleField_triangleRep hc hab hab' hac' hbc' hS.almostComplex_ab hS.almostComplex_bc
      hS.almostComplex_ac hf hr fun q _ => hle q⟩

/-- **Where the linearised equation is onto, the equation on the disk is solvable.** -/
theorem exists_deformation_of_surjective
    (hF : (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀).IsFredholm) {E : Type*}
    {M : E → Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    {N : E → ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)}
    (hM : ∀ e, ∃ f : triangleTargetSubmodule d, M e = triangleTargetEmb hp' f ∧ ∀ q ∈ openStrip,
      (f : ℝ × ℝ → Fin d → ℂ) q = -stripSource (triangleRep Φ K (Punctured.rep ξ₀)) K (N e) q)
    (h : Function.Surjective fun z : E × Punctured.PuncturedSections d isSpaced_zero p =>
      M z.1 + fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀ z.2)
    {η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)}
    (hη : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun z => (⟨diskExtension u z, η z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1))
    (hηc : ∃ r < 1, ∀ z, r < ‖z‖ → η z = 0) :
    ∃ e, ∃ ξ ∈ deformations triangleVertices ![Tα, Tβ, Tγ] (diskExtension u),
      ∀ z ∈ ball (0 : ℂ) 1, linearization K (diskExtension u) ξ z = η z + N e z := by
  obtain ⟨hr, hlin, hfield⟩ := triangleRep_spec hS hp hp' hc hu hξ₀ hf
  have hreal := realises_triangleEquation hS hp hp' hc hf
    (exists_norm_rep_le hξ₀ hf hc.radius_pos) hF
  set r := triangleRep Φ K (Punctured.rep ξ₀)
  have hmap : ∀ q ∈ triangleStrip, r.map q = diskExtension u (stripPoint q) := fun q hq =>
    map_triangleRep_section hξ₀ hq
  obtain ⟨s, hs, hs0⟩ := hηc
  let g : triangleTargetSubmodule d := ⟨stripSource r K η,
    (stripSource_mem (isFramedOn_triangle hr) hmap hfield.contDiffOn_lead hη hs hs0).1⟩
  obtain ⟨⟨e, w⟩, hw⟩ := h (triangleTargetEmb hp' g)
  obtain ⟨f, hMf, hfv⟩ := hM e
  have hw' : fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀ w =
      (triangleRealisation hp hp').tgt (g - f) := by
    rw [map_sub, eq_sub_iff_add_eq']
    exact hMf ▸ hw
  obtain ⟨ζ, rfl⟩ := hreal.regular w _ hw'
  rw [hreal.comm] at hw'
  have hζ : triangleOperator r K ζ = stripSource r K η - f :=
    congrArg Subtype.val ((triangleRealisation hp hp').tgt_injective hw')
  refine ⟨e, frameField (diskExtension u) r ζ, frameField_mem_deformations hr hu.1 hmap ζ.2,
    fun z hz => ?_⟩
  obtain ⟨hq, hqz⟩ := exists_stripPoint_eq hz
  set q := equivRealProdCLM (stripInv z)
  have key := (triangleOperator_eq_stripSource_iff hr hlin (η := fun z => η z + N e z)
    (show u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K (Quot.mk _ ⟨u, hu.1⟩) from ⟨hu.1, rfl,
      hu.2.1.mono fun z hz => ⟨ball_subset_closedBall hz, fun h => by
        rcases h with rfl | rfl | rfl <;> simp at hz⟩, hu.2.2⟩) hmap hS.sq
    (ζ.2.1.2.1.mono FarFloer.Signs.openStrip_subset_triangleStrip)
    (fun q hq => frameField_stripPoint _ _ (FarFloer.Signs.openStrip_subset_triangleStrip hq)) hq).1
    (by rw [hζ, Pi.sub_apply, hfv q hq, sub_neg_eq_add, stripSource_add])
  rwa [hqz] at key

end Published2.Links.HolomorphicPolygon

end
