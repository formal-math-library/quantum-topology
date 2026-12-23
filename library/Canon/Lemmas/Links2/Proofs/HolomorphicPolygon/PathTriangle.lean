/-
Regular pairs of a time and a triangle of a path of almost complex structures, in the proofs.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.DiagramSpace
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyDiagram
import Canon.Lemmas.Links2.HolomorphicPolygon.TriangleOnto
import Canon.Lemmas.Links2.HolomorphicPolygon.TriangleSolutions
import Canon.Lemmas.Links2.Proofs.HolomorphicPolygon.TimeDerivative

/-!
# Regular triangles of a path

Let the almost complex structures over the triangle depend on a time.  In the proofs a pair of a
time and a holomorphic triangle is regular when, in a chart family along the triangle, the
derivative of the equation in the time and the section together is onto between Sobolev spaces.
Officially it is regular in the family when the linearised equation on the disk is solvable for
every smooth right-hand side with compact support, up to the derivative in the time.

## Main results

* `Published2.Links.HolomorphicPolygon.surjective_fderiv_iff_isRegularInFamily`: the two agree in a
  chart family, for structures that do not depend on the time near the vertices.
* `Published2.Links.HolomorphicPolygon.isRegularPathTriangle_iff`: they agree for the perturbed
  paths of a multi-diagram.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate ENNReal

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter MeasureTheory
open FarFloer.ContactIndependence (scaleBy triangleStrip triangleSections)
open FarFloer.Signs

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon Published2.WhitneyPolygon

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {F : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {τ : ℝ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R R' : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- The derivative of a map on a product with the line is the sum of its parts. -/
theorem fderiv_prod_apply {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {G : ℝ × E → L} {a : ℝ} {e : E}
    (h : DifferentiableAt ℝ G (a, e)) (z : ℝ × E) :
    fderiv ℝ G (a, e) z = z.1 • fderiv ℝ G (a, e) (1, 0) + fderiv ℝ (fun η => G (a, η)) e z.2 := by
  rw [← fderiv_comp_inr_eq_slice h, ContinuousLinearMap.comp_apply, ← map_smul, ← map_add]
  congr 1
  simp

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The derivative of the equation of a path is the sum of its parts in the time and the section. -/
theorem fderiv_puncturedMap_apply (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : Punctured.IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set ℝ) ρ R'
      (triangleLead Φ F) (triangleZero Φ F))
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ₀ q‖ ≤ r)
    (z : ℝ × Punctured.PuncturedSections d isSpaced_zero p) :
    fderiv ℝ (Punctured.puncturedMap (triangleLead Φ F) (triangleZero Φ F)) (τ, ξ₀) z =
      z.1 • fderiv ℝ (Punctured.puncturedMap (triangleLead Φ F) (triangleZero Φ F)) (τ, ξ₀) (1, 0) +
        fderiv ℝ (triangleEquation (p := p) Φ (F τ)) ξ₀ z.2 := by
  have hd : DifferentiableAt ℝ (Punctured.puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ F) (triangleZero Φ F)) (τ, ξ₀) :=
    ((Punctured.contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
        (show (τ, ξ₀) ∈ Punctured.puncturedDomain univ ρ from
          ⟨mem_univ _, hξ⟩))).differentiableAt (by simp)
  have e : triangleEquation (p := p) Φ (F τ) = fun η => Punctured.puncturedMap (triangleLead Φ F)
      (triangleZero Φ F) (τ, η) := funext fun η => puncturedMap_const Φ F τ 0 η
  rw [e, fderiv_prod_apply hd z]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The right-hand side on the strip of a multiple. -/
theorem stripSource_smul {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {w : ℂ → X} (r : StripRep d X)
    (e : ℝ) (η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (w z)) (q : ℝ × ℝ) :
    stripSource r K (fun z => e • η z) q = e • stripSource r K η q := by
  by_cases hq : q ∈ openStrip
  · simp only [stripSource, indicator_of_mem hq]
    exact (congrArg _ ((congrArg _ (map_smul (r.coframe q) _ _)).trans (map_smul _ _ _))).trans
      (smul_comm _ _ _)
  · simp [stripSource, hq]

/-- The class of a good right-hand side that comes from a vector field on the disk. -/
theorem triangleTargetEmb_ae_of_eq_stripSource {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {w : ℂ → X} {r : StripRep d X} (hp' : p ≠ ⊤) (hr : IsFramedOn r triangleStrip)
    (hmap : ∀ q ∈ triangleStrip, r.map q = w (stripPoint q))
    {N : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (w z)} {g : triangleTargetSubmodule d}
    (hg : ∀ q ∈ openStrip, (g : ℝ × ℝ → Fin d → ℂ) q = -stripSource r K N q) :
    triangleTargetEmb (p := p) hp' g =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun q =>
      -(Punctured.scale {0} q • r.coframe q (scaleBy (conj (stripRate q))
        (K (stripPoint q) (w (stripPoint q))) (N (stripPoint q)))) := by
  filter_upwards [triangleTargetEmb_ae_eq hp' g, ae_mem_openStrip] with q h₁ hq
  have hqt := FarFloer.Signs.openStrip_subset_triangleStrip hq
  rw [h₁, hg q hq, smul_neg, ← hr.coframe_frame hqt (stripSource r K N q),
    frame_stripSource hr hmap hq, map_smul, smul_smul, scaleRatio,
    div_mul_cancel₀ _ (triangleWeight_pos hqt.2).ne']

/-- **One triangle of a path.**  In a chart family along a holomorphic triangle of the structures at
the time `τ` the derivative of the equation in the time and the section is onto exactly when the
triangle is regular in the family. -/
theorem surjective_fderiv_iff_isRegularInFamily
    (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac (F τ)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hab : Punctured.IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set ℝ) ρ R'
      (triangleLead Φ F) (triangleZero Φ F))
    (hsq : ∀ t, ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, F t z q (F t z q w) = -w) {T : ℝ}
    (hT : ∀ t, ∀ q ∈ triangleStrip, (trianglePoint q ∈ incomingEnd T ∨
      Complex.I * trianglePoint q ∈ incomingEnd T ∨ trianglePoint q ∈ outgoingEnd T) →
        F t (trianglePoint q) = F τ (trianglePoint q))
    (hu : IsSmoothTriangle Tα Tβ Tγ (F τ) x y v u)
    (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u) (hf : Punctured.rep ξ₀ ∈ triangleSections d)
    (hF : (fderiv ℝ (triangleEquation (p := p) Φ (F τ)) ξ₀).IsFredholm) :
    Function.Surjective
        (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ F) (triangleZero Φ F)) (τ, ξ₀)) ↔
      IsRegularInFamily F (fun _ => triangleVertices) ![Tα, Tβ, Tγ] ![x, y] v τ u := by
  have hu' := hu.2.1.mono ball_subset_puncturedTriangle
  have hbd := exists_norm_rep_le hξ₀ hf hc.radius_pos
  have hsum := fderiv_puncturedMap_apply (τ := τ) hp hp' hab hbd
  obtain ⟨hr, -, -⟩ := triangleRep_spec hS hp hp' hc hu hξ₀ hf
  obtain ⟨f, hM, hfr⟩ := exists_triangleTargetEmb_time hp hp' hc hab hξ₀ hf hu' hu.2.2 hsq hT
  set N : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z) := timeField F τ (diskExtension u)
  have hder (e : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      HasDerivAt (fun t : ℝ => (show Fin d → ℂ from F (τ + t • e) z (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I)))
        (e • -(show Fin d → ℂ from N z)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => τ + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add τ
    exact HasDerivAt.scomp (0 : ℝ) (by simpa using hasDerivAt_timeField hc hab hξ₀ hz) hline
  have hsrc₁ (q : ℝ × ℝ) (hq : q ∈ openStrip) : (f : ℝ × ℝ → Fin d → ℂ) q =
      -stripSource (triangleRep Φ (F τ) (Punctured.rep ξ₀)) (F τ) N q := by
    have hqt := FarFloer.Signs.openStrip_subset_triangleStrip hq
    have hframed := isFramedOn_triangle hr
    have h := frame_stripSource (K := F τ) (η := N) hframed
      (fun q hq => map_triangleRep_section hξ₀ hq) hq
    rw [← hframed.coframe_frame hqt ((f : ℝ × ℝ → Fin d → ℂ) q), hfr q hq, map_neg,
      ← hframed.coframe_frame hqt (stripSource _ _ N q), h]
  have hsrc (e : ℝ) : ∃ g : triangleTargetSubmodule d,
      ContinuousLinearMap.toSpanSingleton ℝ (triangleTargetEmb (p := p) hp' f) e =
        triangleTargetEmb hp' g ∧ ∀ q ∈ openStrip, (g : ℝ × ℝ → Fin d → ℂ) q =
          -stripSource (triangleRep Φ (F τ) (Punctured.rep ξ₀)) (F τ) (fun z => e • N z) q := by
    refine ⟨e • f, by rw [ContinuousLinearMap.toSpanSingleton_apply, map_smul], fun q hq => ?_⟩
    rw [stripSource_smul, ← smul_neg, ← hsrc₁ q hq]
    rfl
  constructor
  · intro h
    refine ⟨(WhitneyPolygon.isSmoothTriangle_iff _ _ _ _ _ _ _ _ (hsq τ)).1 hu, fun η hη hηc => ?_⟩
    obtain ⟨e, ξ, hξ, hsol⟩ := exists_deformation_of_surjective hS hp hp' hc hu hξ₀ hf hF hsrc
      (fun g => (h g).imp fun z hz => by rw [← hz, hsum, ← hM]; rfl) hη hηc
    refine ⟨e, 0, fun j => hasDerivAt_const _ _, ξ, hξ.1, fun j => ?_, fun z hz => ?_⟩
    · simpa only [Pi.zero_apply, zero_smul, add_zero] using hξ.2 j
    · refine (hder e hz).congr_deriv ?_
      rw [hsol z hz, smul_neg]
      exact (sub_add_cancel_left _ _).symm
  · rintro ⟨-, h⟩ g
    have hs := surjective_of_exists_deformation hS hp hp' hc hu hξ₀ hf hF (fun e => by
      obtain ⟨g, hg, hgq⟩ := hsrc e
      rw [hg]
      exact triangleTargetEmb_ae_of_eq_stripSource hp' (isFramedOn_triangle hr)
        (fun q hq => map_triangleRep_section hξ₀ hq) hgq) fun η hη hηc => by
      obtain ⟨a, w, hw, ξ, hξ, hv, hsol⟩ := h η hη hηc
      obtain rfl : w = 0 := funext fun j => (hw j).unique (hasDerivAt_const _ _)
      simp only [Pi.zero_apply, zero_smul, add_zero] at hv
      refine ⟨a, ξ, ⟨hξ, hv⟩, fun z hz => ?_⟩
      rw [sub_eq_add_neg, ← smul_neg]
      exact (congrArg _ ((hder a hz).unique (hsol z hz))).trans (add_sub_cancel _ _)
    obtain ⟨z, hz⟩ := hs g
    exact ⟨z, by rw [hsum, ← hM]; exact hz⟩

section Diagram

open TriangleHomotopy

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ} {m : ℕ} {J : ℝ → FamilySpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℂ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  (H : IsPerturbation (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac T J Y δ h O) (θ : ℕ → Fin m → ℝ) (τ : ℝ)

include hij hjl hil hab hbc hac hp hp' H

/-- **Regular pairs of a time and a triangle.**  For every perturbed path of structures of a
multi-diagram, every time `τ` and every holomorphic triangle at this time, the pair is regular in
the proofs exactly when the triangle is officially regular in the family, at the parameter `τ`. -/
theorem isRegularPathTriangle_iff {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {k : D.TriClass x y v} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (member J Y h θ τ) k) :
    IsRegularPathTriangle p (member J Y h θ) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 τ u ↔
      IsRegularInFamily (member J Y h θ) (fun _ => triangleVertices)
        ![torus (range ∘ D.curve i), torus (range ∘ D.curve j), torus (range ∘ D.curve l)]
        ![x.1, y.1] v.1 τ u := by
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hfam := H.isTriangleFamily_member θ τ
  have hS := isTriangleSetting_family Δ hij hjl hab hbc hac hfam he (x := x) (y := y) (v := v)
  have hsm := Δ.isSmoothTriangle_of_mem (J := ⟨_, hfam⟩) hij hjl hil hab hbc hac hu
  have hcoef := Δ.hasTriangleCoefficients hij hjl Jab Jbc Jac T
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ :=
    Δ.hasTriangleCharts hij hjl hil hab hbc hac hp' T ⟨_, hfam⟩ x.1 y.1 v.1 u hsm
  have hf := rep_mem_triangleSections_of_moduli Δ hij hjl hil hab hbc hac hfam hu hc hξ
  have hbd := exists_norm_rep_le hξ hf hc.radius_pos
  have hF : (fderiv ℝ (triangleEquation (p := p) Φ (member J Y h θ τ)) ξ).IsFredholm := by
    rw [(contDiffAt_triangleEquation hS hp hp' hc hbd).2]
    exact Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T ⟨_, hfam⟩ x.1 y.1 v.1 u hsm
      Φ Ψ V W ρ R hc ξ hξ
  obtain ⟨R', hab'⟩ := H.exists_isPuncturedCoeff_member θ hcoef hc
  refine Iff.trans ⟨fun hreg => ?_, fun hs => ?_⟩
    (surjective_fderiv_iff_isRegularInFamily hS hp hp' hc hab'
      (fun t z hz => (isTriangleSetting_family Δ hij hjl hab hbc hac (H.isTriangleFamily_member θ t)
        he (x := x) (y := y) (v := v)).sq z (ball_subset_puncturedTriangle hz))
      (fun t q hq hqe => H.member_eq_of_ends θ t τ hq hqe) hsm hξ hf hF)
  · exact (hreg.surjective hp hp'
      (fun _ _ _ _ _ _ hc => H.exists_isPuncturedCoeff_member θ hcoef hc)
      (hsm.2.1.mono ball_subset_puncturedTriangle) hc hξ).2
  · exact ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ,
      (puncturedMap_const Φ (member J Y h θ) τ (0 : EuclideanSpace ℝ (Fin 0)) ξ).symm.trans
        (triangleEquation_eq_zero_of_solution hc hS.sq hsm hξ), hs⟩

end Diagram

end Published2.Links.HolomorphicPolygon
