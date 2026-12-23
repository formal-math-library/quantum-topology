import Canon.Lemmas.FloerApplications.Based.CONT.DiagramPushforward
import Canon.Lemmas.FloerApplications.Based.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.CONT.Family.DomainTransport
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DiffeoMultiplicity

/-!
# A diagram and its image under a diffeomorphism, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Family.Matching`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.SymFamily

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram

open _root_.FarFloer.Based

open FurtherProofs.DInvariant

open FloerAnalysis

variable (D : BasedDiagram) {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)

omit [RiemannSurface T] [Nonempty T] in
/-- The torus of some circles goes into the torus of their images. -/
theorem mapsTo_push (c : Fin D.d → Circle → D.Surface) :
    MapsTo (symmetricHomeomorph h) (torus (range ∘ c)) (torus (range ∘ fun i => h ∘ c i)) :=
  mapsTo_symmetricMap h fun k => (range_comp h (c k)).symm.subset

omit [RiemannSurface T] [Nonempty T] in
/-- The torus of the images comes from the torus of the circles. -/
theorem mapsTo_push_symm (c : Fin D.d → Circle → D.Surface) :
    MapsTo (symmetricHomeomorph h).symm (torus (range ∘ fun i => h ∘ c i)) (torus (range ∘ c)) := by
  refine mapsTo_symmetricMap h.symm fun k => ?_
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  exact ⟨s, (h.symm_apply_apply _).symm⟩

variable (hh : IsOrientationPreservingOn h univ)

/-- The bijection of the generators. -/
def pushGenerator : D.Generator ≃ (D.pushforward h hh).Generator :=
  (symmetricHomeomorph h).toEquiv.subtypeEquiv fun x =>
    ⟨fun hx => ⟨D.mapsTo_push h D.lower hx.1, D.mapsTo_push h D.upper hx.2⟩, fun hx =>
      ⟨(symmetricHomeomorph h).symm_apply_apply x ▸ D.mapsTo_push_symm h D.lower hx.1,
        (symmetricHomeomorph h).symm_apply_apply x ▸ D.mapsTo_push_symm h D.upper hx.2⟩⟩

/-- The bijection of the classes of discs: the class of the image disc. -/
def pushClass (x y : SymmetricProductSpace D.Surface D.d) :
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y ≃
      WhitneyClass (torus (range ∘ (D.pushforward h hh).lower))
        (torus (range ∘ (D.pushforward h hh).upper)) (symmetricHomeomorph (d := D.d) h x)
          (symmetricHomeomorph (d := D.d) h y) :=
  PlaneModel.whitneyClassEquiv (symmetricHomeomorph h) (D.mapsTo_push h D.lower)
    (D.mapsTo_push h D.upper) (D.mapsTo_push_symm h D.lower)
    (D.mapsTo_push_symm h D.upper) rfl rfl

/-- Multiplicities are kept. -/
theorem isClassMultiplicity_pushClass_iff (x y : SymmetricProductSpace D.Surface D.d)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y)
    (p : D.Surface) (n : ℤ) :
    IsClassMultiplicity (range ∘ (D.pushforward h hh).lower) (range ∘ (D.pushforward h hh).upper)
        (h p) (D.pushClass h hh x y φ) n ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n :=
  isClassMultiplicity_whitneyClassEquiv_iff h hh (D.mapsTo_push h D.lower)
    (D.mapsTo_push h D.upper) (D.mapsTo_push_symm h D.lower) (D.mapsTo_push_symm h D.upper)
    rfl rfl p φ n

/-- The index formula gives the image class the index of the class. -/
theorem maslovIndex_pushClass_eq (x y : D.Generator)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ μ' : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ (D.pushforward h hh).lower)
      (range ∘ (D.pushforward h hh).upper) (D.pushClass h hh x.1 y.1 φ) μ') :
    μ' = μ := by
  set E := D.pushforward h hh
  set g : D.Surface ≃ₜ T := h.toHomeomorph
  obtain ⟨f, hf⟩ := exists_isDomain (D.pushClass h hh x.1 y.1 φ)
  have hEl : range ∘ E.lower = fun k => g '' (range ∘ D.lower) k :=
    funext fun k => range_comp h (D.lower k)
  have hEu : range ∘ E.upper = fun k => g '' (range ∘ D.upper) k :=
    funext fun k => range_comp h (D.upper k)
  have hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (f ∘ h) := fun p hp n =>
    (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ p n).symm.trans
      (hf (h p) (by rw [hEl, hEu, offCurves_image]; exact mem_image_of_mem g hp) n)
  have hc : ∀ c : Fin E.d → Circle → E.Surface, IsCurveFamily c → ∀ k,
      IsClosed ((range ∘ c) k) := fun c hc k => (isCompact_range (hc.continuous k)).isClosed
  have hreg := fun R (hR : R ∈ regions (range ∘ E.lower) (range ∘ E.upper)) s
    (hs : s ∈ R) => hf.eqOn_region (hc _ E.isCurveFamily_lower) (hc _ E.isCurveFamily_upper) hR hs
  have hcomp := fun p (hp : p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper)) s
    (hs : s ∈ connectedComponentIn (offCurves (range ∘ E.lower) (range ∘ E.upper)) p) =>
    hf.eq_of_mem_connectedComponentIn (hc _ E.isCurveFamily_lower) (hc _ E.isCurveFamily_upper)
      hp hs
  have h1 : (μ' : ℚ) = eulerMeasure (range ∘ E.lower) (range ∘ E.upper) f +
      pointMeasure (range ∘ E.lower) (range ∘ E.upper) f (SymmetricProductSpace.map g x.1) +
      pointMeasure (range ∘ E.lower) (range ∘ E.upper) f (SymmetricProductSpace.map g y.1) :=
    E.maslovIndex_eq_measures (D.pushGenerator h hh x) (D.pushGenerator h hh y) hμ' hf
  have h2 := D.maslovIndex_eq_measures x y hμ hf'
  rw [hEl, hEu] at hreg hcomp h1
  have h3 : (μ' : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) (f ∘ g) +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) (f ∘ g) x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) (f ∘ g) y.1 := by
    rw [← eulerMeasure_image hreg, ← pointMeasure_image hcomp x.1, ← pointMeasure_image hcomp y.1]
    exact h1
  exact_mod_cast h3.trans h2.symm

/-- **Maslov indices are kept.** -/
theorem isMaslovIndex_pushClass_iff (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ) :
    IsMaslovIndex (range ∘ (D.pushforward h hh).lower) (range ∘ (D.pushforward h hh).upper)
        (D.pushClass h hh x.1 y.1 φ) μ ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ := by
  set E := D.pushforward h hh
  obtain ⟨μ₀, hμ₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  obtain ⟨μ₁, hμ₁, hu⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex E.isCurveFamily_lower
    E.isCurveFamily_upper E.crosses (D.pushClass h hh x.1 y.1 φ)
  refine ⟨fun hμ => ?_, fun hμ => ?_⟩
  · rwa [D.maslovIndex_pushClass_eq h hh x y hμ₀ hμ]
  · rwa [← D.maslovIndex_pushClass_eq h hh x y hμ hμ₁]

end FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram
