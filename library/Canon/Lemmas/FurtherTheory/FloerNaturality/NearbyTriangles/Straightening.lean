/-
The tori of a multi-diagram are totally real for the structures of nearby surfaces.
-/
import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Setting
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRegular
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FurtherProofs.LightFloer.FloerApplications.Signs.Transport.TamedStraightening

/-!
# Straightening the tori for nearby surfaces

A path that is nearly symmetric through a diffeomorphism tames the form of the metric off the open
set `V`, and the tori of the circles miss `V`.  So they are totally real for it, although it is
not nearly symmetric for the data itself.

## Main results

* `FurtherTheory.FloerNaturality.IsNearlySymmetricThrough.exists_form`: a form at a point off `V`
  that tames the path and vanishes on the tori.
* `FurtherTheory.FloerNaturality.IsNearlySymmetricThrough.exists_straightening`: coordinates in
  which a torus is `ℝ^d`.
-/

open scoped Manifold ContDiff Topology
open Set Function FloerAnalysis HeegaardFloer HeegaardFloer.ClassMaslov SymmetricProductSpace

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace S' D.d}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- At a point off `V` a form tames the path and vanishes on the tangent vectors of the tori. -/
theorem IsNearlySymmetricThrough.exists_form
    (hJ : IsNearlySymmetricThrough φ Δ.nearDiagonal Δ.metric J)
    {q : SymmetricProductSpace D.Surface D.d} (hq : q ∉ Δ.nearDiagonal) :
    ∃ β : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin D.d → ℂ, v ≠ 0 → 0 < β v (GLUB.flatPath J s q v)) ∧
      ∀ i, q ∈ torus (range ∘ D.curve i) → ∀ v ∈ tangentVectors (torus (range ∘ D.curve i)) q,
        ∀ w ∈ tangentVectors (torus (range ∘ D.curve i)) q, β v w = 0 := by
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  have i₀ : Fin N := ⟨0, by have := D.two_le; omega⟩
  obtain ⟨⟨-, -, -, hdiag, -, -, hg⟩, hJ₀'⟩ := hJ₀ i₀ i₀
  obtain ⟨β, -, -, hβ⟩ := Orientation.exists_productForm hdiag hg hJ₀' hq
  refine ⟨β, fun s hs v hv => ?_, fun i hi v hv w hw => Orientation.isotropic_torus hg
    (D.isCurveFamily_curve i) (fun k => (TorusChart.circle_facts
      (D.curve_isSmoothEmbedding i k)).2.1) hi hβ hv hw⟩
  obtain ⟨p, rfl⟩ := mk_surjective q
  have hinj : Injective p := by
    by_contra h
    exact hq (hdiag ⟨p, h, rfl⟩)
  obtain ⟨a, rfl⟩ := (bijective_mfderiv_mk hinj).2 v
  obtain ⟨b, hb⟩ := (bijective_mfderiv_mk hinj).2
    (GLUB.flatPath J s (SymmetricProductSpace.mk p) (quotientDeriv SymmetricProductSpace.mk p a))
  have hb' : quotientDeriv SymmetricProductSpace.mk p b = GLUB.flatPath J s
    (SymmetricProductSpace.mk p) (quotientDeriv SymmetricProductSpace.mk p a) := hb
  have hpos := hJ.tames s hs p hq a b (fun h => hv (by rw [h]; exact map_zero _)) (by
    refine (ComplexStructurePath.mfderiv_mk_real p b).trans (hb.trans ?_)
    exact congrArg (GLUB.flatPath J s (SymmetricProductSpace.mk p))
      (ComplexStructurePath.mfderiv_mk_real p a).symm)
  refine lt_of_lt_of_eq hpos ?_
  rw [← hβ p rfl a b, hb']
  rfl

/-- **The tori are totally real for nearby surfaces.**  At every point of a torus there are
coordinates in which it is `ℝ^d`, uniformly totally real for a path that is nearly symmetric
through a diffeomorphism. -/
theorem IsNearlySymmetricThrough.exists_straightening
    (hJ : IsNearlySymmetricThrough φ Δ.nearDiagonal Δ.metric J) (i : Fin N)
    {q : SymmetricProductSpace D.Surface D.d} (hq : q ∈ torus (range ∘ D.curve i)) :
    ∃ G, TorusChart.IsStraightening J q (torus (range ∘ D.curve i)) (TorusChart.coordIm D.d) G := by
  have hqV : q ∉ Δ.nearDiagonal := fun h =>
    disjoint_left.1 (Δ.disjoint_closure i) (subset_closure h) hq
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨⟨-, -, -, -, -, -, hg⟩, hJ₀'⟩ := hJ₀ i i
  obtain ⟨G, hG⟩ := TorusChart.exists_torusStraightening (D.isCurveFamily_curve i)
    (fun k => (TorusChart.circle_facts (D.curve_isSmoothEmbedding i k)).2.1) hg hJ₀' hq hqV
  obtain ⟨β, hpos, hiso⟩ := hJ.exists_form Δ hqV
  exact FarFloer.Signs.exists_straightening_of_tamed' hG hJ.isAlmostComplexPath hpos (hiso i hq)

end FurtherTheory.FloerNaturality
