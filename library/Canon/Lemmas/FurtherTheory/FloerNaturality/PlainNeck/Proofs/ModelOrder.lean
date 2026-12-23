/-
On the models of a stabilisation larger domains have larger index.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.DomainOrder
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.LowDomains

/-!
# The domain order of the models

The classes of the model of a stabilisation are those of the diagram with constants added.  So when
on the diagram larger domains have larger index, with constants added, the same holds on all models.

## Main results

* `FurtherTheory.FloerNaturality.HasShiftedDomainOrder.model`: the order on the models.
-/

open Set Metric SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab

variable {D : PointedDiagram} {G : Set D.Generator}

/-- Without constants this is the domain order. -/
theorem HasShiftedDomainOrder.hasDomainOrder (h : HasShiftedDomainOrder D G) :
    HasDomainOrder D G :=
  fun x hx y hy φ φ' f f' μ μ' hμ hμ' hf hf' hle hff q hq => by
    simpa using h x hx y hy φ φ' f f' μ μ' 0 0 hμ hμ' hf hf' (by simpa using hle)
      (by simpa using hff) q hq

/-- **The models have a domain order** between the generators that come from `G`. -/
theorem HasShiftedDomainOrder.model (h : HasShiftedDomainOrder D G)
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)} :
    HasDomainOrder (modelDiagram D c hc hdis) (modelGenerator hc hdis '' G) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ψ ψ' g g' ν ν' hν hν' hg hg' hle hgg
  obtain ⟨φ, f, μ, m, hf, hμ, rfl, hfg⟩ := exists_class_add (x := x) (y := y) hν hg
  obtain ⟨φ', f', μ', m', hf', hμ', rfl, hfg'⟩ := exists_class_add (x := x) (y := y) hν' hg'
  have hreg : ∀ {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
      {f : D.Surface → ℤ} {m : ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
        ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p,
          f q + m = f p + m := fun {_ _ m} hf p hp q hq => congrArg (· + m)
    (hf.eq_of_mem_connectedComponentIn (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) hp hq)
  intro q hq
  obtain ⟨p, hp, he⟩ := exists_old_eq (hc := hc) (hdis := hdis) hq
  rw [he _ g hfg, he _ g' hfg']
  refine h x hx y hy φ φ' f f' μ μ' m m' hμ hμ' hf hf' hle (fun p hp => ?_) p hp
  obtain ⟨q, hq, he⟩ := exists_model_eq (hc := hc) (hdis := hdis) hp
  rw [← he _ g hfg (hreg hf), ← he _ g' hfg' (hreg hf')]
  exact hgg q hq

end FurtherTheory.FloerNaturality

end
