/-
A bound on the domains of low index, and the same bound on the models of a stabilisation.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelGradings

/-!
# Domains of low index

Discs of index at most one between the generators of a structure have bounded domains when the
diagram is strongly admissible for the structure.  The domain of a class of the model of a
stabilisation is that of a class of the diagram with a constant added, and the constant adds to the
index, so the bound is stated for domains with a constant added and serves all models at once.

## Main definitions

* `FurtherTheory.FloerNaturality.IsModelDomain D c f g`: the function `g` on the model continues the
  function `f` on the surface.
* `FurtherTheory.FloerNaturality.HasLowDomainBound D G N`: such a bound for the generators of `G`.
* `FurtherTheory.FloerNaturality.HasShiftedDomainOrder D G`: larger domains have larger index.

## Main results

* `FurtherTheory.FloerNaturality.exists_class_add`: the classes of the models.
* `FurtherTheory.FloerNaturality.HasLowDomainBound.model`: the domains of the models.
-/

open Set Metric SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab

/-- Off the circles the function `g` on the model has the values of `f` on the old surface and its
value at the centre on the torus. -/
structure IsModelDomain (D : PointedDiagram) (c : BoundaryCoordinates D.Surface 1)
    (f : D.Surface → ℤ) (g : ModelSurface c → ℤ) : Prop where
  /-- On the old surface. -/
  old : ∀ p ∈ (oldMap c).source, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
    g (oldMap c p) = f p
  /-- On the torus. -/
  new : ∀ t ∈ (newMap c).source, t ∉ range torusLower ∪ range torusUpper →
    g (newMap c t) = f (c.point 0)

/-- Between generators of `G`, a domain with the constant `e` added that is nowhere negative is at
most `N`, when the index of its class with what `e` adds to it is at most one. -/
def HasLowDomainBound (D : PointedDiagram) (G : Set D.Generator) (N : ℕ) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G,
    ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ) (μ e : ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → μ + 2 * e * D.k ≤ 1 →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q + e) →
        ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q + e ≤ (N : ℤ)

/-- Between generators of `G`, two domains with constants added are equal when one is nowhere more
than the other and its index, with what the constants add, is not smaller. -/
def HasShiftedDomainOrder (D : PointedDiagram) (G : Set D.Generator) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G,
    ∀ (φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f f' : D.Surface → ℤ) (μ μ' e e' : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ' →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f' →
      μ' + 2 * e' * D.k ≤ μ + 2 * e * D.k →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q + e ≤ f' q + e') →
        ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q + e = f' q + e'

variable {D : PointedDiagram} {G : Set D.Generator} {N : ℕ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- **A class of the model is one of the diagram with a constant added**, and the constant adds to
the index. -/
theorem exists_class_add {x y : D.Generator}
    {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1}
    {g : (modelDiagram D c hc hdis).Surface → ℤ} {ν : ℤ}
    (hν : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ ν)
    (hg : IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ g) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ) (μ m : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧ ν = μ + 2 * m * D.k ∧
      IsModelDomain D c (fun p => f p + m) g := by
  obtain ⟨φ, f, m, hf, hold, hnew⟩ := exists_class_of_model (x := x) (y := y) hg
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  obtain ⟨ψ', g', hg', hold', hnew'⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
  obtain ⟨ν', hν', -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (modelDiagram D c hc hdis).isCurveFamily_lower (modelDiagram D c hc hdis).isCurveFamily_upper
    (modelDiagram D c hc hdis).crosses ψ'
  have h₁ : ν' = μ := maslovIndex_model_eq x y φ ψ' f g' μ ν' hold' hnew' hf hg' hμ hν'
  have h₂ : ν = ν' + 2 * m * D.k :=
    (modelDiagram D c hc hdis).isMaslovIndex_eq_add (μ := ν') (μ' := ν) hν' hν hg' hg
      (eqOn_model_of_translate hold' hnew' hold hnew)
  exact ⟨φ, f, μ, m, hf, hμ, h₁ ▸ h₂, hold, hnew⟩

include hc hdis

/-- The coordinate disc is off the circles. -/
theorem mem_offCurves_of_mem_coord {p : D.Surface} (hp : p ∈ (c.coord 0).source) :
    p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
  fun h => (circles_subset (hc := hc) (hdis := hdis) h).2 hp

/-- A function on the model has at every point off the circles a value of the function that it
continues. -/
theorem exists_old_eq {q : ModelSurface c}
    (hq : q ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper)) :
    ∃ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ f g, IsModelDomain D c f g → g q = f p := by
  rcases mem_oldMap_target_or c q with h | h
  · have hpq : oldMap c ((oldMap c).symm q) = q := (oldMap c).right_inv h
    have hpc : (oldMap c).symm q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
      by_cases hc' : (oldMap c).symm q ∈ (c.coord 0).source
      · exact mem_offCurves_of_mem_coord (hc := hc) (hdis := hdis) hc'
      · exact (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis)
          (mem_oldPiece_source c hc hc')).1 (hpq.symm ▸ hq)
    exact ⟨_, hpc, fun f g hfg => by rw [← hfg.old _ ((oldMap c).map_target h) hpc, hpq]⟩
  · have htq : newMap c ((newMap c).symm q) = q := (newMap c).right_inv h
    have htc : (newMap c).symm q ∉ range torusLower ∪ range torusUpper := fun h' => by
      have h2 : q ∈ modelOff D c := hq
      rw [modelOff_eq] at h2
      exact h2 (Or.inr ⟨_, h', htq⟩)
    exact ⟨_, mem_offCurves_of_mem_coord (hc := hc) (hdis := hdis) (c.point_mem 0),
      fun f g hfg => by rw [← hfg.new _ ((newMap c).map_target h) htc, htq]⟩

/-- A function that is constant on the regions has at every point off the circles a value of the
functions on the model that continue it. -/
theorem exists_model_eq {p : D.Surface} (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ q ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper), ∀ f g, IsModelDomain D c f g →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
        ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p,
          f q = f p) → g q = f p := by
  obtain ⟨hp₀, hp₀c⟩ := neckPoint_mem (c := c) (hc := hc)
  by_cases h : p ∈ (c.coord 0).source
  · have hoff := mem_offCurves_of_mem_coord (hc := hc) (hdis := hdis) hp₀c
    refine ⟨_, (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hp₀).2 hoff,
      fun f g hfg hreg => ?_⟩
    rw [eq_point_of_mem_coord (hc := hc) (hdis := hdis) hreg h,
      ← eq_point_of_mem_coord (hc := hc) (hdis := hdis) hreg hp₀c]
    exact hfg.old _ (oldPiece_source_subset c hp₀) hoff
  · have hs := mem_oldPiece_source c hc h
    exact ⟨_, (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hs).2 hp, fun f g hfg _ =>
      hfg.old p (oldPiece_source_subset c hs) hp⟩

/-- **The domains of the models.**  A domain of index at most one of a model that is nowhere
negative is at most `N`, and it has one value on the old points of the region of a basepoint. -/
theorem HasLowDomainBound.model (h : HasLowDomainBound D G N) {x y : D.Generator} (hx : x ∈ G)
    (hy : y ∈ G) {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1}
    {g : (modelDiagram D c hc hdis).Surface → ℤ} {ν : ℤ}
    (hν : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ ν) (hν1 : ν ≤ 1)
    (hg : IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ g)
    (hg0 : ∀ q ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper), 0 ≤ g q) :
    (∀ q ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper), g q ≤ (N : ℤ)) ∧
      ∀ i, ∀ p ∈ (oldMap c).source,
        p ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i) →
        g (oldMap c p) = g (oldMap c (D.w i)) := by
  obtain ⟨φ, f, μ, m, hf, hμ, h₂, hfg⟩ := exists_class_add (x := x) (y := y) hν hg
  obtain ⟨-, -, hw⟩ := notMem_coord_source D c hdis
  have hreg : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p,
        f q + m = f p + m := fun p hp q hq => congrArg (· + m) (hf.eq_of_mem_connectedComponentIn
    (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hp hq)
  have hbound : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p + m ≤ (N : ℤ) :=
    h x hx y hy φ f μ m hμ hf (by linarith) fun p hp => by
      obtain ⟨q, hq, he⟩ := exists_model_eq (hc := hc) (hdis := hdis) hp
      exact (hg0 q hq).trans_eq (he _ g hfg hreg)
  refine ⟨fun q hq => ?_, fun i p hp hpi => ?_⟩
  · obtain ⟨p, hp, he⟩ := exists_old_eq (hc := hc) (hdis := hdis) hq
    exact (he _ g hfg).trans_le (hbound p hp)
  · rw [hfg.old p hp (connectedComponentIn_subset _ _ hpi), hreg _ (D.w_notMem i) p hpi,
      hfg.old _ (oldPiece_source_subset c (mem_oldPiece_source c hc (hw i))) (D.w_notMem i)]

end FurtherTheory.FloerNaturality

end
