/-
Comparable triangle domains of a triangle step are equal.
-/
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.AntichainEnds
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.Admissible
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.OutputPair
import Canon.Lemmas.FloerTheory.TriangleEdges.StepTriple
import Canon.Lemmas.FloerAnalysis.Naturality.StepPairings
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints

/-!
# Antichains of domains of a triangle step

In a triangle step with circles, two triangle classes of one index between generators of the
structure `s` of the two diagrams and a torsion generator of the equivalent pair, with one
multiplicity at the basepoint or for a flavour with a negative level, have one domain when their
domains are comparable (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Lemma 8.11 and the proof of Theorem 9.5).

## Main results

* `FloerTheory.TriangleEdges.eq_of_le_upper`, `FloerTheory.TriangleEdges.eq_of_le_lower`: the domains.
* `FurtherTheory.TriangleEdges.hasTriangleAntichain_upper`,
  `FurtherTheory.TriangleEdges.hasTriangleAntichain_lower`: the antichains.
-/

open scoped Manifold ContDiff
open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.HS

noncomputable section

namespace FurtherTheory.TriangleEdges

open FloerTheory FloerTheory.TriangleEdges
variable {X : BasedThreeManifold} {fl : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D : AnalyticDiagram X.orientation}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
  {D' : AnalyticDiagram X.orientation}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}

/-- The circles of the three families of triangle data are smooth in the angle. -/
theorem contMDiff_angle (τ : TripleData D) (hd : 0 < D.genus + 1 - 1) (i : Fin 3)
    (k : Fin (D.genus + 1 - 1)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => (triple τ hd).curve i k (Circle.exp θ) := by
  have := SmoothEmbedding.isManifold_real D.Surface
  exact (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    (ι := (id : D.Surface → D.Surface)) Topology.IsEmbedding.id contMDiff_id
    (fun x => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl)
    ((triple τ hd).curve_isSmoothEmbedding i k)).1

/-- **Comparable domains of a change of the upper circles are equal.** -/
theorem eq_of_le_upper (σ : UpperTriangleStep fl s D J D' J') (hd : 0 < D.genus + 1 - 1)
    (x : D.spinGenerators s) {θ : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third))}
    (hθ : IsTorsionGenerator (range ∘ D.upper) (range ∘ σ.third) D.basepoint θ)
    {v : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ σ.third))} {y : D'.spinGenerators s}
    (hvy : Carries σ.surfaceEquiv v.1 y.1.1)
    {ψ ψ₀ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (torus (range ∘ σ.third)) x.1.1 θ.1 v.1}
    {μ : ℤ} (hμ : IsTriangleIndex (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third) ψ μ)
    (hμ₀ : IsTriangleIndex (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third) ψ₀ μ)
    {f f₀ : D.Surface → ℤ} (hf : IsTriangleMultiplicities D.lower D.upper σ.third ψ f)
    (hf₀ : IsTriangleMultiplicities D.lower D.upper σ.third ψ₀ f₀)
    (hlev : f D.basepoint = f₀ D.basepoint ∨ (-1 : ℤ) ∈ fl.levels)
    (hle : ∀ w ∉ circleSet D.lower ∪ circleSet D.upper ∪ circleSet σ.third, f w ≤ f₀ w) :
    ∀ w ∉ circleSet D.lower ∪ circleSet D.upper ∪ circleSet σ.third, f w = f₀ w := by
  let T := triple σ.toTripleData hd
  have hC := D.isDiagram.complexStructure
  have hemb := fun i k => (T.curve_isSmoothEmbedding i k).isEmbedding
  exact eq_of_le_upper_pair D.isDiagram.isPointed
    (isPointedHeegaardDiagram_carried (A := D.lower) (B := σ.third) (hemb 0) (hemb 2)
      (T.curve_disjoint 0) (T.curve_disjoint 2) σ.inclusion_eq.1 σ.inclusion_eq.2 σ.bodies_eq
      σ.lower_eq σ.upper_eq)
    X.orientation hC.contMDiff hC.isEmbedding hC.injective_mfderiv hC.range_eq (by omega)
    (T.isCurveFamily_curve 0) (T.isCurveFamily_curve 1) (T.isCurveFamily_curve 2)
    (T.transverse 0 1 (by decide)) (T.transverse 1 2 (by decide)) (T.transverse 0 2 (by decide))
    (contMDiff_angle σ.toTripleData hd 0) (contMDiff_angle σ.toTripleData hd 1)
    (contMDiff_angle σ.toTripleData hd 2) (hemb 1) (hemb 2)
    σ.isEquivalent σ.isAdmissibleForPairings x.1.2 x.2 hθ v.2
    (exists_isGeneratorSpinClass_carried (T.curve_disjoint 0) (T.curve_disjoint 2)
      σ.inclusion_eq.1 σ.inclusion_eq.2 σ.bodies_eq σ.lower_eq σ.upper_eq y.2 hvy)
    hμ hμ₀ hf hf₀ hlev hle

/-- **Comparable domains of a change of the lower circles are equal.** -/
theorem eq_of_le_lower (σ : LowerTriangleStep fl s D J D' J') (hd : 0 < D.genus + 1 - 1)
    (x : D.spinGenerators s) {θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.lower))}
    (hθ : IsTorsionGenerator (range ∘ σ.third) (range ∘ D.lower) D.basepoint θ)
    {v : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.upper))} {y : D'.spinGenerators s}
    (hvy : Carries σ.surfaceEquiv v.1 y.1.1)
    {ψ ψ₀ : TriangleClass (torus (range ∘ σ.third)) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) θ.1 x.1.1 v.1}
    {μ : ℤ} (hμ : IsTriangleIndex (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper) ψ μ)
    (hμ₀ : IsTriangleIndex (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper) ψ₀ μ)
    {f f₀ : D.Surface → ℤ} (hf : IsTriangleMultiplicities σ.third D.lower D.upper ψ f)
    (hf₀ : IsTriangleMultiplicities σ.third D.lower D.upper ψ₀ f₀)
    (hlev : f D.basepoint = f₀ D.basepoint ∨ (-1 : ℤ) ∈ fl.levels)
    (hle : ∀ w ∉ circleSet σ.third ∪ circleSet D.lower ∪ circleSet D.upper, f w ≤ f₀ w) :
    ∀ w ∉ circleSet σ.third ∪ circleSet D.lower ∪ circleSet D.upper, f w = f₀ w := by
  let T := triple σ.toTripleData hd
  have hC := D.isDiagram.complexStructure
  have hemb := fun i k => (T.curve_isSmoothEmbedding i k).isEmbedding
  exact eq_of_le_lower_pair D.isDiagram.isPointed
    (isPointedHeegaardDiagram_carried (A := σ.third) (B := D.upper) (hemb 2) (hemb 1)
      (T.curve_disjoint 2) (T.curve_disjoint 1) σ.inclusion_eq.1 σ.inclusion_eq.2 σ.bodies_eq
      σ.lower_eq σ.upper_eq)
    X.orientation hC.contMDiff hC.isEmbedding hC.injective_mfderiv hC.range_eq (by omega)
    (T.isCurveFamily_curve 2) (T.isCurveFamily_curve 0) (T.isCurveFamily_curve 1)
    (T.transverse 2 0 (by decide)) (T.transverse 0 1 (by decide)) (T.transverse 2 1 (by decide))
    (contMDiff_angle σ.toTripleData hd 2) (contMDiff_angle σ.toTripleData hd 0)
    (contMDiff_angle σ.toTripleData hd 1) (hemb 2) (hemb 0)
    σ.isEquivalent σ.isAdmissibleForPairings hθ x.1.2 x.2 v.2
    (exists_isGeneratorSpinClass_carried (T.curve_disjoint 2) (T.curve_disjoint 1)
      σ.inclusion_eq.1 σ.inclusion_eq.2 σ.bodies_eq σ.lower_eq σ.upper_eq y.2 hvy)
    hμ hμ₀ hf hf₀ hlev hle

/-- **The antichain of a change of the upper circles.** -/
theorem hasTriangleAntichain_upper (σ : UpperTriangleStep fl s D J D' J')
    (hd : 0 < D.genus + 1 - 1) (x : D.spinGenerators s)
    {θ : (triple σ.toTripleData hd).Generator 1 2}
    (hθ : IsTorsionGenerator (range ∘ D.upper) (range ∘ σ.third) D.basepoint θ)
    {v : (triple σ.toTripleData hd).Generator 0 2} {y : D'.spinGenerators s}
    (hvy : Carries σ.surfaceEquiv v.1 y.1.1) :
    TriangleLevels.HasTriangleAntichain ∅
      (x.1 : (triple σ.toTripleData hd).Generator 0 1) θ v := by
  intro ψ ψ' μ hμ hμ' hbase hle
  obtain ⟨f, hf⟩ := exists_isTriangleMultiplicities (a := D.lower) (b := D.upper)
    (c := σ.third) ψ
  obtain ⟨f', hf'⟩ := exists_isTriangleMultiplicities (a := D.lower) (b := D.upper)
    (c := σ.third) ψ'
  have hset : ∀ {q : D.Surface}, (q ∉ ⋃ a, familySet (triple σ.toTripleData hd).curve a) ↔
      q ∉ circleSet D.lower ∪ circleSet D.upper ∪ circleSet σ.third := by
    intro q
    simp [familySet, circleSet, Fin.forall_fin_succ]
    tauto
  have hmul : ∀ {q : D.Surface}, (q ∉ circleSet D.lower ∪ circleSet D.upper ∪ circleSet σ.third) →
      IsTriangleMultiplicity q ψ (f q) ∧ IsTriangleMultiplicity q ψ' (f' q) ∧
      (∀ k, IsTriangleMultiplicity q ψ' k → k = f' q) ∧
      ∀ k, IsTriangleMultiplicity q ψ k → k = f q := fun {q} hq => by
    obtain ⟨h₁, h₂, h₃⟩ := notMem_range_of_notMem hq
    exact ⟨hf q h₁ h₂ h₃, hf' q h₁ h₂ h₃,
      fun k hk => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ ψ').unique hk (hf' q h₁ h₂ h₃),
      fun k hk => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ ψ).unique hk (hf q h₁ h₂ h₃)⟩
  have hz := hset.1 ((triple σ.toTripleData hd).w_notMem_familySet 0)
  have heq := eq_of_le_upper σ hd x hθ hvy hμ hμ' hf hf'
    (Or.inl ((hmul hz).2.2.1 _ (hbase 0 _ (hmul hz).1)))
    fun q hq => hle q (hset.2 hq) (by simp) _ _ (hmul hq).1 (hmul hq).2.1
  intro q hq k hk
  rw [(hmul (hset.1 hq)).2.2.2 k hk, heq q (hset.1 hq)]
  exact (hmul (hset.1 hq)).2.1

/-- **The antichain of a change of the lower circles.** -/
theorem hasTriangleAntichain_lower (σ : LowerTriangleStep fl s D J D' J')
    (hd : 0 < D.genus + 1 - 1) (x : D.spinGenerators s)
    {θ : (triple σ.toTripleData hd).Generator 2 0}
    (hθ : IsTorsionGenerator (range ∘ σ.third) (range ∘ D.lower) D.basepoint θ)
    {v : (triple σ.toTripleData hd).Generator 2 1} {y : D'.spinGenerators s}
    (hvy : Carries σ.surfaceEquiv v.1 y.1.1) :
    TriangleLevels.HasTriangleAntichain (i := (2 : Fin 3)) (j := 0) (l := 1) ∅ θ
      (x.1 : (triple σ.toTripleData hd).Generator 0 1) v := by
  intro ψ ψ' μ hμ hμ' hbase hle
  obtain ⟨f, hf⟩ := exists_isTriangleMultiplicities (a := σ.third) (b := D.lower)
    (c := D.upper) ψ
  obtain ⟨f', hf'⟩ := exists_isTriangleMultiplicities (a := σ.third) (b := D.lower)
    (c := D.upper) ψ'
  have hset : ∀ {q : D.Surface}, (q ∉ ⋃ a, familySet (triple σ.toTripleData hd).curve a) ↔
      q ∉ circleSet σ.third ∪ circleSet D.lower ∪ circleSet D.upper := by
    intro q
    simp [familySet, circleSet, Fin.forall_fin_succ]
    tauto
  have hmul : ∀ {q : D.Surface}, (q ∉ circleSet σ.third ∪ circleSet D.lower ∪ circleSet D.upper) →
      IsTriangleMultiplicity q ψ (f q) ∧ IsTriangleMultiplicity q ψ' (f' q) ∧
      (∀ k, IsTriangleMultiplicity q ψ' k → k = f' q) ∧
      ∀ k, IsTriangleMultiplicity q ψ k → k = f q := fun {q} hq => by
    obtain ⟨h₁, h₂, h₃⟩ := notMem_range_of_notMem hq
    exact ⟨hf q h₁ h₂ h₃, hf' q h₁ h₂ h₃,
      fun k hk => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ ψ').unique hk (hf' q h₁ h₂ h₃),
      fun k hk => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ ψ).unique hk (hf q h₁ h₂ h₃)⟩
  have hz := hset.1 ((triple σ.toTripleData hd).w_notMem_familySet 0)
  have heq := eq_of_le_lower σ hd x hθ hvy hμ hμ' hf hf'
    (Or.inl ((hmul hz).2.2.1 _ (hbase 0 _ (hmul hz).1)))
    fun q hq => hle q (hset.2 hq) (by simp) _ _ (hmul hq).1 (hmul hq).2.1
  intro q hq k hk
  rw [(hmul (hset.1 hq)).2.2.2 k hk, heq q (hset.1 hq)]
  exact (hmul (hset.1 hq)).2.1

end FurtherTheory.TriangleEdges
end
