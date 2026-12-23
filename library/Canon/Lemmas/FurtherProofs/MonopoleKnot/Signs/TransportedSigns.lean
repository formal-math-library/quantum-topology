/-
Isomorphisms of spin-c structures carry coherent signs along.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CoherentSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TransportOperators

/-!
# Coherent signs for isomorphic spin-c structures

Two spin-c structures over four-manifolds with the same ends are isomorphic, and the isomorphism is
a gauge transformation on the ends which does not depend on the time.  Let signs of the linearised
monopole equations over both manifolds be coherent with the same signs over the cylinders over the
ends, which gauge transformations keep.  Then they correspond to each other up to one sign.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.exists_isMultiple`: **coherent signs
  correspond** to each other up to one sign for all limits.
-/

open scoped Manifold ContDiff
open Filter Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Transport

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I' M']
  [SigmaCompactSpace M'] [T2Space M'] {T' : MetricFrame I' M' 4} {S' : SpincBundle T'}
  {F : S'.Transport S} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : κ → SliceDatum} {ε : κ → ℝ}
  {W' : S'.Ends N ε} {W : S.Ends N ε} {η : ∀ k, (N k).Slice → Circle}
  {a : S.pairs.jets ≃L[ℝ] S'.pairs.jets}
  {b : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 T'.volume}
  {σ₀ : ∀ k, (N k).Label → (N k).Label →
    BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
  {χ χ' : (∀ k, (N k).Label) → ∀ k, (N k).Label → ℤ}
  {σ : (∀ k, (N k).Label) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
  {σ' : (∀ k, (N k).Label) → T'.Metric → BorderFunction S'.pairs.jets (Lp PairSpace 2 T'.volume)}

/-- **Coherent signs correspond** to each other up to one sign, which is the same for all limits. -/
theorem IsFlat.exists_isMultiple (h : F.IsFlat W' W η) (hN : ∀ k, (N k).IsRegular)
    (ha : ∀ J w, S'.pairs.IsJet (a J).1 (fun x => F.linear x (w (F.map x))) ↔ S.pairs.IsJet J.1 w)
    (hb : ∀ f, ∀ᵐ x ∂T'.volume, b f x = F.value x (f (F.map x)))
    (hσ : W.AreCoherent χ σ₀ σ) (hσ' : W'.AreCoherent χ' σ₀ σ')
    (hσ₀ : ∀ k s t, Orients ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t))
    (hs : ∀ k (g : (N k).turns) s t,
      IsMultiple 1 ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t)
        ((σ₀ k (g • s) (g • t)).carried ((N k).jetTurns g).symm ((N k).lpTurns g).symm))
    (hχ : ∀ x k t, χ x k t * χ x k t = 1)
    (hχ' : ∀ x k t, χ' (fun k => h.turn k • x k) k (h.turn k • t) = χ x k t)
    {G : T.Metric} (hG : G.toStretch = F.metric) :
    ∃ c, c * c = 1 ∧ ∀ x, IsMultiple c (W.operators x G) (σ x G)
      ((σ' (fun k => h.turn k • x k) 1).carried a.symm b.symm) := by
  have h1 := (W.hasEnds_isMoving hN).1 G
  exact h1.exists_isMultiple_carried (𝒟' := fun x => W'.operators x 1)
    (𝒟₀' := fun k s t => (N k).lines (ε k) (W.sign_mul_self k) s.term t.term)
    (σ' := fun x => σ' x 1)
    (σ₀' := σ₀) (χ' := χ') (g := fun k s => h.turn k • s) (hσ₀ := hσ₀) hχ
    (fun x => (hσ.orientsMoving x).orients G) (fun x k t => hσ.multiplies x k t G)
    (fun x => (hσ'.orientsMoving x).isOperatorClass 1) (fun x => (hσ'.orientsMoving x).orients 1)
    (fun x k t => hσ'.multiplies x k t 1) (h.eventually_isCarried ha hb)
    (fun x L hL => h.comp_comp_mem_operators ha hb hG hL)
    (fun k s t L hL => ((N k).isLineAction (ε k) (W.sign_mul_self k)
      SliceDatum.carriesTerm_smul).mem (h.turn k) hL)
    (fun k s t => hs k _ s t) hχ'

end FurtherProofs.MonopoleKnot.SpincBundle.Transport
