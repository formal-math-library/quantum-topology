import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Numbering
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Value

/-!
# The numbering on a trace

On the trace of a surgery along a framed circle of positive framing `a` the number of a structure,
read from the loops over the longitude and the cylinder between them, gives its square.  So the
structures over one structure of the incoming end are numbered with their restrictions and
degrees as soon as two of them differ by an even integer and are equal when their numbers are.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_traceNumbering`: the
  numbering. -/

open Set AlgebraicTopology FloerAnalysis SingularSimplex

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

open TraceSquare _root_.FloerTheory.NegativeDefinite.TraceSquare

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

/-- **The numbering on a trace.** -/
theorem exists_traceNumbering
    (hS : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {a : ℚ} (hapos : 0 < a)
    (ha : ∀ g : singularCochain ↥(sphereExterior Fs) ℚ 1,
      singularCoboundary ℚ ↥(sphereExterior Fs) ℚ 1 g = 0 →
        g (seg (longitudeLoop Fs) 0 1) = a * g (seg (meridianLoop Fs) 0 1))
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, W.outEnd (γ t) = c ((longitudeLoop Fs t : M.carrier), 1))
    {A : singularChain W.carrier 2} (hA : A ∈ singularChainsIn W.carrier (range c) 2)
    (hAb : singularChainBoundary W.carrier 2 A =
      Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
        Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (hdiff : ∀ s s' l l', RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s' t →
      HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A s l →
      HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A s' l' →
      ∃ d : ℤ, l' - l = 2 * d ∧ (d = 0 → s' = s))
    (hsome : ∃ (s : SpinCStructure W.orientation) (t' : _),
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t ∧
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t') :
    ∃ (T : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier) (R : ℤ → ℚ),
      (∀ C : ℚ, {k | C ≤ R k}.Finite) ∧
      (∀ (s : SpinCStructure W.orientation) t' q,
        RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
        RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' →
        IsChernSquare W.orientation s q → ∃ k, t' = T k ∧ (q + 1) / 4 = R k) ∧
      ∀ (I : Set ℤ) (l₀ : ℚ) (ε : ℤˣ) (s : ℤ → SpinCStructure W.orientation)
        (t' : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier), (0 : ℤ) ∈ I →
        (∀ i ∈ I, RestrictsTo M.orientation (fun x => W.inCollar (0, x)) (s i) t ∧
          RestrictsTo N.orientation (fun x => W.outCollar (0, x)) (s i) (t' i) ∧
          HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A (s i)
            (l₀ + 2 * ((ε : ℤ) * i : ℤ))) →
        ∃ k₀ : ℤ, ∀ i ∈ I, t' i = T (k₀ + ε * i) ∧
          turnDegree a (l₀ + 2 * ((ε : ℤ) * i : ℤ)) = R (k₀ + ε * i) ∧
          ∀ q, IsChernSquare W.orientation (s i) q → (q + 1) / 4 = R (k₀ + ε * i) :=
  exists_numbering hapos _ t (fun s _ => exists_hasTraceValue hM hN γ _ A s)
    (fun _ _ _ hl hq => hl.mul_chernSquare_eq hS hM hN ha hγ hA hAb hq) hdiff hsome

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
