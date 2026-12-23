/-
The reflected diagram capped by the diagonal piece represents the manifold.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Homology
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.Body
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Surface
import Canon.Lemmas.FloerTheory.DiagonalPiece.Loop

/-!
# The capped diagram of a nice representation

A nice representation of a parametrised manifold, reflected and capped by the diagonal piece, is a
nice bordered diagram of the same parametrised manifold, so the structure of the capped code is
`CFD` of the manifold.

## Main results

* `FloerTheory.BorderedUniqueness.isCFD_diagonal`: this structure is the invariant.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.PointedMatchedCircle HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] {φ : ℝ × ℝ → M}
  {H : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface} {m : ℕ} {p₀ : Fin m}
  {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4} {low₀ : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up₀ : Fin m → Fin (H.alphaCount + 1)} {P₀ : Finset (Fin m × ZMod 4)}

/-- **The structure of the capped code is `CFD` of the parametrised manifold.** -/
theorem isCFD_diagonal (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (h : IsNiceRepresentation φ H γ p₀ edge₀ low₀ up₀ P₀)
    {N' : TypeD (BorderedGenerators (DiagonalPiece.oldPoint p₀) (DiagonalPiece.low up₀)
      (DiagonalPiece.up low₀))}
    (hN' : N'.δ = typeDMatrix (DiagonalPiece.oldPoint p₀) (DiagonalPiece.edge p₀ edge₀)
      (DiagonalPiece.low up₀) (DiagonalPiece.up low₀) (DiagonalPiece.marked p₀ P₀))
    (hi' : ∀ x, N'.idem x = generatorIdem (DiagonalPiece.low up₀) x.1) :
    IsCFD ((𝓡∂ 3).boundary M) φ N' := by
  obtain ⟨o, hH⟩ := h.represents
  obtain ⟨pt₀, c, w₀, ρ, h₀, hρ, hend⟩ := h.code
  obtain ⟨e, Hα, Hβ, turn, Κ, push, a, b, l, hP, hp, hla, hlb, hll, hCU, hdiag⟩ :=
    exists_isBorderedDiagram_cap hφ hH
  obtain ⟨cT, cH, N, hK⟩ := exists_isCapping hφ hP hp ⟨hla, hlb, hll⟩ h.angle_eq
    (h₀.2.2.1 p₀).1 hρ hend
  have hγ : ∀ s, range (γ s) = range (H.arc s) := fun s => (h.loop s).2.1
  have hpc : H.puncture = pt₀ p₀ := (h.loop 0).2.2.1.symm.trans h₀.1.2.1.symm
  -- the regions of the nice code
  obtain ⟨m', p₀', edge', low', up', P', pt', c', w', h', hdisc, -⟩ := h.nice
  have hloop : IsLoopPair H γ := fun s => by
    obtain ⟨h1, h2, h3, ε, hε, h4⟩ := h.loop s
    refine ⟨h1, h2, h3, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact h4 t ht
  set K₀ : Set H.Surface := ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
    ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _))) with hK₀
  have hcurves : K₀ = H.alphaSet ∪ H.betaSet := Stabilised.curves_eq_of_isLoopPair hloop
  have hbase : region univ K₀ w' = region univ K₀ w₀ := by
    rw [hcurves]
    exact (Stabilised.baseRegion_eq_region hloop h').symm.trans
      (Stabilised.baseRegion_eq_region hloop h₀)
  have hregion : ∀ x ∉ K₀, w₀ ∉ region univ K₀ x →
      Nonempty (region univ K₀ x ≃ₜ ball (0 : ℂ) 1) ∧
        ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region univ K₀ x := fun x hx hw => by
    have hw0 : w₀ ∈ region univ K₀ w₀ := by
      obtain ⟨v, hv, -⟩ := Manifold3.exists_mem_sector_inter_ball 0 one_pos
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1
        ⟨_, h₀.2.2.2.2.2.2.1 ⟨v, hv, rfl⟩⟩)
    obtain ⟨hball, d', hd'⟩ := hdisc x ⟨mem_univ x, hx⟩ fun hw' => hw <| by
      rw [show region univ K₀ x = region univ K₀ w' from connectedComponentIn_eq hw', hbase]
      exact hw0
    exact ⟨hball, exists_cornerSet_subset_region h₀ h' hd'⟩
  have key := exists_cappedCode hK hγ h₀ hpc ⟨h.loopCode.edge_edge, h.loopCode.edge_ne⟩ hregion
  rw [← hCU] at key
  obtain ⟨pt, cc, hcode, htr0, htr, hnice⟩ := key
  refine ⟨hφ, H.alphaCount + 1, _, _, a, b, l, m + 8, _, _, _, _, _, N', hdiag ⟨htr0, htr⟩,
    ⟨m + 8, _, _, _, _, _, pt, cc, _, hcode, hnice, DiagonalPiece.hasSmallFaces h.loopCode⟩,
    ⟨pt, cc, _, hcode⟩, hi', hN', CurveExistence.isHomotopyEquivalent_refl N'⟩

end FloerTheory.BorderedUniqueness
