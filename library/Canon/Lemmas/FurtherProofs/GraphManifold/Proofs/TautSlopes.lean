/-
A taut foliation of a graph manifold gives slopes that fit together.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.PeriodicHomology
import Canon.Lemmas.FurtherProofs.GraphManifold.AlternatingFibre
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeGroup
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeLeafSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.DevelopmentLift
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafAction
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafSpaceOrder
import Canon.Lemmas.FurtherProofs.GraphManifold.NullLoops
import Canon.Lemmas.FurtherProofs.GraphManifold.TautReturn
import Canon.Lemmas.FurtherProofs.GraphManifold.TorusLeaf
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorsionFree

/-!
# Slopes of a taut foliation

Let a closed, orientable, irreducible three-manifold with finite first homology be glued from solid
tori, pairs of pants times a circle and their quotients along a tree.  If it has a co-orientable taut
foliation, then its fundamental group acts on the leaves of the universal cover, which form an
oriented simply connected one-manifold.  Each torus of the tree has a slope in this action, and the
slopes fit together.

## Main results

* `ClosedCode.Realises.hasSlopes`
-/

open Function Topology.Pseudogroup Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

/-- **A taut foliation gives slopes that fit together** on the tori of a graph manifold. -/
theorem ClosedCode.Realises.hasSlopes {c : ClosedCode} {Y : Type u} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (h : c.Realises Y) (hc : c.IsReduced)
    (hor : Manifold.IsOrientableB (𝓡 3) Y) (hirr : IsIrreducible Y) (x : Y)
    [Finite (Abelianization (FundamentalGroup Y x))] {F : CodimensionFoliation 3 1 Y}
    (hco : IsCoorientable F) (hF : IsTopologicallyTaut F) : c.HasSlopes := by
  obtain ⟨S, hSF, hSx, hSp⟩ := hco
  have hS : IsCoorientation F S := ⟨hSF, hSx, hSp⟩
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable Y
  have hlog := FloerAnalysis.Diag.isNull_of_finite_abelianization x
  have hV := nullLoopsClosed_of_isTopologicallyTaut hS hF hlog
  have h₂ (a : Y) (d : Path a a) (hd : IsLeafMap F d) (h : d.Homotopic (.refl a)) :=
    isLeafHomotopic_refl_of_homotopic hS hV hd h
  obtain ⟨_, hlt, _⟩ := LeafSpace.exists_isLeafOrder hS
    (fun t d ht hd => ht.not_homotopic hS hV hd) x
  obtain ⟨ρ, hρ⟩ := LeafSpace.exists_hom_orderIso hlt
  have hup (l : LeafSpace F x) : ∃ g, l < ρ g l := by
    obtain ⟨g, hg⟩ := LeafSpace.exists_isBelow_smul hS hF l
    exact ⟨g, (hlt _ _).2 (hρ g l ▸ hg)⟩
  have : Nonempty (LeafSpace F x) := ⟨LeafSpace.mk F (.refl x)⟩
  have : Infinite (FundamentalGroup Y x) := not_finite_iff_infinite.1 fun _ => by
    obtain ⟨g, hg⟩ := hup (LeafSpace.mk F (.refl x))
    have h := LeafOrder.pow_le_pow hg.le (Nat.one_le_iff_ne_zero.2 (orderOf_pos g).ne')
    rw [pow_one, ← map_pow, pow_orderOf_eq_one, map_one] at h
    exact hg.not_ge h
  obtain ⟨E, _, _, ℓ, _, _, _, _, _, _, hℓ⟩ := LeafSpace.exists_isLeafAction hS hF hlog h₂ hlt hρ
  exact (h.isGroup x).hasSlopes_of_isLeafOrder hc hup
    (fun f hf l => by simpa only [hρ] using LeafSpace.exists_smul_ne hS hF hlog h₂ hf l)
    (fun g n hn hg => Geometrisation.eq_one_of_isOfFinOrder hor hirr
      (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, hg⟩))
    fun A t p hp ht ha i hi j hj => by
      have := hp.eq_two_of_alternates hℓ ht ha (i := i) (by simpa [solidSlots] using hi) j hj
      simpa [solidSlots] using this

end FurtherProofs.GraphManifold
