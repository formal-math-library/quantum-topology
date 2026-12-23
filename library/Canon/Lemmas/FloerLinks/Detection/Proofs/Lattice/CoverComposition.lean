/-
From pairings and forests of pushes to covering paths of sampled chains.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.Pairing
import Canon.Lemmas.FloerLinks.Detection.Forest.RefinedPatch
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Covering
import Canon.Lemmas.FloerLinks.Detection.Refinement.Count
import Canon.Lemmas.FloerLinks.Detection.Refinement.Sampled
import Canon.Lemmas.FloerLinks.Detection.Tongue.ForestPresentation
import Canon.Lemmas.FloerLinks.Detection.Tongue.RefineClass

/-!
# Covering paths from paired chains

A paired chain is a sampled chain in the class of the link whose vertices off the curve are
paired.  Granted that sampled chains give paired chains and that a paired chain has, in some odd
refinement, a forest of pushes over all vertices off the curve after which the dual arrows have no
cycle, sampled chains have covering paths.

## Main definitions

* `FloerLinks.Lattice.HasPairedChain`, `FloerLinks.Lattice.PairingsExist`
* `FloerLinks.Lattice.PairedForests`

## Main results

* `FloerLinks.Detection.HasCurveClass.refined`: refinement keeps the class.
* `FloerLinks.Lattice.sampledChainsCover_of_pairings`
-/

noncomputable section

open Grid.Cubical Relation
open scoped Manifold
open FloerLinks.Detection

namespace FloerLinks.Detection

/-- **The refined curve is in the class of the curve.** -/
theorem HasCurveClass.refined {l k : ℕ} {S : Finset Vertex} {next : Equiv.Perm Vertex}
    {L : Knot.Link 𝓘(ℝ, PolyLink.R3) PolyLink.R3 l} (hc : HasCurveClass S next L)
    (h : IsCurve S next) (hk : 0 < k) :
    HasCurveClass (refinedCurve k S next) (refinedNext k h) L :=
  hc.refine hk (fun _ => mem_refinedCurve) fun _ ha _ hj => refinedNext_edgePoint h ha hj

end FloerLinks.Detection

namespace FloerLinks.Lattice

open Classical in
/-- A sampled chain in the class of the link with its vertices off the curve paired and `c` the
count of its first level. -/
def HasPairedChain {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (c : ℚ) :
    Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (lo hi : Vertex) (sq : ι → Square) (a : TongueState ι),
    HasCurveClass a.S a.next L ∧ IsSampledChain lo hi a.S a.next sq a.τ a.lev ∧ a.S.Nonempty ∧
      Nonempty (VertexPairing a.S sq a.τ) ∧ firstLevelCount a.S sq a.lev = c

/-- Sampled chains give paired chains, after refinements and moves that keep the class and the
count of the first level. -/
def PairingsExist : Prop :=
  ∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (ι : Type) [Fintype ι] (lo hi : Vertex) (sq : ι → Square) (a : TongueState ι),
    IsSampledChain lo hi a.S a.next sq a.τ a.lev → a.S.Nonempty →
      HasCurveClass a.S a.next L → HasPairedChain L (firstLevelCount a.S sq a.lev)

open Classical in
/-- An odd refinement of a paired chain has a forest of pushes over all vertices off the curve,
with a square pushed free at every odd one, after which the dual arrows have no cycle. -/
def PairedForests : Prop :=
  ∀ (ι : Type) [Fintype ι] (lo hi : Vertex) (sq : ι → Square) (a : TongueState ι)
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev), VertexPairing a.S sq a.τ →
      ∃ k, k % 2 = 1 ∧ ∃ F : PushForest (refinedSquare k sq) (refinedState k a h.curve),
        (∀ t, ∀ v ∈ squareVertices (refinedSquare k sq t), v ∉ (refinedState k a h.curve).S →
          ∃ r ∈ F.pushed, v = F.fst r ∨ v = F.snd r) ∧
        (∀ r ∈ F.pushed, ∀ w, w = F.fst r ∨ w = F.snd r → w.level % 2 = 1 →
          ∃ t ∈ F.pushed,
            IsSoleFreeAt (refinedSquare k sq) (refinedState k a h.curve).τ t w) ∧
        ∀ b, F.IsReached F.pushed b →
          ∀ t, ¬TransGen (IsDualArrow b.S b.next (refinedSquare k sq) b.τ b.lev) t t

/-- **Sampled chains have covering paths**, granted pairings and their forests. -/
theorem sampledChainsCover_of_pairings (hpair : PairingsExist) (hforest : PairedForests) :
    SampledChainsCover := by
  intro n L ι _ lo hi sq a h hS hL
  obtain ⟨ι', _, lo', hi', sq', a', hL', h', hS', ⟨M⟩, hcount⟩ := hpair L ι lo hi sq a h hS hL
  obtain ⟨k, hk, F, hall, hodd, hacyclic⟩ := hforest ι' lo' hi' sq' a' h' M
  have href := h'.refined_of_odd hk
  obtain ⟨l, b, hpath, hcov, hac, hmeet⟩ :=
    F.exists_coveringPath href hall hodd fun b hb => hacyclic b (by convert hb)
  obtain ⟨v, hv⟩ := hS'
  exact ⟨ι' × Fin k × Fin k, inferInstance, scaled k lo', scaled k hi', refinedSquare k sq',
    refinedState k a' h'.curve, b, l, hL'.refined h'.curve (by omega), href,
    ⟨_, edgePoint_mem h'.curve hv (by omega) k.zero_le⟩, hpath, hcov, hac, hmeet,
    (firstLevelCount_refined h' (by omega)).trans hcount⟩

end FloerLinks.Lattice

end
