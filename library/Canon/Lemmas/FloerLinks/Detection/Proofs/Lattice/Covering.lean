/-
From sampled chains to layered presentations, granted covering tongue paths.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.KnotEnd
import Canon.Lemmas.FloerLinks.Detection.Tongue.Layered

/-!
# Layered presentations of links with sampled chains

A link of space has a covering path if some sampled chain in its class has a tongue path that
brings all vertices onto the curve, leaves no cycle of dual arrows and meets every sector that saw
one sign at an odd vertex.  Granted that every sampled chain gives one,
a link of the sphere with a sampled chain has a layered presentation.

## Main definitions

* `FloerLinks.Lattice.HasCoveringPath`, `FloerLinks.Lattice.SampledChainsCover`

## Main results

* `FloerLinks.Lattice.nonempty_layeredPresentation_of_hasSampledChain`
-/

noncomputable section

open Metric Grid Grid.Cubical Relation
open scoped Manifold DirectSum
open FloerLinks.Detection (TongueState IsTonguePath IsSampledChain SeesOneSign
  MeetsSector squareVertices HasCurveClass LayeredPresentation firstLevelCount)

namespace FloerLinks.Lattice

open Classical in
/-- A sampled chain in the class of the link has a covering tongue path without dual cycles that
meets every sector that saw one sign at an odd vertex, and `c` is the count of its first level. -/
def HasCoveringPath {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (c : ℚ) :
    Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (lo hi : Vertex) (sq : ι → Square) (a b : TongueState ι)
    (l : List ι), HasCurveClass a.S a.next L ∧ IsSampledChain lo hi a.S a.next sq a.τ a.lev ∧
      a.S.Nonempty ∧ IsTonguePath sq a l b ∧ (∀ t, squareVertices (sq t) ⊆ b.S) ∧
      (∀ t, ¬TransGen (IsDualArrow b.S b.next sq b.τ b.lev) t t) ∧
      (∀ v o p, v.level % 2 = 1 → IsExposed (Set.range sq) v o p → SeesOneSign sq a.τ v o →
        ∃ t ∈ l, MeetsSector sq v o t) ∧
      firstLevelCount a.S sq a.lev = c

/-- Sampled chains give covering paths, after refinements and moves that keep the class and the
count of the first level. -/
def SampledChainsCover : Prop :=
  ∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (ι : Type) [Fintype ι] (lo hi : Vertex) (sq : ι → Square) (a : TongueState ι),
    IsSampledChain lo hi a.S a.next sq a.τ a.lev → a.S.Nonempty →
      HasCurveClass a.S a.next L → HasCoveringPath L (firstLevelCount a.S sq a.lev)

/-- **A sampled chain gives a layered presentation**, granted covering paths. -/
theorem nonempty_layeredPresentation_of_hasSampledChain (hcover : SampledChainsCover) {l : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} (h : HasSampledChain K) :
    Nonempty (LayeredPresentation K) := by
  obtain ⟨C, lo, hi, S, next, hS, hchain, L₀, hiso, hclass⟩ := h
  obtain ⟨ι, _, lo', hi', sq, a, b, path, hL, ha, hne, hp, hall, hacyclic, hmeet, -⟩ :=
    hcover L₀ C.squares lo hi (fun t => (t : Square))
      ⟨S, next, fun t => C.orientation t, fun t => C.level t⟩ hchain hS
      hclass
  obtain ⟨P⟩ := ha.nonempty_layeredPresentation hL hne hp hall hacyclic hmeet
  exact ⟨{ P with presents := P.presents.of_isotopic hiso }⟩

end FloerLinks.Lattice

end
