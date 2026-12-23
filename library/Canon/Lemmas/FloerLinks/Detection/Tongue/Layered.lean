/-
Lemmas only: a covering tongue path of a sampled chain gives a layered presentation.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.BothSigns
import Canon.Lemmas.FloerLinks.Detection.Tongue.ClassPresents
import Canon.Lemmas.FloerLinks.Detection.Tongue.Cover
import Canon.Lemmas.FloerLinks.Detection.Tongue.Invariant
import Canon.Lemmas.FloerLinks.Detection.Tongue.Presentation
import Canon.Lemmas.FloerLinks.Detection.Tongue.PushFlip

/-!
# Layered presentations from tongue paths

A sampled chain is ready for pushes, and pushes keep its exactness on the cubes.  So a tongue path
from it that brings all vertices onto the curve, meets every sector that saw one sign at an odd
vertex and leaves no cycle of dual arrows ends in a layered chain exact on both sides, which
presents every link in the class of the first curve
(`FloerLinks.Detection.IsSampledChain.nonempty_layeredPresentation`).
-/

open scoped Manifold
open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (IsExposed)

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {sq : ι → Square} {a b : TongueState ι}
  {l : List ι}

open Classical in
/-- A sampled chain is ready for pushes. -/
theorem IsSampledChain.isReady (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) :
    a.IsReady sq := by
  refine ⟨h.curve, h.boundary, fun j x y hz hlow => ?_, h.runsAlong⟩
  by_cases hex : ∃ r, a.lev r = j ∧ edgeSign sq a.τ r x y ≠ 0
  swap
  · push Not at hex
    exact Finset.sum_eq_zero fun r hr => hex r (Finset.mem_filter.1 hr).2
  obtain ⟨t, rfl, ht⟩ := hex
  obtain ⟨r, r', hlev, hr, hr', hothers⟩ := h.edges x y t hz ht
  have hrr' : r' ≠ r := fun e => by rw [e] at hr'; omega
  have hnot : ¬ a.lev r < a.lev t := fun hlt =>
    (edgeSign_ne_zero_iff a.τ r x y).1 hr (hlow r hlt)
  have htr : t = r ∨ t = r' := by
    by_contra hn
    rw [not_or] at hn
    exact hnot ((le_max_left _ _).trans_lt (hothers t ht hn.1 hn.2).1)
  have hl : a.lev t = a.lev r := by rcases htr with rfl | rfl <;> [rfl; exact hlev.symm]
  rw [hl]
  have hmem : ∀ e, e ∈ Finset.univ.filter (fun e => a.lev e = a.lev r) ↔ a.lev e = a.lev r :=
    fun e => by simp
  rw [Finset.sum_eq_add_of_mem r r' ((hmem r).2 rfl) ((hmem r').2 hlev.symm) hrr'.symm
    fun e he hne => by_contra fun hs => by
      have := (hothers e hs hne.1 hne.2).1
      rw [(hmem e).1 he] at this
      omega, hr', add_neg_cancel]

/-- **A covering tongue path gives a layered presentation**, twice whose double grading is twice
the components less twice the count of the first level. -/
theorem IsSampledChain.exists_layeredPresentation_of_covering {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, PolyLink.R3) PolyLink.R3 n} (hL : HasCurveClass a.S a.next L)
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) (hS : a.S.Nonempty)
    (hp : IsTonguePath sq a l b) (hcovered : ∀ t, squareVertices (sq t) ⊆ b.S)
    (hacyclic : ∀ t, ¬ TransGen (IsDualArrow b.S b.next sq b.τ b.lev) t t)
    (hmeet : ∀ v o p, v.level % 2 = 1 → IsExposed (Set.range sq) v o p →
      SeesOneSign sq a.τ v o → ∃ t ∈ l, MeetsSector sq v o t) :
    ∃ P : LayeredPresentation L.toSphere,
      2 * (P.doubleGrading : ℚ) = 2 * n - 2 * firstLevelCount a.S sq a.lev := by
  obtain ⟨hb, hcount, hsub, -, -, -⟩ := hp.sign_eq h.isReady
  obtain ⟨w, hc, hneg, hpos, -, -⟩ := exists_isLayeredChain_of_covered h.inner h.margin
    hb.boundary hb.balanced hb.curve
    (hp.exact h.injective h.inner h.margin h.acute h.isReady
      fun ε neg hn A hA => h.exact ε neg hn A hA)
    hcovered hacyclic
    (fun v o p hv hex => hp.not_seesOneSign (h.acute v) (hmeet v o p hv hex))
  obtain ⟨P, hP⟩ := exists_layeredPresentation hb.curve (hS.mono hsub) hc h.injective h.inner
    hneg hpos fun _ _ _ _ hrec => (hp.hasCurveClass hL).presents hrec hb.curve
  refine ⟨P, ?_⟩
  rw [← hcount, firstLevelCount_eq hb.curve hc]
  have := congrArg (fun z : ℤ => (z : ℚ)) hP
  push_cast at this
  linear_combination this

/-- **A covering tongue path gives a layered presentation.** -/
theorem IsSampledChain.nonempty_layeredPresentation {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, PolyLink.R3) PolyLink.R3 n} (hL : HasCurveClass a.S a.next L)
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) (hS : a.S.Nonempty)
    (hp : IsTonguePath sq a l b) (hcovered : ∀ t, squareVertices (sq t) ⊆ b.S)
    (hacyclic : ∀ t, ¬ TransGen (IsDualArrow b.S b.next sq b.τ b.lev) t t)
    (hmeet : ∀ v o p, v.level % 2 = 1 → IsExposed (Set.range sq) v o p →
      SeesOneSign sq a.τ v o → ∃ t ∈ l, MeetsSector sq v o t) :
    Nonempty (LayeredPresentation L.toSphere) :=
  let ⟨P, _⟩ := h.exists_layeredPresentation_of_covering hL hS hp hcovered hacyclic hmeet
  ⟨P⟩

end FloerLinks.Detection
