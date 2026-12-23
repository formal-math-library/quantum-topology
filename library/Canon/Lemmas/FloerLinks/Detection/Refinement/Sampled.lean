/-
Lemmas only: a refinement of a sampled chain is one.
-/
import Canon.Lemmas.FloerLinks.Detection.Refinement.Exact

/-!
# Refining sampled chains

When the lattice is refined `k` times a sampled chain becomes a sampled chain in the scaled box,
with the refined curve, every square keeping its sign and level.  For an odd factor nothing more
is needed; for an even one the negative and the positive faces of the sectors at odd vertices are
to be chained by edges, as they are in a regular layout.

## Main results

* `FloerLinks.Detection.IsSampledChain.refined`: refinement keeps sampled chains.
* `FloerLinks.Detection.IsSampledChain.refined_of_odd`: the case of an odd factor.
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} [Fintype ι] {k : ℕ} {lo hi : Vertex} {S : Finset Vertex}
  {next : Equiv.Perm Vertex} {sq : ι → Square} {τ : ι → ℤˣ} {lev : ι → ℕ}

/-- **Refinement keeps sampled chains.** -/
theorem IsSampledChain.refined (h : IsSampledChain lo hi S next sq τ lev) (hk : 0 < k)
    (hconn : k % 2 = 0 → ∀ (ε : ℤˣ) (neg : Square → Bool),
      (∀ t, neg (sq t) = (sq t).negSide (ε * τ t)) →
        ∀ v : Vertex, v.level % 2 = 1 → Lattice.IsNegConnectedAt (Set.range sq) neg v) :
    IsSampledChain (scaled k lo) (scaled k hi) (refinedCurve k S next) (refinedNext k h.curve)
      (refinedSquare k sq) (fun x : ι × Fin k × Fin k => τ x.1) fun x => lev x.1 where
  injective := refinedSquare_injective hk h.injective
  inner := inner_refined h.inner
  margin := margin_refined h.margin
  curve := isCurve_refined h.curve
  boundary := boundary_refined h.injective h.curve h.boundary
  acute := acute_refined hk h.acute
  knot := knot_refined h.curve h.knot
  edges := edges_refined h.injective h.curve h.edges
  free := free_refined h.injective h.acute h.curve h.edges h.free
  onCurve := onCurve_refined h.acute h.curve h.knot h.onCurve
  reach := reach_refined h.injective h.curve h.reach
  exact ε neg' hneg' := by
    -- the side of the square at the corner stands for the coarse one
    set neg : Square → Bool := fun s => neg' ⟨scaled k s.base, s.plane⟩
    have hcorner : ∀ t, refinedSquare k sq (t, ⟨0, hk⟩, ⟨0, hk⟩) =
        ⟨scaled k (sq t).base, (sq t).plane⟩ := fun t => by
      simp only [refinedSquare, Square.shift, Square.corner, Nat.cast_zero, add_zero]
      generalize sq t = s
      cases s.plane <;> rfl
    have hneg : ∀ t, neg (sq t) = (sq t).negSide (ε * τ t) := fun t => by
      show neg' ⟨_, _⟩ = _
      rw [← hcorner, hneg']
      rfl
    rw [range_refinedSquare hk]
    refine isCubeExact_subsheets (neg := neg) hk h.acute (fun v o p hv o' => ?_)
      (fun s hs s' hsub => ?_) (fun heven => hconn heven ε neg hneg) (h.exact ε neg hneg)
    · obtain ⟨t, ht⟩ := hv
      exact h.margin t v (mem_squareVertices.2 (ht ▸ Lattice.vertex_octantFace v o p)) o'
    · obtain ⟨t, rfl⟩ := hs
      obtain ⟨i, j, rfl⟩ := exists_refinedSquare_eq hk hsub
      rw [hneg', hneg, negSide_refinedSquare]

/-- **Refinement by an odd factor keeps sampled chains.** -/
theorem IsSampledChain.refined_of_odd (h : IsSampledChain lo hi S next sq τ lev)
    (hk : k % 2 = 1) :
    IsSampledChain (scaled k lo) (scaled k hi) (refinedCurve k S next) (refinedNext k h.curve)
      (refinedSquare k sq) (fun x : ι × Fin k × Fin k => τ x.1) fun x => lev x.1 :=
  h.refined (by omega) fun he => absurd he (by omega)

end FloerLinks.Detection
