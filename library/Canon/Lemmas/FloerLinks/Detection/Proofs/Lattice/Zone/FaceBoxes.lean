/-
Lemmas only: the entered points spread over the faces of a region.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.EdgeSeeds

/-!
# The entered points spread over the faces

Off the zeros the entered points of a face are closed as well as open, a zero is entered next to
entered points on the side from which the sheet is pushed, and at edges entered points begin or go
over, by the entered subsquares at the subedges.

## Main results

* `FloerLinks.Lattice.IsInsertable.spreadsOverFaces_enteredPoints`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε κ : ℝ} {N : ℕ} {L : Layout}
  {c₀ : Vertex} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}
  {G : ℝ × ℝ × ℝ → ℂ} {s : L.squares} {up : Bool} {y : ℝ × ℝ × ℝ}

/-- A point of an edge is entered in a face if entered subsquares come near it and its neighbours
along the edge. -/
theorem IsInsertable.mem_enteredPoints_of_edge (hi : IsInsertable P φ ε N κ L c₀ e g)
    {t : L.squares} (hs : L.IsFaceOf c₀ s up)
    (hG : IsCubeExtension N g ((s : Square).cubeOn up) G) (hyt : y ∈ (t : Square).carrier)
    (hys : y ∈ (s : Square).carrier)
    (hseed : ∀ᶠ z in 𝓝 y, z ∈ (t : Square).carrier → z ∈ (s : Square).carrier →
      HasEnteredNear N L c₀ g s up z) :
    y ∈ enteredPoints N L c₀ g s up := by
  by_cases h1 : G y = 1
  · obtain ⟨η, hη, hspread, r, hr, hlo, hhi, hneg⟩ := hi.exists_spread_rim hs hG hys h1
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hseed
    obtain ⟨x, hx, hneg⟩ := hneg (min η ρ) (lt_min hη hρ)
    have hnorm : ‖y + x • axisUnit r - y‖ < min η ρ := by
      have hu : ‖axisUnit r‖ = 1 := by cases r <;> simp [axisUnit, directionVec, Prod.norm_def]
      rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs]
      exact hx
    obtain ⟨hx₁, hx₂⟩ := abs_le.1 (hx.le.trans (min_le_left _ _))
    have hmem : ∀ {f : L.squares}, y ∈ (f : Square).carrier →
        y + x • axisUnit r ∈ (f : Square).carrier := fun hf =>
      add_axisUnit_mem_carrier hf (n := normalCoord r (s : Square).base) (by linarith)
        (by linarith) (by linarith) (by linarith)
    exact hspread _ (hnorm.trans_le (min_le_left _ _)) hneg
      (hball (by rw [dist_eq_norm]; exact hnorm.trans_le (min_le_right _ _)) (hmem hyt) (hmem hys))
  · obtain ⟨η, hη, hspread⟩ := hi.exists_spread_off hs hG hys h1
    exact hspread y (by simpa using hη) (hseed.self_of_nhds hyt hys)

/-- **The entered points spread over the faces.** -/
theorem IsInsertable.spreadsOverFaces_enteredPoints (hi : IsInsertable P φ ε N κ L c₀ e g)
    {G : Vertex → ℝ × ℝ × ℝ → ℂ}
    (hG : ∀ C, SameRegion L.sheets c₀ C → IsCubeExtension N g C (G C)) :
    L.SpreadsOverFaces c₀ G (enteredPoints N L c₀ g) where
  off s up hs y hy h1 := by
    obtain ⟨η, hη, hspread⟩ := hi.exists_spread_off hs (hG _ hs.2) hy h1
    by_cases hQ : y ∈ enteredPoints N L c₀ g s up
    · exact eventually_nhdsWithin_of_eventually_nhds
        ((eventually_mem_enteredPoints hQ).mono fun z hz => iff_of_true hz hQ)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hη)]
        with z hz hd
      refine iff_of_false (fun h => hQ (hspread z ?_ (hasEnteredNear_of_mem hz h))) hQ
      rwa [← dist_eq_norm]
  rim s up hs y hy h1 hfreq := by
    obtain ⟨η, hη, hspread, -⟩ := hi.exists_spread_rim hs (hG _ hs.2) hy h1
    obtain ⟨z, ⟨hneg, hQ⟩, hz, hd⟩ := (hfreq.and_eventually
      ((eventually_mem_nhdsWithin (a := y) (s := s.carrier)).and
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hη)))).exists
    exact eventually_nhdsWithin_of_eventually_nhds (eventually_mem_enteredPoints
      (hspread z (by rwa [← dist_eq_norm]) hneg (hasEnteredNear_of_mem hz hQ)))
  suture s t us ut u v hs _ hne hv ht y hy :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_mem_enteredPoints
      (hi.mem_enteredPoints_of_edge hs (hG _ hs.2) hy.2 hy.1
        (.of_forall fun _ hzt hzs => hi.hasEnteredNear_of_suture hs hne hv ht hzs hzt)))
  glue s t us ut u v hs hft hv ht y hy hQ := by
    have hys : y ∈ enteredPoints N L c₀ g s us := hQ.self_of_nhdsWithin hy.1
    refine eventually_nhdsWithin_of_eventually_nhds (eventually_mem_enteredPoints
      (hi.mem_enteredPoints_of_edge hft (hG _ hft.2) hy.1 hy.2 ?_))
    exact (eventually_mem_enteredPoints hys).mono fun z hz hzs hzt =>
      hi.hasEnteredNear_of_glue hs hft hv ht hzs hzt hz

end FloerLinks.Lattice

end
