import Canon.Lemmas.FurtherTheory.TwistFeet
import Canon.Lemmas.Teichmuller.Penner.PantsPartners
import Canon.Lemmas.Teichmuller.Penner.WPLeftRight
import Canon.Lemmas.Teichmuller.Penner.WPLiftFaces
import Canon.Lemmas.Teichmuller.Penner.WPTwistPieces

/-!
# Displacements between seam feet and the twist coordinate

Let `c` be a pants decomposition of a punctured surface with an ideal triangulation `T`. The proofs
on Wolpert's two-form use, at each point of the Teichmüller space, the set
`Teichmuller.twistValues` of all displacements along the curve `c i` between feet of seams on its
two sides. The Fenchel–Nielsen twist, `Teichmuller.IsOrientedTwistFunction`, is as a length one of
these displacements, chosen by an auxiliary curve through `c i`. The others are this value plus the
integral multiples of half the length of `c i`, because the two seams that leave `c i` on one side
have their feet at opposite points.

## Main statement

* `Published2.Links.Teichmuller.twistValues_eq`
-/

open Teichmuller

namespace Published2.Links.Teichmuller

/-- **The displacements between seam feet.** Along a curve of a pants decomposition of a punctured
surface, in the orientation of an ideal triangulation, the displacements between the feet of seams
on the two sides are the twist length plus the integral multiples of half the length, for
every twist coordinate of the curve and at every point of the Teichmüller space. -/
theorem twistValues_eq {S Sbar F E κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    [Fintype F] [Fintype E] [Fintype κ] {ι : S → Sbar} (T : Surface.IdealTriangulation S F E)
    {c : κ → C(Circle, S)} {i : κ} {aR aL : C(Circle, S)} {τ : FiniteAreaSpace S → ℝ}
    (hτ : IsOrientedTwistFunction ι T c i aR aL τ) (x : FiniteAreaSpace S) :
    twistValues ι T c i x = {t | ∃ m : ℤ, t = twistLength (c i) τ x +
      m * (FiniteAreaSpace.lengthFunction (c i) x / 2)} := by
  have hc : IsPantsSystem c := hτ.1
  obtain ⟨g, n, hS⟩ := hτ.2.1
  obtain ⟨a, ha⟩ : ∃ a, twistValues ι T c i x =
      {t | ∃ m : ℤ, t = a + m * (FiniteAreaSpace.lengthFunction (c i) x / 2)} := by
    have : ConnectedSpace S := hS.isOfType.connectedSpace
    obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, U, m, T₀, π, ε, hlift', hπ, hL, hedge, hε⟩ :=
      Penner.exists_lift_with_faces T
    obtain ⟨B⟩ := FareySet.Developing.nonempty_baseFace (T := U)
    have hin : ∀ u v, U.IsEdge s(u, v) → ∃ w, sbtw u w v := fun u v h => by
      obtain ⟨k, hk⟩ := U.isEdge_iff_exists.1 h
      exact U.isInnerEdge_of_isOfType hS.isOfType k u v hk
    obtain ⟨ρ, hdet, hsm, hsgn⟩ := Penner.exists_holonomy B hin
    obtain ⟨γ, hlift, hyp, hlen, hun⟩ := Penner.exists_curve_elements hS hπ hL hc hdet hsgn
    choose l hl' hγ using hlift
    obtain ⟨A₀, A₁, hA⟩ := Penner.exists_piece_generators (hdet := hdet) hsgn hS hπ hL hc hl' hγ
    obtain ⟨h, hpart, -⟩ := Penner.exists_piece_partners hdet hsgn hS hπ hL hc hl' hA
    obtain ⟨b, -, -, -⟩ := U.exists_three
    choose Rl Rr hPl hPr hlRl hlRr hside hpair using fun k =>
      Penner.exists_left_right_pieces hS hc hdet hsgn hl' hγ hyp hπ hL hsm hun k b
    let d : DecoratedSpace ι := ⟨x, fun _ => ⟨1, one_pos⟩⟩
    let y : E → ℝ := fun e => DecoratedSpace.signedLength d (T₀.edgeSet e) / 2
    have hlen' : FiniteAreaSpace.lengthFunction (c i) x = Penner.axisLength ρ (γ i) y :=
      hlen i y d fun _ => rfl
    rw [hlen']
    exact ⟨Penner.twistCoord U B ρ (γ i) b (h (Rl i) (γ i)) (h (Rr i) (γ i)) y, Set.ext fun t =>
      Penner.mem_twistValues_iff_of_partners hA hS hc hl' hγ hpart hsgn hπ hL ε hε hyp i b
        (hPl i) (hPr i) (hlRl i) (hlRr i) (hside i) (x := d) (fun _ => rfl) t⟩
  obtain ⟨k, hk⟩ := ha.subset (FurtherTheory.IsOrientedTwistFunction.mem_twistValues hτ x)
  rw [ha]
  ext t
  exact ⟨fun ⟨m, hm⟩ => ⟨m - k, by rw [hm, hk]; push_cast; ring⟩,
    fun ⟨m, hm⟩ => ⟨m + k, by rw [hm, hk]; push_cast; ring⟩⟩

end Published2.Links.Teichmuller
