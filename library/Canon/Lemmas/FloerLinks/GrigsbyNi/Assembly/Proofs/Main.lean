/-
Lemmas only: braid detection from small Euler bounds of two opposite twisted closures.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Closing
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Top
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.Return
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.StraightPair
import Canon.Lemmas.FloerLinks.GrigsbyNi.StringLinks

/-!
# Braid detection from small bounds of opposite twists

Rank one removes the closed components and gives an isotopic string link with closing data of
rank one.  If for such data some twist `N` and its opposite have surfaces whose Euler bounds add
up to at most `2 (N n + 1) (n - 1)`, these give a straight pair, the pair a stack of layers about
the arcs, and the stack a braid.

## Main results

* `FloerLinks.GrigsbyNi.braidDetection_of_bounds`
-/

noncomputable section

open Set Metric Module Knot Diagram KhovanovB Canon Canon.Sutured Manifold3.DoubleSum

open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

/-- **Braid detection from small bounds of opposite twists.** -/
theorem braidDetection_of_bounds
    (hbounds : ∀ {n : ℕ}, 0 < n → ∀ D : ClosingData n,
      (∀ {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        L.carrier = closureMap '' D.strandFamily.carrier 0 →
        ∃ (A : AnnularPD) (o : A.toPD.Orientation), A.IsDiagramOf o L ∧
          finrank ℚ (skhWeightPiece ℚ A n) = 1) →
      ∃ N a b : ℕ,
        (∀ L : Link (𝓡 3) SphereThree (Braid.ClosedBraid.numCycles D.strandFamily.next + 1),
          IsTwistedClosure D.strandFamily N false L →
          ∃ (T : Tube L) (P : Piece SphereThree) (φ : SphereThree → ℂ),
            T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
              Detection.IsLinkExterior L T.circleTube P φ ∧ EulerBound (sheet P.height φ) a) ∧
        (∀ L : Link (𝓡 3) SphereThree (Braid.ClosedBraid.numCycles D.strandFamily.next + 1),
          IsTwistedClosure D.strandFamily (-N) true L →
          ∃ (T : Tube L) (P : Piece SphereThree) (φ : SphereThree → ℂ),
            T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
              Detection.IsLinkExterior L T.circleTube P φ ∧ EulerBound (sheet P.height φ) b) ∧
        (a : ℤ) + b ≤ 2 * ((N * n + 1 : ℕ) : ℤ) * ((n : ℤ) - 1))
    {n c : ℕ} (T : BalancedTangle n c) (hT : T.IsUpwardOriented) (hP : T.HasMatchedEnds) :
    (∃ A : AnnularPD, T.IsClosureDiagram A) ∧
      ∀ A : AnnularPD, T.IsClosureDiagram A →
        finrank (ZMod 2) (tangleSKh (ZMod 2) n A) = 1 →
          ∃ B : BalancedTangle n c, B.IsBraid ∧ T.IsotopicRelBoundary B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact braidDetection_zero T hT hP
  refine braidDetection_of_stringLink T hT hP fun S hS _ A hA h => ?_
  obtain ⟨S', D, hrel, hS', hD, hrank⟩ := exists_closing_rank_one hS hA h
  obtain ⟨N, a, b, ha, hb, hab⟩ := hbounds hn D hrank
  obtain ⟨U, X, φ, ψ, -, hcore, hX, hφ, hψ⟩ := exists_straightPair D.strandFamily N ha hb
  obtain ⟨γ, τ, Ds, M, φ₀, hM, hst, hout, hslab, hφ₀⟩ :=
    exists_stack_around_arcs S' hS' D hD U X hcore hX hφ hψ hab
  obtain ⟨B, hB, hSB⟩ := exists_braid_of_layerStack S' hS' hM hst hout hslab hφ₀
  exact ⟨B, hB, isotopicRelBoundary_comp hrel hSB⟩

end FloerLinks.GrigsbyNi

end
