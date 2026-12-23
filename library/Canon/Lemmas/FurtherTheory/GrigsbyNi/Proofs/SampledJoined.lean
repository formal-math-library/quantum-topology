/-
Lemmas only: a copy of the development in Detection/Proofs/Collar/SampledJoined
over the quick check of stars.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.CollarClimb
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Proofs.SampledBase
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.SampledClimb

/-!
# Joined subsquares

In fine samplings of a sheet with a rim opposite to a sign a subsquare of positive rank climbs to
the faces of that sign, whose neighbours are joined to the curve or get a pass from off the faces.

## Main results

* `FurtherTheory.GrigsbyNi.HasOppositeRim.exists_joined`
-/

noncomputable section

open Set Grid.Cubical Relation Canon.Sutured
open Canon (SphereThree)
open FloerLinks.Detection (refinedCurve refinedNext)
open scoped Manifold ContDiff

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Lattice

variable {N : ℕ} {L : Layout} {c₀ : Vertex} {κ a d : ℝ} {P : Piece SphereThree}
  {φ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

open Classical in
/-- **The subsquares of positive rank are joined to entries.** -/
theorem HasOppositeRim.exists_joined (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hg : IsPlacedSheet N κ L c₀ P φ e g) (hrim : HasOppositeRim N a d L c₀ g)
    (ha : a = 1 ∨ a = -1) :
    HoldsForFineSamplings N L c₀ g fun M R δ l =>
      ∀ c₁, SameRegion L.sheets c₀ (coarseCube M c₁) →
      ∀ K S next (h : L.IsSampledAt K S next), c₀ ∉ K → ∀ f : (L.refined M).squares,
        0 < (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f →
        ∃ f' : (L.refined M).squares,
          (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f ≤
            (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f' ∧
          ((∃ u v, curveChain (refinedCurve M S next) (refinedNext M h.curve) u v ≠ 0 ∧
              (L.refined M).edgeValue f' u v ≠ 0) ∨
            ∃ x : (L.refined M).squares, ∃ s ∈ L.squares, ∃ t ∈ L.squares, t ≠ s ∧
              IsSubsquare M s f' ∧ IsSubsquare M t x ∧
              (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) x f' ∧
              ¬(L.refined M).Faces c₁ x) ∧
          ReflTransGen (fun x y : (L.refined M).squares =>
            (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f ≤
              (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ y ∧
              ((∃ s ∈ L.squares, IsNextSubsquare M s x y) ∨
                ∃ s t, s ≠ t ∧ IsSubsquare M s x ∧ IsSubsquare M t y ∧
                  (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) x y))
            f' f := by
  obtain ⟨η, hη, hbase⟩ := (HasOppositeRim.exists_base_joined (hrim := hrim)) hN hac hg ha
  refine ((hrim.exists_climb hN hac hg ha hη).and hbase).mono ?_
  rintro M R δ l ⟨⟨V, hV⟩, hbase⟩ c₁ hc₁ K S next h hK f hf
  exact Layout.exists_joined_of_climb h.curve V _ _
    (fun f hf => (hV c₁ hc₁ K S next h hK f hf).imp_right fun ⟨b, hle, hlt, hstep⟩ =>
      ⟨b, hle, hlt, .inl hstep⟩)
    (fun f hf hb => hbase c₁ hc₁ K S next h hK f hf hb) f hf

end FurtherTheory.GrigsbyNi

end
