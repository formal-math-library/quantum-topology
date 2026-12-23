/-
Tight links have instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.ExistsCrossing
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Signed
import Canon.Lemmas.FurtherProofs.TightWeb.FillingBifold
import Canon.Lemmas.FurtherProofs.TightWeb.HopfCutBall
import Canon.Lemmas.FurtherProofs.TightWeb.Link
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.ExistsDivision
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.ExistsFilling
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.ExistsHopfSum
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.FillingMarks
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.NotExact
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.TightCut
import Canon.Lemmas.FurtherProofs.TightWeb.Tube
import Canon.Lemmas.FurtherProofs.WebHomology.Component
import Canon.Lemmas.FurtherProofs.WebHomology.Isomorphic
import Canon.Lemmas.FurtherProofs.WebHomology.Transport
import Canon.Lemmas.FurtherProofs.WebHomology.Unique

/-!
# Tight links are visible

A tight link with an even number of circles is cut, together with a Hopf link in a ball, out of a
closed manifold the instanton homology of which is not zero.  Excision along the tori round the
circles turns this manifold and copies of the three-sphere with a Hopf link into the manifold with
the link.  So the link has instanton homology.

## Main result

* `FurtherProofs.TightWeb.isVisible_of_isTight`
-/

open Set
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.TightWeb

open Orbifold OrbifoldSpace WebHomology
open InstantonKnot (officialNumbers)

/-- **Tight links are visible**, if the number of their circles is even. -/
theorem isVisible_of_isTight {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) N} {L : Set N} (hw : IsWeb L ∅) (ht : IsTight L ∅)
    (hL : L.Nonempty) (he : Even (Nat.card (ConnectedComponents L))) : IsVisible o L ∅ := by
  obtain ⟨K, hK⟩ := hw.exists_link
  have hn : 0 < Nat.card (ConnectedComponents L) := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨x, hx⟩ := hL
    rw [← hK, Knot.Link.carrier, mem_iUnion] at hx
    exact (h0 ▸ hx.choose).elim0
  obtain ⟨TK, hT⟩ := exists_preservesOrientation K o
  have ρ (A : InstantonKnot.FloerSlice) : A.Retraction :=
    (officialNumbers.nonempty_retraction A).some
  obtain ⟨A, V, j, U, m, h, P, hV, hh, hm, hP, hPU, hPh, -, hA⟩ := exists_isTorusCut
    (officialNumbers.values ρ) InstantonKnot.allLaws hT hn he (hK.symm ▸ ht)
  rw [hK] at hh
  have hPU (i p) : P (U i p) = torusLine p.1 := hPU i p.1 p.2
  -- the disjoint union, glued crosswise
  obtain ⟨_, T₀, F₀, U₀, h₀, hd₀, hs₀⟩ := exists_isHopfSphere
  obtain ⟨_, TS, G, Y, _, _, T, F, a, b, u, _, _, hd, hs, hY, hu, hG⟩ :=
    h₀.exists_isHopfSum hd₀ hs₀ hP hV.isOpenEmbedding hV.isLocalDiffeomorph hV.preserves hV.disjoint
      hPU
  have : Nonempty (Σ _ : Option (Fin (Nat.card (ConnectedComponents L))), Circle × Circle) :=
    ⟨⟨none, 1⟩⟩
  obtain ⟨Y', _, _, T', F', v, Ψ, _, _, hΨ⟩ := hu.exists_isCrossing hG
  have hd' := hΨ.isLocallyDouble hd
  have : IsNearlyDouble (𝓡 3) Y' := ⟨hΨ.isSharp hs, fun y => (hasOrder_two_iff.2 hd' y).of_dvd
    (by norm_num), ∅, finite_empty, fun y _ => hd'.isDoubleAt y⟩
  obtain ⟨H, _, _, -, -, -, -, hH, -⟩ := h₀.exists_floerSlice
  obtain ⟨κ, _, N', y', m', h'⟩ := hY.exists_isDivision hΨ hd' hV.isLocalDiffeomorph hPU hH
  -- the component of the link
  obtain ⟨_, TN, FN, c, hc, hcF, hFN⟩ := hY.exists_isHopfFilling hΨ hV hm
  obtain ⟨φ, hφ, hφl, hφq⟩ := hh.exists_isHopfBall
  obtain ⟨F₁, R, hR, hF₁, hH⟩ := exists_hasHomology (K := fun k => (N' k).modTwo) (y := y')
    (m := m') ⟨h'.isCoveredAt, h'.map_mul, h'.bijective⟩ (fun k hk => IsHopfSum.not_isExact h₀ hd₀
      hY hd hs hP hV.isOpenEmbedding hV.isLocalDiffeomorph hV.preserves hV.disjoint hPU hA hΨ h' k
      fun x hx => (N' k).exists_eq_vecMul_of_isExact_modTwo (N' k).differential_mul_self hk hx)
    hc hcF
  refine .isVisible hw hφ (@IsVisibleAt.of_isBifold _ _ _ _ _ _ _ _ hw _ hφ _ ?_ _ _
    (hFN.isOver h₀ hY hV) (fun x hx => ?_)
      ((hFN.isMarked h₀ hY hV hs hh (fun p => hPh p.1 p.2) hφ hφl hφq).of_isCovered hR hF₁) hH)
  · have h1 := hFN.isBifold h₀ hY hV hs
    rwa [hh.range_core, ← hφl] at h1
  · obtain ⟨k, c, rfl⟩ := mem_iUnion.1 (hh.range_core.ge (.inl hx))
    exact hF₁.isTwistedAt (mem_univ _) (hFN.isTwistedAt h₀ k c)

end FurtherProofs.TightWeb

end
