/-
Two opposite sheets of large Euler characteristic are turned to a tight pair.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ClosedLevel
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.Layers
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelCount

/-!
# Tight pairs

A count pair is turned a little and changed off the edge to have as few crossings as possible.  Then
the number of its crossings shows that no crossing circle bounds a disc in a sheet, no level has a
sphere and every component of a level reaches the edge.

## Main results

* `FurtherTheorems.ZeroSurgery.IsCountPair.exists_isTightPair`
-/

noncomputable section

open Set Metric Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {δ : ℝ}
  {o : N → ℝ} {e : N × ℝ → N} {k l : ℕ} {φ₀ ψ₀ : N → ℂ}

/-- **A tight pair.** -/
theorem IsCountPair.exists_isTightPair (oN : ManifoldOrientation (𝓡 3) N)
    (h : IsCountPair P δ o e k l φ₀ ψ₀) (hP : P.IsTaut) (hE : IsConnected P.edge)
    (hs : P.sutures.Nonempty) : ∃ ζ η φ ψ v V, IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation oN
  have hB := hP.spheresBoundBalls
  obtain ⟨η₁, hη₁, hcount⟩ := h.exists_hasEulerChar_levelSlice hN hP hs
  obtain ⟨η₂, hη₂, hdisc⟩ := h.exists_boundsNoDisc hN hP hs
  obtain ⟨ζ, ⟨hζ0, hζ⟩, η, hη, φ, ψ, v, V, hd, hmin, hT, hχ⟩ := h.exists_isTurnedEdge hN
    hE.isPreconnected (η₀ := min (min η₁ η₂) (1 / 4)) (by positivity)
  simp only [lt_min_iff] at hζ
  obtain ⟨⟨hζ1, hζ2⟩, hζ4⟩ := hζ
  obtain ⟨hp, hφ, hψ, hφm, hψm, hmin⟩ := hmin
  obtain ⟨hbelow, habove⟩ := hdisc ζ ⟨hζ0, hζ2⟩ η hη φ ψ v hT
  -- narrow levels have no spheres
  obtain ⟨w₁, hw₁, hsphere⟩ := hd.exists_disc_of_not_sphereFree hN hp
  have hfree (w : ℝ) (hw : w ∈ Ioo 0 w₁) (i : ℤ) :
      SphereFree (P.levelSlice (levelFun w v φ ψ) i) := by
    by_contra hbad
    obtain ⟨D, hD, hDP, hrim, -, hDs⟩ := hsphere w hw i hφ hψ hbad
    exact hmin (hasFewerCrossings_of_disc hN hB hp hφ hψ hD hDP hrim hDs)
  obtain ⟨w₂, hw₂, hc⟩ := hcount ζ ⟨hζ0, hζ1⟩ η hη φ ψ v V hd hp hT hχ ⟨w₁, hw₁, hfree⟩
  obtain ⟨w₃, hw₃, hw₃4, hwidth⟩ := hd.exists_width hp
  obtain ⟨w₄, hw₄, hmeet⟩ :=
    exists_forall_levelSlice_meets_edge oN hB hd hp hφ hψ hφm hψm hmin
  refine ⟨ζ, η, φ, ψ, v, V, h, ⟨hζ0, hζ4⟩, hη, hd, hp, hT, hφm, hψm, hbelow, habove,
    fun D hD hDP hrim => ⟨fun hDs => hmin ?_, fun hDs => hmin ?_⟩,
    min w₂ (min w₃ w₄), by positivity, fun w ⟨hw, hlt⟩ => ?_⟩
  · exact hasFewerCrossings_of_disc hN hB hp hφ hψ hD hDP hrim (.inl hDs)
  · exact hasFewerCrossings_of_disc hN hB hp hφ hψ hD hDP hrim (.inr hDs)
  · simp only [lt_min_iff] at hlt
    obtain ⟨h2, h3, h4⟩ := hlt
    obtain ⟨hmid, hend, -⟩ := hc w ⟨hw, h2⟩
    have hrim : P.rim φ = P.rim φ₀ := Set.ext fun x => and_congr_right fun hx => by rw [hT.left hx]
    refine ⟨hwidth w ⟨hw, h3⟩, hmid, hrim ▸ hend,
      fun i hi => eq_empty_of_forall_notMem fun x hx => hi ?_, hmeet w ⟨hw, h4⟩⟩
    obtain ⟨y, hy, hye⟩ := hmeet w ⟨hw, h4⟩ i x hx
    exact h.level_mem_Icc hd ⟨hζ0, hζ4⟩ hη hT ⟨hw, h3.le.trans hw₃4⟩ hye
      (connectedComponentIn_subset _ _ hy).2

end FurtherTheorems.ZeroSurgery

end
