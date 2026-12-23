import Canon.Lemmas.LatticeConjectures.LevinWen.General.LabelKeeping
import Canon.Lemmas.LatticeConjectures.LevinWen.General.SegmentString

/-!
# Moves of the legs

At a leg whose segment does not come back to it a family of states is, after the projection of the
region, a combination of images under strings along the segment of families with the vacuum at the
leg and the same labels at all other legs but the one at the end of the segment.

## Main results

* `LatticeConjectures.LevinWenNet.exists_legMove`
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [DecidableEq F]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {dir : E → D}
  {K : Bond T → Bond T → State T → State T → Bond T → ℂ}
  {H : Finset F} {P X : Matrix (V → State T) (V → State T) ℂ}

/-- **The leg move.** If `P` absorbs the vacuum strings of the region and `P` and `X` commute with
the strings along the segment of a leg, then, after `P`, a family of states is a combination of
images under operators that commute with both of families with the vacuum at the leg, whose labels
at the other legs, but the next one, are the old ones. -/
theorem exists_legMove (hK : IsNormalisedGauge T K) (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir)
    (hPabsorb : P * loopNet T Γ dir (regionVerts Γ H) (regionDarts Γ H) (fun _ => T.one) = P)
    {b : LeggedDart Γ H} (hb : Surface.nextLegged hΓ b ≠ b)
    (hcomm : ∀ a β,
      Commute P (net T Γ dir (regionVerts Γ H) (regionDarts Γ H)
        (openLabels T Γ dir (segmentSet hΓ b) (legDart Γ b) a) β) ∧
      Commute X (net T Γ dir (regionVerts Γ H) (regionDarts Γ H)
        (openLabels T Γ dir (segmentSet hΓ b) (legDart Γ b) a) β))
    (y : V → State T) :
    ∃ w ∈ Submodule.span ℂ {x | ∃ (S : Matrix (V → State T) (V → State T) ℂ) (z : V → State T),
          Commute P S ∧ Commute X S ∧ regionLabel T Γ dir z (legDart Γ b) = T.one ∧
          (∀ e, Γ.vert e ∈ regionVerts Γ H → e ∉ regionDarts Γ H → e ≠ legDart Γ b →
            e ≠ legDart Γ (Surface.nextLegged hΓ b) →
              regionLabel T Γ dir z e = regionLabel T Γ dir y e) ∧
          x = S.mulVec (Pi.single z 1)},
        P.mulVec (Pi.single y 1) = P.mulVec w := by
  classical
  set W := regionVerts Γ H with hW
  set gl := regionDarts Γ H with hgl
  set C := segmentSet hΓ b with hC
  set d₀ := legDart Γ b with hd₀
  have hfree : d₀ ∈ freeDarts Γ W gl := legDart_mem_freeDarts b
  have hsum := sum_openReturn_mul_openEmpty hK hdir hΓ (isRegion_of_faces Γ H) hfree
    (legDart_mem_segmentSet_iff hΓ hb) (isReached_segmentSet hΓ hb) (segmentSet_closed hΓ b)
    (fun _ h => vert_mem_of_mem_segmentSet hΓ h)
  refine ⟨(loopNet T Γ dir W gl fun _ => T.one).mulVec (Pi.single y 1), ?_,
    by rw [Matrix.mulVec_mulVec, hPabsorb]⟩
  rw [← hsum]
  simp only [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun β' _ => ?_
  set R := openReturn Γ dir K W gl C d₀ a β'
  have hR : Commute P R ∧ Commute X R :=
    ⟨(Commute.sum_right _ _ _ fun β _ => (hcomm a β).1.smul_right _).smul_right _,
      (Commute.sum_right _ _ _ fun β _ => (hcomm a β).2.smul_right _).smul_right _⟩
  have hexp : (openEmpty Γ dir W gl C d₀ a β').mulVec (Pi.single y 1) =
      ∑ z, openEmpty Γ dir W gl C d₀ a β' z y • Pi.single z (1 : ℂ) := by
    rw [Matrix.mulVec_single_one]
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hexp, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun z _ => ?_
  rw [Matrix.mulVec_smul]
  by_cases hz : openEmpty Γ dir W gl C d₀ a β' z y = 0
  · rw [hz, zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨R, z, hR.1, hR.2,
    stateLabel_eq_one_of_openEmpty hdir hΓ hfree hz, fun e he heg h₀ h₁ => ?_, rfl⟩)
  obtain ⟨hc₁, hc₂⟩ := not_mem_segmentSet_of_free hΓ
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, he, heg⟩) h₀ h₁
  have hquiet : ∀ d, d ∉ C → T.dual (openLabels T Γ dir C d₀ a d) = T.one := fun d hd => by
    rw [openLabels, if_neg hd, dual_vacuum T]
  unfold openEmpty at hz
  split_ifs at hz
  · exact keepsLabels_net hΓ hdir W gl _ β' z y hz e ⟨he, hquiet _ hc₁, hquiet _ hc₂⟩
  · exact absurd rfl hz

end LatticeConjectures.LevinWenNet
