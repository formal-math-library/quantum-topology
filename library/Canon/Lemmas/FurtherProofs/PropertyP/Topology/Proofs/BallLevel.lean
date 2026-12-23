/-
The level of a map to the circle in a ball with one suture is connected.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Ball
import Canon.Lemmas.Port.Manifold.LocalExtremum
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.MappedCopy
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.ZeroLevel
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Levels in balls

Let a map to the circle turn in a copy of a ball with one suture and be near `-1` there, and let it
be `-1` on the edge at the suture only.  Then its level `-1` in the ball is connected.

## Main results

* `FurtherProofs.PropertyP.IsMappedCopy.isPreconnected_level`
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff
open private exists_chart_ball from Canon.Bridge.Proofs.Sutured.IsolatedFlow.Ball

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ} {E E' : N → ℂ} {P : Piece SphereThree} {W : TopologicalSpace.Opens SphereThree}
  {j : W → N} {a : ℝ}

/-- A map that turns at a point has no local minimum of the tangent of half its angle there. -/
theorem not_isLocalMin_halfAngle {x : N} (hE : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ E x)
    (hn : ∀ᶠ y in 𝓝 x, ‖E y‖ = 1) (h1 : E x ≠ 1)
    (hv : ∃ v : EuclideanSpace ℝ (Fin 3), 0 < turnRate (fun _ => v) E x) {c : ℝ} (hc : c ≠ 0) :
    ¬ IsLocalMin (fun y => c * halfAngle (E y)) x := fun h => by
  obtain ⟨v, hv⟩ := hv
  have h2 := re_lt_one hn.self_of_nhds h1
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => halfAngle (E y)) x :=
    ((contDiffAt_halfAngle h2.ne).contMDiffAt.comp x hE).mdifferentiableAt (by simp)
  have h3 : rateAlong (fun _ => v) (fun y => c * halfAngle (E y)) x = 0 :=
    DFunLike.congr_fun h.mfderiv_eq_zero' v
  rw [rateAlong_mul _ (u := fun _ => c) mdifferentiableAt_const hd, rateAlong_const, mul_zero,
    add_zero, rateAlong_halfAngle hE hn h1] at h3
  exact (mul_ne_zero hc (div_pos hv (sub_pos.2 h2)).ne') h3

/-- **The level in a ball.** -/
theorem IsMappedCopy.isPreconnected_level (H : IsMappedCopy P W j a h E) (hh : Continuous h)
    (ht : P.IsTaut) (he : Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs : IsConnected P.sutures) (hE' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E') (hn : ∀ x, ‖E' x‖ = 1)
    (hre : ∀ x, 0 ≤ h x → (E' x).re < 0) (hEE : ∀ x, h x = 0 → E' x = E x)
    (hv : ∀ x ∈ range j, 0 ≤ h x → ∃ v : EuclideanSpace ℝ (Fin 3), 0 < turnRate (fun _ => v) E' x) :
    IsPreconnected ({x | 0 ≤ h x ∧ E' x = -1} ∩ range j) := by
  obtain ⟨φ, -, -, htg, hside, hedge⟩ := exists_chart_ball P ht he
  set D := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hmem : ∀ z : D, φ.symm z ∈ P.side := fun z => hside ▸ mem_image_of_mem _ z.2
  have hφ : Continuous φ.symm := continuousOn_univ.1 (htg ▸ φ.continuousOn_symm)
  set κ : D → W := fun z => ⟨φ.symm z, H.side_subset (hmem z)⟩
  have hκ : Continuous κ := (hφ.comp continuous_subtype_val).subtype_mk _
  have hjc := H.isLocalDiffeomorph.contMDiff.continuous
  have hκ0 : ∀ z, 0 ≤ h (j (κ z)) := fun z => (H.nonneg_iff _).2 (hmem z)
  have hne : ∀ x, 0 ≤ h x → E' x ≠ 1 := fun x hx h1 => by
    have := hre x hx
    rw [h1, Complex.one_re] at this
    exact this.not_ge zero_le_one
  have hzero : ∀ z, halfAngle (E' (j (κ z))) = 0 ↔ E' (j (κ z)) = -1 := fun z =>
    halfAngle_eq_zero_iff (hn _) (hne _ (hκ0 z))
  -- the ball is open in the interior
  have hnhds : ∀ z : D, ‖(z : EuclideanSpace ℝ (Fin 3))‖ ≠ 1 →
      𝓝 (j (κ z)) = map (fun z => j (κ z)) (𝓝 z) := fun z hz => by
    have h1 : D ∈ 𝓝 (z : EuclideanSpace ℝ (Fin 3)) :=
      closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 z.2).lt_of_ne hz))
    have h2 : map κ (𝓝 z) = 𝓝 (κ z) := by
      refine map_injective Subtype.val_injective (Eq.trans ?_
        (map_nhds_subtype_coe_eq_nhds (κ z).2 (W.isOpen.mem_nhds (κ z).2)).symm)
      rw [map_map]
      change map (φ.symm ∘ Subtype.val) (𝓝 z) = 𝓝 (φ.symm z)
      rw [← map_map, map_nhds_subtype_coe_eq_nhds z.2 h1]
      exact φ.symm.map_nhds_eq (htg.ge (mem_univ _))
    rw [← (IsOpenEmbedding.of_continuous_injective_isOpenMap hjc H.injective
      H.isLocalDiffeomorph.isOpenMap).map_nhds_eq, ← h2, map_map]
    rfl
  have hext : ∀ z : D, ‖(z : EuclideanSpace ℝ (Fin 3))‖ ≠ 1 → ∀ c : ℝ, c ≠ 0 →
      ¬ IsLocalMin (fun z => c * halfAngle (E' (j (κ z)))) z := fun z hz c hc h1 =>
    not_isLocalMin_halfAngle (hE' _) (Eventually.of_forall hn) (hne _ (hκ0 z))
      (hv _ (mem_range_self _) (hκ0 z)) hc (by
        rw [IsLocalMin, IsMinFilter, hnhds z hz]
        exact h1)
  have hedge' : ∀ z : D, ‖(z : EuclideanSpace ℝ (Fin 3))‖ = 1 → φ.symm z ∈ P.edge := fun z hz =>
    hedge ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)
  have hsut : ∀ z : D, ‖(z : EuclideanSpace ℝ (Fin 3))‖ = 1 →
      (halfAngle (E' (j (κ z))) = 0 ↔ P.sign (φ.symm z) = 0) := fun z hz => by
    have h1 := H.height_eq_zero hh (x := κ z) (hedge' z hz)
    rw [halfAngle, div_eq_zero_iff, neg_eq_zero, or_iff_left (by linarith [hre _ (hκ0 z)]),
      hEE _ h1]
    exact (H.sign_iff (κ z) (hedge' z hz)).2.symm
  have hlvl : IsPreconnected {z | halfAngle (E' (j (κ z))) = 0} := by
    have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have : ContractibleSpace D := (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
    have : LocallyPathConnectedSpace D := (convex_closedBall 0 1).locallyPathConnectedSpace
    refine isPreconnected_zeros (e := {z | ‖(z : EuclideanSpace ℝ (Fin 3))‖ = 1}) ?_
      (isClosed_eq (by fun_prop) continuous_const) ?_ ?_
      (fun z hz h1 => hext z hz (-1) (by simp) (by simpa using h1.neg))
      fun z hz h1 => hext z hz 1 one_ne_zero (by simpa using h1)
    · refine continuous_iff_continuousAt.2 fun z => ?_
      exact ContinuousAt.comp (f := fun z => E' (j (κ z)))
        (contDiffAt_halfAngle (re_lt_one (hn _) (hne _ (hκ0 z))).ne).continuousAt
        (hE'.continuous.comp (hjc.comp hκ)).continuousAt
    · refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
      have h1 : (Subtype.val : D → _) '' {z : D | ‖(z : EuclideanSpace ℝ (Fin 3))‖ = 1} =
          sphere 0 1 := by
        ext z
        exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ mem_sphere_zero_iff_norm.2 hw, fun hz =>
          ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩⟩
      rw [h1]
      exact isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1
    · refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
      have h1 : (Subtype.val : D → _) '' {z : D | ‖(z : EuclideanSpace ℝ (Fin 3))‖ = 1 ∧
          halfAngle (E' (j (κ z))) = 0} = φ '' P.sutures := by
        ext z
        constructor
        · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
          exact ⟨φ.symm z, ⟨hedge' z hz, (hsut z hz).1 hz0⟩, φ.right_inv (htg ▸ mem_univ _)⟩
        · rintro ⟨_, ⟨hx, hx0⟩, rfl⟩
          obtain ⟨z, hz, rfl⟩ := hedge.subset hx
          have hz1 := mem_sphere_zero_iff_norm.1 hz
          exact ⟨⟨z, sphere_subset_closedBall hz⟩, ⟨hz1, (hsut ⟨z, _⟩ hz1).2 hx0⟩,
            (φ.right_inv (htg ▸ mem_univ _)).symm⟩
      refine (congrArg IsPreconnected h1).mpr (hs.isPreconnected.image φ
        (φ.continuousOn.mono fun x hx => ?_))
      obtain ⟨z, -, rfl⟩ := hedge.subset hx.1
      exact φ.map_target (htg ▸ mem_univ _)
  have h1 : {x | 0 ≤ h x ∧ E' x = -1} ∩ range j = (fun z => j (κ z)) ''
      {z | halfAngle (E' (j (κ z))) = 0} := by
    ext x
    constructor
    · rintro ⟨⟨hx, hx1⟩, w, rfl⟩
      obtain ⟨z, hz, hzw⟩ := hside.subset ((H.nonneg_iff w).1 hx)
      have h2 : κ ⟨z, hz⟩ = w := Subtype.ext hzw
      exact ⟨⟨z, hz⟩, (hzero _).2 (h2 ▸ hx1), congrArg j h2⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨hκ0 z, (hzero z).1 hz⟩, mem_range_self _⟩
  rw [h1]
  exact hlvl.image _ (hjc.comp hκ).continuousOn

end FurtherProofs.PropertyP

end
