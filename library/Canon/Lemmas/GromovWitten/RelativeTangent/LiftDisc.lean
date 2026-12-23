/-
Converging discs from converging lifts.
-/
import Canon.Lemmas.GromovWitten.RelativeTangent.DiscLimit
import Canon.Lemmas.GromovWitten.RelativeTangent.Limit
import Canon.Lemmas.GromovWitten.Tangent.LiftCoordinate

/-!
# Converging discs from converging lifts

Converging lifts of converging curves to a chart carry the discs round a mark to converging discs.
These may be centred at converging points near the mark.  Maps which follow maps of stabilised
curves carry converging discs to converging discs.

## Main results

* `GromovWitten.TendsToLift.exists_isDiscLimit`: discs centred at converging points.
* `GromovWitten.Follows.isDiscLimit`: discs in the stabilised curves.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- A holomorphic open embedding carries a disc to a disc. -/
theorem IsDisc.comp {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {ρ : ℝ} {P : ℂ → X} (hP : IsDisc ρ P) {j : X → Y}
    (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j) (hj' : IsOpenEmbedding j) : IsDisc ρ (j ∘ P) :=
  ⟨hj'.comp hP.isOpenEmbedding, fun z hz => (hj _).comp z (hP.mdifferentiableAt z hz)⟩

section Lift

variable {g n d : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} {K : CurveChart c}
  {C : StableNodalCurve g n} {i : Fin n}

/-- The disc round a mark given by a lift, centred at the point `x`. -/
def ChartLift.discAt (i : Fin n) (p : ChartLift K C) (x : C.carrier) (z : ℂ) : C.carrier :=
  p.iso.toEquiv.symm (familyPatch K.discs K.normalises i (K.param p.point) (p.coord i x + z))

/-- The centre of the disc. -/
theorem ChartLift.InDisc.discAt_zero {p : ChartLift K C} {x : C.carrier} (hx : p.InDisc i x) :
    p.discAt i x 0 = x := by
  rw [ChartLift.discAt, add_zero, hx.familyPatch_coord.2, Equiv.symm_apply_apply]

/-- It is a disc. -/
theorem ChartLift.InDisc.isDisc {p : ChartLift K C} {x : C.carrier} (hx : p.InDisc i x) {ρ : ℝ}
    (hρ : ρ ≤ 1 / 2) : IsDisc ρ (p.discAt i x) := by
  have hadd : ∀ z : ℂ, ‖z‖ < ρ → ‖p.coord i x + z‖ < 1 := fun z hz =>
    (norm_add_le _ _).trans_lt (by linarith [hx.familyPatch_coord.1])
  refine IsDisc.comp (P := fun z => familyPatch K.discs K.normalises i (K.param p.point)
    (p.coord i x + z)) ⟨?_, fun z hz => ?_⟩ p.iso.mdifferentiable_invFun
      (biholHomeomorph p.iso).symm.isOpenEmbedding
  · let j : ball (0 : ℂ) ρ → ball (0 : ℂ) 1 := fun u =>
      ⟨p.coord i x + u, mem_ball_zero_iff.2 (hadd u (mem_ball_zero_iff.1 u.2))⟩
    have hj : IsOpenEmbedding j := IsOpenEmbedding.of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal
      ((Homeomorph.addLeft (p.coord i x)).isOpenEmbedding.comp
        isOpen_ball.isOpenEmbedding_subtypeVal)
    exact (isOpenEmbedding_familyPatch le_rfl).comp hj
  · exact MDifferentiableAt.comp (f := fun z => p.coord i x + z) z
      (mdifferentiableAt_familyPatch (hadd z hz))
        (differentiableAt_id.const_add _).mdifferentiableAt

variable {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier}
  {r : ∀ k, ChartLift K (D k)} {s : ChartLift K C}
  {H : ∀ k, (K.curve s.point).carrier → (K.curve (r k).point).carrier}
  {x : ∀ k, (D k).carrier} {x₀ : C.carrier}

/-- **Discs of converging lifts**, centred at converging points near a mark, converge. -/
theorem TendsToLift.exists_isDiscLimit (hr : TendsToLift h r s H) (hD : IsNearLimit C D h)
    (hx : TendsToPoint i h x x₀) (hs : s.InDisc i x₀) :
    ∃ ρ, IsDiscLimit h ρ (fun k => (r k).discAt i (x k)) (s.discAt i x₀) := by
  obtain ⟨hdisc, hc⟩ := hr.tendsto_coord hD hx hs
  set c₀ := s.coord i x₀ with hc₀
  have hc8 : ‖c₀‖ < 1 / 8 := hs.familyPatch_coord.1
  obtain ⟨ρ, hρ, hρ8, hρc⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ‖c₀‖ + ρ < 1 / 8 ∧ (c₀ ≠ 0 → ρ ≤ ‖c₀‖) := by
    rcases eq_or_ne c₀ 0 with h0 | h0
    · exact ⟨1 / 16, by norm_num, by rw [h0, norm_zero]; norm_num, fun h => absurd h0 h⟩
    · exact ⟨min ‖c₀‖ ((1 / 8 - ‖c₀‖) / 2), lt_min (norm_pos_iff.2 h0) (by linarith),
        by linarith [min_le_right ‖c₀‖ ((1 / 8 - ‖c₀‖) / 2)], fun _ => min_le_left _ _⟩
  have hz8 : ∀ z : ℂ, ‖z‖ < ρ → ‖c₀ + z‖ < 1 / 8 := fun z hz =>
    (norm_add_le _ _).trans_lt (by linarith)
  have hne : ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → c₀ + z ≠ 0 := fun z hz hzρ h => by
    rcases eq_or_ne c₀ 0 with h0 | h0
    · rw [h0, zero_add] at h
      exact hz h
    · rw [eq_neg_of_add_eq_zero_right h, norm_neg] at hzρ
      exact (hρc h0).not_gt hzρ
  have hns : ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → familyPatch K.discs K.normalises i (K.param s.point)
      (c₀ + z) ∉ (K.curve s.point).branchSet ∪ range (K.curve s.point).mark := fun z hz hzρ =>
    familyPatch_notMem_special ((hz8 z hzρ).trans (by norm_num)) (hne z hz hzρ)
  have hρ2 : ρ ≤ 1 / 2 := by linarith [norm_nonneg c₀]
  refine ⟨ρ, hρ, hdisc.mono fun k hk => hk.isDisc hρ2, hs.isDisc hρ2, fun z hz hzρ hm => ?_,
    fun z hz hzρ V hV => ?_⟩
  · refine hns z hz hzρ ?_
    rw [← s.isNodalIso.image_special]
    exact ⟨_, hm, s.iso.toEquiv.apply_symm_apply _⟩
  · obtain ⟨N, hN, hev⟩ := hr.symm _ (hns z hz hzρ) V hV
    have hcont : ContinuousAt (familyPatch K.discs K.normalises i (K.param s.point)) (c₀ + z) :=
      (mdifferentiableAt_familyPatch ((hz8 z hzρ).trans (by norm_num))).continuousAt
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (inter_mem (hcont hN)
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hz8 z hzρ))))
    refine ⟨ball z (ε / 2), ball_mem_nhds _ (half_pos hε), ?_⟩
    filter_upwards [hev, hc.eventually (ball_mem_nhds c₀ (half_pos hε)),
      hr.isModelLimit.apply_familyPatch] with k h₁ h₂ h₃ v hv
    have hmem : (r k).coord i (x k) + v ∈ ball (c₀ + z) ε := by
      rw [dist_eq_norm] at h₂
      rw [mem_ball, dist_eq_norm] at hv ⊢
      calc ‖(r k).coord i (x k) + v - (c₀ + z)‖ = ‖((r k).coord i (x k) - c₀) + (v - z)‖ := by
            ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < ε := by linarith
    have := h₁ (hεN hmem).1
    change (r k).iso.toEquiv.symm (H k _) ∈ _ at this
    rwa [h₃ i _ (mem_ball_zero_iff.1 (hεN hmem).2).le] at this

end Lift

section Stabilisation

variable {g n : ℕ} {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n}
  {D' : ℕ → StableNodalCurve g (n + 1)} {D : ℕ → StableNodalCurve g n}
  {i₀ : C.carrier → C'.carrier} {j : ∀ k, (D k).carrier → (D' k).carrier}
  {h : ∀ k, C'.carrier → (D' k).carrier} {f : ∀ k, C.carrier → (D k).carrier} {ρ : ℝ}
  {P : ∀ k, ℂ → (D k).carrier} {Q : ℂ → C.carrier}

/-- **Converging discs in the stabilised curves** are converging discs in the curves. -/
theorem Follows.isDiscLimit (hg : 2 < 2 * g + n) (H : Follows i₀ j h f)
    (h₀ : IsStabilisationMap C' C i₀) (hj : ∀ k, IsStabilisationMap (D' k) (D k) (j k))
    (HP : IsDiscLimit f ρ P Q)
    (hQ : ∀ z ≠ 0, ‖z‖ < ρ → i₀ (Q z) ≠ C'.mark (Fin.last n)) :
    IsDiscLimit h ρ (fun k => j k ∘ P k) (i₀ ∘ Q) := by
  have hs : ∀ z ≠ 0, ‖z‖ < ρ → i₀ (Q z) ∉ C'.branchSet ∪ range C'.mark := fun z hz hzρ h =>
    HP.notMem_special z hz hzρ (mem_special_of_apply_mem hg h₀ h (hQ z hz hzρ))
  refine ⟨HP.pos, HP.isDisc.mono fun k hk => hk.comp (hj k).1 (hj k).2.1,
    HP.isDisc_limit.comp h₀.1 h₀.2.1, hs, fun z hz hzρ V hV => ?_⟩
  obtain ⟨N, hN, hev⟩ := H.mapsTo_symm (Q z) (hs z hz hzρ) V hV
  obtain ⟨N', hN', hev'⟩ := HP.tendsto z hz hzρ N hN
  refine ⟨N', hN', (hev.and hev').mono fun k hk v hv => ?_⟩
  obtain ⟨w, hw, hwv⟩ := hk.2 hv
  rw [comp_apply, ← hwv]
  exact hk.1 hw

end Stabilisation

end GromovWitten
