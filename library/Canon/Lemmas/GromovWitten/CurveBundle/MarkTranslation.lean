/-
Maps between model curves that translate the discs at the marks.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Closed
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Member

/-!
# Translations at the marks

The curves of a model family at converging parameters tend to the curve at the limit by maps which
in the coordinates at the marks are translations by the displacement of the marks.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.eventually_isModelMove_translate`.
* `StableMappingClass.Moduli.CoverDiscs.IsModelCurve.exists_seq_maps_translate`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}

/-- Diffeomorphisms of the plane of small dilatation, the identity off the unit disc, give one of
the curve when applied in the discs at the marks. -/
theorem moveDiscs_spec {T : Fin n → ℂ ≃ₜ ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hT : ∀ i, ContDiff ℝ 1 (T i))
    (hdil : ∀ i, HasDilatationLE (T i) univ ε) (hfix : ∀ i z, 1 < ‖z‖ → T i z = z) :
    Bijective (F.moveDiscs fun i => T i) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (F.moveDiscs fun i => T i) ∧
      HasDilatationLE (F.moveDiscs fun i => T i) univ ε ∧
      ∀ x, F.moveDiscs (fun i => T i) x = x ∨
        ∃ i, x ∈ F.markDisc i ∧ F.moveDiscs (fun i => T i) x ∈ F.markDisc i := by
  have hfix' : ∀ i z, 1 < ‖z‖ → (T i).symm z = z := fun i z hz =>
    (T i).symm_apply_eq.2 (hfix i z hz).symm
  have hball : ∀ i z, ‖z‖ ≤ 1 → ‖T i z‖ ≤ 1 := fun i z hz => not_lt.1 fun h =>
    (h.trans_eq (congrArg norm ((T i).injective (hfix i _ h)))).not_ge hz
  have hball' : ∀ i z, ‖z‖ ≤ 1 → ‖(T i).symm z‖ ≤ 1 := fun i z hz => not_lt.1 fun h =>
    h.not_ge (by rwa [← hfix i _ h, (T i).apply_symm_apply] at *)
  have hloc : ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (F.moveDiscs fun i => T i) x ∧
      HasDilatationLE (F.moveDiscs fun i => T i) {x} ε := by
    intro x
    by_cases h : ∃ i, x ∈ (F.coord (.inr i)).symm '' ball 0 2
    · obtain ⟨i, z, hz, rfl⟩ := h
      have hz' : ‖z‖ < 2 := mem_ball_zero_iff.1 hz
      have hTz : ‖T i z‖ ≤ 2 := by
        by_cases h1 : ‖z‖ ≤ 1
        · exact (hball i z h1).trans one_le_two
        · exact (congrArg norm (hfix i z (not_le.1 h1))).trans_le hz'.le
      have hπ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F.coord (.inr i)).symm
          (F.coord (.inr i)).symm.source :=
        (F.contMDiffOn_coord_symm _).mdifferentiableOn (by simp)
      refine contMDiffAt_hasDilatationLE_of_coordinates hπ hπ
        (F.closedBall_subset _ (mem_closedBall_zero_iff.2 hz'.le))
        (F.closedBall_subset _ (mem_closedBall_zero_iff.2 hTz))
        (hT i).contMDiff.contMDiffAt ?_ ((hdil i).mono (subset_univ _) le_rfl)
      filter_upwards [isOpen_ball.mem_nhds hz] with v hv
      exact moveDiscs_symm hfix i (mem_ball_zero_iff.1 hv).le
    · have hU : IsOpen (⋃ i, F.markDisc i)ᶜ :=
        (isClosed_iUnion_of_finite fun i =>
          (F.isCompact_closedDisc _ one_le_two).isClosed).isOpen_compl
      have hx : x ∈ (⋃ i, F.markDisc i)ᶜ := fun hx => by
        obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
        exact h ⟨i, z, closedBall_subset_ball one_lt_two hz, rfl⟩
      have he : (F.moveDiscs fun i => T i) =ᶠ[𝓝 x] id := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact moveDiscs_of_notMem fun i hi => hy (mem_iUnion.2 ⟨i, hi⟩)
      refine ⟨contMDiffAt_id.congr_of_eventuallyEq he, fun y hy L hL => ?_⟩
      obtain rfl := mem_singleton_iff.1 hy
      exact hasDilatationLE_of_isOpenEmbedding mdifferentiable_id IsOpenEmbedding.id univ hε _
        (mem_univ _) L (hL.trans he.mfderiv_eq)
  exact ⟨bijective_iff_has_inverse.2 ⟨F.moveDiscs fun i => (T i).symm,
    moveDiscs_moveDiscs hfix' hball hfix fun i z => (T i).symm_apply_apply z,
    moveDiscs_moveDiscs hfix hball' hfix' fun i z => (T i).apply_symm_apply z⟩,
    fun x => (hloc x).1, fun x _ => (hloc x).2 x rfl, moveDiscs_eq_or hfix hball⟩

/-- **For parameters near `w₀`** there are maps to fit together that are translations near the
centres of the discs at the marks. -/
theorem eventually_isModelMove_translate {w₀ : Param F.crit C.nodes n} (hw₀ : ‖w₀‖ < 1 / 8)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 w₀, ∃ G Φ, F.IsModelMove w₀ w r ε G Φ ∧ ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 / 4 →
      Φ ((F.coord (.inr i)).symm z) = (F.coord (.inr i)).symm (z + (w.2.2 i - w₀.2.2 i)) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hG : ∀ i, ∀ᶠ w in 𝓝 w₀, ∃ T : ℂ ≃ₜ ℂ, ContDiff ℝ 1 T ∧ HasDilatationLE T univ ε ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 / 4 → T z = z + (w.2.2 i - w₀.2.2 i)) ∧ ∀ z, 1 / 2 ≤ ‖z‖ → T z = z := by
    intro i
    filter_upwards [eventually_interpolation (χ := χ) (O := univ)
      (g := fun (w : Param F.crit C.nodes n) z => z + (w.2.2 i - w₀.2.2 i)) isOpen_univ
      (Eventually.of_forall fun w => (differentiableOn_id.add_const _))
      (fun z _ => by
        exact (continuous_snd.add (Continuous.sub (by fun_prop) continuous_const)).continuousAt)
      (fun z _ => by simp) χ.contDiff χ.hasCompactSupport (subset_univ _) hε
      (show (0 : ℝ) < 1 by norm_num)] with w ⟨T, hT, hT1, hT0, _, hdil⟩
    exact ⟨T, hT, hdil, fun z hz => hT1 z (χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)),
      fun z hz => hT0 z (χ.zero_of_le_dist (by simpa [χ] using hz))⟩
  filter_upwards [eventually_isModelMove hw₀ hr hr' hε, eventually_all.2 hG]
    with w ⟨G, _, hM⟩ hw
  choose T hT hdil hTw hTid using hw
  have hfix : ∀ i z, 1 < ‖z‖ → T i z = z := fun i z hz => hTid i z (by linarith)
  have htr : ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → F.moveDiscs (fun i => T i) ((F.coord (.inr i)).symm z) =
      (F.coord (.inr i)).symm (z + (w.2.2 i - w₀.2.2 i)) := fun i z hz => by
    rw [moveDiscs_symm hfix i (hz.trans (by norm_num)), hTw i z hz]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := moveDiscs_spec (F := F) hε.le hT hdil hfix
  refine ⟨G, F.moveDiscs fun i => T i, { hM with
    core_bijective := h₁
    core_smooth := ⟨h₂, h₃⟩
    core_fixed := h₄
    core_mark := fun i => ?_ }, htr⟩
  rw [htr i _ ((Param.norm_mark_lt hw₀ i).le.trans (by norm_num)), add_sub_cancel]

/-- Maps that exist in the end for every radius and bound can be chosen in one sequence. -/
theorem exists_seq_isNearlyWithinBy {D₀ : StableNodalCurve g n}
    {z : (Fin D₀.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph D₀.carrier ℂ}
    (hz : IsCoordinateSystem (Moduli.specialPoint D₀) z) {D : ℕ → StableNodalCurve g n}
    {P : ∀ k, (D₀.carrier → (D k).carrier) → Prop}
    (H : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      ∃ h, IsNearlyWithinBy z r ε (D k) h ∧ P k h) :
    ∃ h : ∀ k, D₀.carrier → (D k).carrier, (∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
      ∀ᶠ k in atTop, IsNearlyWithinBy z r ε (D k) (h k)) ∧ ∀ᶠ k in atTop, P k (h k) := by
  classical
  let Q : ℕ → ℕ → Prop := fun k j => ∃ h,
    IsNearlyWithinBy z (1 / (2 * ((j : ℝ) + 1))) (1 / ((j : ℝ) + 1)) (D k) h ∧ P k h
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨J, hJtop, hJ⟩ := exists_nat_tendsto_atTop (η := fun k : ℕ => 1 / ((k : ℝ) + 1))
    (tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun k =>
      show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity⟩) (P := Q) fun j => H _ ⟨by positivity,
        one_div_le_one_div_of_le two_pos (by linarith [j.cast_nonneg (α := ℝ)])⟩ _ (by positivity)
  have hex : ∀ k, ∃ h : D₀.carrier → (D k).carrier, Q k (J k) →
      IsNearlyWithinBy z (1 / (2 * ((J k : ℝ) + 1))) (1 / ((J k : ℝ) + 1)) (D k) h ∧ P k h :=
    fun k => by
    by_cases hk : Q k (J k)
    · exact hk.imp fun _ hh _ => hh
    · exact ⟨fun _ => (D k).connected.toNonempty.some.out, fun h => absurd h hk⟩
  choose h hh using hex
  refine ⟨h, fun r hr ε hε => ?_, hJ.mono fun k hk => (hh k hk).2⟩
  obtain ⟨i, hir, hiε⟩ := ((ht.eventually (gt_mem_nhds hr.1)).and
    (ht.eventually (gt_mem_nhds hε))).exists
  filter_upwards [hJ, hJtop.eventually_ge_atTop i] with k hk hik
  have hle : 1 / ((J k : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hik)
  have := D₀.compactSpace
  refine (IsNearlyWithinBy.of_le hz (by positivity) ?_ hr.2 (hh k hk).1).mono (by linarith)
  calc 1 / (2 * ((J k : ℝ) + 1)) ≤ 1 / ((J k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [(J k).cast_nonneg (α := ℝ)])
    _ ≤ r := by linarith

/-- **Maps along a sequence.**  Model curves at parameters tending to `w₀` are nearly within that
of `w₀` for every radius and bound, by one sequence of maps that are the identity at the test
points and translations near the marks. -/
theorem IsModelCurve.exists_seq_maps_translate {w₀ : Param F.crit C.nodes n} {hw₀ : ‖w₀‖ < 1 / 8}
    {D₀ : StableNodalCurve g n} {e₀ : F.Carrier w₀ hw₀ ≃ₜ D₀.carrier}
    {ι₀ : Fin D₀.nodes ≃ F.keptNode w₀} (hD₀ : F.IsModelCurve w₀ hw₀ D₀ e₀ ι₀)
    {w : ℕ → Param F.crit C.nodes n} {hw : ∀ k, ‖w k‖ < 1 / 8} {D : ℕ → StableNodalCurve g n}
    {e : ∀ k, F.Carrier (w k) (hw k) ≃ₜ (D k).carrier} {ι : ∀ k, Fin (D k).nodes ≃ F.keptNode (w k)}
    (hD : ∀ k, F.IsModelCurve (w k) (hw k) (D k) (e k) (ι k)) (hlim : Tendsto w atTop (𝓝 w₀)) :
    ∃ h : ∀ k, D₀.carrier → (D k).carrier,
      (∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
        ∀ᶠ k in atTop, IsNearlyWithinBy hD₀.modelCoord r ε (D k) (h k)) ∧
      ∀ᶠ k in atTop, (∀ x ∈ F.testSet (3 / 2),
          h k (e₀ (F.corePoint w₀ hw₀ x)) = e k (F.corePoint (w k) (hw k) x)) ∧
        ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → h k (e₀ (F.corePoint w₀ hw₀ ((F.coord (.inr i)).symm z))) =
          e k (F.corePoint (w k) (hw k) ((F.coord (.inr i)).symm
            (z + ((w k).2.2 i - w₀.2.2 i)))) := by
  refine exists_seq_isNearlyWithinBy (D := D) (P := fun k h => (∀ x ∈ F.testSet (3 / 2),
    h (e₀ (F.corePoint w₀ hw₀ x)) = e k (F.corePoint (w k) (hw k) x)) ∧ ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 / 4 →
      h (e₀ (F.corePoint w₀ hw₀ ((F.coord (.inr i)).symm z))) = e k (F.corePoint (w k) (hw k)
        ((F.coord (.inr i)).symm (z + ((w k).2.2 i - w₀.2.2 i)))))
    hD₀.isCoordinateSystem_modelCoord fun r hr ε hε => ?_
  filter_upwards [hlim.eventually (eventually_isModelMove_translate hw₀ (half_pos hr.1)
    (by linarith [hr.2]) hε)] with k ⟨G, Φ, hM, hΦ⟩
  refine ⟨_, hM.isNearlyWithinBy hD₀ (hD k) (half_lt_self hr.1) hr.2, fun x hx => ?_,
    fun i z hz => ?_⟩
  · have hc := F.testSet_subset_core (by norm_num) hx
    rw [e₀.symm_apply_apply, F.corePoint_eq _ hc, F.corePoint_eq _ hc]
    exact congrArg (e k) (hM.modelMap_ofCore hc (F.testSet_off_collars hx).1
      (F.testSet_off_collars hx).2)
  · obtain ⟨hsub, hdis⟩ := F.markDisc_subset i
    have hm : (F.coord (.inr i)).symm z ∈ F.markDisc i :=
      ⟨z, mem_closedBall_zero_iff.2 (hz.trans (by norm_num)), rfl⟩
    have hc := (hM.core_mem_iff ((F.coord (.inr i)).symm z)).1.2 (hsub hm)
    rw [hΦ i z hz] at hc
    rw [e₀.symm_apply_apply, F.corePoint_eq _ (hsub hm), F.corePoint_eq _ hc,
      ← F.corePatch_apply _ _ (hsub hm), ← F.corePatch_apply _ _ hc,
      hM.modelMap_core (hsub hm) fun s hs => absurd hs (disjoint_left.1 (hdis s) hm), hΦ i z hz]

end StableMappingClass.Moduli.CoverDiscs
