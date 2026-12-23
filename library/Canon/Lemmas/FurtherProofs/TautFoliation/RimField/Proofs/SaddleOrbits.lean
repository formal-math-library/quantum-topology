/-
The orbits between saddles on the rims.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Length
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Branches
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Inner
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.OuterPieces

/-!
# The orbits between saddles on the rims

An orbit of the changed flow from one saddle on a rim to another runs in the rim, or leaves the
first box at the top.  Then it goes from box to box, passes some of them and ends in the last one.
In the boxes it stays out of the unit cylinder.

## Main results

* `RimField.FlowBoxes.exists_top_or_rim`: the beginning of such an orbit;
* `RimField.FlowBoxes.exists_le_integral`: integrals along the rest of it.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField.FlowBoxes

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

section Pieces

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {N : ℕ} {B : FlowBoxes M N}

omit [T2Space M] in
/-- The integral of a function along an orbit, cut in two. -/
theorem integral_orbit_eq_add {φ : ℝ → M → M} {X : M → Space} (hφ : IsFlowOf φ X) {G : M → ℝ}
    (hG : Continuous G) (x : M) (s b : ℝ) : ∫ t in 0..b, G (φ t x) =
      (∫ t in 0..s, G (φ t x)) + ∫ t in 0..b - s, G (φ t (φ s x)) := by
  have hc : Continuous fun t => G (φ t x) :=
    hG.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := b - s) (fun t => G (φ t x)) s
  simp only [hφ.map_add, zero_add, sub_add_cancel] at h1
  rw [h1, intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]

omit [T2Space M] in
/-- In a box the integral along an orbit that stays out of the unit cylinder is bounded. -/
theorem neg_le_integral_point {G : M → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) {i : Fin N}
    (hG : ∀ p ∈ box B.thickness, |G (B.point i p)| ≤ κ *
      (‖(spaceField B.thickness (2 / B.halfHeight) (B.turning i) p).1‖ +
        |(spaceField B.thickness (2 / B.halfHeight) (B.turning i) p).2|)) {γ : ℝ → ℂ × ℝ}
    (hγ : ∀ τ, HasDerivAt γ (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ)) τ)
    {a b : ℝ} (hab : a ≤ b) (h : ∀ τ ∈ Icc a b, γ τ ∈ box B.thickness ∧ 1 ≤ ‖(γ τ).1‖) :
    -(22 * κ) ≤ ∫ τ in a..b, G (B.point i (γ τ)) := by
  have hv : Continuous fun τ => spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ) :=
    (contDiff_spaceField _ _ (B.isTurning i).contDiff).continuous.comp
      (continuous_iff_continuousAt.2 fun τ => (hγ τ).continuousAt)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hab (μ := MeasureTheory.volume)
    (f := fun τ => G (B.point i (γ τ))) (.of_forall fun τ hτ => hG _ (h τ ⟨hτ.1.le, hτ.2⟩).1)
    ((((continuous_fst.comp hv).norm.add (continuous_snd.comp hv).abs).const_mul
      κ).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (integral_norm_spaceField_le B.thickness_le_one B.speed_pos
    (B.isTurning i) hγ hab h) hκ
  linarith [(abs_le.1 (h1.trans h2)).1]

/-- **The integral along an orbit to a saddle on a rim** is large if it is on the pieces of the
orbit from box to box. -/
theorem exists_le_integral (h : B.Settles) {ψ : ℝ → M → M} (hψ : IsFlowOf ψ B.newField) {G : M → ℝ}
    (hG : Continuous G) {κ g : ℝ} (hκ : 0 ≤ κ) (hκg : 22 * κ ≤ g)
    (hcost : ∀ i, ∀ p ∈ box B.thickness, |G (B.point i p)| ≤ κ *
      (‖(spaceField B.thickness (2 / B.halfHeight) (B.turning i) p).1‖ +
        |(spaceField B.thickness (2 / B.halfHeight) (B.turning i) p).2|))
    (hgain : ∀ i z j p s, normSq z ≤ 1 + 2 * B.thickness → p.2 = -2 →
      normSq p.1 ≤ 1 + 2 * B.thickness → 0 ≤ s → B.flow s (B.point i (z, 2)) = B.point j p →
      (∀ σ ∈ Icc 0 s, B.flow σ (B.point i (z, 2)) ∉ B.core) →
      g ≤ ∫ τ in 0..s, G (ψ τ (B.point i (z, 2))))
    {j : Fin N} {w : ℂ} (hw : ‖w‖ = 1) {i : Fin N} {z : ℂ} (hz : normSq z ≤ 1 + 2 * B.thickness)
    (hlim : Tendsto (fun t => ψ t (B.point i (z, 2))) atTop (𝓝 (B.point j (w, 0)))) :
    ∃ b₀, ∀ b, b₀ ≤ b → g - 22 * κ ≤ ∫ t in 0..b, G (ψ t (B.point i (z, 2))) := by
  have hε := B.thickness_pos
  have hε1 := B.thickness_le_one
  have hM := B.speed_pos
  have hW : WellFounded fun y x => B.Passes x y :=
    wellFounded_iff_isEmpty_descending_chain.2 ⟨fun f => h.not_passes f.1 f.2⟩
  generalize hx : B.point i (z, 2) = x at hlim ⊢
  induction x using hW.induction generalizing i z with
  | h x ih =>
  subst hx
  set x : M := B.point i (z, 2)
  have hout : x ∈ B.outer := .inr (mem_iUnion.2 ⟨i, _, ⟨rfl, hz⟩, rfl⟩)
  obtain ⟨m, p, hp⟩ := h.exists_enters x hout
  obtain ⟨hp2, hpn, s, hs, hsx, hcore⟩ := id hp
  have hpb : p ∈ box B.thickness := ⟨hpn, by rw [hp2]; norm_num⟩
  have hψs : ψ s x = B.point m p := by
    rw [← hsx]
    exact B.flow_eq hψ hs hcore
      (B.eventually_notMem_core (.inr (mem_iUnion.2 ⟨i, _, ⟨.inl rfl, hz⟩, rfl⟩)))
      (B.eventually_notMem_core (.inr (mem_iUnion.2 ⟨m, p, ⟨.inr hp2, hpn⟩, hsx.symm⟩)))
  have hg := hgain i z m p s hz hp2 hpn hs hsx hcore
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow hε (2 / B.halfHeight) (B.isTurning m).contDiff
  set γ : ℝ → ℂ × ℝ := fun τ => Θ τ p
  have hγ : ∀ τ, HasDerivAt γ
      (spaceField B.thickness (2 / B.halfHeight) (B.turning m) (γ τ)) τ := fun τ => hΘ τ p
  have hγ0 : γ 0 = p := hΘ0 p
  have hγ2 : (γ 0).2 = -2 := by rw [hγ0, hp2]
  -- a piece of the orbit in the box
  have hbox : ∀ b, 0 ≤ b → (∀ τ ∈ Icc 0 b, γ τ ∈ box B.thickness ∧ 1 ≤ ‖(γ τ).1‖) →
      -(22 * κ) ≤ ∫ t in 0..b, G (ψ t (ψ s x)) := fun b hb h2 => by
    refine (neg_le_integral_point hκ (hcost m) hγ hb h2).trans_eq
      (intervalIntegral.integral_congr fun τ hτ => ?_)
    rw [uIcc_of_le hb] at hτ
    have h3 := B.flow_point hψ m hγ hτ.1 fun σ hσ => (h2 σ ⟨hσ.1, hσ.2.trans hτ.2⟩).1
    rw [sub_zero, hγ0, ← hψs] at h3
    simp only [h3]
  rcases lt_trichotomy ‖(γ 0).1‖ B.radius with h1 | h1 | h1
  · -- the orbit does not go to a sink
    have h2 := tendsto_nhds_unique hlim (hp.tendsto_sink hψ hout (by rwa [hγ0] at h1))
    have h3 := congrArg Prod.snd
      (eq_of_point_eq (B.mem_box_rim hw) (B.mem_box_axis (by norm_num)) h2).2
    norm_num at h3
  · -- the orbit ends in this box
    obtain ⟨v, hv, -, h2⟩ := B.isThreshold.tendsto_rim (B.isTurning m) hγ hγ2 h1
    have h3 : Tendsto (fun τ => toPlane (γ τ)) atTop (𝓝 (1, 0)) := by
      have h3 := (contDiff_toPlane.continuous.tendsto (v, 0)).comp h2
      rwa [toPlane, normSq_eq_norm_sq, hv, one_pow] at h3
    refine ⟨s, fun b hb => ?_⟩
    rw [integral_orbit_eq_add hψ hG x s b]
    have h4 := hbox (b - s) (sub_nonneg.2 hb) fun τ hτ =>
      ⟨mem_box_of_tendsto hε hε1 hM (B.isTurning m).contDiff hγ h2 (hγ0 ▸ hpb) hτ.1, by
        have h4 := one_le_fst_of_tendsto_saddle (fun τ => hasDerivAt_plane (hγ τ)) hε hM
          (fun τ => normSq_nonneg _) h3 (a := 0) (by rw [toPlane, hγ2]; norm_num) hτ.1
        rw [toPlane, normSq_eq_norm_sq] at h4
        exact (one_le_sq_iff₀ (norm_nonneg _)).1 h4⟩
    linarith
  · -- the orbit passes
    obtain ⟨b, hb, hb2, hbn, h2⟩ := B.isThreshold.exists_top (B.isTurning m) hγ hγ2 h1
    have hbx : ∀ τ ∈ Icc 0 b, γ τ ∈ box B.thickness := fun τ hτ =>
      ⟨normSq_le hε hε1 (B.isTurning m).contDiff hγ (σ := 0) (hγ0 ▸ hpn) τ,
        le_height hε hε1 hM (B.isTurning m).contDiff hγ hγ2.ge hτ.1,
        height_le hε hε1 hM (B.isTurning m).contDiff hγ hb2.le hτ.2⟩
    have hy := B.flow_point hψ m hγ hb.le hbx
    rw [sub_zero, hγ0, ← hψs] at hy
    have hγb : γ b = ((γ b).1, 2) := Prod.ext rfl hb2
    obtain ⟨b₀, hb₀⟩ := ih (B.point m (γ b)) ⟨m, p, γ b, hp, hγ0 ▸ h1, hb2, hγ0 ▸ hbn, by
      have h3 := mem_arc (B.isTurning m) hγ hb.le fun τ _ =>
        (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (h2 τ)
      rwa [hγ0] at h3, rfl⟩ (i := m) (z := (γ b).1) (hbx b ⟨hb.le, le_rfl⟩).1 (by rw [← hγb]) (by
        rw [← hy]
        exact (hlim.comp (tendsto_atTop_add_const_right atTop (b + s) tendsto_id)).congr fun t => by
          rw [Function.comp_apply, id, hψ.map_add, hψ.map_add])
    refine ⟨b₀ + b + s, fun c hc => ?_⟩
    rw [integral_orbit_eq_add hψ hG x s c, integral_orbit_eq_add hψ hG (ψ s x) b (c - s), hy]
    have h4 := hbox b hb.le fun τ hτ => ⟨hbx τ hτ, h2 τ⟩
    have h5 := hb₀ (c - s - b) (by linarith)
    linarith

end Pieces

variable {M : ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N}

/-- **An orbit between saddles on rims** runs in a rim or comes to the top of the first box, and
stays out of the unit cylinder until then. -/
theorem exists_top_or_rim {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField)
    {i j : Fin N} {w w' : ℂ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) {x : M.carrier}
    (h : Tendsto (fun t => ψ t x) atBot (𝓝 (B.point i (w, 0))))
    (h' : Tendsto (fun t => ψ t x) atTop (𝓝 (B.point j (w', 0)))) :
    (∃ v, ‖v‖ = 1 ∧ x = B.point i (v, 0)) ∨ ∃ (γ : ℝ → ℂ × ℝ) (b : ℝ), (∀ τ, HasDerivAt γ
      (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ)) τ) ∧ (γ b).2 = 2 ∧
        ∀ τ ≤ b, γ τ ∈ box B.thickness ∧ 1 ≤ ‖(γ τ).1‖ ∧ ψ τ x = B.point i (γ τ) := by
  have hε := B.thickness_pos
  have hM := B.speed_pos
  have hsrc := (B.chart i).open_source.mem_nhds (B.point_mem_source i (B.mem_box_rim hw))
  have hcoord : Tendsto (fun t => B.coord i (ψ t x)) atBot (𝓝 (w, 0)) := by
    have h1 := ((B.continuousOn_coord i).continuousAt hsrc).tendsto.comp h
    rwa [B.coord_point i (B.mem_box_rim hw)] at h1
  have hin : ∀ᶠ p : ℂ × ℝ in 𝓝 (w, 0), p ∈ box B.thickness := by
    have h1 : IsOpen {p : ℂ × ℝ | normSq p.1 < 1 + 2 * B.thickness ∧ p.2 ∈ Ioo (-2) 2} :=
      (isOpen_lt (continuous_normSq.comp continuous_fst) continuous_const).inter
        (isOpen_Ioo.preimage continuous_snd)
    filter_upwards [h1.mem_nhds ⟨by rw [normSq_eq_norm_sq, hw]; linarith, by norm_num⟩] with p hp
    exact ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  obtain ⟨t₀, ht₀⟩ := ((h.eventually hsrc).and (hcoord.eventually hin)).exists_forall_of_atBot
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow hε (2 / B.halfHeight) (B.isTurning i).contDiff
  set γ : ℝ → ℂ × ℝ := fun τ => Θ (τ - t₀) (B.coord i (ψ t₀ x))
  have hγ : ∀ τ, HasDerivAt γ (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ)) τ :=
    fun τ => (hΘ (τ - t₀) _).comp_sub_const τ t₀
  have hγ0 : γ t₀ = B.coord i (ψ t₀ x) := by simp [γ, hΘ0]
  have hearly : ∀ t ≤ t₀, γ t = B.coord i (ψ t x) := fun t ht =>
    FlowOrbit.eqOn_of_hasDerivWithinAt ((contDiff_spaceField _ _ (B.isTurning i).contDiff).of_le
      (by simp)) (a := t) (b := t₀) (c := t₀) ⟨ht, le_rfl⟩ (fun s _ => (hγ s).hasDerivWithinAt)
      (fun s hs => (hasDerivAt_coord hψ i (ht₀ s hs.2).1).hasDerivWithinAt) hγ0 ⟨le_rfl, ht⟩
  have hbot : Tendsto (fun τ => toPlane (γ τ)) atBot (𝓝 (1, 0)) := by
    have h1 := (contDiff_toPlane.continuous.tendsto (w, 0)).comp hcoord
    rw [toPlane, normSq_eq_norm_sq, hw, one_pow] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_le_atBot t₀] with t ht
    rw [hearly t ht]
    rfl
  have hψγ : ∀ t, (∀ τ ∈ Icc t₀ t, γ τ ∈ box B.thickness) → ψ t x = B.point i (γ t) :=
    fun t ht => by
    rcases le_total t t₀ with h1 | h1
    · rw [hearly t h1, B.point_coord i (ht₀ t h1).1]
    · have h2 := B.flow_point hψ i hγ h1 ht
      rwa [hγ0, B.point_coord i (ht₀ t₀ le_rfl).1, ← hψ.map_add, sub_add_cancel] at h2
  have hp : ∀ τ, HasDerivAt (fun σ => toPlane (γ σ))
      (planeField B.thickness (2 / B.halfHeight) (toPlane (γ τ))) τ :=
    fun τ => hasDerivAt_plane (hγ τ)
  have hbox0 : ∀ τ ≤ t₀, γ τ ∈ box B.thickness := fun τ hτ => hearly τ hτ ▸ (ht₀ τ hτ).2
  rcases fate_box hε B.thickness_le_one hM hγ (B.isTurning i) (hbox0 t₀ le_rfl) with
    ⟨b, hb, hb2, hbox⟩ | ⟨p, hpz, hlim, hbox⟩
  · refine .inr ⟨γ, b, hγ, hb2, fun τ hτ =>
      ⟨?_, ?_, hψγ τ fun σ hσ => hbox σ ⟨hσ.1, hσ.2.trans hτ⟩⟩⟩
    · rcases le_total τ t₀ with h1 | h1
      exacts [hbox0 τ h1, hbox τ ⟨h1, hτ⟩]
    · have h1 := one_le_fst_of_tendsto_saddle_atBot hp hε hM (fun σ => normSq_nonneg _) hbot
        (b := b) (by rw [toPlane, hb2]; norm_num) hτ
      rw [toPlane, normSq_eq_norm_sq] at h1
      exact (one_le_sq_iff₀ (norm_nonneg _)).1 h1
  · left
    have hall : ∀ t, ψ t x = B.point i (γ t) := fun t => hψγ t fun τ hτ => hbox τ hτ.1
    have hpb : p ∈ box B.thickness := (isCompact_box B.thickness).isClosed.mem_of_tendsto hlim
      ((eventually_ge_atTop t₀).mono hbox)
    have h1 : B.point i p = B.point j (w', 0) := by
      refine tendsto_nhds_unique ((B.continuousAt_point i hpb).tendsto.comp hlim) ?_
      exact h'.congr hall
    have h2 := (eq_of_point_eq hpb (B.mem_box_rim hw') h1).2
    have h3 := (contDiff_toPlane.continuous.tendsto p).comp hlim
    rw [h2, toPlane, normSq_eq_norm_sq, hw', one_pow] at h3
    have h4 := eq_of_tendsto_saddle hp hε hM (fun σ => normSq_nonneg _) h3 hbot 0
    refine ⟨(γ 0).1, ?_, ?_⟩
    · have h5 : normSq (γ 0).1 = 1 := congrArg Prod.fst h4
      rw [normSq_eq_norm_sq] at h5
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5
    · rw [show ((γ 0).1, (0 : ℝ)) = γ 0 from Prod.ext rfl (congrArg Prod.snd h4).symm, ← hall,
        hψ.map_zero]

end FurtherProofs.TautFoliation.RimField.FlowBoxes

end
