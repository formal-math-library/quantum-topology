/-
Discs round a mark of converging stable curves.
-/
import Canon.Lemmas.GromovWitten.Tangent.LiftCoordinate

/-!
# Discs round a mark of converging curves

Let stable curves converge, and let embedded discs round the marks `i` of these curves converge off
their centres.  Then the derivatives at the centres converge as tangent vectors at the mark.  When
the discs shrink to the mark of the limit instead, these tangent vectors tend to zero.

## Main definitions

* `GromovWitten.IsMarkDisc`: discs round a mark.
* `GromovWitten.TendsToDisc`: convergence off the centre.

## Main results

* `GromovWitten.TendsToLift.tendsto_frame_curveDeriv`: tangent vectors of converging discs.
* `GromovWitten.TendsToLift.tendsto_frame_zero`: tangent vectors of discs that shrink to the mark.
-/

open Set Metric Filter Topology StableMappingClass.Moduli StableMappingClass.Recon RiemannSurface
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n d : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} {K : CurveChart c}
  {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier}
  {i : Fin n} {R : ℝ}

/-- The map `p` embeds the disc of radius `R` **as a disc round the mark** `i`. -/
structure IsMarkDisc (C : StableNodalCurve g n) (i : Fin n) (R : ℝ) (p : ℂ → C.carrier) :
    Prop where
  mdifferentiableAt : ∀ z, ‖z‖ < R → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p z
  isOpenEmbedding : IsOpenEmbedding ((ball 0 R).domRestrict p)
  apply_zero : p 0 = C.mark i

/-- A smaller disc is one too. -/
theorem IsMarkDisc.mono {p : ℂ → C.carrier} (hp : IsMarkDisc C i R p) {R' : ℝ} (hR : R' ≤ R) :
    IsMarkDisc C i R' p where
  mdifferentiableAt z hz := hp.mdifferentiableAt z (hz.trans_le hR)
  isOpenEmbedding := hp.isOpenEmbedding.comp (.inclusion (ball_subset_ball hR)
    (isOpen_ball.preimage continuous_subtype_val))
  apply_zero := hp.apply_zero

/-- The discs `p k` of converging curves **tend to the disc** `p₀` off the centre. -/
def TendsToDisc (h : ∀ k, C.carrier → (D k).carrier) (R : ℝ) (p : ∀ k, ℂ → (D k).carrier)
    (p₀ : ℂ → C.carrier) : Prop :=
  ∀ z ≠ 0, ‖z‖ < R → ∀ V ∈ 𝓝 (p₀ z), ∃ N ∈ 𝓝 z, ∀ᶠ k in atTop, MapsTo (p k) N (h k '' V)

/-- The tangent vector of a disc in the frame of a lift. -/
theorem ChartLift.frame_curveDeriv (q : ChartLift K C) {p : ℂ → C.carrier} (hR : 0 < R)
    (hp : IsMarkDisc C i R p) (v : ℂ) :
    q.frame i (curveDeriv p 0 v) = deriv (fun z => q.coord i (p z)) 0 * v := by
  have h1 := q.mdifferentiableAt_coord (q.inDisc_mark (i := i))
  rw [← q.curveDeriv_coord, ← hp.apply_zero]
  rw [← hp.apply_zero] at h1
  refine (curveDeriv_comp_at h1 (hp.mdifferentiableAt 0 (by simpa)) v).symm.trans ?_
  rw [curveDeriv, mfderiv_eq_fderiv]
  exact (fderiv_eq_smul_deriv v).trans (mul_comm _ _)

variable {r : ∀ k, ChartLift K (D k)} {s : ChartLift K C}
  {H : ∀ k, (K.curve s.point).carrier → (K.curve (r k).point).carrier}
  {p : ∀ k, ℂ → (D k).carrier} {p₀ : ℂ → C.carrier} {y : ℕ → ℂ} {y₀ : ℂ}

/-- **Tangent vectors of converging discs converge.** -/
theorem TendsToLift.tendsto_frame_curveDeriv (hr : TendsToLift h r s H) (hR : 0 < R)
    (hp : ∀ k, IsMarkDisc (D k) i R (p k)) (hp₀ : IsMarkDisc C i R p₀) (hlim : TendsToDisc h R p p₀)
    (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun k => (r k).frame i (curveDeriv (p k) 0 (y k))) atTop
      (𝓝 (s.frame i (curveDeriv p₀ 0 y₀))) := by
  simp only [ChartLift.frame_curveDeriv _ hR (hp _), ChartLift.frame_curveDeriv _ hR hp₀]
  refine Tendsto.mul ?_ hy
  obtain ⟨R₁, hR₁, hR₁R, hin⟩ : ∃ R₁, 0 < R₁ ∧ R₁ ≤ R ∧ ∀ z, ‖z‖ < R₁ → s.InDisc i (p₀ z) := by
    have hev := (hp₀.mdifferentiableAt 0 (by simpa)).continuousAt.eventually
      (hp₀.apply_zero ▸ s.eventually_inDisc (i := i))
    obtain ⟨t, ht, ht'⟩ := nhds_basis_ball.eventually_iff.1 hev
    exact ⟨min t R, lt_min ht hR, min_le_right _ _, fun z hz =>
      ht' (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _)))⟩
  have hf : ∀ z, ‖z‖ < R₁ → DifferentiableAt ℂ (fun z => s.coord i (p₀ z)) z := fun z hz =>
    mdifferentiableAt_iff_differentiableAt.1 ((s.mdifferentiableAt_coord (hin z hz)).comp z
      (hp₀.mdifferentiableAt z (hz.trans_le hR₁R)))
  have hne : ∀ z, ‖z‖ < R₁ → z ≠ 0 → s.coord i (p₀ z) ≠ 0 := fun z hz hz0 h0 => hz0 <|
    (disc_spec (hp₀.mono hR₁R).isOpenEmbedding).2.1 (mem_ball_zero_iff.2 hz) (mem_ball_self hR₁) <|
      s.iso.toEquiv.injective <| by
        rw [← (hin z hz).familyPatch_coord.2, h0, familyPatch_zero, hp₀.apply_zero, s.isNodalIso.2]
  have hconv := exists_tendstoUniformlyOn (R' := 1 / 8) (l := atTop) (p := p)
    (q := fun k => familyPatch K.discs K.normalises i (K.param (r k).point))
    (y := fun k => familyCoord K.discs K.normalises i (K.param (r k).point))
    (f := fun z => s.coord i (p₀ z)) (fun k => ((hp k).mono hR₁R).isOpenEmbedding)
    (fun k => isOpenEmbedding_familyPatch (by norm_num))
    (fun k v hv => familyCoord_familyPatch (hv.trans (by norm_num)))
    (fun k => biholHomeomorph (r k).iso) (fun k => ?_) (fun k z hz hzr => ?_) hf
    (fun z hz => (hin z hz).familyPatch_coord.1) hR₁ ?_ ?_ fun z hz0 hz V hV => ?_
  · obtain ⟨ρ, hρ, hρR, hev, hu⟩ := hconv
    refine (((hu.mono ball_subset_closedBall).tendstoLocallyUniformlyOn).deriv (hev.mono
      fun k hk z hz => ?_) isOpen_ball).tendsto_at (mem_ball_self hρ)
    rw [mem_ball_zero_iff] at hz
    exact (mdifferentiableAt_iff_differentiableAt.1 (((r k).mdifferentiableAt_coord
      (hk z hz.le)).comp z ((hp k).mdifferentiableAt z ((hz.trans hρR).trans_le
        hR₁R)))).differentiableWithinAt
  · rw [(hp k).apply_zero, familyPatch_zero, (r k).isNodalIso.2]
    rfl
  · exact mdifferentiableAt_iff_differentiableAt.1 (((r k).mdifferentiableAt_coord hzr).comp z
      ((hp k).mdifferentiableAt z (hz.trans_le hR₁R)))
  · rw [hp₀.apply_zero, s.coord_mark]
  · refine Frequently.filter_mono (f := 𝓝[≠] 0) (Eventually.frequently ?_) nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_self hR₁))] with z hz0 hz
    exact hne z (mem_ball_zero_iff.1 hz) hz0
  · have hx := (hin z hz).familyPatch_coord
    obtain ⟨-, -, ho⟩ := disc_spec (p := familyPatch K.discs K.normalises i (K.param s.point))
      (isOpenEmbedding_familyPatch le_rfl)
    obtain ⟨O, hOV, hO, hzO⟩ := _root_.mem_nhds_iff.1
      (inter_mem hV (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx.1)))
    have hsp : p₀ z ∉ C.branchSet ∪ range C.mark := fun h' =>
      familyPatch_notMem_special (hx.1.trans (by norm_num)) (hne z hz hz0) <| by
        rw [hx.2, ← s.isNodalIso.image_special]
        exact mem_image_of_mem _ h'
    obtain ⟨N₁, hN₁, hev₁⟩ := hr.tendsToIsoBy _ hsp
      (familyPatch K.discs K.normalises i (K.param s.point) '' O) (hx.2 ▸ (ho O (fun v hv =>
        ball_subset_ball (by norm_num) (hOV hv).2) hO).mem_nhds ⟨_, hzO, rfl⟩)
    obtain ⟨N, hN, hev⟩ := hlim z hz0 (hz.trans_le hR₁R) N₁ hN₁
    refine ⟨N, hN, ?_⟩
    filter_upwards [hev₁, hev, hr.isModelLimit.apply_familyPatch] with k h₁ h₂ h₃ v hv
    obtain ⟨x, hx, hxv⟩ := h₂ hv
    obtain ⟨_, ⟨w, hw, rfl⟩, hwx⟩ := h₁ hx
    rw [h₃ i w (mem_ball_zero_iff.1 (hOV hw).2).le] at hwx
    exact ⟨w, (hOV hw).1, hwx.trans (congrArg (r k).iso.toEquiv hxv)⟩

/-- **Discs which shrink to a mark** have tangent vectors which tend to zero. -/
theorem TendsToLift.tendsto_frame_zero (hr : TendsToLift h r s H) (hD : IsNearLimit C D h)
    (hR : 0 < R) (hp : ∀ k, IsMarkDisc (D k) i R (p k))
    (hlim : ∀ S : Set C.carrier, IsCompact S → Disjoint S (C.branchSet ∪ range C.mark) →
      ∀ᶠ k in atTop, Disjoint (h k '' S) (p k '' ball 0 R)) (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun k => (r k).frame i (curveDeriv (p k) 0 (y k))) atTop (𝓝 0) := by
  have key : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z, ‖z‖ < R →
      (r k).InDisc i (p k z) ∧ ‖(r k).coord i (p k z)‖ < ε := by
    intro ε hε
    have hex : ∀ k, ∃ z, ‖z‖ < R ∧ ((r k).InDisc i (p k z) ∧ ‖(r k).coord i (p k z)‖ < ε →
        ∀ z, ‖z‖ < R → (r k).InDisc i (p k z) ∧ ‖(r k).coord i (p k z)‖ < ε) := fun k => by
      by_cases hk : ∀ z, ‖z‖ < R → (r k).InDisc i (p k z) ∧ ‖(r k).coord i (p k z)‖ < ε
      · exact ⟨0, by simpa, fun _ => hk⟩
      · obtain ⟨z, hz⟩ := not_forall.1 hk
        obtain ⟨hz, hk⟩ := Classical.not_imp.1 hz
        exact ⟨z, hz, fun h' => absurd h' hk⟩
    choose z hz hzk using hex
    have hmark : TendsToMark i h fun k => p k (z k) := fun S hS hSd => by
      filter_upwards [hlim S hS hSd] with k hk
      refine ((convex_ball (0 : ℂ) R).isPreconnected.image (p k) fun w hw =>
        ((hp k).mdifferentiableAt w (mem_ball_zero_iff.1 hw)).continuousAt.continuousWithinAt)
          |>.subset_connectedComponentIn ⟨0, mem_ball_self hR, (hp k).apply_zero⟩
            hk.subset_compl_left ⟨z k, mem_ball_zero_iff.2 (hz k), rfl⟩
    obtain ⟨h1, h2⟩ := hr.tendsto_coord hD (.inr ⟨rfl, hmark⟩) s.inDisc_mark
    rw [s.coord_mark] at h2
    filter_upwards [h1, h2.eventually (ball_mem_nhds 0 hε)] with k hk hk'
    exact hzk k ⟨hk, mem_ball_zero_iff.1 hk'⟩
  simp only [ChartLift.frame_curveDeriv _ hR (hp _)]
  suffices Tendsto (fun k => deriv (fun z => (r k).coord i (p k z)) 0) atTop (𝓝 0) by
    simpa using this.mul hy
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [key (ε / 2 * R) (by positivity)] with k hk
  have h1 := Complex.norm_deriv_le_div_of_mapsTo_ball (f := fun z => (r k).coord i (p k z)) (c := 0)
    (R₁ := R) (R₂ := ε / 2 * R) (fun z hz => ?_) (fun z hz => ?_) hR
  · rw [mul_div_cancel_right₀ _ hR.ne'] at h1
    rw [dist_zero_right]
    exact h1.trans_lt (half_lt_self hε)
  · rw [mem_ball_zero_iff] at hz
    exact (mdifferentiableAt_iff_differentiableAt.1 (((r k).mdifferentiableAt_coord
      (hk z hz).1).comp z ((hp k).mdifferentiableAt z hz))).differentiableWithinAt
  · rw [(hp k).apply_zero, ChartLift.coord_mark, mem_closedBall_zero_iff]
    exact (hk z (mem_ball_zero_iff.1 hz)).2.le

end GromovWitten
