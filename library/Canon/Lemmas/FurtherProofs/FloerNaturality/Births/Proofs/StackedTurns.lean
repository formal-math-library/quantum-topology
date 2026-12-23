/-
Half a turn of a band near a second handle below a foot of the first one.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedGroup
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bodies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CapMotions
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SquareMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedArcs

/-!
# Half a turn near the second handle

Two handles stand on one band, the second one below a foot of the first. Half a turn of the band
near the second handle exchanges its feet and is the identity near the first one. So it comes from
the surfaces with one and with both handles, and it exchanges the two round dual circles of the
second handle.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsStacked.exists_isHalfTurn`;
* `FurtherProofs.FloerNaturality.Cut.IsHalfTurn.image_round`.
-/

noncomputable section

open Set Filter Function Topology Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- **Half a turn of the middle of a band**, with one profile for all bands. -/
theorem exists_halfTurn_profile : ∃ ρ : ℝ → ℝ, Continuous ρ ∧ (∀ s, |s| ≤ 1 / 4 → ρ s = 1 / 2) ∧
    (∀ s, 1 / 2 ≤ |s| → ρ s = 0) ∧ ∀ {F : BasedSurface} {B : ℝ × ℝ → F}, IsAnnularBand (𝓡 2) B →
      F.point ∉ range B → ∃ r : Diffeo F F, r.IsTrivial ∧ (∀ x s, r (B (x, s)) = B (x + ρ s, s)) ∧
        ∀ y ∉ range B, r y = y := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hβ0 : ∀ s : ℝ, 1 / 2 ≤ |s| → β s = 0 := fun s hs =>
    β.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  refine ⟨fun s => β s * (1 / 2), β.continuous.mul continuous_const, fun s hs => ?_,
    fun s hs => by simp only [hβ0 s hs, zero_mul], fun {F B} hB hw => ?_⟩
  · simp only [β.one_of_mem_closedBall (x := s) (by
      rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]), one_mul]
  have hw' : ContDiff ℝ ∞ fun q : ℝ × ℝ => β q.2 := β.contDiff.comp contDiff_snd
  obtain ⟨g', hg, hout, hP⟩ := hB.exists_isotopy_displace (w := fun q : ℝ × ℝ => β q.2) hw'
    (fun q => by simp) (r := 1 / 2) (fun q => hβ0 q.2) (1 / 2, 0) fun q => by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => β q.2)
        (deriv β q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      ((β.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt).comp_hasFDerivAt q
        hasFDerivAt_snd
    rw [h1.fderiv]
    simp
  have hiso := hP {F.point} fun q hq => (hw ⟨q, hq⟩).elim
  obtain ⟨g, rfl⟩ := exists_diffeo_of_isSmoothlyIsotopicToId hiso rfl
  exact ⟨g, hiso, fun x s => (hg _).trans (congrArg B (by ext <;> simp)), hout⟩

namespace Cut

variable {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
  {h : Diffeo L'.base L.base} {B : ℝ × ℝ → L.base}

/-- **The band near the second handle**, off the new points of the first one. -/
theorem IsStacked.exists_lowerBand (hS : K.IsStacked K' L' L h B) : ∃ B₁ : ℝ × ℝ → L.base,
    IsAnnularBand (𝓡 2) B₁ ∧ range B₁ ⊆ range B ∩ L.cap.centresᶜ ∧
      ∀ x s, |s| ≤ 1 / 2 → B₁ (x, s) = B (x, s - 1) := by
  obtain ⟨σ, hσ, hσ', hσi, hσr⟩ :=
    SmoothReparam.exists_clamp (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  refine ⟨B ∘ Prod.map id fun u => σ u - 1, Band.isAnnularBand_comp_prod hS.isAnnularBand
    contDiff_id (fun _ => rfl) (fun x => by simp) (hσ.sub contDiff_const)
      fun y => by simpa using hσ' y, ?_, fun x s hs => by simp [hσi s hs]⟩
  rintro _ ⟨q, rfl⟩
  refine ⟨⟨_, rfl⟩, hS.apply_notMem fun h0 => ?_⟩
  have h1 : σ q.2 - 1 = 0 := h0
  linarith [(abs_lt.1 (hσr q.2)).2]

/-- **Half a turn near the second handle** exists. -/
theorem IsStacked.exists_isHalfTurn (hS : K.IsStacked K' L' L h B) :
    ∃ g g₁ g₂ r ρ, K.IsHalfTurn K' L' L h B g g₁ g₂ r ρ := by
  obtain ⟨ρ, hρ, hρ1, hρ0, hturn⟩ := exists_halfTurn_profile
  obtain ⟨B₁, hB₁, hsub, hBB⟩ := hS.exists_lowerBand
  have hcen : range B₁ ⊆ L.cap.centresᶜ := hsub.trans inter_subset_right
  have hw : L.base.point ∉ range B₁ := fun h => (hS.range_subset (hsub h).1).1 rfl
  have hD₁ := CutAndCap.isAnnularBand_invFun_comp (c := L.cap) hB₁ hcen
  have hDB : ∀ q, L.cap.toFun (L.cap.invFun (B₁ q)) = B₁ q := fun q =>
    L.cap.rightInvOn (hcen ⟨q, rfl⟩)
  obtain ⟨r, hr, hrB, hrout⟩ := hturn hB₁ hw
  obtain ⟨g₂, hg₂, hgD, hgout⟩ := hturn (F := K'.base) hD₁ fun ⟨q, hq⟩ =>
    hw ⟨q, (hDB q).symm.trans (congrArg L.cap.toFun hq)⟩
  -- the half turn on the whole band
  have hrB' : ∀ x s, r (B (x, s)) = B (x + ρ (s + 1), s) := fun x s => by
    by_cases hs : |s + 1| ≤ 1 / 2
    · have h1 : ∀ x, B₁ (x, s + 1) = B (x, s) := fun x => by rw [hBB x _ hs, add_sub_cancel_right]
      rw [← h1, hrB, h1]
    rw [hρ0 _ (not_le.1 hs).le, add_zero]
    by_cases hB : B (x, s) ∈ range B₁
    · obtain ⟨⟨y, u⟩, hu⟩ := hB
      have h2 : 1 / 2 ≤ |u| := le_of_not_ge fun h2 => hs (by
        have h1 := (hS.isAnnularBand.injective_mod _ _ ((hBB y u h2).symm.trans hu)).1
        rwa [show s = u - 1 from h1.symm, sub_add_cancel])
      rw [← hu, hrB, hρ0 _ h2, add_zero]
    · exact hrout _ hB
  have hL : L.Induces L g₂ r := by
    refine ⟨(image_congr fun x hx => hgout x ?_).trans (image_id' _), fun x hx => ?_⟩
    · rintro ⟨q, rfl⟩
      exact L.cap.mapsTo_invFun (hcen ⟨q, rfl⟩) hx
    · by_cases hxD : x ∈ range (L.cap.invFun ∘ B₁)
      · obtain ⟨q, rfl⟩ := hxD
        rw [hgD]
        exact (congrArg r (hDB _)).trans ((hrB _ _).trans (hDB _).symm)
      · rw [hgout x hxD]
        exact hrout _ fun ⟨q, hq⟩ => hxD ⟨q, (congrArg L.cap.invFun hq).trans (L.cap.leftInvOn hx)⟩
  -- the surface with both handles
  have hhalf : ∀ᶠ s in 𝓝 (-1 : ℝ), ρ (s + 1) = 1 / 2 := by
    filter_upwards [Metric.closedBall_mem_nhds (-1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    exact hρ1 _ (by simpa [Real.dist_eq] using Metric.mem_closedBall.1 hs)
  have hR : Tendsto (fun v : EuclideanSpace ℝ (Fin 2) => !₂[-v 0, v 1]) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => !₂[-v 0, v 1] := by fun_prop
    refine h1.tendsto' 0 0 ?_
    ext i
    fin_cases i <;> simp
  obtain ⟨g, hg⟩ := exists_induces_of_reflect (K := K') g₂ fun b => by
    filter_upwards [hS.isBelow b, hR.eventually (hS.isBelow !b),
      eventually_foot_ne b (neg_ne_zero.2 one_ne_zero),
      eventually_halfTurn_foot hS.isAnnularBand (r := r) (s := -1) (by
        filter_upwards [hhalf] with s hs x
        rw [hrB', hs]) b] with v h1 h2 h3 h4
    rw [h1, h2, hL.apply_invFun (hS.apply_notMem h3), h4]
  obtain ⟨g₁, hg₁, hL'⟩ := hS.isSquare.symm.exists_induces hS.isSquare.symm hg hL
  refine ⟨g, g₁, g₂, r, fun s => ρ (s + 1), hg₁, hg, hL, hL', hg₂, hr, by fun_prop, hrB', hhalf,
    fun s hs => hρ0 _ ?_, fun z hz => ?_⟩
  · rw [abs_of_nonneg] <;> linarith
  -- the half turn is the identity near the feet of the first handle
  have hzL : z ∉ L'.curve.range := Set.disjoint_left.1 hS.disjoint_centres hz
  obtain ⟨b, rfl⟩ : z ∈ range fun b => K.disc b 0 := K.range_disc_zero ▸ hz
  have hz' : h (L'.cap.toFun (K.disc b 0)) = L.disc b 0 := (hS.eventually_disc b).self_of_nhds
  have hr1 : ∀ᶠ y in 𝓝 (L.disc b 0), r y = y := by
    filter_upwards [(Band.isClosed_image_strip hB₁).isOpen_compl.mem_nhds (x := L.disc b 0)
      fun ⟨q, _, hq⟩ => hcen ⟨q, hq⟩ (L.range_disc_zero ▸ ⟨b, rfl⟩)] with y hy
    by_cases hyB : y ∈ range B₁
    · obtain ⟨⟨x, s⟩, rfl⟩ := hyB
      rw [hrB, hρ0 s (le_of_not_ge fun h1 => hy ⟨(x, s), ⟨trivial, abs_le.1 h1⟩, rfl⟩), add_zero]
    · exact hrout y hyB
  rw [← hz'] at hr1
  filter_upwards [((h.toDiffeomorph.continuous.continuousAt.comp
      (CutAndCap.contMDiffAt_toFun hzL).continuousAt).eventually hr1),
    L'.curve.isCompact_range.isClosed.isOpen_compl.mem_nhds hzL] with y hy hyL
  refine L'.cap.leftInvOn.injOn (hL'.apply_notMem hyL) hyL ((hL'.apply_toFun y hyL).symm.trans ?_)
  exact (congrArg h.toDiffeomorph.symm hy).trans (h.toDiffeomorph.symm_apply_apply _)

/-- **Half a turn near the second handle exchanges its round dual circles.** -/
theorem IsHalfTurn.image_round (hS : K.IsStacked K' L' L h B) {g : Diffeo F F}
    {g₁ : Diffeo K.base K.base} {g₂ : Diffeo K'.base K'.base} {r : Diffeo L.base L.base} {ρ : ℝ → ℝ}
    (hg : K.IsHalfTurn K' L' L h B g g₁ g₂ r ρ) {m m' : K'.Dual} {μ μ' : L'.Dual}
    (hm : m.IsCarried μ) (hm' : m'.IsCarried μ')
    (ha : m.arc = L.cap.invFun '' (B '' (Icc 0 (1 / 2) ×ˢ {-1})))
    (ha' : m'.arc = L.cap.invFun '' (B '' (Icc (1 / 2) 1 ×ˢ {-1}))) :
    g '' m.curve.range = m'.curve.range ∧ g₁ '' μ.curve.range = μ'.curve.range := by
  have h1 : g '' m.curve.range = m'.curve.range := by
    have key : ∀ x : ℝ, g₂ (L.cap.invFun (B (x, -1))) = L.cap.invFun (B (x + 1 / 2, -1)) :=
      fun x => by
        rw [hg.induces.apply_invFun (hS.apply_notMem (by simp)), hg.apply_band,
          hg.eq_half.self_of_nhds]
    refine hg.induces₂.image_eq_of_arc ?_
    rw [ha, ha']
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, ⟨⟨x, s⟩, ⟨hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨(x + 1 / 2, -1), ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩, rfl⟩,
        (key x).symm⟩
    · rintro _ ⟨_, ⟨⟨x, s⟩, ⟨hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨(x - 1 / 2, -1), ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩, rfl⟩,
        rfl⟩, ?_⟩
      rw [key, sub_add_cancel]
  refine ⟨h1, ?_⟩
  rw [← hm.image_curve, ← hm'.image_curve, ← h1]
  refine (image_image _ _ _).trans ((image_congr fun x hx => ?_).trans (image_image _ _ _).symm)
  exact hg.induces₁.apply_toFun x (Set.disjoint_left.1 hm.disjoint hx)

end Cut

end FurtherProofs.FloerNaturality

end
