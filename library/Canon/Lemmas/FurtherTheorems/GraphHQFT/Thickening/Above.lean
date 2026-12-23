/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.CouponChart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.CouponPair

/-!
# Points above a coupon

An isotopy that keeps a coupon keeps the points close above its interior above it.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.eventually_above`: the points stay above the coupon.
-/

open Set Filter Function Topology RibbonGraphB
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph within)
open FieldTheoryResults.SurgeryHQFT (box)

/-- A continuous injective map of the unit square keeps the interior. -/
theorem mapsTo_openSquare_of_injOn {α : ℝ × ℝ → ℝ × ℝ} (hm : MapsTo α unitSquare unitSquare)
    (hc : ContinuousOn α unitSquare) (hi : InjOn α unitSquare) :
    MapsTo α openSquare openSquare := by
  have hs : openSquare ⊆ unitSquare := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have h := interior_maximal ((hm.mono_left hs).image_subset)
    (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (isOpen_Ioo.prod isOpen_Ioo) (hc.mono hs)
      (hi.mono hs))
  rw [interior_unitSquare] at h
  exact fun x hx => h (mem_image_of_mem _ hx)

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W}

/-- An isotopy that carries a coupon with its box to another one, and keeps the coupon, keeps the
points above its interior above it. -/
theorem eventually_above {J : unitInterval → W.W → W.W}
    (hJ : Continuous fun p : unitInterval × W.W => J p.1 p.2) (hi : ∀ u, Injective (J u))
    {c : Fin Γ.coupons} {c' : Fin Γ'.coupons}
    (hJ₁ : ∀ p ∈ box, J 1 (Γ.coupon c p) = Γ'.coupon c' p)
    (hJs : ∀ u, J u '' (Γ.coupon c '' (sheet '' unitSquare)) =
      Γ'.coupon c' '' (sheet '' unitSquare))
    {x : ℝ × ℝ} (hx : x ∈ openSquare) : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ u,
      J u (Γ.coupon c (x.1, x.2, z)) ∈ Γ'.coupon c' '' {p ∈ box | 0 < p.2.2} := by
  have C' := (nonempty_thickChart (Γ'.isThick_coupon c')).some
  have hxs : x ∈ unitSquare := ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
  -- the part of the box over the interior
  set O : Set (ℝ × ℝ × ℝ) := {p | shadow p ∈ openSquare ∧ |p.2.2| < 1} with hO
  have hOo : IsOpen O := ((isOpen_Ioo.prod isOpen_Ioo).preimage shadow.continuous).inter
    (isOpen_lt (f := fun p : ℝ × ℝ × ℝ => |p.2.2|) (by fun_prop) continuous_const)
  have hOb : O ⊆ box := fun p hp =>
    ⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2, abs_le.1 hp.2.le⟩
  have hV : IsOpen (Γ'.coupon c' '' O) := by
    simpa [within_empty] using C'.isOpen_image_of_subset hOo (hOb.trans C'.box_subset)
  have hinv : ∀ p ∈ box, C'.inv (Γ'.coupon c' p) = p := fun p hp =>
    C'.inv_apply p ⟨C'.box_subset hp, by simp [within_empty]⟩
  have hinvc : ContinuousOn C'.inv (Γ'.coupon c' '' box) := C'.continuousOn_inv.mono
    (image_mono fun p hp => ⟨C'.box_subset hp, by simp [within_empty]⟩)
  have hxV : ∀ u, J u (Γ.coupon c (sheet x)) ∈ Γ'.coupon c' '' O := fun u => by
    have key : ∀ y ∈ unitSquare, shadow (C'.inv (J u (Γ.coupon c (sheet y)))) ∈ unitSquare ∧
        Γ'.coupon c' (sheet (shadow (C'.inv (J u (Γ.coupon c (sheet y)))))) =
          J u (Γ.coupon c (sheet y)) := fun y hy => by
      obtain ⟨_, ⟨y', hy', rfl⟩, h⟩ := (hJs u).subset
        (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ hy)))
      rw [← h, hinv _ (sheet_mem_box hy')]
      exact ⟨hy', rfl⟩
    have h := mapsTo_openSquare_of_injOn
      (α := fun y => shadow (C'.inv (J u (Γ.coupon c (sheet y))))) (fun y hy => (key y hy).1) ?_
      (fun y hy y' hy' h => ?_) hx
    · exact ⟨sheet (shadow (C'.inv (J u (Γ.coupon c (sheet x))))), ⟨h, by simp⟩, (key x hxs).2⟩
    · refine shadow.continuous.comp_continuousOn (hinvc.comp ?_ fun y hy => ?_)
      · exact (hJ.comp (f := fun w => (u, w)) (by fun_prop)).comp_continuousOn
          ((Γ.continuousOn_thick (.inr c)).comp sheet.continuous.continuousOn
            fun y hy => sheet_mem_box hy)
      · rw [← (key y hy).2]
        exact mem_image_of_mem _ (sheet_mem_box (key y hy).1)
    · have h₁ := hi u ((key y hy).2.symm.trans ((congrArg (fun a => Γ'.coupon c' (sheet a)) h).trans
        (key y' hy').2))
      exact congrArg shadow (Γ.injOn_thick (.inr c) (sheet_mem_box hy) (sheet_mem_box hy') h₁)
  -- for small heights the paths stay over the interior
  have hxO : sheet x ∈ O := ⟨hx, by simp⟩
  have h₁ : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ u ∈ (univ : Set unitInterval),
      J u (Γ.coupon c (x.1, x.2, z)) ∈ Γ'.coupon c' '' O := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    have h₂ : ContinuousAt (Γ.coupon c) (sheet x) := (Γ.continuousOn_thick (.inr c)).continuousAt
      (Filter.mem_of_superset (hOo.mem_nhds hxO) hOb)
    have h₃ : ContinuousAt (fun q : ℝ × unitInterval => J q.2 (Γ.coupon c (x.1, x.2, q.1)))
        (0, u) := hJ.continuousAt.comp (continuousAt_snd.prodMk
        (h₂.comp_of_eq (f := fun q : ℝ × unitInterval => (x.1, x.2, q.1)) (by fun_prop) rfl))
    exact h₃.eventually_mem (hV.mem_nhds (hxV u))
  filter_upwards [nhdsWithin_le_nhds h₁, Ioo_mem_nhdsGT one_pos] with z hz hz₁
  have hzb : (x.1, x.2, z) ∈ box := ⟨hxs.1, hxs.2, by linarith [hz₁.1], hz₁.2.le⟩
  -- the height over the coupon
  have hk : Continuous fun u => (C'.inv (J u (Γ.coupon c (x.1, x.2, z)))).2.2 :=
    (continuous_snd.comp continuous_snd).comp (hinvc.comp_continuous
      (hJ.comp (f := fun u => (u, Γ.coupon c (x.1, x.2, z))) (by fun_prop))
      fun u => image_mono hOb (hz u (mem_univ u)))
  have hne : ∀ u, (C'.inv (J u (Γ.coupon c (x.1, x.2, z)))).2.2 ≠ 0 := fun u h => by
    obtain ⟨p, hp, hpJ⟩ := hz u (mem_univ u)
    rw [← hpJ, hinv p (hOb hp)] at h
    have h₂ : Γ'.coupon c' p ∈ Γ'.coupon c' '' (sheet '' unitSquare) :=
      mem_image_of_mem _ ⟨shadow p, ⟨(hOb hp).1, (hOb hp).2.1⟩, Prod.ext rfl (Prod.ext rfl h.symm)⟩
    rw [hpJ, ← hJs u] at h₂
    obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, h₃⟩ := h₂
    have h₄ := Γ.injOn_thick (.inr c) (sheet_mem_box hy) hzb (hi u h₃)
    exact hz₁.1.ne (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h₄)
  have hpos : ∀ u, 0 < (C'.inv (J u (Γ.coupon c (x.1, x.2, z)))).2.2 := fun u => by
    by_contra! h
    obtain ⟨v, -, hv⟩ := isPreconnected_univ.intermediate_value (mem_univ u) (mem_univ 1)
      hk.continuousOn ⟨h, by rw [hJ₁ _ hzb, hinv _ hzb]; exact hz₁.1.le⟩
    exact hne v hv
  intro u
  obtain ⟨p, hp, hpJ⟩ := hz u (mem_univ u)
  refine ⟨p, ⟨hOb hp, ?_⟩, hpJ⟩
  have := hpos u
  rwa [← hpJ, hinv p (hOb hp)] at this

end FurtherTheorems.GraphHQFT.Thickening

end
