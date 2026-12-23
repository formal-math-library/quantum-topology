/-
Pushes of a foot of the first one of two handles on a band.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedGroup
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SquareMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedHandles

/-!
# Pushes on a band with a second handle

The foot of the first handle is pushed once round the core of the band, above the second handle. The
push comes from the surfaces with one of the handles and with both of them.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsStacked.exists_push`.
-/

noncomputable section

open Set Function Filter Topology Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff unitInterval
open Surface.DehnLickorish (isAnnularBand_parallel)

namespace FurtherProofs.FloerNaturality

/-- A map that is injective on an open set with a band carries the twist along the band to the twist
along its image. -/
theorem map_twist {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] {b : ℝ × ℝ → M} {φ : M → N}
    {U : Set M} (hφ : InjOn φ U) (hb : IsAnnularBand (𝓡 2) b) (hbU : range b ⊆ U)
    (hb' : IsAnnularBand (𝓡 2) (φ ∘ b)) (n : ℤ) {x : M} (hx : x ∈ U) :
    Band.twist b n x ∈ U ∧ φ (Band.twist b n x) = Band.twist (φ ∘ b) n (φ x) := by
  by_cases h : x ∈ range b
  · obtain ⟨q, rfl⟩ := h
    rw [Band.twist_apply hb, ← comp_apply (f := φ), ← comp_apply (f := φ) (x := q),
      Band.twist_apply hb']
    exact ⟨hbU ⟨_, rfl⟩, rfl⟩
  · rw [Band.twist_of_notMem h, Band.twist_of_notMem]
    · exact ⟨hx, rfl⟩
    · rintro ⟨q, hq⟩
      exact h ⟨q, hφ (hbU ⟨q, rfl⟩) hx hq⟩

open BasedSurface

variable {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
  {h : Diffeo L'.base L.base} {B : ℝ × ℝ → L.base}

/-- **The foot of the first handle is pushed round the core of the band**, and nothing moves near
the second handle and below it. -/
theorem Cut.IsStacked.exists_push (hS : K.IsStacked K' L' L h B)
    {β : Path (L.cap.disc₂ 0 : L.base) (L.cap.disc₂ 0)} (hβ : ∀ t, β t = B (1 / 4 + t, 0)) :
    ∃ (k : Diffeo F F) (k₁ : Diffeo K.base K.base) (k₂ : Diffeo K'.base K'.base)
      (k₃ : Diffeo L.base L.base) (γ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)),
      K.Induces K k k₁ ∧ K'.Induces K' k k₂ ∧ L.Induces L k₂ k₃ ∧ L.IsFootPush β k₃ ∧
        K.IsFootPush γ k₁ ∧ (∀ t, γ t = L'.cap.invFun (h.symm (B (1 / 4 + t, 0)))) ∧
          ∀ x s, s ≤ -(1 / 2) → k₂ (L.cap.invFun (B (x, s))) = L.cap.invFun (B (x, s)) := by
  obtain ⟨κ, hκ, hκ', hκi, hκr⟩ := SmoothReparam.exists_clamp (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
  have hκ0 : κ 0 = 0 := hκi 0 (by norm_num)
  -- the band above the second handle
  let b : ℝ × ℝ → L.base := B ∘ Prod.map (fun x => 1 / 4 + x) κ
  have hb' : IsAnnularBand (𝓡 2) b := Band.isAnnularBand_comp_prod hS.isAnnularBand
    (contDiff_const.add contDiff_id) (fun x => by ring) (fun x => by simp) hκ hκ'
  have hbr : range b ⊆ L.offFoot := (range_comp_subset_range _ _).trans hS.range_subset
  have hβb : ∀ t : I, β t = b (t, 0) := fun t => (hβ t).trans (by
    show B (1 / 4 + t, 0) = B (1 / 4 + t, κ 0)
    rw [hκ0])
  obtain ⟨k₃, hk₃, hk₃b⟩ := Cut.exists_isFootPush hb' hβb hbr
  -- the band on the surface with the second handle
  have hoff : range (h.symm ∘ b) ⊆ L'.cap.centresᶜ := by
    rintro _ ⟨q, rfl⟩ hq
    rw [← L'.range_disc_zero] at hq
    obtain ⟨c, hc⟩ := hq
    have h1 : h (L'.disc c 0) = b q := (congrArg h hc).trans (h.toDiffeomorph.apply_symm_apply _)
    have h2 : (Cut.foot c (-1) 0).2 = κ q.2 := (hS.isAnnularBand.injective_mod _ _
      ((hS.eventually_disc' c).self_of_nhds.symm.trans h1)).1
    have h3 : -1 = κ q.2 := by simpa [Cut.foot] using h2
    linarith [(abs_lt.1 (hκr q.2)).1]
  have he : IsAnnularBand (𝓡 2) (L'.cap.invFun ∘ h.symm ∘ b) :=
    CutAndCap.isAnnularBand_invFun_comp (hb'.comp_of_injective h.symm.toDiffeomorph.contMDiff
      h.symm.toDiffeomorph.injective fun x =>
        (h.symm.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).bijective) hoff
  set e : ℝ × ℝ → K.base := L'.cap.invFun ∘ h.symm ∘ b
  have heL : range e ⊆ L'.curve.rangeᶜ := by
    rintro _ ⟨q, rfl⟩
    exact L'.cap.mapsTo_invFun (hoff ⟨q, rfl⟩)
  let φ : K.base → L.base := h ∘ L'.cap.toFun
  have hφe : φ ∘ e = b := funext fun q =>
    (congrArg h (L'.cap.rightInvOn (hoff ⟨q, rfl⟩))).trans (h.toDiffeomorph.apply_symm_apply _)
  have hφ : InjOn φ L'.curve.rangeᶜ := fun x hx y hy hxy =>
    L'.cap.leftInvOn.injOn hx hy (h.toDiffeomorph.injective hxy)
  have hφK : ∀ c, φ (K.disc c 0) = L.disc c 0 := fun c => (hS.eventually_disc c).self_of_nhds
  have hKL : ∀ c, K.disc c 0 ∉ L'.curve.range := fun c =>
    Set.disjoint_left.1 hS.disjoint_centres (K.range_disc_zero ▸ ⟨c, rfl⟩)
  have heK : range e ⊆ K.offFoot := by
    rintro _ ⟨q, rfl⟩
    refine ⟨fun h1 => (hbr ⟨q, rfl⟩).1 ?_, fun h1 => (hbr ⟨q, rfl⟩).2 ?_⟩
    · exact (congrFun hφe q).symm.trans ((congrArg φ h1).trans h.map_point)
    · exact (congrFun hφe q).symm.trans ((congrArg φ h1).trans (hφK true))
  have he0 : e (0, 0) = K.cap.disc₂ 0 := hφ (heL ⟨_, rfl⟩) (hKL false)
    ((congrFun hφe _).trans (((hβb 0).symm.trans β.source).trans (hφK false).symm))
  let γ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0) :=
    ⟨⟨fun t => e (t, 0), he.contMDiff.continuous.comp (by fun_prop)⟩, he0, by
      have h1 := he.periodic 0 0
      rw [zero_add] at h1
      exact h1.trans he0⟩
  obtain ⟨k₁, hk₁, hk₁e⟩ := Cut.exists_isFootPush he (γ := γ) (fun _ => rfl) heK
  -- the two pushes agree off the second handle
  have hr : ∀ {S : BasedSurface} (a : ℝ × ℝ → S) (c : ℝ) (n : ℤ) {x : S}, x ∉ range a →
      Band.twist (a ∘ Prod.map id fun s => s + c) n x = x := fun a c n _ hx =>
    Band.twist_of_notMem (fun h' => hx (range_comp_subset_range _ _ h')) n
  have hL' : L'.Induces L' k₁ (h.trans (k₃.trans h.symm)) := by
    refine ⟨?_, fun x hx => ?_⟩
    · have h1 : ∀ x ∈ L'.curve.range, k₁ x = x := fun x hx => by
        have h2 : x ∉ range e := fun h' => heL h' hx
        exact (hk₁e x).trans ((congrArg _ (hr e 1 (-1) h2)).trans (hr e (-1) 1 h2))
      exact (image_congr h1).trans (image_id' _)
    · have h1 : ∀ c : ℝ, range (e ∘ Prod.map id fun s => s + c) ⊆ L'.curve.rangeᶜ := fun c =>
        (range_comp_subset_range _ _).trans heL
      have h2 : ∀ c : ℝ, φ ∘ e ∘ Prod.map id (fun s => s + c) = b ∘ Prod.map id fun s => s + c :=
        fun c => congrArg (· ∘ Prod.map id fun s => s + c) hφe
      have h3 : ∀ (c : ℝ) (n : ℤ) {x : K.base}, x ∉ L'.curve.range →
          Band.twist (e ∘ Prod.map id fun s => s + c) n x ∉ L'.curve.range ∧
            φ (Band.twist (e ∘ Prod.map id fun s => s + c) n x) =
              Band.twist (b ∘ Prod.map id fun s => s + c) n (φ x) := fun c n x hx => by
        rw [← h2]
        exact map_twist hφ (isAnnularBand_parallel he c) (h1 c)
          ((h2 c).symm ▸ isAnnularBand_parallel hb' c) n hx
      have h4 := h3 1 (-1) hx
      have h5 : φ (k₁ x) = k₃ (φ x) := (congrArg φ (hk₁e x)).trans ((h3 (-1) 1 h4.1).2.trans
        ((congrArg _ h4.2).trans (hk₃b _).symm))
      exact (congrArg h.symm h5.symm).trans (h.toDiffeomorph.symm_apply_apply _)
  obtain ⟨k, hk, -⟩ := K.exists_induces_of_eventually_eq k₁ hk₁.eventually_eq
  obtain ⟨k₂, hk₂, hL⟩ := hS.isSquare.exists_induces hS.isSquare hk hL'
  have h3 : h.symm.trans ((h.trans (k₃.trans h.symm)).trans h) = k₃ := Diffeo.ext fun y =>
    (h.toDiffeomorph.apply_symm_apply _).trans
      (congrArg k₃ (h.toDiffeomorph.apply_symm_apply y))
  rw [h3] at hL
  refine ⟨k, k₁, k₂, k₃, γ, hk, hk₂, hL, hk₃, hk₁, fun t => ?_, fun x s hs => ?_⟩
  · show L'.cap.invFun (h.symm (B (1 / 4 + t, κ 0))) = _
    rw [hκ0]
  · have h4 : B (x, s) ∉ range b := by
      rintro ⟨q, hq⟩
      have h5 : κ q.2 = s := (hS.isAnnularBand.injective_mod _ _ hq).1
      linarith [(abs_lt.1 (hκr q.2)).1]
    have h5 : B (x, s) ∉ L.cap.centres := by
      rintro (h' | h')
      · exact (hS.range_subset ⟨_, rfl⟩).2 h'
      · exact h4 ⟨(0, 0), ((hβb 0).symm.trans β.source).trans h'.symm⟩
    refine (hL.apply_invFun h5).trans (congrArg L.cap.invFun ?_)
    exact (hk₃b _).trans ((congrArg _ (hr b 1 (-1) h4)).trans (hr b (-1) 1 h4))

end FurtherProofs.FloerNaturality

end
