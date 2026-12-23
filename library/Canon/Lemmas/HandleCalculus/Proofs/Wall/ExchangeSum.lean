/-
An exchange passes to a sum with a further summand.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumMoves
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Models

/-!
# Exchanges and sums

If the target of an exchange is summed with a manifold at a point off the sphere, the source is
summed with it at the corresponding point, and thinner tubes are exchanged by the sums.

## Main results

* `HandleCalculus.Wall.IsExchange.exists_sum`: the exchange of the sums.
-/

open Set Function Filter Topology Metric Manifold BordismB
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

variable {Z M N S : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier}

/-- An exchange read backwards is an isomorphism off the two cores. -/
theorem IsExchange.exists_summandIso_symm (e : IsExchange Z M T F h) :
    ∃ g, IsSummandIso M Z (sphereCore F) (circleCore T) g ∧ ∀ z ∉ circleCore T, g (h z) = z := by
  have : Nonempty Z.carrier := ⟨T (0, 1)⟩
  obtain ⟨g, hg⟩ : ∃ g : M.carrier → Z.carrier, ∀ z ∉ circleCore T, g (h z) = z :=
    ⟨invFunOn h (circleCore T)ᶜ, fun z hz => e.injOn.leftInvOn_invFunOn hz⟩
  have hloc : ∀ y ∉ sphereCore F, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g y ∧
      M.orientation.PreservesAt Z.orientation g y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hy
    have hev : g ∘ h =ᶠ[𝓝 z] id :=
      eventually_of_mem (e.circleTube.isClosed_core.isOpen_compl.mem_nhds hz) fun w hw => hg w hw
    have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (e.isLocalDiffeomorphAt z hz)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞).isLocalDiffeomorph z) hev.symm)
    exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (e.preservesAt z hz)
      ((Z.orientation.preservesAt_id z).congr_of_eventuallyEq hev.symm)
      (h2.contMDiffAt.mdifferentiableAt (by simp))
      ((e.isLocalDiffeomorphAt z hz).contMDiffAt.mdifferentiableAt (by simp))⟩
  refine ⟨g, ⟨e.sphereTube.isClosed_core, e.circleTube.isClosed_core, fun y hy => (hloc y hy).1,
    fun y hy => (hloc y hy).2, fun y hy y' hy' he => ?_, ?_⟩, hg⟩
  · obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hy
    obtain ⟨z', hz', rfl⟩ := e.exists_apply_eq hy'
    rw [hg z hz, hg z' hz'] at he
    rw [he]
  · refine subset_antisymm ?_ fun z hz => ⟨h z, e.apply_notMem hz, hg z hz⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hy
    rw [hg z hz]
    exact hz

/-- **An exchange passes to sums.**  If the centre of a sum of the target lies off the sphere, a
sum of the source is exchanged with it along thinner tubes, that of the sphere being the old one
in the sum. -/
theorem IsExchange.exists_sum (e : IsExchange Z M T F h)
    {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))} {i₁ : R4 → M.carrier}
    {i₂ : R4 → S.carrier} {j₁ : M.carrier → N.carrier} {j₂ : S.carrier → N.carrier}
    (hd : IsSumData o S M N i₁ i₂ j₁ j₂) (hi : i₁ 0 ∉ sphereCore F) :
    ∃ (Z' : ClosedFour) (r : ℝ) (T' : CircleModel → Z'.carrier) (h' : Z'.carrier → N.carrier),
      IsInteriorSum S Z Z' ∧ 0 < r ∧ (∀ q, thinSphere r F q ≠ i₁ 0) ∧
      IsExchange Z' N T' (j₁ ∘ thinSphere r F) h' := by
  obtain ⟨g, hg, hgh⟩ := e.exists_summandIso_symm
  obtain ⟨W', a, b, k₁, k₂, Θ, C, hd', hb0, hC, hCK, hiC, hΘd, hΘi, hΘim, hΘg⟩ :=
    exists_summandSwap (sumData_swap hd) hg hi
  obtain ⟨r, hr, hrC⟩ :=
    exists_thin_disjoint e.sphereTube.isLocalDiffeomorph.contMDiff.continuous hC hCK
  have hFC : ∀ q, thinSphere r F q ∉ C := fun q => hrC _ (norm_squash_lt hr q.2)
  have hcentre : ∀ q, thinSphere r F q ≠ i₁ 0 := fun q hq => hFC q (hq ▸ hiC)
  have ht := e.thin hr
  have hcentre' : ∀ p, thinCircle r T p ≠ b 0 := fun p hp => by
    have hb : b 0 ∉ circleCore T := hb0 ▸ hg.image_eq.subset ⟨_, hi, rfl⟩
    by_cases hc : thinCircle r T p ∈ circleCore T
    · exact hb (hp ▸ hc)
    · have hp' : p.1 ≠ 0 := fun h0 => hc ⟨(0, p.2), rfl, by simp [thinCircle, h0, squash_zero]⟩
      have h1 : g (h (thinCircle r T p)) = g (i₁ 0) := by
        rw [hgh _ hc, hp, hb0]
      have h2 := hg.injOn (e.apply_notMem hc) hi h1
      rw [show h (thinCircle r T p) = thinSphere r F _ from ht.map_tube p.1 hp' p.2] at h2
      exact hcentre _ h2
  have hTloc : ∀ p, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ k₂ (thinCircle r T p) := fun p =>
    hd'.smooth₂ ⟨_, hcentre' p⟩
  have hFloc : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₁ (thinSphere r F q) := fun q =>
    hd.smooth₁ ⟨_, hcentre q⟩
  have hT' : IsCircleTube W' (k₂ ∘ thinCircle r T) :=
    ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (ht.circleTube.isLocalDiffeomorph p) (hTloc p),
      fun p p' he => ht.circleTube.injective (hd'.injOn₂ (hcentre' p) (hcentre' p') he),
      fun p => Manifold.Orientation.PreservesAt.comp (hd'.preserves₂ _ (hcentre' p))
        (ht.circleTube.preserves p) ((hTloc p).contMDiffAt.mdifferentiableAt (by simp))
        (ht.circleTube.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))⟩
  have hF' : IsSphereTube N (j₁ ∘ thinSphere r F) :=
    ⟨fun q => IsLocalDiffeomorphAt.comp _ _ (ht.sphereTube.isLocalDiffeomorph q) (hFloc q),
      fun q q' he => ht.sphereTube.injective (hd.injOn₁ (hcentre q) (hcentre q') he),
      fun q => Manifold.Orientation.PreservesAt.comp (hd.preserves₁ _ (hcentre q))
        (ht.sphereTube.preserves q) ((hFloc q).contMDiffAt.mdifferentiableAt (by simp))
        (ht.sphereTube.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))⟩
  have hcT : circleCore (k₂ ∘ thinCircle r T) = k₂ '' circleCore T := by
    rw [← circleCore_thinCircle T hr, circleCore, circleCore, image_comp]
  have hcF : sphereCore (j₁ ∘ thinSphere r F) = j₁ '' sphereCore F := by
    rw [← sphereCore_thinSphere F hr, sphereCore, sphereCore, image_comp]
  obtain ⟨h', hh'⟩ : ∃ h' : W'.carrier → N.carrier, ∀ y ∉ j₁ '' sphereCore F, h' (Θ y) = y := by
    have : Nonempty N.carrier := ⟨j₁ (i₁ 0)⟩
    exact ⟨invFunOn Θ (j₁ '' sphereCore F)ᶜ, fun y hy => hΘi.leftInvOn_invFunOn hy⟩
  have hsurj : ∀ z ∉ k₂ '' circleCore T, ∃ y, y ∉ j₁ '' sphereCore F ∧ Θ y = z := fun z hz =>
    hΘim.symm.subset hz
  have hloc : ∀ z ∉ k₂ '' circleCore T, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h' z ∧
      W'.orientation.PreservesAt N.orientation h' z := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hsurj z hz
    have hopen : IsOpen (j₁ '' sphereCore F)ᶜ := hcF ▸ hF'.isClosed_core.isOpen_compl
    have hev : h' ∘ Θ =ᶠ[𝓝 y] id :=
      eventually_of_mem (hopen.mem_nhds hy) fun w hw => hh' w hw
    have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (hΘd y hy).1
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡∂ 4) N.carrier ∞).isLocalDiffeomorph y) hev.symm)
    exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (hΘd y hy).2
      ((N.orientation.preservesAt_id y).congr_of_eventuallyEq hev.symm)
      (h2.contMDiffAt.mdifferentiableAt (by simp))
      ((hΘd y hy).1.contMDiffAt.mdifferentiableAt (by simp))⟩
  refine ⟨W', r, k₂ ∘ thinCircle r T, h', (sumData_swap hd').isInteriorSum, hr, hcentre, hT', hF',
    fun z hz => (hloc z (hcT ▸ hz)).1, fun z hz => (hloc z (hcT ▸ hz)).2, ?_, ?_, fun x hx θ => ?_⟩
  · rw [hcT]
    intro z hz z' hz' he
    obtain ⟨y, hy, rfl⟩ := hsurj z hz
    obtain ⟨y', hy', rfl⟩ := hsurj z' hz'
    rw [hh' y hy, hh' y' hy'] at he
    rw [he]
  · rw [hcT, hcF]
    refine subset_antisymm ?_ fun y hy =>
      ⟨Θ y, hΘim.subset ⟨y, hy, rfl⟩, hh' y hy⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hsurj z hz
    rw [hh' y hy]
    exact hy
  · set q : SphereModel :=
      (Schoenflies.sphereRetraction 2 x, ‖x‖ • Manifold.CircleSurgery.circleVector θ)
    have hq : thinSphere r F q = h (thinCircle r T (x, θ)) := (ht.map_tube x hx θ).symm
    have hnc : thinCircle r T (x, θ) ∉ circleCore T := fun hc => by
      rw [← circleCore_thinCircle T hr] at hc
      exact hx (ht.circleTube.mem_core_iff.1 hc)
    have hK : thinSphere r F q ∉ sphereCore F := hq ▸ e.apply_notMem hnc
    have hj : j₁ (thinSphere r F q) ∉ j₁ '' sphereCore F := by
      rintro ⟨y, hy, he⟩
      exact hK (hd.injOn₁ (fun h0 => hi (h0 ▸ hy)) (hcentre q) he ▸ hy)
    show h' (k₂ (thinCircle r T (x, θ))) = j₁ (thinSphere r F q)
    have hval : Θ (j₁ (thinSphere r F q)) = k₂ (thinCircle r T (x, θ)) := by
      rw [hΘg _ (hFC q) hK, hq, hgh _ hnc]
    rw [← hval, hh' _ hj]

end HandleCalculus.Wall
