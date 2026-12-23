/-
Tubes round a band become radial where the band crosses a page.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.StraightGerms
import Canon.Lemmas.FurtherNotions.KirbySlide.MovedPiece

/-!
# Radial tubes

Near the page of a given radius a band in the front boundary may run radially through the tubes of
the 1-handles.  Then a tube round the band, the product of the band with an interval, is made radial
there too, by an isotopy that fixes the band: parallels of the band are radial bands beside it.

## Main definitions

* `FurtherNotions.KirbySlide.IsTube I Q`: the map `Q` parametrises a tube.
* `FurtherNotions.RelativeHandlebody.Region.conePoint`: cones over rectangles.
* `FurtherNotions.RelativeHandlebody.Region.IsRadialTubeAt`: tubes that are radial at a crossing.

## Main results

* `FurtherNotions.KirbySlide.exists_isIsotopyEnd_germ`: two charts that agree on a hyperplane.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_isRadialTube`: tubes are made radial.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

open Manifold

section Germ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ℓ : F →L[ℝ] ℝ} {e z₀ : F} {O : Set F}

/-- The differential of a map that fixes the points of a hyperplane fixes them too. -/
theorem fderiv_apply_of_fixes {B : F → F} (hz₀ : ℓ z₀ = 0) (hB : DifferentiableAt ℝ B z₀)
    (hfix : ∀ᶠ z in 𝓝 z₀, ℓ z = 0 → B z = z) {v : F} (hv : ℓ v = 0) : fderiv ℝ B z₀ v = v := by
  have h1 : HasDerivAt (fun ε : ℝ => z₀ + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀
  have h2 : HasDerivAt (fun ε : ℝ => B (z₀ + ε • v)) (fderiv ℝ B z₀ v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun ε : ℝ => z₀ + ε • v) 0
      (by rw [zero_smul, add_zero]; exact hB.hasFDerivAt) h1
  refine h2.unique (h1.congr_of_eventuallyEq ?_)
  have h3 : Tendsto (fun ε : ℝ => z₀ + ε • v) (𝓝 0) (𝓝 z₀) := by
    simpa using h1.continuousAt.tendsto
  filter_upwards [h3.eventually hfix] with ε hε
  exact hε (by rw [map_add, map_smul, hz₀, hv, smul_zero, add_zero])

variable [FiniteDimensional ℝ F]

/-- **Germs that fix a hyperplane.**  A germ of a diffeomorphism that fixes the points of a
hyperplane and keeps its sides is the end of an isotopy with small support that fixes the points of
the hyperplane. -/
theorem exists_isSupportedFamily_fixing_ker (he : ℓ e = 1) (hz₀ : ℓ z₀ = 0) {B : F → F}
    (hB : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ B z) (hfix : ∀ᶠ z in 𝓝 z₀, ℓ z = 0 → B z = z)
    (hpos : 0 < ℓ (fderiv ℝ B z₀ e)) (hO : IsOpen O) (h0 : z₀ ∈ O) :
    ∃ Θ, IsSupportedFamily O Θ ∧ (∀ t z, ℓ z = 0 → Θ t z = z) ∧ Θ 1 =ᶠ[𝓝 z₀] B := by
  obtain ⟨W, hWB, hW, hz₀W⟩ := _root_.eventually_nhds_iff.1 (hB.and hfix)
  have hd : DifferentiableAt ℝ B z₀ := hB.self_of_nhds.differentiableAt (by simp)
  have hBW : ContDiffOn ℝ ∞ B W := fun z hz => (hWB z hz).1.contDiffWithinAt
  have hbij : ∀ s ∈ Icc (0 : ℝ) 1, Bijective (fderiv ℝ (fun z => (1 - s) • z + s • B z) z₀) := by
    intro s hs
    have h1 : HasFDerivAt (fun y => (1 - s) • y + s • B y)
        ((1 - s) • ContinuousLinearMap.id ℝ F + s • fderiv ℝ B z₀) z₀ :=
      ((hasFDerivAt_id z₀).const_smul (1 - s)).add (hd.hasFDerivAt.const_smul s)
    rw [h1.fderiv]
    have hi : Injective ((1 - s) • ContinuousLinearMap.id ℝ F + s • fderiv ℝ B z₀) := by
      refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      have h2 : (1 - s) • y + s • fderiv ℝ B z₀ y = 0 := hy
      have h3 : fderiv ℝ B z₀ (y - ℓ y • e) = y - ℓ y • e := fderiv_apply_of_fixes hz₀ hd hfix (by
        rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self])
      have h4 : fderiv ℝ B z₀ y = y - ℓ y • e + ℓ y • fderiv ℝ B z₀ e := by
        rw [← h3, map_sub, map_smul, sub_add_cancel]
      have h5 : ((1 - s) + s * ℓ (fderiv ℝ B z₀ e)) * ℓ y = 0 := by
        have := congrArg ℓ h2
        rw [h4] at this
        simp only [map_add, map_smul, map_sub, he, smul_eq_mul, map_zero] at this
        linear_combination this
      have h6 : 0 < (1 - s) + s * ℓ (fderiv ℝ B z₀ e) := by
        obtain h | h := hs.2.eq_or_lt
        · rw [h, sub_self, zero_add, one_mul]
          exact hpos
        · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg hs.1 hpos.le)
      have h7 : ℓ y = 0 := (mul_eq_zero.1 h5).resolve_left h6.ne'
      rw [h4, h7, zero_smul, zero_smul, sub_zero, add_zero, ← add_smul, sub_add_cancel,
        one_smul] at h2
      exact h2
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hid : ∀ s : ℝ, ∀ z ∈ W, ℓ z = 0 → (1 - s) • z + s • B z = z := fun s z hz h => by
    rw [(hWB z hz).2 h, ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨Θ, τ, hΘ, -, -, hΘf, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending_fixing
    (f := fun s z => (1 - s) • z + s • B z) (K := {z₀}) (V := ∅) (A₀ := {z | ℓ z = 0})
    isCompact_singleton hW (singleton_subset_iff.2 hz₀W)
    (((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
      (contDiff_fst.contDiffOn.smul (hBW.comp contDiff_snd.contDiffOn fun _ hz => hz.2)))
    (fun z _ => by simp) hO isOpen_empty (fun _ _ hz => hz.1.elim)
    (fun _ _ => subsingleton_singleton.injOn _) (fun s hs z hz => hz ▸ hbij s hs)
    (fun s _ z hz => by
      obtain rfl : z = z₀ := hz
      left
      rwa [hid s z hz₀W hz₀])
    (isClosed_eq ℓ.continuous continuous_const) (fun s _ z hz => hid s z hz.2 hz.1)
    fun s _ z hz _ => (mem_singleton_iff.1 hz) ▸ hz₀
  refine ⟨Θ, hΘ, fun t z hz => hΘf t z hz, ?_⟩
  rw [nhdsSet_singleton] at hev
  filter_upwards [hev] with z hz
  rw [hz, hτ1, sub_self, zero_smul, zero_add, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {Q Q' : F → M}

/-- **Charts that agree on a hyperplane.**  Let the chart `Q` of a manifold and the local
diffeomorphism `Q'` agree on a hyperplane near a point.  Then an isotopy in the domain of the chart,
which fixes the hyperplane, carries one to the other near the point, up to a reflection in the
hyperplane. -/
theorem exists_isIsotopyEnd_germ (hO : IsOpen O) (h0 : z₀ ∈ O)
    (hQ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ Q z) (hi : InjOn Q O)
    (hQ' : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ Q' z₀) (he : ℓ e = 1) (hz₀ : ℓ z₀ = 0)
    (hQQ' : ∀ᶠ z in 𝓝 z₀, ℓ z = 0 → Q' z = Q z) :
    ∃ (κ : ℝ) (f : M → M), |κ| = 1 ∧ IsIsotopyEnd I (Q '' O) f ∧
      (∀ z ∈ O, ℓ z = 0 → f (Q z) = Q z) ∧
      ∀ᶠ z in 𝓝 z₀, f (Q z) = Q' (z + ((κ - 1) * ℓ z) • e) := by
  have hB : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (invFunOn Q O ∘ Q') z₀ := by
    refine hQ'.comp 𝓘(ℝ, F) F ?_
    rw [hQQ'.self_of_nhds hz₀]
    exact isLocalDiffeomorphAt_invFunOn hO hi h0 (hQ z₀ h0)
  have hfix : ∀ᶠ z in 𝓝 z₀, ℓ z = 0 → (invFunOn Q O ∘ Q') z = z := by
    filter_upwards [hQQ', hO.mem_nhds h0] with z h1 h2 h3
    rw [comp_apply, h1 h3]
    exact hi.leftInvOn_invFunOn h2
  have hd : DifferentiableAt ℝ (invFunOn Q O ∘ Q') z₀ :=
    hB.contMDiffAt.contDiffAt.differentiableAt (by simp)
  set D := fderiv ℝ (invFunOn Q O ∘ Q') z₀ with hD
  have hDi : Injective D := by
    have h1 := (hB.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [← ContinuousLinearEquiv.coe_coe, hB.mfderivToContinuousLinearEquiv_coe (by simp),
      mfderiv_eq_fderiv] at h1
    exact h1
  have hDe : ℓ (D e) ≠ 0 := fun h => by
    have h1 := hDi (fderiv_apply_of_fixes hz₀ hd hfix h)
    rw [h1, he] at h
    exact one_ne_zero h
  obtain ⟨κ, hκ, hκD⟩ : ∃ κ : ℝ, |κ| = 1 ∧ 0 < κ * ℓ (D e) := by
    obtain h | h := hDe.lt_or_gt
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  let r : F →L[ℝ] F := ContinuousLinearMap.id ℝ F + ((κ - 1) • ℓ).smulRight e
  have hr : ∀ z, r z = z + ((κ - 1) * ℓ z) • e := fun z => rfl
  have hr0 : ∀ z, ℓ z = 0 → r z = z := fun z h => by rw [hr, h, mul_zero, zero_smul, add_zero]
  have hrt : Tendsto r (𝓝 z₀) (𝓝 z₀) := by
    have := r.continuous.tendsto z₀
    rwa [hr0 z₀ hz₀] at this
  have hre : r e = κ • e := by
    rw [hr, he, mul_one, sub_smul, one_smul, add_sub_cancel]
  obtain ⟨Φ, hΦ₀, hΦ⟩ := id hB
  have hBs : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (invFunOn Q O ∘ Q') z := by
    filter_upwards [Φ.open_source.mem_nhds hΦ₀] with z hz
    exact (show IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (invFunOn Q O ∘ Q') z from
      ⟨Φ, hz, hΦ⟩).contMDiffAt.contDiffAt
  obtain ⟨Θ, hΘ, hΘℓ, hΘB⟩ := exists_isSupportedFamily_fixing_ker
    (B := invFunOn Q O ∘ Q' ∘ r) he hz₀
    (by
      filter_upwards [hrt.eventually hBs] with z hz
      exact ContDiffAt.comp z (g := invFunOn Q O ∘ Q') hz r.contDiff.contDiffAt)
    (by
      filter_upwards [hfix] with z h1 h2
      rw [comp_apply, comp_apply, hr0 z h2]
      exact h1 h2)
    (by
      have h1 : HasFDerivAt (invFunOn Q O ∘ Q' ∘ r) (D.comp r) z₀ :=
        HasFDerivAt.comp (g := invFunOn Q O ∘ Q') z₀ (by
          rw [hr0 z₀ hz₀]
          exact hd.hasFDerivAt) r.hasFDerivAt
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, hre, map_smul, map_smul, smul_eq_mul]
      exact hκD) hO h0
  obtain ⟨f, hf, hfΘ⟩ := exists_isIsotopyEnd_of_isSupportedFamily hO hQ hi hΘ
  refine ⟨κ, f, hκ, hf, fun z hz h => by rw [hfΘ z hz, hΘℓ 1 z h], ?_⟩
  have hmem : ∀ᶠ z in 𝓝 z₀, Q' (r z) ∈ Q '' O := by
    refine hrt.eventually (hQ'.contMDiffAt.continuousAt.eventually ?_)
    rw [hQQ'.self_of_nhds hz₀]
    exact (isOpen_image_of_isLocalDiffeomorphAt hO hQ).mem_nhds (mem_image_of_mem Q h0)
  filter_upwards [hΘB, hmem, hO.mem_nhds h0] with z h1 h2 h3
  rw [hfΘ z h3, h1]
  exact invFunOn_eq h2

end Germ

end FurtherNotions.KirbySlide

namespace FurtherNotions.RelativeHandlebody.Region

open KirbySlide

variable {R : Region} {x₀ : R.Front} {φ : AttachingMap} {c σ a s₀ : ℝ} {Q : ℝ × ℝ × ℝ → R.Front}
  {v : Space} {ρ : ℝ × ℝ → ℝ}

/-- Near a radial crossing the radius of the cone is a smooth function, and it is monotone along the
core. -/
theorem exists_radius_of_isRadialAt (hφ : φ ∈ R.feet) (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (hσ : |σ| = 1)
    (hQ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ Q (s₀, 0, 0))
    (h : R.IsRadialAt (fun _ : Fin 1 => fun q => Q (q.1, 0, q.2)) φ c σ) (hv : ‖v‖ = c)
    (hvt : φ false v ∈ R.trace {Q (s₀, 0, 0)}) :
    ∃ (a : ℝ) (ρ : ℝ × ℝ → ℝ), |a| < 1 ∧ (∀ᶠ q in 𝓝 (s₀, 0), ContDiffAt ℝ ∞ ρ q) ∧
      0 < ρ (s₀, 0) ∧ v = ρ (s₀, 0) • !₂[a, 0, σ] ∧ fderiv ℝ ρ (s₀, 0) (1, 0) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (s₀, 0), ρ q • !₂[a, -q.2, σ] ∈ R.collar φ ∧
        R.tube x₀ φ (ρ q • !₂[a, -q.2, σ]) = Q (q.1, 0, q.2) := by
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  obtain ⟨a, ρ, ha, hρ, hρ0, hvρ, hev⟩ := h 0 s₀ v hv hvt
  obtain ⟨hv1, hv2⟩ := (mem_trace_singleton_iff (x₀ := x₀)).1 hvt
  have hvc : v ∈ R.collar φ := ⟨by rw [shell, mem_ofPred_eq, hv]; exact hc, hv1⟩
  -- the point in the coordinates of the tube of the handle
  let T : R.Front → Space := invFunOn (R.tube x₀ φ) (R.collar φ)
  have hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (T ∘ Q) (s₀, 0, 0) := by
    refine hQ.comp (𝓡 3) Space ?_
    rw [← hv2]
    exact Manifold.isLocalDiffeomorphAt_invFunOn (isOpen_collar hφ) (injOn_tube hφ) hvc
      (isLocalDiffeomorphAt_tube hφ hvc)
  have hw : ContinuousAt (fun q : ℝ × ℝ => ρ q • (!₂[a, -q.2, σ] : Space)) (s₀, 0) :=
    hρ.continuousAt.smul ((OneHandlebody.contDiff_leg _ σ).continuous.comp
      continuous_snd).continuousAt
  have hev' : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), ρ q • !₂[a, -q.2, σ] ∈ R.collar φ ∧
      R.tube x₀ φ (ρ q • !₂[a, -q.2, σ]) = Q (q.1, 0, q.2) := by
    filter_upwards [hev, hw.eventually ((isOpen_collar hφ).mem_nhds
      (by
        show ρ (s₀, 0) • !₂[a, -0, σ] ∈ R.collar φ
        rwa [neg_zero, ← hvρ]))] with q h1 h2
    exact ⟨h2, (mem_trace_singleton_iff.1 h1).2⟩
  have hTQ : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), T (Q (q.1, 0, q.2)) = ρ q • !₂[a, -q.2, σ] := by
    filter_upwards [hev'] with q hq
    rw [← hq.2]
    exact (injOn_tube hφ).leftInvOn_invFunOn hq.1
  have hρT : ρ =ᶠ[𝓝 (s₀, 0)] fun q => σ * T (Q (q.1, 0, q.2)) 2 := by
    filter_upwards [hTQ] with q hq
    rw [hq]
    show ρ q = σ * (ρ q * σ)
    linear_combination -ρ q * hσσ
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, (0 : ℝ), q.2) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hint : Tendsto (fun q : ℝ × ℝ => (q.1, (0 : ℝ), q.2)) (𝓝 (s₀, 0)) (𝓝 (s₀, 0, 0)) :=
    hin.continuous.tendsto (s₀, 0)
  obtain ⟨Φ, hΦ₀, hΦ⟩ := id hT
  have hTs : ∀ᶠ z in 𝓝 (s₀, (0 : ℝ), (0 : ℝ)), ContDiffAt ℝ ∞ (T ∘ Q) z := by
    filter_upwards [Φ.open_source.mem_nhds hΦ₀] with z hz
    exact (show IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (T ∘ Q) z from
      ⟨Φ, hz, hΦ⟩).contMDiffAt.contDiffAt
  have hρs : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), ContDiffAt ℝ ∞ ρ q := by
    filter_upwards [hρT.eventuallyEq_nhds, hint.eventually hTs] with q h1 h2
    refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const.mul ?_) h1
    exact (contDiffAt_euclidean.1 (ContDiffAt.comp q (g := T ∘ Q) h2 hin.contDiffAt)) 2
  refine ⟨a, ρ, ha, hρs, hρ0, hvρ, fun h0 => ?_, hev'⟩
  -- the core is regular
  have hi : Injective (fderiv ℝ (T ∘ Q) (s₀, 0, 0)) := by
    have h1 := (hT.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [← ContinuousLinearEquiv.coe_coe, hT.mfderivToContinuousLinearEquiv_coe (by simp),
      mfderiv_eq_fderiv] at h1
    exact h1
  have h1 : HasDerivAt (fun s : ℝ => T (Q (s, 0, 0)))
      (fderiv ℝ (T ∘ Q) (s₀, 0, 0) (1, 0, 0)) s₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ), (0 : ℝ))) s₀
      (hTs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ ((0 : ℝ), (0 : ℝ))))
  have h2 : HasDerivAt (fun s : ℝ => ρ (s, 0) • (!₂[a, 0, σ] : Space))
      ((0 : ℝ) • !₂[a, 0, σ]) s₀ := by
    have h5 : HasDerivAt (fun s : ℝ => ρ (s, 0)) (fderiv ℝ ρ (s₀, 0) (1, 0)) s₀ :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) s₀
        (hρs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ)))
    rw [h0] at h5
    exact h5.smul_const (!₂[a, 0, σ] : Space)
  have h3 : (fun s : ℝ => T (Q (s, 0, 0))) =ᶠ[𝓝 s₀] fun s => ρ (s, 0) • (!₂[a, 0, σ] : Space) := by
    have h4 : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 s₀) (𝓝 (s₀, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto s₀
    filter_upwards [h4.eventually hTQ] with s hs
    rw [hs, neg_zero]
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  rw [zero_smul] at h4
  exact one_ne_zero (congrArg Prod.fst (hi (h4.trans (map_zero _).symm)))

/-- The points of a cone over a rectangle. -/
def conePoint (ρ : ℝ × ℝ → ℝ) (a κ σ : ℝ) (z : ℝ × ℝ × ℝ) : Space :=
  ρ (z.1, z.2.2) • !₂[a + κ * z.2.1, -z.2.2, σ]

/-- A cone over a rectangle is a chart of space. -/
theorem isLocalDiffeomorphAt_conePoint (hσ : σ ≠ 0)
    (hρ : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), ContDiffAt ℝ ∞ ρ q) (hρ0 : 0 < ρ (s₀, 0))
    (hρ' : fderiv ℝ ρ (s₀, 0) (1, 0) ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (conePoint ρ a 1 σ) (s₀, 0, 0) := by
  let π : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let Λ : ℝ × ℝ × ℝ →L[ℝ] Space :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
        (EuclideanSpace.single 0 1) -
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
        (EuclideanSpace.single 1 1)
  have hΛ : ∀ z, Λ z = !₂[z.2.1, -z.2.2, 0] := fun z => by
    ext j
    fin_cases j <;> simp [Λ]
  have e : conePoint ρ a 1 σ = fun z => ρ (π z) • (!₂[a, 0, σ] + Λ z) := by
    ext z j
    rw [hΛ]
    fin_cases j <;> simp [conePoint, π, mul_add]
  have hπ : Tendsto π (𝓝 (s₀, 0, 0)) (𝓝 (s₀, 0)) := π.continuous.tendsto (s₀, 0, 0)
  have h1 : HasFDerivAt (fun z => ρ (π z)) ((fderiv ℝ ρ (s₀, 0)).comp π) (s₀, 0, 0) :=
    HasFDerivAt.comp (g := ρ) (f := π) (s₀, 0, 0)
      (hρ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt π.hasFDerivAt
  have h2 := h1.smul (Λ.hasFDerivAt.const_add (!₂[a, 0, σ] : Space))
  rw [e]
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective ?_ h2 ?_
  · filter_upwards [hπ.eventually hρ] with z hz
    exact (ContDiffAt.comp z hz π.contDiff.contDiffAt).smul
      (contDiffAt_const.add Λ.contDiff.contDiffAt)
  have hi : Injective (ρ (π (s₀, 0, 0)) • Λ +
      ((fderiv ℝ ρ (s₀, 0)).comp π).smulRight (!₂[a, 0, σ] + Λ (s₀, 0, 0))) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h3 : ρ (s₀, 0) • Λ z +
        fderiv ℝ ρ (s₀, 0) (z.1, z.2.2) • (!₂[a, 0, σ] + Λ (s₀, 0, 0)) = 0 := hz
    rw [hΛ, hΛ] at h3
    have h4 : ρ (s₀, 0) * z.2.1 + fderiv ℝ ρ (s₀, 0) (z.1, z.2.2) * a = 0 := by
      simpa using congrArg (fun v : Space => v 0) h3
    have h5 : ρ (s₀, 0) = 0 ∨ z.2.2 = 0 := by simpa using congrArg (fun v : Space => v 1) h3
    have h6 : fderiv ℝ ρ (s₀, 0) (z.1, z.2.2) = 0 ∨ σ = 0 := by
      simpa using congrArg (fun v : Space => v 2) h3
    have h7 := h5.resolve_left hρ0.ne'
    have h8 := h6.resolve_right hσ
    rw [h8, zero_mul, add_zero] at h4
    rw [h7, show (z.1, (0 : ℝ)) = z.1 • ((1, 0) : ℝ × ℝ) by ext <;> simp, map_smul] at h8
    exact Prod.ext ((smul_eq_zero.1 h8).resolve_right hρ')
      (Prod.ext ((mul_eq_zero.1 h4).resolve_left hρ0.ne') h7)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp) (f :=
    (ρ (π (s₀, 0, 0)) • Λ + ((fderiv ℝ ρ (s₀, 0)).comp π).smulRight
      (!₂[a, 0, σ] + Λ (s₀, 0, 0))).toLinearMap)).1 hi⟩

/-- **Radial tubes at a crossing.**  Let a chart `(s, x, t)` of the front boundary contain a band as
the plane `x = 0`, and let the band cross a page radially.  An isotopy in the chart that fixes the
band makes the whole chart radial there. -/
theorem exists_isIsotopyEnd_conePoint (hφ : φ ∈ R.feet) (hσ : σ ≠ 0) {O : Set (ℝ × ℝ × ℝ)}
    (hO : IsOpen O) (h0 : (s₀, 0, 0) ∈ O)
    (hQ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ Q z) (hi : InjOn Q O)
    (hρ : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), ContDiffAt ℝ ∞ ρ q) (hρ0 : 0 < ρ (s₀, 0))
    (hρ' : fderiv ℝ ρ (s₀, 0) (1, 0) ≠ 0)
    (hev : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), ρ q • !₂[a, -q.2, σ] ∈ R.collar φ ∧
      R.tube x₀ φ (ρ q • !₂[a, -q.2, σ]) = Q (q.1, 0, q.2)) :
    ∃ (κ : ℝ) (f : R.Front → R.Front), |κ| = 1 ∧ IsIsotopyEnd (𝓡 3) (Q '' O) f ∧
      (∀ z ∈ O, z.2.1 = 0 → f (Q z) = Q z) ∧ ∀ᶠ z in 𝓝 (s₀, (0 : ℝ), (0 : ℝ)),
        conePoint ρ a κ σ z ∈ R.collar φ ∧ f (Q z) = R.tube x₀ φ (conePoint ρ a κ σ z) := by
  let ℓ : ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hcone : ∀ κ z, conePoint ρ a 1 σ (z + ((κ - 1) * ℓ z) • ((0, 1, 0) : ℝ × ℝ × ℝ)) =
      conePoint ρ a κ σ z := fun κ z => by
    have e : z + ((κ - 1) * ℓ z) • ((0, 1, 0) : ℝ × ℝ × ℝ) = (z.1, κ * z.2.1, z.2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · show z.2.1 + (κ - 1) * z.2.1 * 1 = κ * z.2.1
        ring
      · simp
    rw [e, conePoint, conePoint, one_mul]
  have hloc := isLocalDiffeomorphAt_conePoint (a := a) hσ hρ hρ0 hρ'
  have hz₀ : conePoint ρ a 1 σ (s₀, 0, 0) ∈ R.collar φ := by
    have := hev.self_of_nhds.1
    rwa [conePoint, mul_zero, add_zero]
  have hin : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (𝓝 (s₀, 0, 0)) (𝓝 (s₀, 0)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto (s₀, (0 : ℝ), (0 : ℝ))
  obtain ⟨κ, f, hκ, hf, hfℓ, hfQ⟩ := exists_isIsotopyEnd_germ (ℓ := ℓ) (e := (0, 1, 0)) hO h0 hQ hi
    (hloc.comp (𝓡 3) R.Front (isLocalDiffeomorphAt_tube (x₀ := x₀) hφ hz₀)) rfl rfl (by
      filter_upwards [hin.eventually hev] with z h1 h2
      have h2 : z.2.1 = 0 := h2
      rw [comp_apply, conePoint, h2, mul_zero, add_zero, h1.2]
      exact congrArg Q (Prod.ext rfl (Prod.ext h2.symm rfl)))
  refine ⟨κ, f, hκ, hf, hfℓ, ?_⟩
  have hr : Tendsto (fun z : ℝ × ℝ × ℝ => z + ((κ - 1) * ℓ z) • ((0, 1, 0) : ℝ × ℝ × ℝ))
      (𝓝 (s₀, 0, 0)) (𝓝 (s₀, 0, 0)) := by
    have h1 : Continuous fun z : ℝ × ℝ × ℝ => z + ((κ - 1) * ℓ z) • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
      fun_prop
    have h2 := h1.tendsto (s₀, 0, 0)
    rwa [show ℓ (s₀, 0, 0) = 0 from rfl, mul_zero, zero_smul, add_zero] at h2
  filter_upwards [hfQ, hr.eventually (hloc.contMDiffAt.continuousAt.eventually
    ((isOpen_collar hφ).mem_nhds hz₀))] with z h1 h2
  rw [comp_apply, hcone] at h1
  rw [hcone] at h2
  exact ⟨h2, h1⟩

variable (R φ Q σ) in
/-- The map `Q` is **radial** near the point `(s, 0, 0)`, which has the coordinates `v` at the foot
`φ false`: there it is a cone over a rectangle, whose side `t` points to the viewer. -/
def IsRadialTubeAt (s : ℝ) (v : Space) : Prop :=
  ∃ (a κ : ℝ) (ρ : ℝ × ℝ → ℝ), |a| < 1 ∧ |κ| = 1 ∧ (∀ᶠ q in 𝓝 (s, (0 : ℝ)), ContDiffAt ℝ ∞ ρ q) ∧
    0 < ρ (s, 0) ∧ v = ρ (s, 0) • !₂[a, 0, σ] ∧
    ∀ᶠ z in 𝓝 (s, (0 : ℝ), (0 : ℝ)), φ false (conePoint ρ a κ σ z) ∈ R.trace {Q z}

end FurtherNotions.RelativeHandlebody.Region

namespace FurtherNotions.KirbySlide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `Q` parametrises a **tube** in the manifold `M`: an embedded product of a circle with
the rectangle `|x| < 1`, `|t| < 1`. -/
structure IsTube (Q : ℝ × ℝ × ℝ → M) : Prop where
  add_one : ∀ s x t, Q (s + 1, x, t) = Q (s, x, t)
  isLocalDiffeomorphAt : ∀ z : ℝ × ℝ × ℝ, |z.2.1| < 1 → |z.2.2| < 1 →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Q z
  exists_eq_add : ∀ z z' : ℝ × ℝ × ℝ, |z.2.1| < 1 → |z.2.2| < 1 → |z'.2.1| < 1 → |z'.2.2| < 1 →
    Q z = Q z' → z'.2 = z.2 ∧ ∃ k : ℤ, z'.1 = z.1 + k

variable {I} {Q : ℝ × ℝ × ℝ → M}

/-- The point does not change when the parameter of the circle changes by an integer. -/
theorem IsTube.add_intCast (h : IsTube I Q) (s x t : ℝ) (k : ℤ) :
    Q (s + k, x, t) = Q (s, x, t) := by
  have h1 : Function.Periodic (fun s => Q (s, x, t)) 1 := fun s => h.add_one s x t
  simpa using h1.int_mul k s

end FurtherNotions.KirbySlide

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

open KirbySlide

variable {s t : ℕ} {V : OneHandlebody s t} {Q : ℝ × ℝ × ℝ → V.region.Front} {c : ℝ}
  {σ : AttachingMap → ℝ} (hQ : IsTube (𝓡 3) Q) (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
  (hσ : ∀ φ ∈ V.region.feet, |σ φ| = 1)
  (h : ∀ φ ∈ V.region.feet,
    V.region.IsRadialAt (fun _ : Fin 1 => fun q => Q (q.1, 0, q.2)) φ c (σ φ))
include hQ hc hσ h

/-- A tube round a radial band is made radial at one crossing. -/
theorem exists_isRadialTubeAt {s₀ : ℝ} (hs : Q (s₀, 0, 0) ∈ V.region.pages {c})
    {W : Set V.region.Front} (hW : IsOpen W) (hsW : Q (s₀, 0, 0) ∈ W) :
    ∃ f, IsIsotopyEnd (𝓡 3) W f ∧ (∀ s t, |t| < 1 → f (Q (s, 0, t)) = Q (s, 0, t)) ∧
      ∀ φ ∈ V.region.feet, ∀ s v, Q (s, 0, 0) = Q (s₀, 0, 0) → ‖v‖ = c →
        φ false v ∈ V.region.trace {Q (s₀, 0, 0)} →
          V.region.IsRadialTubeAt φ (σ φ) (f ∘ Q) s v := by
  have hσ0 : ∀ φ ∈ V.region.feet, σ φ ≠ 0 := fun φ hφ => abs_pos.1 (by rw [hσ φ hφ]; exact one_pos)
  obtain ⟨φ, hφ, v, hv, hvt⟩ := exists_mem_trace hc hs
  obtain ⟨a, ρ, ha, hρ, hρ0, hvρ, hρ', hev⟩ := Region.exists_radius_of_isRadialAt
    (x₀ := Q (s₀, 0, 0)) hφ hc (hσ φ hφ) (hQ.isLocalDiffeomorphAt (s₀, 0, 0) (by simp) (by simp))
    (h φ hφ) hv hvt
  let D : Set (ℝ × ℝ × ℝ) := {z | |z.1 - s₀| < 1 / 2 ∧ |z.2.1| < 1 ∧ |z.2.2| < 1}
  have hD : IsOpen D := by
    have h1 : IsOpen {z : ℝ × ℝ × ℝ | |z.1 - s₀| < 1 / 2} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {z : ℝ × ℝ × ℝ | |z.2.1| < 1} := isOpen_lt (by fun_prop) continuous_const
    have h3 : IsOpen {z : ℝ × ℝ × ℝ | |z.2.2| < 1} := isOpen_lt (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  have hDQ : ∀ z ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ Q z := fun z hz =>
    hQ.isLocalDiffeomorphAt z hz.2.1 hz.2.2
  have hO : IsOpen (D ∩ Q ⁻¹' W) := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hDQ z hz).contMDiffAt.continuousAt.continuousWithinAt) hD hW
  have h0 : (s₀, (0 : ℝ), (0 : ℝ)) ∈ D ∩ Q ⁻¹' W := ⟨⟨by simp, by simp, by simp⟩, hsW⟩
  have hi : InjOn Q (D ∩ Q ⁻¹' W) := fun z hz z' hz' e => by
    obtain ⟨h1, k, h2⟩ := hQ.exists_eq_add z z' hz.1.2.1 hz.1.2.2 hz'.1.2.1 hz'.1.2.2 e
    have h3 : |(k : ℝ)| < 1 := by
      have h4 := abs_lt.1 hz.1.1
      have h5 := abs_lt.1 hz'.1.1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have h4 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    refine Prod.ext ?_ h1.symm
    rw [h2, h4, Int.cast_zero, add_zero]
  obtain ⟨κ, f, hκ, hf, hfix, hfQ⟩ := Region.exists_isIsotopyEnd_conePoint hφ (hσ0 φ hφ) hO h0
    (fun z hz => hDQ z hz.1) hi hρ hρ0 hρ' hev
  refine ⟨f, hf.mono (image_subset_iff.2 fun z hz => hz.2), fun s t ht => ?_,
    fun ψ hψ s v' hsv hv' hvt' => ?_⟩
  · by_cases hm : Q (s, 0, t) ∈ Q '' (D ∩ Q ⁻¹' W)
    · obtain ⟨z, hz, e⟩ := hm
      rw [← e]
      exact hfix z hz (congrArg Prod.fst (hQ.exists_eq_add z (s, 0, t) hz.1.2.1 hz.1.2.2
        (by simp) ht e).1).symm
    · exact hf.eq_of_notMem hm
  have hball : ∀ {v : Space}, ‖v‖ = c → v ∈ closedBall (0 : Space) 2 := fun {v} hv =>
    mem_closedBall_zero_iff.2 (hv.trans_le hc.2.le)
  obtain ⟨rfl, rfl⟩ := Region.eq_or_eq_invert hφ hψ (e := false) (hball hv') (hball hv) hvt' hvt
  obtain ⟨-, k, hk⟩ := hQ.exists_eq_add (s₀, 0, 0) (s, 0, 0) (by simp) (by simp) (by simp) (by simp)
    hsv.symm
  obtain rfl : s = s₀ + k := hk
  have hshift : Tendsto (fun q : ℝ × ℝ => (q.1 - k, q.2)) (𝓝 (s₀ + k, 0)) (𝓝 (s₀, 0)) := by
    have h1 : Continuous fun q : ℝ × ℝ => (q.1 - k, q.2) := by fun_prop
    have h2 := h1.tendsto (s₀ + k, 0)
    rwa [add_sub_cancel_right] at h2
  have hshift' : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1 - k, z.2))
      (𝓝 (s₀ + k, 0, 0)) (𝓝 (s₀, 0, 0)) := by
    have h1 : Continuous fun z : ℝ × ℝ × ℝ => (z.1 - k, z.2) := by fun_prop
    have h2 := h1.tendsto (s₀ + k, 0, 0)
    rwa [add_sub_cancel_right] at h2
  refine ⟨a, κ, fun q => ρ (q.1 - k, q.2), ha, hκ, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hshift.eventually hρ] with q hq
    exact ContDiffAt.comp q hq (by fun_prop)
  · show 0 < ρ (s₀ + k - k, 0)
    rwa [add_sub_cancel_right]
  · show v' = ρ (s₀ + k - k, 0) • _
    rwa [add_sub_cancel_right]
  · filter_upwards [hshift'.eventually hfQ] with z hz
    refine Region.mem_trace_singleton_iff.2 ⟨hz.1.2, hz.2.symm.trans (congrArg f ?_)⟩
    have := hQ.add_intCast (z.1 - k) z.2.1 z.2.2 k
    rw [sub_add_cancel] at this
    exact this.symm

/-- A band that is radial at a page crosses it in finitely many points. -/
theorem finite_setOf_mem_pages_of_isTube :
    {x | x ∈ V.region.pages {c} ∧ ∃ s, Q (s, 0, 0) = x}.Finite := by
  have hloc : ∀ s : ℝ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ Q (s, 0, 0) := fun s =>
    hQ.isLocalDiffeomorphAt (s, 0, 0) (by simp) (by simp)
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, (0 : ℝ), (0 : ℝ)) :=
    contDiff_fst.prodMk contDiff_const
  have hfin := finite_setOf_mem_pages (V := V) (g := fun _ : Fin 1 => fun q => Q (q.1, 0, 0))
    (c := c) (fun _ q => (hloc q.1).contMDiffAt.comp q hin.contMDiff.contMDiffAt) hc
    (fun _ s₀ hs => ?_) 0
  · refine (hfin.image fun s => Q (s, 0, 0)).subset ?_
    rintro _ ⟨hx, s, rfl⟩
    have h1 : Q (Int.fract s, 0, 0) = Q (s, 0, 0) := by
      rw [← hQ.add_intCast (Int.fract s) 0 0 ⌊s⌋, Int.fract_add_floor]
    exact ⟨Int.fract s, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, by rwa [h1]⟩, h1⟩
  · obtain ⟨φ, hφ, v, hv, hvt⟩ := exists_mem_trace hc hs
    obtain ⟨a, ρ, -, hρ, hρ0, -, hρ', hev⟩ := Region.exists_radius_of_isRadialAt
      (x₀ := Q (s₀, 0, 0)) hφ hc (hσ φ hφ) (hloc s₀) (h φ hφ) hv hvt
    have hl : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 s₀) (𝓝 (s₀, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto s₀
    have h1 : (fun s => V.region.radius (Q (s, 0, 0))) =ᶠ[𝓝 s₀]
        fun s => ρ (s, 0) * ‖(!₂[a, -0, σ φ] : Space)‖ := by
      filter_upwards [hl.eventually hev, hl.eventually
        (hρ.self_of_nhds.continuousAt.eventually (isOpen_Ioi.mem_nhds hρ0))] with s h2 h3
      rw [← h2.2, Region.radius_tube hφ h2.1, norm_smul, Real.norm_of_nonneg (le_of_lt h3)]
    have h2 : HasDerivAt (fun s : ℝ => ρ (s, 0)) (fderiv ℝ ρ (s₀, 0) (1, 0)) s₀ :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) s₀
        (hρ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ)))
    show deriv (fun s => V.region.radius (Q (s, 0, 0))) s₀ ≠ 0
    rw [h1.deriv_eq, (h2.mul_const _).deriv]
    exact mul_ne_zero hρ' (norm_leg_pos (hσ φ hφ)).ne'

/-- **Radial tubes.**  Let a band be radial at a page.  A tube round the band is made radial at the
page by an isotopy that fixes the band and a given closed set which does not meet the crossings. -/
theorem exists_isRadialTube {A : Set V.region.Front} (hA : IsClosed A)
    (hQA : ∀ s, Q (s, 0, 0) ∈ V.region.pages {c} → Q (s, 0, 0) ∉ A) :
    ∃ f, IsIsotopyEnd (𝓡 3) Aᶜ f ∧ (∀ s t, |t| < 1 → f (Q (s, 0, t)) = Q (s, 0, t)) ∧
      ∀ φ ∈ V.region.feet, ∀ s v, ‖v‖ = c → φ false v ∈ V.region.trace {Q (s, 0, 0)} →
        V.region.IsRadialTubeAt φ (σ φ) (f ∘ Q) s v := by
  have hX := finite_setOf_mem_pages_of_isTube hQ hc hσ h
  obtain ⟨U, hU, hUd⟩ := hX.t2_separation
  have key : ∀ x ∈ {x | x ∈ V.region.pages {c} ∧ ∃ s, Q (s, 0, 0) = x},
      ∃ f, IsIsotopyEnd (𝓡 3) (U x ∩ Aᶜ) f ∧ (∀ s t, |t| < 1 → f (Q (s, 0, t)) = Q (s, 0, t)) ∧
        ∀ φ ∈ V.region.feet, ∀ s v, Q (s, 0, 0) = x → ‖v‖ = c → φ false v ∈ V.region.trace {x} →
          V.region.IsRadialTubeAt φ (σ φ) (f ∘ Q) s v := by
    rintro _ ⟨hx, s, rfl⟩
    exact exists_isRadialTubeAt hQ hc hσ h hx ((hU _).2.inter hA.isOpen_compl) ⟨(hU _).1, hQA s hx⟩
  choose! F hF hFfix hFQ using key
  obtain ⟨f, hf, hfF⟩ := exists_isIsotopyEnd_biUnion hX
    (fun x hx y hy hne => (hUd hx hy hne).mono inter_subset_left inter_subset_left) hF
  refine ⟨f, hf.mono (iUnion₂_subset fun x _ => inter_subset_right), fun s t ht => ?_,
    fun φ hφ s v hv hvt => ?_⟩
  · by_cases hm : Q (s, 0, t) ∈ ⋃ x ∈ {x | x ∈ V.region.pages {c} ∧ ∃ s, Q (s, 0, 0) = x}, U x ∩ Aᶜ
    · obtain ⟨x, hx, hxm⟩ := mem_iUnion₂.1 hm
      rw [hfF x hx hxm, hFfix x hx s t ht]
    · exact hf.eq_of_notMem hm
  · have hx : Q (s, 0, 0) ∈ V.region.pages {c} :=
      Region.mem_pages_of_mem_trace hφ (e := false) hv hvt
    obtain ⟨a, κ, ρ, ha, hκ, hρ, hρ0, hvρ, hev⟩ := hFQ _ ⟨hx, s, rfl⟩ φ hφ s v rfl hv hvt
    refine ⟨a, κ, ρ, ha, hκ, hρ, hρ0, hvρ, ?_⟩
    have hQc : ContinuousAt Q (s, 0, 0) :=
      (hQ.isLocalDiffeomorphAt (s, 0, 0) (by simp) (by simp)).contMDiffAt.continuousAt
    filter_upwards [hev, hQc.eventually (((hU _).2.inter hA.isOpen_compl).mem_nhds
      ⟨(hU (Q (s, 0, 0))).1, hQA s hx⟩)] with z h1 h2
    rw [comp_apply, hfF _ ⟨hx, s, rfl⟩ h2]
    exact h1

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
