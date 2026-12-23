/-
The local equation of the half-planes at a seam.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FacetCover
import Canon.Lemmas.FurtherProofs.ConicalBifolds.RayEquation
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamLift

/-!
# The local equation at a seam

Off the seam the three half-planes have one complex equation near each point of the seam.  The
quotient of the normal spaces by even sign changes is the double cover which is branched along them:
the equation has smooth roots there.

## Main results

* `FoamBifolds.IsSeamFrame.exists_straight`: coordinates in which the half-planes are straight.
* `FoamBifolds.IsSeamFrame.exists_isEquationSystem`: the equation and its roots.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb GaugeAnalysis.WebAtlas Manifold

noncomputable section

namespace FoamBifolds

variable {S Z : Set SpaceTime} {ψ : SpaceTime → SpaceTime} {m : ℝ → Fin 3 → Space}

/-- Off the seam there are coordinates in which the half-planes are the model rays at all times. -/
theorem IsSeamFrame.exists_straight (h : IsSeamFrame S Z ψ m) : ∃ Λ Ψ : SpaceTime → SpaceTime,
    (∀ᶠ p in 𝓝 (ψ 0), p ∉ Z → ContDiffAt ℝ ∞ Λ p ∧ ContDiffAt ℝ ∞ Ψ (Λ p) ∧ Ψ (Λ p) = p ∧
      (∀ᶠ q in 𝓝 (Λ p), Λ (Ψ q) = q) ∧ (Λ p).2 ≠ 0 ∧ (p ∈ S ↔ (Λ p).2 ∈ rays modelDirections)) ∧
    ∀ᶠ q in 𝓝 0, q.2 ≠ 0 → Λ (seamChart ψ m q) = (q.1, corner q.2) := by
  obtain ⟨k, hψ, hk⟩ := exists_inverse_of_isLocalDiffeomorphAt h.isLocalDiffeomorphAt
  obtain ⟨R, hR⟩ := exists_inverse_radial_rayMap
  refine ⟨fun x => ((k x).1, R (m (k x).1) (k x).2),
    fun q => ψ (q.1, radial (rayMap (m q.1)) q.2), ?_, ?_⟩
  · have h1 := hψ.self_of_nhds
    have hkt : Tendsto k (𝓝 (ψ 0)) (𝓝 0) := by
      simpa only [ContinuousAt, h1.2.2.1] using h1.2.1.continuousAt
    have hkt1 : Tendsto (fun p => (k p).1) (𝓝 (ψ 0)) (𝓝 0) := (continuous_fst.tendsto 0).comp hkt
    filter_upwards [hk, hkt.eventually hψ.eventually_nhds, hkt.eventually h.mem_iff,
      hkt1.eventually h.directions.eventually_nhds] with p h2 h3 h4 h5 hp
    rw [h2] at h4
    have hq0 : (k p).2 ≠ 0 := fun h6 => hp (h4.2.2 h6)
    obtain ⟨hm, hm1, hm2⟩ := h5.self_of_nhds
    obtain ⟨v, hv⟩ := surjective_fold hm1 hm2 (k p).2
    have hRv : R (m (k p).1) (k p).2 = corner v := by rw [← hv, fold, (hR _ hm1 hm2 _).1]
    have hv0 : corner v ≠ 0 := fun h6 => hq0 (by rw [← hv, fold, h6]; simp [radial])
    have hkp : ContDiffAt ℝ ∞ k p := by simpa only [h2] using h3.self_of_nhds.2.1
    have hΨ : ContDiffAt ℝ ∞ (fun q : SpaceTime => ((q.1, radial (rayMap (m q.1)) q.2) : SpaceTime))
        ((k p).1, corner v) :=
      contDiffAt_fst.prodMk (ContDiffAt.comp (f := fun q : SpaceTime => (m q.1, q.2))
        ((k p).1, corner v) (contDiffAt_radial_rayMap hm1 hm2 hv0)
          ((hm.comp ((k p).1, corner v) contDiffAt_fst).prodMk contDiffAt_snd))
    have hΨp : ((k p).1, radial (rayMap (m (k p).1)) (corner v)) = k p := Prod.ext rfl hv
    simp only [hRv, hΨp, h2]
    refine ⟨?_, ?_, trivial, ?_, hv0, ?_⟩
    · exact hkp.fst.prodMk (ContDiffAt.comp (f := fun x => (m (k x).1, (k x).2)) _
        ((hR _ hm1 hm2 _).2.2.2.2 hq0) ((hm.comp p hkp.fst).prodMk hkp.snd))
    · exact ContDiffAt.comp _ (by simpa only [hΨp] using h3.self_of_nhds.1) hΨ
    · have h6 := hΨ.continuousAt.tendsto
      rw [hΨp] at h6
      filter_upwards [h6.eventually h3, (continuous_fst.tendsto ((k p).1, corner v)).eventually h5]
        with q h7 h8
      rw [h7.2.2.1, (hR _ h8.2.1 h8.2.2 _).1]
    · rw [h4.1, ← hv, fold_mem_rays_iff hm1 hm2, corner_mem_rays_iff]
  · filter_upwards [(tendsto_seamChart h.directions).eventually hψ,
      (continuous_fst.tendsto' (0 : SpaceTime) 0 rfl).eventually h.directions] with q h1 h2 hq
    have h3 : k (seamChart ψ m q) = (q.1, fold (m q.1) q.2) := h1.2.2.1
    rw [h3, fold, (hR _ h2.2.1 h2.2.2 _).1]

theorem IsSeamFrame.tendsto_seamChart (h : IsSeamFrame S Z ψ m) :
    Tendsto (seamChart ψ m) (𝓝 0) (𝓝 (ψ 0)) :=
  h.isLocalDiffeomorphAt.contMDiffAt.continuousAt.tendsto.comp
    (FoamBifolds.tendsto_seamChart h.directions)

/-- The quotient map is smooth off the seam. -/
theorem IsSeamFrame.eventually_contDiffAt (h : IsSeamFrame S Z ψ m) :
    ∀ᶠ q in 𝓝 0, q.2 ≠ 0 → ContDiffAt ℝ ∞ (seamChart ψ m) q := by
  obtain ⟨k, hψ, -⟩ := exists_inverse_of_isLocalDiffeomorphAt h.isLocalDiffeomorphAt
  filter_upwards [(FoamBifolds.tendsto_seamChart h.directions).eventually hψ,
    (continuous_fst.tendsto' (0 : SpaceTime) 0 rfl).eventually h.directions] with q h1 h2 hq
  exact h1.1.comp q (contDiffAt_seamChart h2 hq)

/-- The points over the half-planes and over the seam. -/
theorem IsSeamFrame.eventually_seamChart_mem_iff (h : IsSeamFrame S Z ψ m) :
    ∀ᶠ q in 𝓝 0, (seamChart ψ m q ∈ S ↔ ¬ IsFree (Finset.univ : Finset (Fin 3)) q.2) ∧
      (seamChart ψ m q ∈ Z ↔ q.2 = 0) := by
  filter_upwards [(FoamBifolds.tendsto_seamChart h.directions).eventually h.mem_iff,
    (continuous_fst.tendsto' (0 : SpaceTime) 0 rfl).eventually h.directions] with q h1 h2
  refine ⟨h1.1.trans (fold_mem_rays_iff h2.2.1 h2.2.2 _), h1.2.trans ?_⟩
  rw [← norm_eq_zero (a := q.2), ← pow_eq_zero_iff (a := ‖q.2‖) two_ne_zero,
    ← norm_fold h2.2.1 h2.2.2, norm_eq_zero]
  rfl

/-- **A seam has a local equation** of its half-planes, which has roots on the quotient. -/
theorem IsSeamFrame.exists_isEquationSystem (hZ : IsClosed Z) (h : IsSeamFrame S Z ψ m) :
    ∃ (U : Set SpaceTime) (f : SpaceTime → ℂ),
      IsEquationSystem 𝓘(ℝ, SpaceTime) S (fun _ : Unit => U) (fun _ => f) ∧ Disjoint U Z ∧
        (∀ᶠ p in 𝓝 (ψ 0), p ∈ S → p ∉ Z → p ∈ U) ∧ ∀ᶠ q in 𝓝 0, q.2 ≠ 0 →
          IsCoverAt S (fun _ : Unit => U) (fun _ => f) (seamChart ψ m) q := by
  obtain ⟨Λ, Ψ, hΛ, hc⟩ := h.exists_straight
  let f (p : SpaceTime) : ℂ := rayCoord (Λ p).2
  let U : Set SpaceTime := {p | ∀ᶠ y in 𝓝 p, y ∉ Z ∧ ContDiffAt ℝ ∞ f y ∧ (f y = 0 ↔ y ∈ S) ∧
    (y ∈ S → Function.Surjective (fderiv ℝ f y))}
  refine ⟨U, f, ⟨fun _ => isOpen_setOfPred_eventually_nhds, fun _ y hy => ?_, fun hy => ?_,
    fun hy hS => ?_, fun _ _ => .refl _ _⟩, disjoint_left.2 fun y hy => hy.self_of_nhds.1, ?_, ?_⟩
  · exact hy.self_of_nhds.2.1.contMDiffAt.contMDiffWithinAt
  · exact hy.self_of_nhds.2.2.1
  · rw [mfderiv_eq_fderiv]
    exact hy.self_of_nhds.2.2.2 hS
  · filter_upwards [hΛ.eventually_nhds] with p h1 hpS hpZ
    obtain ⟨h2, -, -, -, h3, h4⟩ := h1.self_of_nhds hpZ
    have key {x : Space} (hx : x ≠ 0) (hr : x ∈ rays modelDirections) :
        ∃ i, ∃ t : ℝ, 0 < t ∧ x = t • modelDirections i := by
      obtain ⟨i, t, ht, rfl⟩ := hr
      exact ⟨i, t, ht.lt_of_ne fun h => hx (by rw [← h, zero_smul]), rfl⟩
    obtain ⟨i, t, ht, h5⟩ := key h3 (h4.1 hpS)
    have h6 : (Λ p).2 ∈ rayCoordDomain := by
      rw [h5]
      exact modelDirections_mem i ht
    filter_upwards [h1, hZ.isOpen_compl.mem_nhds hpZ,
      h2.continuousAt.snd (isOpen_rayCoordDomain.mem_nhds h6)] with y h7 h8 h9
    obtain ⟨h10, h11, h12, h13, h14, h15⟩ := h7 h8
    have hF := smoothNear_rayCoord h9
    have hf : ContDiffAt ℝ ∞ f y := ContDiffAt.comp (g := rayCoord) y hF.contDiffAt h10.snd
    refine ⟨h8, hf, (rayCoord_eq_zero_iff h9).trans h15.symm, fun hS z => ?_⟩
    obtain ⟨j, r, hr, h16⟩ := key h14 (h15.1 hS)
    obtain ⟨u, rfl⟩ := surjective_fderiv_rayCoord j hr z
    have h17 : HasFDerivAt (f ∘ Ψ) _ (Λ y) := HasFDerivAt.comp (Λ y)
      (by rw [h12]; exact (hf.differentiableAt (by simp)).hasFDerivAt)
      (h11.differentiableAt (by simp)).hasFDerivAt
    have h18 : HasFDerivAt (rayCoord ∘ Prod.snd) _ (Λ y) :=
      hF.differentiableAt.hasFDerivAt.comp (Λ y) hasFDerivAt_snd
    refine ⟨fderiv ℝ Ψ (Λ y) (0, u), (DFunLike.congr_fun (h17.unique
      (h18.congr_of_eventuallyEq (h13.mono fun q hq => ?_))) (0, u)).trans ?_⟩
    · simp [f, hq]
    · simp [h16]
  · filter_upwards [hc.eventually_nhds, h.eventually_contDiffAt.eventually_nhds,
      h.eventually_seamChart_mem_iff, h.tendsto_seamChart.eventually hΛ]
      with q h1 h2 h3 h4 hq hS _ _
    obtain ⟨w, hw⟩ := exists_isRootAt_corner q.1 hq (h3.1.1 hS)
    have hq' : ∀ᶠ r : SpaceTime in 𝓝 q, r.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne hq
    have h5 : ∀ᶠ r in 𝓝 q, Λ (seamChart ψ m r) = (r.1, corner r.2) := by
      filter_upwards [h1, hq'] with r h6 h7 using h6 h7
    refine ⟨w, ?_, hw.eventually_contMDiffAt, ?_, fun u hu => hw.eq_zero u ?_⟩
    · filter_upwards [h2, hq'] with r h6 h7 using (h6 h7).contMDiffAt
    · filter_upwards [hw.eventually_sq, h5] with r h6 h7
      simp only [h6, f, h7]
    · have h6 := (((h4 (mt h3.2.1 hq)).1.differentiableAt (by simp)).hasFDerivAt.comp q
        ((h2.self_of_nhds hq).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
          (h5.mono fun r hr => hr.symm)
      rw [mfderiv_eq_fderiv] at hu ⊢
      exact (DFunLike.congr_fun h6.fderiv u).trans
        ((congrArg (fderiv ℝ Λ (seamChart ψ m q)) hu).trans (map_zero _))

end FoamBifolds
