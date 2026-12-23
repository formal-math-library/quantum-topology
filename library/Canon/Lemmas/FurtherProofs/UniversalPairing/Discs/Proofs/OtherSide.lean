/-
A disc on the other side of a surface with the rim of a given one.
-/
import Canon.Bridge.Proofs.Manifold.NullDisc
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.LevelFlow

/-!
# The disc on the other side

The zeros of a smooth function on a closed three-manifold are regular, and a disc in the side where
the function is positive has its rim in the zeros.  If a map of a disc into the other side has the
same rim, then there is a smooth thickened disc on the other side which is the given one along the
rim.  So the two discs fit together to a sphere.

## Main results

* `UniversalPairing.exists_otherSide`: the disc.
-/

open Set Function Filter Metric Topology Canon Canon.Chartwise Canon.Smoothing
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {g : N → ℝ} {Φ : ℝ → N → N} {δ : ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- A map into a three-manifold with a smooth left inverse is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_eventually_leftInverse [IsManifold (𝓡 3) ∞ N] {f : ℂ × ℝ → N}
    {r : N → ℂ × ℝ} {p : ℂ × ℝ} (hf : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f q)
    (hr : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ r (f p)) (hrf : ∀ᶠ q in 𝓝 p, r (f q) = q) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f p := by
  have hd := mfderiv_comp p (hr.mdifferentiableAt (by simp))
    (hf.self_of_nhds.mdifferentiableAt (by simp))
  rw [(show r ∘ f =ᶠ[𝓝 p] id from hrf).mfderiv_eq, mfderiv_id] at hd
  have hinj : Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p) := fun a b h =>
    (DFunLike.congr_fun hd a).trans ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) r (f p)) h).trans
      (DFunLike.congr_fun hd b).symm)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hf ⟨hinj, ?_⟩
  let L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) ?_).1 hinj
  rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self,
    finrank_euclideanSpace_fin]

/-! ### The collar -/

/-- The annulus next to the unit circle as a cylinder of height `c` over the circle. -/
def rimCoord (c : ℝ) (z : ℂ) : ℂ × ℝ := ((‖z‖⁻¹ : ℝ) • z, c * (‖z‖ - 1))

theorem contDiffAt_rimCoord (c : ℝ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (rimCoord c) z :=
  (((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id).prodMk
    (contDiffAt_const.mul ((contDiffAt_norm ℝ hz).sub contDiffAt_const))

theorem norm_rimCoord_fst (c : ℝ) {z : ℂ} (hz : z ≠ 0) : ‖(rimCoord c z).1‖ = 1 :=
  norm_inv_norm_smul hz

/-- The annulus is recovered from the cylinder. -/
theorem smul_rimCoord {c : ℝ} (hc : c ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (1 + (rimCoord c z).2 / c) • (rimCoord c z).1 = z := by
  rw [rimCoord, mul_div_cancel_left₀ _ hc, add_sub_cancel, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]

/-- The collar on the other side of the annulus at the rim of a meridian chart. -/
def rimCollar (Φ : ℝ → N → N) (e : OpenPartialHomeomorph (ℂ × ℝ) N) (c ε : ℝ) (p : ℂ × ℝ) : N :=
  Φ (-(ε * p.2)) (e (rimCoord c p.1))

/-- The part of the plane and the heights on which the collar is used. -/
abbrev rimDomain : Set (ℂ × ℝ) := {z : ℂ | ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)} ×ˢ Ioo (-1) 1

theorem isOpen_rimDomain : IsOpen rimDomain :=
  (isOpen_Ioo.preimage continuous_norm).prod isOpen_Ioo

theorem ne_zero_of_mem_rimDomain {p : ℂ × ℝ} (hp : p ∈ rimDomain) : p.1 ≠ 0 := fun h => by
  have h1 : (1 / 2 : ℝ) < ‖p.1‖ := hp.1.1
  rw [h, norm_zero] at h1
  linarith

section Collar

variable {c ε : ℝ} (h : IsLevelFlow g Φ δ) (he : IsMeridianChart g e) (hc : 0 < c)
  (hce : slab c ⊆ e.source) (hε : 0 < ε) (hεδ : ε < δ)
include hc hce

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem rimCoord_mem_source {z : ℂ} (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    rimCoord c z ∈ e.source := by
  have hz0 : z ≠ 0 := fun h0 => by
    have h1 := hz.1
    rw [h0, norm_zero] at h1
    linarith
  refine hce ⟨?_, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_rimCoord_fst c hz0]
    linarith
  · change -c ≤ c * (‖z‖ - 1)
    nlinarith [hz.1]
  · change c * (‖z‖ - 1) ≤ c
    nlinarith [hz.2]

include he in
theorem apply_rimCoord {z : ℂ} (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)) : g (e (rimCoord c z)) = 0 := by
  have hz0 : z ≠ 0 := fun h0 => by
    have h1 := hz.1
    rw [h0, norm_zero] at h1
    linarith
  exact (he.eq_zero_iff _ (rimCoord_mem_source hc hce hz)).2 (norm_rimCoord_fst c hz0)

include h he hε hεδ

/-- The height in the collar. -/
theorem apply_rimCollar {p : ℂ × ℝ} (hp : p ∈ rimDomain) :
    g (rimCollar Φ e c ε p) = -(ε * p.2) := by
  refine h.apply_flow_zero (apply_rimCoord he hc hce hp.1) ?_
  rw [abs_neg, abs_mul, abs_of_pos hε]
  have h1 : |p.2| < 1 := abs_lt.2 hp.2
  nlinarith [abs_nonneg p.2]

theorem injOn_rimCollar : InjOn (rimCollar Φ e c ε) rimDomain := by
  intro p hp q hq hpq
  have h1 := congrArg g hpq
  rw [apply_rimCollar h he hc hce hε hεδ hp, apply_rimCollar h he hc hce hε hεδ hq] at h1
  have h2 : p.2 = q.2 := mul_left_cancel₀ hε.ne' (neg_injective h1)
  have h3 := congrArg (Φ (ε * p.2)) hpq
  rw [rimCollar, rimCollar, ← h2, h.apply_neg, h.apply_neg] at h3
  have h4 := e.injOn (rimCoord_mem_source hc hce hp.1) (rimCoord_mem_source hc hce hq.1) h3
  refine Prod.ext ?_ h2
  rw [← smul_rimCoord hc.ne' (ne_zero_of_mem_rimDomain hp), h4,
    smul_rimCoord hc.ne' (ne_zero_of_mem_rimDomain hq)]

theorem isLocalDiffeomorphAt_rimCollar [IsManifold (𝓡 3) ∞ N] (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    {p : ℂ × ℝ} (hp : p ∈ rimDomain) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (rimCollar Φ e c ε) p := by
  have hsm : ∀ q ∈ rimDomain, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (rimCollar Φ e c ε) q :=
    fun q hq => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun r : ℂ × ℝ => e (rimCoord c r.1)) q :=
      (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds
        (rimCoord_mem_source hc hce hq.1))).comp q
          (((contDiffAt_rimCoord c (ne_zero_of_mem_rimDomain hq)).comp q
            contDiffAt_fst).contMDiffAt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ) ∞ (fun r : ℂ × ℝ => -(ε * r.2)) q :=
      (contDiff_const.mul contDiff_snd).neg.contMDiff.contMDiffAt
    exact ContMDiffAt.comp (I' := 𝓘(ℝ).prod (𝓡 3)) q
      (h.contMDiff (-(ε * q.2), e (rimCoord c q.1))) (h2.prodMk h1)
  let r : N → ℂ × ℝ := fun y =>
    ((1 + (e.symm (Φ (-g y) y)).2 / c) • (e.symm (Φ (-g y) y)).1, -g y / ε)
  have hback : ∀ q ∈ rimDomain, Φ (-g (rimCollar Φ e c ε q)) (rimCollar Φ e c ε q) =
      e (rimCoord c q.1) := fun q hq => by
    rw [apply_rimCollar h he hc hce hε hεδ hq, neg_neg, rimCollar, h.apply_neg]
  refine isLocalDiffeomorphAt_of_eventually_leftInverse (r := r) ?_ ?_ ?_
  · filter_upwards [isOpen_rimDomain.mem_nhds hp] with q hq using hsm q hq
  · have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => Φ (-g y) y) (rimCollar Φ e c ε p) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ).prod (𝓡 3)) _ (h.contMDiff _)
        ((hg.neg.contMDiffAt).prodMk contMDiffAt_id)
    have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (fun y => e.symm (Φ (-g y) y))
        (rimCollar Φ e c ε p) := by
      refine ContMDiffAt.comp (I' := 𝓡 3) _ (he.contMDiffOn_symm.contMDiffAt
        (e.open_target.mem_nhds ?_)) h1
      rw [hback p hp]
      exact e.map_source (rimCoord_mem_source hc hce hp.1)
    have h3 : ContDiff ℝ ∞ fun q : (ℂ × ℝ) × ℝ => ((1 + q.1.2 / c) • q.1.1, -q.2 / ε) := by
      fun_prop
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, (ℂ × ℝ) × ℝ)) _ h3.contMDiff.contMDiffAt
      (h2.prodMk_space hg.contMDiffAt)
  · filter_upwards [isOpen_rimDomain.mem_nhds hp] with q hq
    refine Prod.ext ?_ ?_
    · change (1 + (e.symm (Φ (-g _) _)).2 / c) • (e.symm (Φ (-g _) _)).1 = q.1
      rw [hback q hq, e.left_inv (rimCoord_mem_source hc hce hq.1),
        smul_rimCoord hc.ne' (ne_zero_of_mem_rimDomain hq)]
    · change -g _ / ε = q.2
      rw [apply_rimCollar h he hc hce hε hεδ hq, neg_neg, mul_div_cancel_left₀ _ hε.ne']

end Collar

/-! ### The disc -/

/-- **A disc on the other side.**  The rim of a disc in the side where the function `g` is positive
bounds a map of a disc into the other side.  Then it bounds there a smooth thickened disc, which
is the given one along the rim. -/
theorem exists_otherSide [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (he : IsMeridianChart g e) {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFg : ∀ z ∈ closedBall (0 : ℂ) 1, g (F z) ≤ 0) (hFe : ∀ z : ℂ, ‖z‖ = 1 → F z = e (z, 0)) :
    ∃ (ρ τ : ℝ) (Θ : ℂ × ℝ → N), 1 < ρ ∧ 0 < τ ∧
      (∀ p ∈ ball (0 : ℂ) ρ ×ˢ Ioo (-τ) τ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Θ p) ∧
      InjOn Θ (ball 0 ρ ×ˢ Ioo (-τ) τ) ∧
      (∀ p ∈ ball (0 : ℂ) ρ ×ˢ Ioo (-τ) τ,
        (g (Θ p) ≤ 0 ↔ ‖p.1‖ ≤ 1) ∧ (g (Θ p) = 0 ↔ ‖p.1‖ = 1)) ∧
      ∀ (u : ℂ) (t : ℝ), ‖u‖ = 1 → t ∈ Ioo (-τ) τ → (u, t) ∈ e.source ∧ Θ (u, t) = e (u, t) := by
  obtain ⟨Φ, δ, h⟩ := exists_levelFlow hg hreg
  obtain ⟨c, hc, hce⟩ := exists_slab_subset e.open_source he.disc_subset
  replace hce := hce c le_rfl
  set ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos h.pos
  have hεδ : ε < δ := half_lt_self h.pos
  set ι := rimCollar Φ e c ε
  have hι := fun p (hp : p ∈ rimDomain) => apply_rimCollar h he hc hce hε hεδ hp
  have hιd := fun p (hp : p ∈ rimDomain) => isLocalDiffeomorphAt_rimCollar h he hc hce hε hεδ hg hp
  let H : N → ℝ := fun y => -g y / ε
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := by
    have h1 : ContDiff ℝ ∞ fun s : ℝ => -s / ε := by fun_prop
    exact h1.contMDiff.comp hg
  have hιH : ∀ p ∈ rimDomain, H (ι p) = p.2 := fun p hp => by
    change -g _ / ε = p.2
    rw [hι p hp, neg_neg, mul_div_cancel_left₀ _ hε.ne']
  let W : Set N := {y | g y < 0} ∪ ι '' rimDomain
  have hW : IsOpen W := (isOpen_lt hg.continuous continuous_const).union
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_rimDomain hιd)
  have hlevel : ∀ y ∈ W, H y = 0 → ∃ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ ι (z, 0) = y := by
    rintro y (hy | ⟨p, hp, rfl⟩) h0
    · have h1 : -g y / ε = 0 := h0
      rw [div_eq_zero_iff, neg_eq_zero] at h1
      exact absurd (h1.resolve_right hε.ne') hy.ne
    · rw [hιH p hp] at h0
      exact ⟨p.1, hp.1, by rw [← h0]⟩
  -- the given map is pushed off the zeros
  have hrim : ∀ z : ℂ, ‖z‖ = 1 → ι (z, 0) = e (z, 0) := fun z hz => by
    change Φ (-(ε * 0)) (e (rimCoord c z)) = _
    rw [mul_zero, neg_zero, h.zero, rimCoord, hz, inv_one, one_smul, sub_self, mul_zero]
  let F' : ℂ → N := fun z => Φ (-(ε * (1 - ‖z‖))) (F z)
  have hF' : ContinuousOn F' (closedBall 0 1) :=
    h.contMDiff.continuous.comp_continuousOn ((by fun_prop : ContinuousOn
      (fun z : ℂ => -(ε * (1 - ‖z‖))) _).prodMk hF)
  have hF'ι : ∀ z ∈ sphere (0 : ℂ) 1, F' z = ι (z, 0) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    change Φ (-(ε * (1 - ‖z‖))) (F z) = _
    rw [hrim z hz, hz, sub_self, mul_zero, neg_zero, h.zero, hFe z hz]
  have hF'W : MapsTo F' (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y} := fun z hz => by
    have hz1 := mem_closedBall_zero_iff.1 hz
    rcases hz1.eq_or_lt with h1 | h1
    · have hmem : ((z, 0) : ℂ × ℝ) ∈ rimDomain :=
        ⟨by change ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2); rw [h1]; norm_num, by norm_num⟩
      rw [hF'ι z (mem_sphere_zero_iff_norm.2 h1)]
      exact ⟨.inr ⟨_, hmem, rfl⟩, (hιH _ hmem).ge⟩
    · have h2 : 0 < ε * (1 - ‖z‖) := mul_pos hε (sub_pos.2 h1)
      have h3 : |ε * (1 - ‖z‖)| < δ := by
        rw [abs_of_pos h2]
        nlinarith [norm_nonneg z]
      have h4 : g (F' z) < 0 := by
        refine lt_of_le_of_ne (not_lt.1 fun h5 => ?_) fun h5 => ?_
        · exact ((h.pos_iff hg.continuous h3).1 h5).not_ge ((hFg z hz).trans h2.le)
        · exact h2.not_ge ((h.eq_zero_iff h3).1 h5 ▸ hFg z hz)
      exact ⟨.inl h4, div_nonneg (neg_nonneg.2 h4.le) hε.le⟩
  obtain ⟨r₀, d, τ, Θ, hr₀, -, hd, hτ, hband, hΘd, hΘi, -, hΘH⟩ :=
    exists_nullDisc (a := 1 / 2) (b := 3 / 2) (by norm_num) (by norm_num) (by norm_num) hW
      hH.contMDiffOn (injOn_rimCollar h he hc hce hε hεδ) hιd (fun p hp => .inr ⟨p, hp, rfl⟩) hιH
      hlevel hF' hF'W hF'ι
  have hcd : 0 < c * d := mul_pos hc hd
  -- the height is scaled to that of the chart
  let S : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (c * d)⁻¹ (inv_ne_zero hcd.ne')))
  have hS : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-(c * d * τ)) (c * d * τ),
      S p ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-τ) τ := fun p hp => by
    refine ⟨hp.1, ?_, ?_⟩
    · change -τ < (c * d)⁻¹ * p.2
      rw [inv_mul_eq_div, lt_div_iff₀ hcd]
      linarith [hp.2.1]
    · change (c * d)⁻¹ * p.2 < τ
      rw [inv_mul_eq_div, div_lt_iff₀ hcd]
      linarith [hp.2.2]
  refine ⟨2, c * d * τ, Θ ∘ S, one_lt_two, mul_pos hcd hτ, fun p hp => ?_, fun p hp q hq hpq => ?_,
    fun p hp => ?_, fun u t hu ht => ?_⟩
  · exact (S.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := N) (hΘd _ (hS p hp))
  · exact S.injective (hΘi (hS p hp) (hS q hq) hpq)
  · rcases lt_or_ge ‖p.1‖ 1 with h1 | h1
    · have h2 : 0 < -g (Θ (S p)) / ε := hΘH _ ⟨mem_ball_zero_iff.2 h1, (hS p hp).2⟩
      have h3 : g (Θ (S p)) < 0 := neg_pos.1 ((div_pos_iff_of_pos_right hε).1 h2)
      exact ⟨iff_of_true h3.le h1.le, iff_of_false h3.ne h1.ne⟩
    · obtain ⟨h2, h3⟩ := hband _ (hS p hp) (by change _ ≤ ‖p.1‖; linarith)
      have h4 : g (Θ (S p)) = ε * (‖p.1‖ - 1) := by
        rw [h3, hι _ h2, ← mul_neg]
        exact congrArg (ε * ·) (neg_sub _ _)
      rw [comp_apply, h4]
      refine ⟨⟨fun h5 => ?_, fun h5 => ?_⟩, ⟨fun h5 => ?_, fun h5 => ?_⟩⟩
      · exact sub_nonpos.1 (nonpos_of_mul_nonpos_right h5 hε)
      · exact mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 h5)
      · exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hε.ne')
      · rw [h5, sub_self, mul_zero]
  · have key : ∀ s ∈ Ioo (-(c * d * τ)) (c * d * τ), ((1 + s / c) • u, (0 : ℝ)) ∈ rimDomain ∧
        Θ (S (u, s)) = ι ((1 + s / c) • u, 0) := fun s hs => by
      have h1 := hband _ (hS (u, s) ⟨mem_ball_zero_iff.2 (hu.trans_lt one_lt_two), hs⟩)
        (by change _ ≤ ‖u‖; linarith)
      have h2 : bandPolar d (S (u, s)) = ((1 + s / c) • u, 0) := by
        refine Prod.ext ?_ ?_
        · change (1 + d * ((c * d)⁻¹ * s)) • ((‖u‖⁻¹ : ℝ) • u) = _
          rw [hu, inv_one, one_smul]
          congr 2
          field_simp
        · change 1 - ‖u‖ = 0
          rw [hu, sub_self]
      rwa [h2] at h1
    have h5 : 0 < 1 + t / c := by
      by_contra! hle
      have h1 : t ≤ -c := by
        have := mul_le_mul_of_nonneg_left hle hc.le
        rw [mul_add, mul_div_cancel₀ _ hc.ne'] at this
        linarith
      refine ne_zero_of_mem_rimDomain (key (-c) ⟨ht.1.trans_le h1, by
        linarith [mul_pos hcd hτ]⟩).1 ?_
      rw [neg_div, div_self hc.ne', add_neg_cancel, zero_smul]
    obtain ⟨h2, h3⟩ := key t ht
    have h6 : rimCoord c ((1 + t / c) • u) = (u, t) := by
      rw [rimCoord, norm_smul, hu, mul_one, Real.norm_of_nonneg h5.le, smul_smul,
        inv_mul_cancel₀ h5.ne', one_smul, add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
    refine ⟨h6 ▸ rimCoord_mem_source hc hce h2.1, h3.trans ?_⟩
    change Φ (-(ε * 0)) (e (rimCoord c _)) = _
    rw [h6, mul_zero, neg_zero, h.zero]

end UniversalPairing
