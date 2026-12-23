/-
A surgery map determines the framing of the link.
-/
import Canon.Other.Proofs.Lemmas.Knot.Framing.BlackboardHomotopy
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# The framing of a surgery

Surgery on a framed link gives a map of the exterior of the link to the result.  This map
determines the framing: near the new core the longitudes of the tubes shrink to points.  So a
diffeomorphism of space that carries one link to another, and one such map to the other, carries
the framings to homotopic framings.

## Main results

* `Published3.Links.exists_fderiv_tubeVector_eq`
* `Published3.Links.areFramingsHomotopic_of_isSurgeryGluing`
-/

open Set Filter Function Canon Canon.Link
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Published3.Links

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {L L' : Link} {o o' : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {τ' : Fin L'.numComponents → ℝ × ℂ → E3}
  {ψ ψ' : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M}
  {σ' : Fin L'.numComponents → ℝ × ℂ → M}

/-- The limit of a curve that leaves the core of a tube transversally, read in the result of the
surgery: a point of the new core, whose parameter is the angle of departure. -/
theorem tendsto_of_hasDerivAt (g : L.IsSurgeryGluing o τ ψ σ) (j : Fin L.numComponents)
    {q : ℝ → ℝ × ℂ} {t s ρ : ℝ} {b : ℝ} (hρ : 0 < ρ) (h0 : q 0 = (t, 0))
    (hq : HasDerivAt q (b, ρ * unitPoint s) 0) :
    Tendsto (fun r => ψ (toSphereThree (τ j (q r)))) (𝓝[>] 0) (𝓝 (σ j (s, 0))) := by
  have hw : HasDerivAt (fun r => (q r).2) (ρ * unitPoint s) 0 := hq.snd
  have hw0 : (q 0).2 = 0 := by rw [h0]
  -- the disc coordinate, turned back by the angle of departure
  set c : ℝ → ℂ := fun r => unitPoint (-s) * (q r).2
  have hc : HasDerivAt c (ρ : ℂ) 0 := by
    refine (hw.const_mul (unitPoint (-s))).congr_deriv ?_
    rw [mul_left_comm, unitPoint_neg_mul_self, mul_one]
  have hslope : Tendsto (fun r : ℝ => r⁻¹ • c r) (𝓝[>] 0) (𝓝 (ρ : ℂ)) := by
    have h := (hasDerivAt_iff_tendsto_slope.1 hc).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    refine h.congr fun r => ?_
    simp [slope_def_module, c, hw0]
  have harg : Tendsto (fun r => (c r).arg) (𝓝[>] 0) (𝓝 0) := by
    have h := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 hρ)).tendsto.comp hslope
    rw [Complex.arg_ofReal_of_nonneg hρ.le] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact Complex.arg_real_mul _ (inv_pos.2 hr)
  have hne : ∀ᶠ r in 𝓝[>] (0 : ℝ), c r ≠ 0 := by
    filter_upwards [hslope.eventually_ne (Complex.ofReal_ne_zero.2 hρ.ne')] with r hr h
    exact hr (by rw [h, smul_zero])
  have hσ : Continuous (σ j) := continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph j p).contMDiffAt.continuousAt
  have hlim : Tendsto (fun r => σ j (s + (c r).arg / (2 * π), (‖(q r).2‖ : ℂ) *
      unitPoint (q r).1)) (𝓝[>] 0) (𝓝 (σ j (s, 0))) := by
    refine (hσ.tendsto (s, 0)).comp (Tendsto.prodMk_nhds ?_ ?_)
    · simpa using tendsto_const_nhds.add (harg.div_const (2 * π))
    · have h2 : Tendsto (fun r => ‖(q r).2‖) (𝓝[>] 0) (𝓝 0) := by
        have := hw.continuousAt.norm.tendsto
        rw [hw0, norm_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm (fun r => ?_) h2
      rw [norm_mul, norm_unitPoint, mul_one, Complex.norm_real, norm_norm]
  refine hlim.congr' ?_
  filter_upwards [hne] with r hr
  have hr0 : (q r).2 ≠ 0 := fun h => hr (by simp [c, h])
  rw [g.gluing j _ _ _ (norm_pos_iff.2 hr0)]
  refine congrArg (fun z => ψ (toSphereThree (τ j ((q r).1, z)))) ?_
  have hn : ‖c r‖ = ‖(q r).2‖ := by simp [c, norm_unitPoint]
  rw [unitPoint_add, mul_left_comm, ← hn, norm_mul_unitPoint_arg]
  show unitPoint s * (unitPoint (-s) * (q r).2) = _
  rw [← mul_assoc, mul_comm (unitPoint s), unitPoint_neg_mul_self, one_mul]

/-- The velocity of the core of a tube. -/
theorem deriv_curve_eq (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) (t : ℝ) :
    deriv (L.curve i) t = fderiv ℝ (τ i) (t, 0) (1, 0) := by
  have h1 := ((h.smooth i).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
  rw [show (τ i ∘ fun x => (id x, (0 : ℂ))) = L.curve i from funext (h.core i)] at h1
  exact h1.deriv

/-- **A surgery map determines the framing.**  If a diffeomorphism of space carries a component of
one link to a component of another and the maps of the exteriors to the results of surgeries
correspond under it, then it carries the vectors of the first tube to those of one constant
direction of the second tube, up to positive factors and tangents. -/
theorem exists_fderiv_tubeVector_eq [T2Space M] (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o' τ' ψ' σ') {D : E3 → E3} (hD : ContDiff ℝ ∞ D)
    (hD' : ∀ x, Injective (fderiv ℝ D x))
    (hψ : ∀ x ∉ L.image, ψ' (toSphereThree (D x)) = ψ (toSphereThree x))
    {i : Fin L.numComponents} {j : Fin L'.numComponents}
    (hij : ∀ t, D (L.curve i t) = L'.curve j t) :
    ∃ s : ℝ, ∀ t, ∃ b ρ : ℝ, 0 < ρ ∧ fderiv ℝ D (L.curve i t) (tubeVector τ i t) =
      b • deriv (L'.curve j) t + ρ • fderiv ℝ (τ' j) (t, 0) (0, unitPoint s) := by
  have key : ∀ t, ∃ b ρ s : ℝ, 0 < ρ ∧ fderiv ℝ D (L.curve i t) (tubeVector τ i t) =
      fderiv ℝ (τ' j) (t, 0) (b, ρ * unitPoint s) ∧ σ' j (s, 0) = σ i (0, 0) := by
    intro t
    let A : (ℝ × ℂ) ≃L[ℝ] E3 := (LinearEquiv.ofBijective
      (fderiv ℝ (τ' j) (t, 0)).toLinearMap (g'.tubes.deriv_bijective j _)).toContinuousLinearEquiv
    have hA : HasStrictFDerivAt (τ' j) (A : (ℝ × ℂ) →L[ℝ] E3) (t, 0) :=
      (g'.tubes.smooth j).contDiffAt.hasStrictFDerivAt (by simp)
    -- the transversal segment of the first tube, carried over and read in the second
    set k : ℝ → E3 := fun r => D (τ i (t, (r : ℂ)))
    have hk0 : k 0 = τ' j (t, 0) := by
      simp only [k, Complex.ofReal_zero, g.tubes.core, hij, g'.tubes.core]
    set v := fderiv ℝ D (L.curve i t) (tubeVector τ i t)
    have hk : HasDerivAt k v 0 := by
      have h1 : HasDerivAt (fun x : ℝ => (t, (x : ℂ))) ((0 : ℝ), (1 : ℂ)) 0 :=
        (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp
      have h2 := ((g.tubes.smooth i).differentiable (by simp)
        (t, ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt 0 h1
      have h3 := (hD.differentiable (by simp) (τ i (t, ((0 : ℝ) : ℂ)))).hasFDerivAt.comp_hasDerivAt
        0 h2
      rw [Complex.ofReal_zero, g.tubes.core] at h3
      exact h3
    set q : ℝ → ℝ × ℂ := fun r => hA.localInverse _ _ _ (k r)
    have hq0 : q 0 = (t, 0) := by
      simp only [q, hk0]
      exact hA.localInverse_apply_image
    have hq : HasDerivAt q (A.symm v) 0 := by
      have h := hA.to_localInverse.hasFDerivAt
      rw [← hk0] at h
      exact h.comp_hasDerivAt 0 hk
    have hqk : ∀ᶠ r in 𝓝 (0 : ℝ), τ' j (q r) = k r := by
      have h := hA.eventually_right_inverse
      rw [← hk0] at h
      exact hk.continuousAt.eventually h
    obtain ⟨b, w, hbw⟩ : ∃ b w, A.symm v = (b, w) := ⟨_, _, rfl⟩
    have hv : v = fderiv ℝ (τ' j) (t, 0) (b, w) := by
      rw [← A.apply_symm_apply v, hbw]
      rfl
    have hw : w ≠ 0 := by
      rintro rfl
      refine (g.tubes.isFraming_tubeVector i).ne_smul_deriv t b (hD' (L.curve i t) ?_)
      have hd : deriv (L'.curve j) t = fderiv ℝ D (L.curve i t) (deriv (L.curve i) t) := by
        rw [← funext hij]
        exact ((hD.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          ((L.smooth i).differentiable (by simp) t).hasDerivAt).deriv
      rw [map_smul, ← hd, deriv_curve_eq g'.tubes, ← map_smul]
      refine hv.trans (congrArg _ ?_)
      simp
    refine ⟨b, ‖w‖, w.arg / (2 * π), norm_pos_iff.2 hw, by rw [norm_mul_unitPoint_arg, hv], ?_⟩
    have hlim := tendsto_of_hasDerivAt g' j (norm_pos_iff.2 hw) hq0
      (by rw [norm_mul_unitPoint_arg]; exact hbw ▸ hq)
    have hσ : Continuous (σ i) := continuous_iff_continuousAt.2 fun p =>
      (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt
    have hlim' : Tendsto (fun r : ℝ => σ i (0, r * unitPoint t)) (𝓝[>] 0) (𝓝 (σ i (0, 0))) := by
      refine ((hσ.comp (by fun_prop : Continuous fun r : ℝ => ((0 : ℝ), (r : ℂ) * unitPoint t))
        ).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hlim (hlim'.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hqk] with r (hr : 0 < r) hqr
    have hoff : τ i (t, (r : ℂ)) ∉ L.image := fun h => by
      obtain ⟨l, u, e⟩ := mem_iUnion.1 h
      exact Complex.ofReal_ne_zero.2 hr.ne'
        (g.tubes.eq_imp i l _ _ (e.symm.trans (g.tubes.core l u).symm)).2.1
    rw [hqr, hψ _ hoff, g.gluing i _ _ _ hr, show unitPoint 0 = 1 by simp [unitPoint], mul_one]
  choose b ρ s hρ hv hs using key
  refine ⟨s 0, fun t => ⟨b t, ρ t, hρ t, ?_⟩⟩
  obtain ⟨-, k, hk⟩ := g'.core_eq_imp j j (s 0) (s t) ((hs 0).trans (hs t).symm)
  rw [hv t, hk, unitPoint_add, show unitPoint (k : ℝ) = 1 from ?_, mul_one,
    deriv_curve_eq g'.tubes, ← map_smul, ← map_smul, ← map_add]
  · simp
  · rw [unitPoint, mul_comm, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_two_pi, one_zpow,
      Circle.coe_one]

/-- The vectors of a tube in any constant direction are homotopic framings of its core. -/
theorem areFramingsHomotopic_transversal (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    (s : ℝ) : AreFramingsHomotopic (L.curve i)
      (fun t => fderiv ℝ (τ i) (t, 0) (0, unitPoint s)) (tubeVector τ i) := by
  refine ⟨fun u t => fderiv ℝ (τ i) (t, 0) (0, unitPoint ((1 - u) * s)), ?_,
    fun u => h.isFraming_transversal i (Circle.coe_ne_zero _), by simp, ?_⟩
  · exact (((h.smooth i).fderiv_right (by norm_num)).comp
      (contDiff_snd.prodMk contDiff_const)).clm_apply
        (contDiff_const.prodMk (contDiff_unitPoint.comp
          ((contDiff_const.sub contDiff_fst).mul contDiff_const)))
  · funext t
    simp [tubeVector, unitPoint]

/-- The framing of a framed link is homotopic to the vectors of tubes with its framing numbers. -/
theorem areFramingsHomotopic_tubeVector {F : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → E3}
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (i : Fin F.numComponents) :
    AreFramingsHomotopic (F.curve i) (F.framing i) (tubeVector τ i) :=
  SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq F.isFraming hτ.1.isFraming_tubeVector i
    ((⟨F.toLink, tubeVector τ, hτ.1.isFraming_tubeVector⟩ :
      SpatialFramedLink).framingNumber_eq_of_hasPushOffLinking i (hτ.hasPushOffLinking i)).symm

/-- **A diffeomorphism that respects surgery maps respects the framings.**  If a diffeomorphism of
space carries a component of one framed link to a component of another and the maps of the
exteriors to the results of the surgeries correspond under it, then it carries the framing of the
one to a framing homotopic to that of the other. -/
theorem areFramingsHomotopic_of_isSurgeryGluing [T2Space M] {F F' : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → E3} {τ' : Fin F'.numComponents → ℝ × ℂ → E3}
    {σ : Fin F.numComponents → ℝ × ℂ → M} {σ' : Fin F'.numComponents → ℝ × ℂ → M}
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (hτ' : F'.toLink.HasTubeFramings τ' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing o' τ' ψ' σ') {D D' : E3 → E3} (hD : ContDiff ℝ ∞ D)
    (hD' : ContDiff ℝ ∞ D') (hDD : ∀ x, D' (D x) = x)
    (hψ : ∀ x ∉ F.toLink.image, ψ' (toSphereThree (D x)) = ψ (toSphereThree x))
    {i : Fin F.numComponents} {j : Fin F'.numComponents}
    (hij : ∀ t, D (F.curve i t) = F'.curve j t) :
    AreFramingsHomotopic (F'.curve j) (fun t => fderiv ℝ D (F.curve i t) (F.framing i t))
      (F'.framing j) := by
  have hinj : ∀ x, Injective (fderiv ℝ D x) := fun x => by
    have h := (hD'.differentiable (by simp) (D x)).hasFDerivAt.comp x
      (hD.differentiable (by simp) x).hasFDerivAt
    rw [show D' ∘ D = id from funext hDD] at h
    exact LeftInverse.injective fun v => DFunLike.congr_fun (h.unique (hasFDerivAt_id x)) v
  obtain ⟨s, hs⟩ := exists_fderiv_tubeVector_eq g g' hD hinj hψ hij
  have h1 := (areFramingsHomotopic_tubeVector hτ i).map hD hD' hDD (F.smooth i) (F.periodic i)
  have h2 := (g.tubes.isFraming_tubeVector i).map hD hD' hDD (F.smooth i) (F.periodic i)
  rw [show (fun t => D (F.curve i t)) = F'.curve j from funext hij] at h1 h2
  have h3 := g'.tubes.isFraming_transversal j (a := unitPoint s) (Circle.coe_ne_zero _)
  refine h1.trans ((areFramingsHomotopic_of_segment h2 h3 fun x hx t c e => ?_).trans
    ((areFramingsHomotopic_transversal g'.tubes j s).trans
      (areFramingsHomotopic_tubeVector hτ' j).symm))
  obtain ⟨b, ρ, hρ, hb⟩ := hs t
  have hpos : 0 < (1 - x) * ρ + x := by
    rcases hx.1.eq_or_lt with rfl | hx0
    · simpa using hρ
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hx.2]) hρ.le) hx0
  refine h3.ne_smul_deriv t (((1 - x) * ρ + x)⁻¹ * (c - (1 - x) * b)) ?_
  rw [mul_smul, eq_inv_smul_iff₀ hpos.ne', sub_smul, ← e, hb]
  module

end Published3.Links

end
