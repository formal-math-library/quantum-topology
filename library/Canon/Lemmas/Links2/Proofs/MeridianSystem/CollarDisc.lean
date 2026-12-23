import Canon.Bridge.Proofs.BHMV.ConformalBlocks.RimSqueeze
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscPlane
import Canon.Published2.MeridianSystem

/-!
# Discs of an open handlebody bounded by a curve at its end

An open handlebody `U` carries a collar of its missing boundary surface.  `Canon.IsMeridianDisc`
says that an open disc, closed in `U`, runs to the end of `U` along the annulus over a curve `γ` of
the surface.  The official `Published2.MeridianSystem.IsMeridianDisk` is about a compact disc of a
compact handlebody.

## Main results

* `Published2.Links.MeridianSystem.exists_isMeridianDisc_iff`: the discs of the first notion are
  the sets which run along the annulus over `γ` from some height of the collar on, and whose part up
  to a greater height is a disc of the second notion.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.MeridianSystem

open Canon Published2.MeridianSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [CompactSpace F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}

/-- The boundary of the part of the handlebody up to a height is the level of this height. -/
theorem frontier_compl_image_Ioi (hc : IsBoundaryCollar oP oU c) (s : openUnitInterval) :
    frontier (c '' (univ ×ˢ Ioi s))ᶜ = c '' (univ ×ˢ {s}) := by
  have ho : IsOpen (c '' (univ ×ˢ Ioi s)) :=
    hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)
  rw [frontier_compl, ho.frontier_eq]
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hy, hy'⟩
    obtain ⟨⟨x, r⟩, ⟨-, hr⟩, rfl⟩ := closure_minimal
      (image_mono (prod_mono_right Ioi_subset_Ici_self)) (hc.isClosed_image_Ici s) hy
    refine ⟨(x, r), ⟨trivial, ?_⟩, rfl⟩
    by_contra hne
    exact hy' ⟨(x, r), ⟨trivial, lt_of_le_of_ne hr (Ne.symm hne)⟩, rfl⟩
  · rintro _ ⟨⟨x, r⟩, ⟨-, rfl : r = s⟩, rfl⟩
    refine ⟨?_, fun ⟨q, ⟨_, hq⟩, he⟩ => ?_⟩
    · refine image_closure_subset_closure_image hc.isOpenEmbedding.continuous
        (mem_image_of_mem c ?_)
      rw [closure_prod_eq]
      refine ⟨subset_closure trivial, closure_subtype.2 ?_⟩
      rw [show (Subtype.val '' Ioi r : Set ℝ) = Ioo (r : ℝ) 1 from Set.ext fun u =>
        ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨hv, v.2.2⟩, fun hu =>
          ⟨⟨u, r.2.1.trans hu.1, hu.2⟩, hu.1, rfl⟩⟩, closure_Ioo r.2.2.ne]
      exact ⟨le_rfl, r.2.2.le⟩
    · rw [hc.injective he] at hq
      exact lt_irrefl r hq

/-- Every point of the plane other than the origin has polar coordinates. -/
private theorem exists_polarExp {w : ℂ} (hw : w ≠ 0) : ∃ σ u, polarExp σ u = w := by
  refine ⟨(Complex.log w).re / (2 * π), (Complex.log w).im / (2 * π), ?_⟩
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  refine (congrArg Complex.exp (Eq.trans ?_ (Complex.re_add_im (Complex.log w)))).trans
    (Complex.exp_log hw)
  push_cast
  field_simp

variable {γ : SimpleClosedCurve I F} {d : openUnitDisc → U} {hc : IsBoundaryCollar oP oU c}

/-- Cut off at a height of the collar, a disc that runs to the end of the handlebody along the
annulus over `γ` is a meridian disc, whose meridian curve is the copy of `γ` at this height. -/
theorem exists_isMeridianDisk (hd : IsMeridianDisc hc γ d) : ∃ t s : openUnitInterval, t < s ∧
    range d ∩ c '' (univ ×ˢ Ioi t) = c '' (γ.range ×ˢ Ioi t) ∧
    IsMeridianDisk (c '' (univ ×ˢ Ioi s))ᶜ (range d \ c '' (univ ×ˢ Ioi s))
      (c '' (γ.range ×ˢ {s})) := by
  obtain ⟨D⟩ := hd.nonempty_discPlane
  have hmono : StrictMono D.height := fun a b hab =>
    strictMono_of_deriv_pos D.deriv_height_pos hab
  have hcov : ∀ p, D.height 0 < p.2 → c p ∈ range d → ∃ σ u, 0 < σ ∧ p = (γ u, D.height σ) :=
    fun p hp hpd => by
      obtain ⟨u, hu⟩ := D.mem_range_of_lt p hp hpd
      obtain ⟨σ, hσ, hσp⟩ := D.exists_height p.2 hp
      exact ⟨σ, u, hσ, Prod.ext hu.symm hσp.symm⟩
  have hpol : ∀ σ u, 0 ≤ σ → c (γ u, D.height σ) ∈ range d := fun σ u hσ => by
    rw [← D.range_eq, ← D.apply_polarExp σ u hσ]
    exact mem_range_self _
  have hvert : range d ∩ c '' (univ ×ˢ Ioi (D.height 0)) = c '' (γ.range ×ˢ Ioi (D.height 0)) := by
    ext y
    constructor
    · rintro ⟨hy, p, ⟨-, hp⟩, rfl⟩
      exact ⟨p, ⟨D.mem_range_of_lt p hp hy, hp⟩, rfl⟩
    · rintro ⟨⟨_, r⟩, ⟨⟨u, rfl⟩, hr⟩, rfl⟩
      obtain ⟨σ, hσ, rfl⟩ := D.exists_height r hr
      exact ⟨hpol σ u hσ.le, _, ⟨trivial, hr⟩, rfl⟩
  have h01 : D.height 0 < D.height 1 := hmono one_pos
  -- the part of the disc above a height is the outside of a circle
  have hout : ∀ w, D.toFun w ∈ c '' (univ ×ˢ Ioi (D.height 1)) ↔ Real.exp (2 * π) < ‖w‖ := by
    intro w
    constructor
    · rintro ⟨p, ⟨-, hp⟩, he⟩
      obtain ⟨σ, u, hσ, rfl⟩ := hcov p (h01.trans hp) (he ▸ D.range_eq ▸ mem_range_self w)
      rw [← D.apply_polarExp σ u hσ.le] at he
      rw [← D.injective he, norm_polarExp, Real.exp_lt_exp]
      have : 1 < σ := hmono.lt_iff_lt.1 hp
      nlinarith [Real.pi_pos]
    · intro hw
      obtain ⟨σ, u, rfl⟩ := exists_polarExp (norm_pos_iff.1 ((Real.exp_pos _).trans hw))
      rw [norm_polarExp, Real.exp_lt_exp] at hw
      have hσ : 1 < σ := by nlinarith [Real.pi_pos]
      exact ⟨(γ u, D.height σ), ⟨trivial, hmono hσ⟩, (D.apply_polarExp σ u (by linarith)).symm⟩
  have hρ := Real.exp_pos (2 * π)
  let m : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp (2 * π)) hρ.ne')
  have hm : ∀ z, ‖m z‖ = Real.exp (2 * π) * ‖z‖ := fun z => by
    rw [show m z = Real.exp (2 * π) • z from rfl, norm_smul, Real.norm_of_nonneg hρ.le]
  have hle : ∀ z, D.toFun (m z) ∈ c '' (univ ×ˢ Ioi (D.height 1)) ↔ 1 < ‖z‖ := fun z => by
    rw [hout, hm, lt_mul_iff_one_lt_right hρ]
  refine ⟨D.height 0, D.height 1, h01, hvert, ⟨D.toFun ∘ m, ⟨univ, isOpen_univ, subset_univ _,
    (D.contMDiff.comp m.contDiff.contMDiff).contMDiffOn⟩, (D.injective.comp m.injective).injOn,
    fun z _ => ?_, ?_, ?_⟩, fun y hy => hy.2, ?_⟩
  · rw [mfderiv_comp z (D.contMDiff.mdifferentiable (by simp) _)
      m.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, m.fderiv]
    exact (D.injective_mfderiv _).comp m.injective
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨D.range_eq ▸ mem_range_self (m z), fun h =>
        ((hle z).1 h).not_ge (mem_closedBall_zero_iff.1 hz)⟩
    · rintro ⟨hy, hy'⟩
      rw [← D.range_eq] at hy
      obtain ⟨w, rfl⟩ := hy
      obtain ⟨z, rfl⟩ := m.surjective w
      exact ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 fun h => hy' ((hle z).2 h)), rfl⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖m z‖ = Real.exp (2 * π) := by rw [hm, mem_sphere_zero_iff_norm.1 hz, mul_one]
      obtain ⟨σ, u, hσ⟩ := exists_polarExp (norm_pos_iff.1 (hρ.trans_eq hz1.symm))
      rw [← hσ, norm_polarExp, Real.exp_eq_exp, mul_eq_left₀ Real.two_pi_pos.ne'] at hz1
      subst hz1
      exact ⟨(γ u, D.height 1), ⟨⟨u, rfl⟩, rfl⟩, (D.apply_polarExp 1 u zero_le_one).symm.trans
        (congrArg D.toFun hσ)⟩
    · rintro ⟨⟨_, r⟩, ⟨⟨u, rfl⟩, rfl : r = D.height 1⟩, rfl⟩
      obtain ⟨z, hz⟩ := m.surjective (polarExp 1 u)
      have h1 := hm z
      rw [hz, norm_polarExp, mul_one, eq_comm, mul_eq_left₀ hρ.ne'] at h1
      exact ⟨z, mem_sphere_zero_iff_norm.2 h1, (congrArg D.toFun hz).trans
        (D.apply_polarExp 1 u zero_le_one)⟩
  · rw [frontier_compl_image_Ioi hc]
    ext y
    constructor
    · rintro ⟨⟨hy, -⟩, ⟨x, r⟩, ⟨-, rfl : r = D.height 1⟩, rfl⟩
      exact ⟨(x, D.height 1), ⟨D.mem_range_of_lt _ h01 hy, rfl⟩, rfl⟩
    · rintro ⟨⟨_, r⟩, ⟨⟨u, rfl⟩, rfl : r = D.height 1⟩, rfl⟩
      refine ⟨⟨hpol 1 u zero_le_one, fun ⟨q, ⟨_, hq⟩, he⟩ => ?_⟩, (γ u, D.height 1),
        ⟨trivial, rfl⟩, rfl⟩
      rw [hc.injective he] at hq
      exact lt_irrefl (D.height 1) hq

/-- The height stretched by a function. -/
private theorem isLocalDiffeomorphAt_stretch {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L)
    (hLd : ∀ r, deriv L r ≠ 0) {η : openUnitInterval → openUnitInterval} {r : openUnitInterval}
    (hη : ∀ᶠ u in 𝓝 r, (η u : ℝ) = L u) :
    IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ η r := by
  have hd : ∀ v, fderiv ℝ L r v = v * deriv L r := fun v => by
    rw [((hL.differentiable (by simp) r).hasDerivAt).hasFDerivAt.fderiv]
    rfl
  have hb : Bijective (fderiv ℝ L r) :=
    ⟨fun v w h => mul_right_cancel₀ (hLd r) (by rwa [← hd, ← hd]),
      fun v => ⟨v / deriv L r, (hd _).trans (div_mul_cancel₀ v (hLd r))⟩⟩
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ L r :=
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hL.contMDiff.contMDiffOn (mem_univ _)
      (by rw [mfderiv_eq_fderiv]; exact hb)
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val ∘ η) r :=
    ((openUnitInterval.isLocalDiffeomorph_val r).comp (K := 𝓘(ℝ)) (P := ℝ)
      h1).congr_of_eventuallyEq hη
  refine IsLocalDiffeomorphAt.of_comp (openUnitInterval.isLocalDiffeomorph_val _) ?_ h2
  exact IsInducing.subtypeVal.continuousAt_iff.2 h2.contMDiffAt.continuousAt

/-- The part of the handlebody below a height `s` of the collar, stretched to the whole of it; what
is not above the height `t` stays in place. -/
private theorem exists_stretch [I.Boundaryless] (hc : IsBoundaryCollar oP oU c)
    {t s : openUnitInterval} (hts : t < s) :
    ∃ (Φ : U → U) (η : openUnitInterval → openUnitInterval),
      (∀ p ∉ c '' (univ ×ˢ Ici s), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ p) ∧
      (∀ p ∉ c '' (univ ×ˢ Ioi t), Φ p = p) ∧ (∀ x r, Φ (c (x, r)) = c (x, η r)) ∧
      StrictMonoOn η (Iio s) ∧ (∀ r, r ≤ η r) ∧ ∀ r, t < r → ∃ r' < s, t < r' ∧ η r' = r := by
  classical
  obtain ⟨L, hL, hLd, hLm, hLid, hLge, hLlt, hLs⟩ := exists_heightStretch hts s.2.2
  let η : openUnitInterval → openUnitInterval := fun r =>
    if h : L r < 1 then ⟨L r, r.2.1.trans_le (hLge r), h⟩ else r
  have hη : ∀ r < s, (η r : ℝ) = L r := fun r hr => by simp only [η, hLlt r hr, dif_pos]
  have hηid : ∀ r ≤ t, η r = r := fun r hr =>
    Subtype.ext ((hη r (hr.trans_lt hts)).trans (hLid r hr))
  let Φ : U → U := extend c (fun x => c (x.1, η x.2)) id
  have hΦc : ∀ x r, Φ (c (x, r)) = c (x, η r) := fun x r => hc.injective.extend_apply _ _ (x, r)
  have hΦ : ∀ p ∉ c '' (univ ×ˢ Ioi t), Φ p = p := fun p hp => by
    by_cases hpc : p ∈ range c
    · obtain ⟨⟨x, r⟩, rfl⟩ := hpc
      rw [hΦc, hηid r (not_lt.1 fun h => hp ⟨(x, r), ⟨trivial, h⟩, rfl⟩)]
    · exact extend_apply' _ _ _ hpc
  refine ⟨Φ, η, fun p hp => ?_, hΦ, hΦc, fun r hr u hu hru => ?_, fun r => ?_, fun r hr => ?_⟩
  · by_cases hpc : p ∈ range c
    · obtain ⟨⟨x, r⟩, rfl⟩ := hpc
      have : Nonempty (F × openUnitInterval) := ⟨(x, r)⟩
      have hcl : ∀ q, IsLocalDiffeomorphAt (I.prod 𝓘(ℝ)) (𝓡 3) ∞ c q := fun q =>
        isLocalDiffeomorphAt_of_injOn isOpen_univ hc.contMDiff.contMDiffOn hc.injective.injOn
          (fun y _ => hc.bijective_mfderiv y) (mem_univ q)
      have hr : r < s := not_le.1 fun h => hp ⟨(x, r), ⟨trivial, h⟩, rfl⟩
      have hηr : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ η r := isLocalDiffeomorphAt_stretch hL hLd
        ((isOpen_Iio.eventually_mem (show r ∈ Iio s from hr)).mono hη)
      refine (hcl (x, r)).of_comp_right ?_
      rw [show Φ ∘ c = c ∘ Prod.map id η from funext fun q => hΦc q.1 q.2]
      exact (((Diffeomorph.refl I F ∞).isLocalDiffeomorph x).prodMap hηr).comp (K := 𝓡 3) (P := U)
        (hcl _)
    · refine ((Diffeomorph.refl (𝓡 3) U ∞).isLocalDiffeomorph p).congr_of_eventuallyEq ?_
      filter_upwards [(hc.isClosed_image_Ici t).isOpen_compl.mem_nhds
        fun h => hpc (image_subset_range _ _ h)] with q hq
      exact hΦ q fun h => hq (image_mono (prod_mono_right Ioi_subset_Ici_self) h)
  · show (η r : ℝ) < η u
    rw [hη r hr, hη u hu]
    exact hLm hru
  · show (r : ℝ) ≤ η r
    by_cases h : L r < 1
    · simp only [η, h, dif_pos]
      exact hLge r
    · simp only [η, h, dif_neg, not_false_eq_true, le_refl]
  · obtain ⟨v, hv, hLv⟩ := intermediate_value_Icc hts.le hL.continuous.continuousOn
      (show (r : ℝ) ∈ Icc (L t) (L s) by
        rw [hLid _ le_rfl, hLs]
        exact ⟨hr.le, r.2.2.le⟩)
    have hv1 : (t : ℝ) < v := lt_of_le_of_ne hv.1 fun h => hr.ne (Subtype.ext (by
      rw [← hLv, ← h, hLid _ le_rfl]))
    have hv2 : v < s := lt_of_le_of_ne hv.2 fun h => r.2.2.ne (by rw [← hLv, h, hLs])
    exact ⟨⟨v, t.2.1.trans hv1, hv2.trans s.2.2⟩, hv2, hv1, Subtype.ext ((hη _ hv2).trans hLv)⟩

/-- The coordinates of the open unit disc as complex numbers. -/
private def toPlane (x : openUnitDisc) : ℂ := Complex.orthonormalBasisOneI.repr.symm x.1

private theorem toPlane_mem (x : openUnitDisc) : toPlane x ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, toPlane, LinearIsometryEquiv.norm_map]
  exact mem_ball_zero_iff.1 x.2

private theorem isEmbedding_toPlane : IsEmbedding toPlane :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isEmbedding.comp .subtypeVal

private theorem exists_toPlane_eq {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : ∃ x, toPlane x = w :=
  ⟨⟨Complex.orthonormalBasisOneI.repr w, by
    show _ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.1 hw⟩, Complex.orthonormalBasisOneI.repr.symm_apply_apply w⟩

private theorem isLocalDiffeomorph_toPlane : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ toPlane :=
  fun x => (openUnitDisc.isLocalDiffeomorph_val x).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ)
    (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
      x.1)

/-- A subset of the handlebody that ends along the annulus over `γ`, and whose part up to a height
is a meridian disc with the copy of `γ` at this height as its meridian curve, is a disc that runs to
the end of the handlebody. -/
theorem exists_isMeridianDisc [I.Boundaryless] {R : Set U} {t s : openUnitInterval} (hts : t < s)
    (hR : R ∩ c '' (univ ×ˢ Ioi t) = c '' (γ.range ×ˢ Ioi t))
    (h : IsMeridianDisk (c '' (univ ×ˢ Ioi s))ᶜ (R \ c '' (univ ×ˢ Ioi s))
      (c '' (γ.range ×ˢ {s}))) :
    ∃ d : openUnitDisc → U, IsMeridianDisc hc γ d ∧ range d = R := by
  obtain ⟨⟨g, ⟨O, hO, hOb, hg⟩, hginj, hgi, hgb, hgs⟩, -, -⟩ := h
  obtain ⟨Φ, η, hΦl, hΦid, hΦc, hηm, hηle, hηs⟩ := exists_stretch hc hts
  have hRm : ∀ x r, t < r → (c (x, r) ∈ R ↔ x ∈ γ.range) := fun x r hr => by
    constructor
    · intro hx
      obtain ⟨q, hq, he⟩ := hR.subset ⟨hx, (x, r), ⟨trivial, hr⟩, rfl⟩
      rw [hc.injective he] at hq
      exact hq.1
    · exact fun hx => (hR.ge ⟨(x, r), ⟨hx, hr⟩, rfl⟩).1
  -- the open disc is the part of the set below the height
  have hball : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ R ∧ g w ∉ c '' (univ ×ˢ Ici s) := fun w hw => by
    obtain ⟨h1, h2⟩ := hgb.subset (mem_image_of_mem g (ball_subset_closedBall hw))
    refine ⟨h1, ?_⟩
    rintro ⟨⟨x, r⟩, ⟨-, hr⟩, he⟩
    obtain rfl : r = s := le_antisymm (not_lt.1 fun h => h2 ⟨(x, r), ⟨trivial, h⟩, he⟩) hr
    obtain ⟨z, hz, hzw⟩ := hgs.ge ⟨(x, r), ⟨(hRm x r hts).1 (he ▸ h1), rfl⟩, he⟩
    rw [hginj (sphere_subset_closedBall hz) (ball_subset_closedBall hw) hzw,
      mem_sphere_zero_iff_norm] at hz
    exact (mem_ball_zero_iff.1 hw).ne hz
  have hcov : ∀ y ∈ R, y ∉ c '' (univ ×ˢ Ici s) → ∃ x, g (toPlane x) = y := fun y hy hys => by
    obtain ⟨w, hw, rfl⟩ := hgb.ge ⟨hy, fun h => hys (image_mono (prod_mono_right
      Ioi_subset_Ici_self) h)⟩
    obtain ⟨x, rfl⟩ := exists_toPlane_eq (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1
      hw).lt_of_ne fun h1 => hys (by
        obtain ⟨q, hq, he⟩ := hgs.subset (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 h1))
        exact ⟨q, ⟨trivial, hq.2.ge⟩, he⟩)))
    exact ⟨x, rfl⟩
  let d : openUnitDisc → U := fun x => Φ (g (toPlane x))
  have hgx : ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ g (toPlane x) := fun x =>
    hg.contMDiffAt (hO.mem_nhds (hOb (ball_subset_closedBall (toPlane_mem x))))
  have hΦx : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ (g (toPlane x)) := fun x =>
    hΦl _ (hball _ (toPlane_mem x)).2
  have hds : ContMDiff (𝓡 2) (𝓡 3) ∞ d := fun x =>
    (hΦx x).contMDiffAt.comp x ((hgx x).comp x (isLocalDiffeomorph_toPlane x).contMDiffAt)
  have hdi : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) d x) := fun x => by
    have h1 := isLocalDiffeomorph_toPlane x
    have h2 := (hgx x).mdifferentiableAt (by simp)
    have h3 := h1.mdifferentiableAt (by simp)
    rw [show d = Φ ∘ (g ∘ toPlane) from rfl, mfderiv_comp x ((hΦx x).mdifferentiableAt (by simp))
      (h2.comp x h3), mfderiv_comp x h2 h3]
    exact ((hΦx x).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      ((hgi _ (ball_subset_closedBall (toPlane_mem x))).comp
        (h1.mfderivToContinuousLinearEquiv (by simp)).injective)
  have hdr : range d = R := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨h1, h2⟩ := hball _ (toPlane_mem x)
      by_cases hx : g (toPlane x) ∈ c '' (univ ×ˢ Ioi t)
      · obtain ⟨⟨z, r⟩, ⟨-, hr⟩, he⟩ := hx
        show Φ (g (toPlane x)) ∈ R
        rw [← he, hΦc, hRm z _ (lt_of_lt_of_le hr (hηle r)), ← hRm z r hr, he]
        exact h1
      · show Φ (g (toPlane x)) ∈ R
        rwa [hΦid _ hx]
    · intro hy
      by_cases hx : y ∈ c '' (univ ×ˢ Ioi t)
      · obtain ⟨⟨z, r⟩, ⟨-, hr⟩, rfl⟩ := hx
        obtain ⟨r', hr's, htr', rfl⟩ := hηs r hr
        obtain ⟨x, hx⟩ := hcov (c (z, r')) ((hRm z r' htr').2 ((hRm z _ hr).1 hy)) (by
          rintro ⟨q, ⟨-, hq⟩, he⟩
          rw [hc.injective he] at hq
          exact hr's.not_ge hq)
        exact ⟨x, (congrArg Φ hx).trans (hΦc z r')⟩
      · obtain ⟨x, hx'⟩ := hcov y hy fun ⟨q, ⟨_, hq⟩, he⟩ =>
          hx ⟨q, ⟨trivial, hts.trans_le hq⟩, he⟩
        exact ⟨x, (congrArg Φ hx').trans (hΦid y hx)⟩
  have hΦi : InjOn Φ (c '' (univ ×ˢ Ici s))ᶜ := by
    have hup : ∀ p ∈ c '' (univ ×ˢ Ioi t), Φ p ∈ c '' (univ ×ˢ Ioi t) := by
      rintro _ ⟨⟨x, r⟩, ⟨-, hr⟩, rfl⟩
      exact ⟨(x, η r), ⟨trivial, lt_of_lt_of_le hr (hηle r)⟩, (hΦc x r).symm⟩
    intro p hp q hq he
    by_cases hpt : p ∈ c '' (univ ×ˢ Ioi t) <;> by_cases hqt : q ∈ c '' (univ ×ˢ Ioi t)
    · obtain ⟨⟨x, r⟩, -, rfl⟩ := hpt
      obtain ⟨⟨y, u⟩, -, rfl⟩ := hqt
      rw [hΦc, hΦc] at he
      obtain ⟨rfl, h2⟩ := Prod.mk.inj (hc.injective he)
      rw [hηm.injOn (show r < s from not_le.1 fun h => hp ⟨(x, r), ⟨trivial, h⟩, rfl⟩)
        (show u < s from not_le.1 fun h => hq ⟨(x, u), ⟨trivial, h⟩, rfl⟩) h2]
    · exact absurd (hΦid q hqt ▸ he ▸ hup p hpt) hqt
    · exact absurd (hΦid p hpt ▸ he ▸ hup q hqt) hpt
    · rwa [hΦid p hpt, hΦid q hqt] at he
  have hdcl : IsClosedEmbedding d := by
    have := U.isOpen.locallyCompactSpace
    refine .of_continuous_injective_isClosedMap hds.continuous (fun x y he => ?_)
      (isProperMap_iff_isCompact_preimage.2 ⟨hds.continuous, fun K hK => ?_⟩).isClosedMap
    · exact isEmbedding_toPlane.injective (hginj (ball_subset_closedBall (toPlane_mem x))
        (ball_subset_closedBall (toPlane_mem y))
        (hΦi (hball _ (toPlane_mem x)).2 (hball _ (toPlane_mem y)).2 he))
    · obtain ⟨r₀, hr₀⟩ := hc.exists_disjoint K hK
      obtain ⟨r, hrs, -, hr⟩ := hηs (max r₀ s) (lt_max_of_lt_right hts)
      have ho : IsOpen (c '' (univ ×ˢ Ioi r)) :=
        hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)
      have hC : IsCompact (closedBall (0 : ℂ) 1 ∩ g ⁻¹' (c '' (univ ×ˢ Ioi r))ᶜ) :=
        (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
          ((hg.continuousOn.mono hOb).preimage_isClosed_of_isClosed isClosed_closedBall
            ho.isClosed_compl) inter_subset_left
      refine ((isEmbedding_toPlane.isInducing.isCompact_preimage_iff ?_).2 hC).of_isClosed_subset
        (hK.isClosed.preimage hds.continuous) fun x hx =>
          ⟨ball_subset_closedBall (toPlane_mem x), ?_⟩
      · rintro w ⟨hw, hwr⟩
        refine exists_toPlane_eq (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne
          fun h1 => hwr ?_))
        obtain ⟨q, hq, he⟩ := hgs.subset (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 h1))
        exact ⟨q, ⟨trivial, hrs.trans_eq (Eq.symm hq.2)⟩, he⟩
      · rintro ⟨⟨z, u⟩, ⟨-, hu⟩, he⟩
        have hus : u < s := not_le.1 fun h =>
          (hball _ (toPlane_mem x)).2 ⟨(z, u), ⟨trivial, h⟩, he⟩
        refine disjoint_left.1 hr₀ hx ⟨(z, η u), ⟨trivial, ?_⟩,
          (hΦc z u).symm.trans (congrArg Φ he)⟩
        exact (le_max_left r₀ s).trans_lt (hr.symm.trans_lt (hηm hrs hus hu))
  exact ⟨d, ⟨hds, hdi, hdcl, t, by rw [hdr, hR]⟩, hdr⟩

/-- **The discs of an open handlebody that run to its end are the meridian discs of the parts below
a height of the collar.**  For a subset `R` of the handlebody and a curve `γ` of its missing
boundary surface, `R` is the set of points of a disc of `Canon.IsMeridianDisc` exactly when, from
some height on, `R` is the annulus over `γ`, and at a greater height the part of `R` up to this
height is a meridian disc, in the official sense, of the part of the handlebody up to this height,
with the copy of `γ` at this height as its meridian curve. -/
theorem exists_isMeridianDisc_iff [I.Boundaryless] (hc : IsBoundaryCollar oP oU c)
    (γ : SimpleClosedCurve I F) {R : Set U} :
    (∃ d : openUnitDisc → U, IsMeridianDisc hc γ d ∧ range d = R) ↔
      ∃ t s : openUnitInterval, t < s ∧ R ∩ c '' (univ ×ˢ Ioi t) = c '' (γ.range ×ˢ Ioi t) ∧
        IsMeridianDisk (c '' (univ ×ˢ Ioi s))ᶜ (R \ c '' (univ ×ˢ Ioi s))
          (c '' (γ.range ×ˢ {s})) :=
  ⟨fun ⟨_, hd, hR⟩ => hR ▸ exists_isMeridianDisk hd,
    fun ⟨_, _, hts, hR, h⟩ => exists_isMeridianDisc hts hR h⟩

end Published2.Links.MeridianSystem
