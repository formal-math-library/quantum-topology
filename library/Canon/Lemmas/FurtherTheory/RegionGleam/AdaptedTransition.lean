/-
Sheet charts and adapted positive charts at an interior point.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.PairProduct

/-!
# Adapted charts read in a sheet chart

Near an interior point of the surface a positive adapted chart whose plane covers a disc by the
surface has, compared with a sheet chart, one sign: normal coordinates turn that many times as
often, up to a function of the ends, and small circles of its plane wind that many times about the
point.

## Main results

* `FurtherTheory.RegionGleam.IsSheetChart.exists_adapted_transition`: the comparison.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex
open scoped Real

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- An affine map of the plane that is injective on a nonempty open set is invertible. -/
theorem det_ne_zero_of_injOn {a : ℂ →ᵃ[ℝ] ℂ} {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty)
    (hinj : InjOn a O) : LinearMap.det a.linear ≠ 0 := by
  obtain ⟨u, hu⟩ := hne
  have hi : Function.Injective a.linear := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hc : Continuous fun t : ℝ => t • v + u := by fun_prop
    obtain ⟨t, ht, ht0⟩ := ((((hc.tendsto' 0 u (by simp)).eventually_mem
      (hO.mem_nhds hu)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
    have he := hinj ht hu (by rw [← vadd_eq_add, a.map_vadd, map_smul, hv, smul_zero, zero_vadd])
    simpa [smul_eq_zero, (show t ≠ 0 from ht0)] using he
  exact (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2
    ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)).ne_zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {g g₀ : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N N₀ : Set (Fin k → ℝ)} {x : Fin k → ℝ}

/-- **Adapted charts in a sheet chart.**  At an interior point of the surface a positive adapted
chart with a disc of its plane covered by the surface compares with a sheet chart by one sign
`ε`: normal coordinates of curves off the polyhedron turn `ε` times as often up to a function of
the ends, and small circles of the disc wind `ε` times round the point in the sheet. -/
theorem IsSheetChart.exists_adapted_transition (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) (hx : x ∈ N) (hxB : x ∉ (C.boundary 2).space)
    (hg₀ : IsAdaptedChart W.space X C.space f x g₀ N₀) (hpos : ω.IsPositiveCube g₀) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1)
    (hdisc : ∀ q ∈ closedBall (0 : ℂ) r, ∃ y ∈ N₀, f y = g₀ ![q.re, q.im, 0, 0]) :
    ∃ ρ > 0, ∃ σ₀ ∈ Ioc (0 : ℝ) r, ∃ (ε : ℤ) (U : Set E) (Λ : E → ℝ),
      (ε = 1 ∨ ε = -1) ∧ U ⊆ O ∩ W.space ∩ coreRegion g κ ∧
      (∀ u ∈ closedBall (sheetParam g f x) ρ, ∃ z ∈ N ∩ N₀, sheetParam g f z = u) ∧
      (∀ z ∈ N, ‖sheetParam g f z - sheetParam g f x‖ ≤ ρ → U ∈ 𝓝[W.space] f z) ∧
      (∀ γ : unitInterval → E, Continuous γ → (∀ t, γ t ∈ U ∧ γ t ∉ X) →
        (Complex.logChange fun t => normalCoord (cubeCoord g₀ (γ t))).im =
          ε * (Complex.logChange fun t => normalCoord (cubeCoord g (γ t))).im +
            (Λ (γ 1) - Λ (γ 0))) ∧
      ∀ σ ∈ Ioc (0 : ℝ) σ₀, ∀ y : unitInterval → Fin k → ℝ,
        (∀ t, y t ∈ N₀ ∧
          f (y t) = g₀ (sheetPoint (σ * Complex.exp (2 * π * Complex.I * (t : ℝ))))) →
        (∀ t, y t ∈ N ∧ ‖sheetParam g f (y t) - sheetParam g f x‖ ≤ ρ) ∧
          (Continuous fun t => sheetParam g f (y t) - sheetParam g f x) ∧
          (∀ t, sheetParam g f (y t) - sheetParam g f x ≠ 0) ∧
          sheetParam g f (y 1) = sheetParam g f (y 0) ∧
          Complex.logChange (fun t => sheetParam g f (y t) - sheetParam g f x) =
            ε * (2 * π * Complex.I) := by
  classical
  obtain ⟨hPL, hW₀, himg, hg00, hN0C, hN0, hinj0, hplane0, -⟩ := hg₀
  obtain ⟨hco, hgx, hφx, -⟩ := hc.param_spec hx
  set u₀ := sheetParam g f x
  have hcore : u₀ ∈ sheetCore κ := not_not.1 fun hn => hxB ((hc.mem_boundary_iff h hx).2 hn)
  have hcube₀ : (0 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := ⟨fun i => by simp, fun i => by simp⟩
  have hfx : cubeCoord g₀ (f x) = 0 := by
    rw [← hg00]; exact hPL.1.leftInvOn_invFunOn hcube₀
  have hcc₀ : ∀ e ∈ g₀ '' Icc (-1) 1, g₀ (cubeCoord g₀ e) = e ∧
      cubeCoord g₀ e ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [cubeCoord, hPL.1.leftInvOn_invFunOn hp]
    exact ⟨rfl, hp⟩
  -- where the comparison is made
  have hT : {e | e ∈ g₀ '' Icc (-1) 1 ∧ g₀ '' Icc (-1) 1 ∈ 𝓝[W.space] e ∧
      ‖planeCoord (cubeCoord g₀ e)‖ < r} ∈ 𝓝[W.space] f x := by
    refine Eventually.and himg ((eventually_eventually_nhdsWithin.2 himg).and ?_)
    refine nhdsWithin_le_of_mem himg (((continuous_planeCoord.norm.comp_continuousOn
      (hPL.continuousOn_invFunOn isCompact_Icc)) (f x) (hg00 ▸ mem_image_of_mem g₀ hcube₀)
        ).eventually_lt_const ?_)
    show ‖planeCoord (cubeCoord g₀ (f x))‖ < r
    rw [hfx, show planeCoord 0 = 0 from Complex.ext rfl rfl, norm_zero]
    exact hr.1
  set e₂ := (sheetCoord : (Fin 4 → ℝ) ≃ₗ[ℝ] ℂ × ℂ)
  have hsymm : Continuous e₂.symm := e₂.symm.toLinearMap.continuous_of_finiteDimensional
  have hs0 : ∀ u : ℂ, e₂.symm (u, 0) = sheetPoint u := fun u => by
    ext i; fin_cases i <;> rfl
  obtain ⟨U₄, hU₄sub, hU₄, hU₄x⟩ := _root_.mem_nhds_iff.1
    (inter_mem (hc.exists_coord_nhds hx hT) (eventually_eq_zero_of_mem_sheetCore hcore))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 ((hU₄.preimage hsymm).mem_nhds
    (show (u₀, (0 : ℂ)) ∈ e₂.symm ⁻¹' U₄ by rw [mem_preimage, hs0]; exact hU₄x))
  obtain ⟨r₀, hr₀, hcov⟩ := hc.exists_preimage h hx hN0
  set ρ := min R r₀ / 2
  have hρ : 0 < ρ := half_pos (lt_min hR hr₀)
  have hρR : ρ < R ∧ ρ < r₀ := lt_min_iff.1 (half_lt_self (lt_min hR hr₀))
  let T : Set (ℂ × ℂ) := closedBall u₀ ρ ×ˢ (ball 0 ρ \ {0})
  have hsub : ∀ p : ℂ × ℂ, p.1 ∈ closedBall u₀ ρ → p.2 ∈ ball (0 : ℂ) ρ →
      e₂.symm p ∈ U₄ := fun p h1 h2 => hball <| by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt ((mem_closedBall.1 h1).trans_lt hρR.1) ((mem_ball.1 h2).trans hρR.1)
  let H : (Fin 4 → ℝ) → Fin 4 → ℝ := fun q => cubeCoord g₀ (g q)
  have hU₄spec : ∀ q ∈ U₄, q ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g q ∈ g₀ '' Icc (-1) 1 ∧
      ‖planeCoord (H q)‖ < r ∧ planeCoord q ∈ sheetCore κ ∧
        (spacePart q ∈ sideModel κ → q 2 = 0) := fun q hq =>
    ⟨closedBall_zero_one_eq ▸ ball_subset_closedBall (hU₄sub hq).1.1, (hU₄sub hq).1.2.2.1,
      (hU₄sub hq).1.2.2.2.2, (hU₄sub hq).2.1, (hU₄sub hq).2.2⟩
  have hHc : ContinuousOn H U₄ := (hPL.continuousOn_invFunOn isCompact_Icc).comp
    (hc.patch.isPositive.1.continuousOn.mono fun q hq => (hU₄spec q hq).1)
    fun q hq => (hU₄spec q hq).2.1
  -- the sheet seen in the adapted chart
  let η : ℂ → ℂ := fun u => planeCoord (H (sheetPoint u))
  have hsheet : ∀ u ∈ closedBall u₀ ρ, sheetPoint u ∈ U₄ ∧ H (sheetPoint u) = sheetPoint (η u) ∧
      ∃ z ∈ N ∩ N₀, sheetParam g f z = u := fun u hu => by
    have hmem : sheetPoint u ∈ U₄ := hs0 u ▸ hsub (u, 0) hu (mem_ball_self hρ)
    obtain ⟨z, hz, hzu⟩ := hcov u (mem_ball.2 ((mem_closedBall.1 hu).trans_lt hρR.2))
      (sideFun_eq_zero_of_mem_sheetCore (planeCoord_sheetPoint u ▸ (hU₄spec _ hmem).2.2.2.1))
    refine ⟨hmem, ?_, z, hz, hzu⟩
    obtain ⟨p, hp, hp0, hpe⟩ := hplane0 z hz.2
    have hHp : H (sheetPoint u) = p := by
      show cubeCoord g₀ (g (sheetPoint u)) = p
      rw [← hzu, (hc.param_spec hz.1).2.1, ← hpe]
      exact hPL.1.leftInvOn_invFunOn hp
    have h2 : p 2 = 0 := congrArg Complex.re hp0
    have h3 : p 3 = 0 := congrArg Complex.im hp0
    rw [show η u = planeCoord p from congrArg planeCoord hHp, hHp]
    ext i; fin_cases i <;> simp [sheetPoint, planeCoord, h2, h3]
  have hη0 : η u₀ = 0 := by
    show planeCoord (cubeCoord g₀ (g (sheetPoint u₀))) = 0
    rw [hgx, hfx]
    exact Complex.ext rfl rfl
  have hηc : ContinuousOn η (closedBall u₀ ρ) := continuous_planeCoord.comp_continuousOn
    (hHc.comp continuous_sheetPoint.continuousOn fun u hu => (hsheet u hu).1)
  have hηi : InjOn η (closedBall u₀ ρ) := fun u hu v hv e => by
    have hg : g (sheetPoint u) = g (sheetPoint v) := by
      rw [← (hcc₀ _ (hU₄spec _ (hsheet u hu).1).2.1).1,
        ← (hcc₀ _ (hU₄spec _ (hsheet v hv).1).2.1).1]
      exact congrArg g₀ ((hsheet u hu).2.1.trans ((congrArg sheetPoint e).trans
        (hsheet v hv).2.1.symm))
    rw [← planeCoord_sheetPoint u, hc.patch.isPositive.1.1 (hU₄spec _ (hsheet u hu).1).1
      (hU₄spec _ (hsheet v hv).1).1 hg, planeCoord_sheetPoint]
  -- off the sheet the new normal coordinate is nonzero
  have hzero : ∀ q ∈ U₄, normalCoord (H q) = 0 → normalCoord q = 0 := fun q hq h0 => by
    obtain ⟨hqc, hqi, hqr, hqcore, hqm⟩ := hU₄spec q hq
    have hHq : H q = sheetPoint (planeCoord (H q)) := by
      have h2 : H q 2 = 0 := congrArg Complex.re h0
      have h3 : H q 3 = 0 := congrArg Complex.im h0
      ext i; fin_cases i <;> simp [sheetPoint, planeCoord, h2, h3]
    obtain ⟨z, hz, hzq⟩ := hdisc _ (mem_closedBall_zero_iff.2 hqr.le)
    have hX : g q ∈ X := by
      rw [← (hcc₀ _ hqi).1, show cubeCoord g₀ (g q) = H q from rfl, hHq,
        show g₀ (sheetPoint _) = f z from hzq.symm]
      exact map_mem_of_mem_space h (hN0C hz)
    obtain ⟨h3, hm⟩ := (hc.patch.mem_iff q hqc).1 hX
    exact Complex.ext (hqm hm) h3
  obtain ⟨m, l, hl, hlF⟩ := Complex.exists_zpow_mul_exp (convex_closedBall u₀ ρ) hρ
    (F := fun p => normalCoord (H (e₂.symm p)))
    (continuous_normalCoord.comp_continuousOn (hHc.comp hsymm.continuousOn fun p hp =>
      hsub p hp.1 hp.2.1))
    fun p hp e0 => hp.2.2 ((congrArg Prod.snd (e₂.apply_symm_apply p)).symm.trans
      (hzero _ (hsub p hp.1 hp.2.1) e0))
  -- an open part of the sheet on which the change is affine
  obtain ⟨nA, Cs, As, hCA⟩ := exists_pieces hc.patch.isPositive.1 hPL
  obtain ⟨hcover, hval⟩ := hCA U₄ hU₄ (fun q hq => (hU₄spec q hq).1)
    fun q hq => (hU₄spec q hq).2.1
  obtain ⟨i, -, u₁, hu₁⟩ := Complex.exists_interior_inter_nonempty
    (Q := fun i => {u : ℂ | ∀ L ∈ Cs i, 0 ≤ L (sheetPoint u)}) (fun i => by
      simp only [ofPred_forall]
      exact isClosed_iInter fun L => isClosed_iInter fun _ => isClosed_le continuous_const
        (L.continuous_of_finiteDimensional.comp continuous_sheetPoint))
    Finset.univ (isOpen_ball (x := u₀) (ε := ρ)) ⟨u₀, mem_ball_self hρ⟩
    fun u hu => (hcover _ (hsheet u (ball_subset_closedBall hu)).1).imp fun i hi =>
      ⟨Finset.mem_univ i, hi⟩
  set J := interior (ball u₀ ρ ∩ {u : ℂ | ∀ L ∈ Cs i, 0 ≤ L (sheetPoint u)})
  let a : ℂ →ᵃ[ℝ] ℂ := (LinearMap.fst ℝ ℂ ℂ ∘ₗ e₂.toLinearMap).toAffineMap.comp
    ((As i).comp (e₂.symm.toLinearMap ∘ₗ LinearMap.inl ℝ ℂ ℂ).toAffineMap)
  have hJ : ∀ u ∈ J, u ∈ closedBall u₀ ρ ∧ η u = a u := fun u hu => by
    obtain ⟨h1, h2⟩ := interior_subset hu
    refine ⟨ball_subset_closedBall h1, ?_⟩
    show planeCoord (H (sheetPoint u)) = planeCoord (As i (e₂.symm (u, 0)))
    rw [hs0, ← hval i _ (hsheet u (ball_subset_closedBall h1)).1 h2]
    rfl
  have ha : LinearMap.det a.linear ≠ 0 := det_ne_zero_of_injOn isOpen_interior ⟨u₁, hu₁⟩
    fun u hu v hv e => hηi (hJ u hu).1 (hJ v hv).1 ((hJ u hu).2.trans (e.trans (hJ v hv).2.symm))
  set ε : ℤ := if 0 < LinearMap.det a.linear then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by simp only [ε]; split_ifs <;> simp
  have hεε : (ε : ℂ) * ε = 1 := by rcases hε with e | e <;> simp [e]
  -- both exponents are the sign
  have hcircle : ∀ {s : ℝ}, 0 < s → Continuous (fun t : unitInterval =>
      (s : ℂ) * Complex.exp (2 * π * Complex.I * t)) ∧
      (∀ t : unitInterval, ‖(s : ℂ) * Complex.exp (2 * π * Complex.I * t)‖ = s) ∧
      Complex.logChange (fun t : unitInterval => (s : ℂ) * Complex.exp (2 * π * Complex.I * t)) =
        2 * π * Complex.I := fun {s} hs => ⟨by fun_prop,
      fun t => by simp [Complex.norm_exp, abs_of_pos hs], by
      rw [Complex.logChange_const_mul (Complex.ofReal_ne_zero.2 hs.ne') (by fun_prop)
        fun t => Complex.exp_ne_zero _, Complex.logChange_exp_two_pi]⟩
  have hm : (m : ℂ) = ε := by
    obtain ⟨τ, hτ, hτJ⟩ := Metric.isOpen_iff.1 isOpen_interior u₁ hu₁
    set U₃ := U₄ ∩ planeCoord ⁻¹' J
    obtain ⟨r', hr', l', hl', htr⟩ := exists_normalCoord_transition hc.patch.isPositive hpos
      (hU₄.inter (isOpen_interior.preimage continuous_planeCoord))
      (fun q hq => (hU₄spec q hq.1).1) (fun q hq => (hU₄spec q hq.1).2.1) a ha
      (fun q hq hn => by
        have e : q = sheetPoint (planeCoord q) := by
          have h2 : q 2 = 0 := congrArg Complex.re hn
          have h3 : q 3 = 0 := congrArg Complex.im hn
          ext i; fin_cases i <;> simp [sheetPoint, planeCoord, h2, h3]
        have hu : planeCoord q ∈ J := hq.2
        show sheetCoord (H q) = (a (planeCoord q), 0)
        rw [e, (hsheet _ (hJ _ hu).1).2.1, (hJ _ hu).2, planeCoord_sheetPoint]
        exact Prod.ext rfl (Complex.ext rfl rfl))
      (isCompact_closedBall u₁ (τ / 2)) (convex_closedBall u₁ (τ / 2))
      ⟨u₁, ball_subset_interior_closedBall (mem_ball_self (half_pos hτ))⟩
      fun u hu => by
        have huJ := hτJ (closedBall_subset_ball (half_lt_self hτ) hu)
        rw [hs0]
        exact ⟨(hsheet u (hJ u huJ).1).1, by rw [mem_preimage, planeCoord_sheetPoint]; exact huJ⟩
    set s := min ρ r' / 2
    have hs : 0 < s := half_pos (lt_min hρ hr')
    have hsr : s < ρ ∧ s < r' := lt_min_iff.1 (half_lt_self (lt_min hρ hr'))
    obtain ⟨hcc, hcn, hone⟩ := hcircle hs
    let γ : unitInterval → ℂ × ℂ := fun t =>
      (u₁, (s : ℂ) * Complex.exp (2 * π * Complex.I * t))
    have hne : ∀ t, (γ t).2 ≠ 0 := fun t => norm_ne_zero_iff.1 (by rw [hcn]; exact hs.ne')
    have e1 := Complex.logChange_zpow_mul_exp (S := T) (fun p hp => hp.2.2) hl hlF (γ := γ)
      (continuous_const.prodMk hcc) fun t =>
        ⟨(hJ u₁ hu₁).1, by rw [mem_ball_zero_iff, hcn]; exact hsr.1, hne t⟩
    have e2 := Complex.logChange_zpow_mul_exp
      (S := closedBall u₁ (τ / 2) ×ˢ (ball (0 : ℂ) r' \ {0}))
      (F := fun p => normalCoord (H (e₂.symm p)))
      (fun p hp => hp.2.2) hl' (fun p hp => (htr p hp).2) (γ := γ) (continuous_const.prodMk hcc)
      fun t => ⟨mem_closedBall_self (half_pos hτ).le,
        by rw [mem_ball_zero_iff, hcn]; exact hsr.2, hne t⟩
    have hloop : γ 1 = γ 0 := by simp [γ, Complex.exp_two_pi_mul_I]
    rw [e2, hone, hloop, sub_self, add_zero, sub_self, add_zero] at e1
    exact_mod_cast (mul_right_cancel₀ Complex.two_pi_I_ne_zero e1).symm
  obtain ⟨d, lη, hlη, hlηF⟩ := Complex.exists_zpow_mul_exp (V := ℂ) (convex_singleton (0 : ℂ)) hρ
    (F := fun p => η (u₀ + p.2))
    (hηc.comp (continuous_const.add continuous_snd).continuousOn fun p hp =>
      mem_closedBall_iff_norm.2 (by simpa using (mem_ball_zero_iff.1 hp.2.1).le))
    fun p hp e => hp.2.2 (by
      have := hηi (mem_closedBall_iff_norm.2 (by simpa using (mem_ball_zero_iff.1 hp.2.1).le))
        (mem_closedBall_self hρ.le) (e.trans hη0.symm)
      simpa using this)
  have hd : (d : ℂ) = ε := by
    obtain ⟨D, hD⟩ := Complex.exists_hasTurning hρ hηc hηi
    have haff : D = Real.sign (LinearMap.det a.linear) * (2 * π * Complex.I) :=
      ((hD u₁ (mem_ball_iff_norm.1 (interior_subset hu₁).1)).congr
        (eventually_of_mem (isOpen_interior.mem_nhds hu₁) fun u hu =>
          show η u = a 0 + a.linear u by
            rw [(hJ u hu).2, congrFun a.decomp u, Pi.add_apply, add_comm])).unique
        (Complex.hasTurning_affine _ _ _ ha)
    obtain ⟨s, hs', hs, hsρ⟩ := ((hD u₀ (by simpa using hρ)).and (Ioo_mem_nhdsGT hρ)).exists
    obtain ⟨hcc, hcn, hone⟩ := hcircle hs
    have e := Complex.logChange_zpow_mul_exp (S := ({0} : Set ℂ) ×ˢ (ball (0 : ℂ) ρ \ {0}))
      (fun p hp => hp.2.2) hlη hlηF
      (γ := fun t : unitInterval => ((0 : ℂ), (s : ℂ) * Complex.exp (2 * π * Complex.I * t)))
      (continuous_const.prodMk hcc) fun t => ⟨rfl, by rw [mem_ball_zero_iff, hcn]; exact hsρ,
        fun e => hs.ne' (by rw [← hcn t]; simpa using e)⟩
    rw [show (fun t : unitInterval =>
        η (u₀ + (s : ℂ) * Complex.exp (2 * π * Complex.I * t))) =
        fun t => η (Complex.smallCircle u₀ s t) - η u₀ from
        funext fun t => by simp [Complex.smallCircle, hη0], hs', hone, haff] at e
    rw [show ((0 : ℂ), (s : ℂ) * Complex.exp (2 * π * Complex.I * (1 : unitInterval))) =
        (0, (s : ℂ) * Complex.exp (2 * π * Complex.I * (0 : unitInterval))) by
      simp [Complex.exp_two_pi_mul_I], sub_self, add_zero] at e
    rw [← mul_right_cancel₀ Complex.two_pi_I_ne_zero e]
    simp only [ε]
    split_ifs with hpos'
    · simp [Real.sign_of_pos hpos']
    · simp [Real.sign_of_neg (lt_of_le_of_ne (not_lt.1 hpos') ha)]
  -- the part of the manifold
  let U : Set E := {e | e ∈ W.space ∧ e ∈ O ∧
    planeCoord (cubeCoord g e) ∈ closedBall u₀ ρ ∧ ‖normalCoord (cubeCoord g e)‖ < ρ}
  have hUmem : ∀ e ∈ U, cubeCoord g e ∈ U₄ ∧ g (cubeCoord g e) = e := fun e he => by
    refine ⟨?_, (hc.patch.coord_spec ⟨he.2.1, he.1⟩).1⟩
    have := hsub (sheetCoord (cubeCoord g e)) he.2.2.1 (mem_ball_zero_iff.2 he.2.2.2)
    rwa [sheetCoord.symm_apply_apply] at this
  have hUn : ∀ z ∈ N, ‖sheetParam g f z - u₀‖ ≤ ρ / 2 → U ∈ 𝓝[W.space] f z := fun z hz hle => by
    have hfz : f z ∈ O ∩ W.space := ⟨(hc.mem z hz).1.1, hc.patch.subset (hc.mem z hz).1.2⟩
    have hev : ∀ᶠ q in 𝓝 (cubeCoord g (f z)),
        planeCoord q ∈ closedBall u₀ ρ ∧ ‖normalCoord q‖ < ρ := by
      rw [(hc.param_spec hz).1]
      refine ((continuous_planeCoord.tendsto' _ _ (planeCoord_sheetPoint _)).eventually_mem
        (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 (by linarith)))
          ball_subset_closedBall)).and
        (continuous_normalCoord.norm.continuousAt.eventually_lt_const ?_)
      simpa [normalCoord, sheetPoint, show (⟨0, 0⟩ : ℂ) = 0 from rfl] using hρ
    exact Eventually.and (f := 𝓝[W.space] f z) self_mem_nhdsWithin
      (hc.patch.eventually_coord hfz hev)
  obtain ⟨σ₀, hσ₀, hσr, hσU⟩ : ∃ σ₀ > (0 : ℝ), σ₀ ≤ r ∧ ∀ v : ℂ, ‖v‖ ≤ σ₀ →
      sheetPoint v ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g₀ (sheetPoint v) ∈ U ∧
        ‖planeCoord (cubeCoord g (g₀ (sheetPoint v))) - u₀‖ < ρ / 2 := by
    have hball1 : ∀ᶠ v in 𝓝 (0 : ℂ), sheetPoint v ∈ ball (0 : Fin 4 → ℝ) 1 :=
      (continuous_sheetPoint.tendsto' 0 0 (by ext i; fin_cases i <;> simp [sheetPoint])
        ).eventually_mem (ball_mem_nhds _ one_pos)
    have hcube : ball (0 : Fin 4 → ℝ) 1 ⊆ Icc (-1) 1 :=
      closedBall_zero_one_eq ▸ ball_subset_closedBall
    have ht : Tendsto (fun v => g₀ (sheetPoint v)) (𝓝 0) (𝓝[W.space] f x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hball1.mono fun v hv =>
        hW₀ (mem_image_of_mem g₀ (hcube hv))⟩
      rw [← hg00]
      exact ((hPL.continuousOn.mono hcube).continuousAt (ball_mem_nhds _ one_pos)).tendsto.comp
        (continuous_sheetPoint.tendsto' 0 0 (by ext i; fin_cases i <;> simp [sheetPoint]))
    have hfz : f x ∈ O ∩ W.space := ⟨(hc.mem x hx).1.1, hc.patch.subset (hc.mem x hx).1.2⟩
    have hnear : ∀ᶠ e in 𝓝[W.space] f x, ‖planeCoord (cubeCoord g e) - u₀‖ < ρ / 2 := by
      refine (hc.patch.eventually_coord hfz (p := fun q => ‖planeCoord q - u₀‖ < ρ / 2) ?_).mono
        fun e he => he.2
      rw [hco]
      refine (continuous_planeCoord.sub continuous_const).norm.continuousAt.eventually_lt_const ?_
      simpa [u₀] using half_pos hρ
    obtain ⟨δ, hδ, hδv⟩ := Metric.eventually_nhds_iff.1
      (hball1.and (ht.eventually (Eventually.and (hUn x hx (by
        simpa [u₀] using (half_pos hρ).le)) hnear)))
    refine ⟨min r (δ / 2), lt_min hr.1 (half_pos hδ), min_le_left _ _, fun v hv => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hδv (y := v) (by
      rw [dist_zero_right]; linarith [hv.trans (min_le_right r (δ / 2))])
    exact ⟨hcube h1, h2, h3⟩
  refine ⟨ρ / 2, half_pos hρ, σ₀, ⟨hσ₀, hσr⟩, ε, U,
    fun e => (l (sheetCoord (cubeCoord g e))).im, hε,
    fun e he => ⟨⟨he.2.1, he.1⟩, (hU₄spec _ (hUmem e he).1).2.2.2.1⟩,
    fun u hu => (hsheet u (closedBall_subset_closedBall (by linarith) hu)).2.2, hUn,
    fun γ hγ hmem => ?_, fun σ hσ y hy => ?_⟩
  · have hγc : Continuous fun t => cubeCoord g (γ t) := hc.patch.continuousOn_coord.comp_continuous
      hγ fun t => hc.patch.inter_subset_image ⟨(hmem t).1.2.1, (hmem t).1.1⟩
    have hnz : ∀ t, normalCoord (cubeCoord g (γ t)) ≠ 0 := fun t e0 => (hmem t).2 <| by
      obtain ⟨hq, hge⟩ := hUmem _ (hmem t).1
      rw [← hge]
      refine (hc.patch.mem_iff _ (hU₄spec _ hq).1).2 ⟨congrArg Complex.im e0, Or.inl ?_⟩
      rw [planePart_spacePart, sideFun_eq_zero_of_mem_sheetCore (hU₄spec _ hq).2.2.2.1, neg_zero,
        abs_eq_zero]
      exact congrArg Complex.re e0
    have e := Complex.logChange_zpow_mul_exp (S := T) (fun p hp => hp.2.2) hl hlF
      (γ := fun t => sheetCoord (cubeCoord g (γ t)))
      ((continuous_planeCoord.comp hγc).prodMk (continuous_normalCoord.comp hγc)) fun t =>
        ⟨(hmem t).1.2.2.1, mem_ball_zero_iff.2 (hmem t).1.2.2.2, hnz t⟩
    simp only [sheetCoord_snd, e₂, LinearEquiv.symm_apply_apply, H] at e
    rw [show (fun t => normalCoord (cubeCoord g₀ (γ t))) =
      fun t => normalCoord (cubeCoord g₀ (g (cubeCoord g (γ t)))) from
      funext fun t => by rw [(hUmem _ (hmem t).1).2], e, Complex.add_im, Complex.sub_im, hm]
    rcases hε with hε' | hε' <;> simp [hε']
  obtain ⟨hcc, hcn, hone⟩ := hcircle hσ.1
  set c : unitInterval → ℂ := fun t => (σ : ℂ) * Complex.exp (2 * π * Complex.I * t)
  have hc' : ∀ t, sheetPoint (c t) ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g₀ (sheetPoint (c t)) ∈ U ∧
      ‖planeCoord (cubeCoord g (g₀ (sheetPoint (c t)))) - u₀‖ < ρ / 2 :=
    fun t => hσU _ ((hcn t).le.trans hσ.2)
  set v : unitInterval → ℂ := fun t => planeCoord (cubeCoord g (g₀ (sheetPoint (c t))))
  have key : ∀ t, y t ∈ N ∧ sheetParam g f (y t) = v t ∧ η (v t) = c t := fun t => by
    obtain ⟨hyN₀, hfy⟩ := hy t
    obtain ⟨hpc, hU', hlt⟩ := hc' t
    obtain ⟨hq, hge⟩ := hUmem _ hU'
    have hX : g₀ (sheetPoint (c t)) ∈ X := by
      rw [show g₀ (sheetPoint (c t)) = f (y t) from hfy.symm]
      exact map_mem_of_mem_space h (hN0C hyN₀)
    set q := cubeCoord g (g₀ (sheetPoint (c t)))
    obtain ⟨h3, hm'⟩ := (hc.patch.mem_iff q (hU₄spec _ hq).1).1 (by rw [hge]; exact hX)
    have h2 : q 2 = 0 := (hU₄spec _ hq).2.2.2.2 hm'
    have hqs : q = sheetPoint (v t) := by
      show q = sheetPoint (planeCoord q)
      ext i; fin_cases i <;> simp [sheetPoint, planeCoord, h2, h3]
    obtain ⟨-, -, z, hz, hzu⟩ := hsheet (v t)
      (mem_closedBall_iff_norm.2 (by linarith [show ‖v t - u₀‖ < ρ / 2 from hlt]))
    have hfz : f z = f (y t) := by
      rw [← (hc.param_spec hz.1).2.1, hzu, ← hqs, hge]; exact hfy.symm
    obtain rfl := hinj0 hz.2 hyN₀ hfz
    refine ⟨hz.1, hzu, ?_⟩
    show planeCoord (cubeCoord g₀ (g (sheetPoint (v t)))) = c t
    rw [← hqs, hge, cubeCoord, hPL.1.leftInvOn_invFunOn hpc, planeCoord_sheetPoint]
  have hvc : Continuous v := continuous_planeCoord.comp
    (hc.patch.continuousOn_coord.comp_continuous (hPL.continuousOn.comp_continuous
      (continuous_sheetPoint.comp hcc) fun t => (hc' t).1) fun t =>
        hc.patch.inter_subset_image ⟨(hc' t).2.1.2.1, (hc' t).2.1.1⟩)
  have hfun : (fun t => sheetParam g f (y t) - u₀) = fun t => v t - u₀ :=
    funext fun t => by rw [(key t).2.1]
  have hne : ∀ t, v t - u₀ ≠ 0 := fun t e => by
    have h1 := hcn t
    rw [show (σ : ℂ) * Complex.exp (2 * π * Complex.I * t) = η (v t) from (key t).2.2.symm,
      sub_eq_zero.1 e, hη0, norm_zero] at h1
    exact hσ.1.ne h1
  have hend : v 1 = v 0 := by simp [v, c, Complex.exp_two_pi_mul_I]
  refine ⟨fun t => ⟨(key t).1, by rw [(key t).2.1]; exact (hc' t).2.2.le⟩,
    hfun ▸ hvc.sub continuous_const, fun t => by rw [(key t).2.1]; exact hne t,
    by rw [(key 1).2.1, (key 0).2.1, hend], ?_⟩
  have e := Complex.logChange_zpow_mul_exp (S := ({0} : Set ℂ) ×ˢ (ball (0 : ℂ) ρ \ {0}))
    (fun p hp => hp.2.2) hlη hlηF (γ := fun t => ((0 : ℂ), v t - u₀))
    (continuous_const.prodMk (hvc.sub continuous_const)) fun t =>
      ⟨rfl, mem_ball_zero_iff.2 (by linarith [show ‖v t - u₀‖ < ρ / 2 from (hc' t).2.2]), hne t⟩
  rw [show (fun t => η (u₀ + (v t - u₀))) = c from funext fun t => by
    rw [add_sub_cancel, (key t).2.2], hone, hd, hend, sub_self, add_zero] at e
  rw [hfun, e, ← mul_assoc, hεε, one_mul]

end FurtherTheory.RegionGleam

end
