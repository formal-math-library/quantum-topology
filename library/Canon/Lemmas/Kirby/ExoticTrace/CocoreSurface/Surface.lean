/-
A sphere that generates the homology of a trace gives planar surfaces bounded by parallels.
-/
import Canon.Lemmas.Kirby.ExoticTrace.CocoreSurface.BallProjection
import Canon.Lemmas.Kirby.ExoticTrace.CocoreSurface.Coordinates
import Canon.Lemmas.Kirby.ExoticTrace.CocoreSurface.Shears
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Domain

/-!
# Planar surfaces in the ball bounded by parallels

A sphere in the interior of the trace `W` of a tube `T`, whose class is a generator, meets a cocore
transversally in `2 r + 1` points with `r` positive ones.  With the cocore taken out, the sphere is
a holed disc in the ball grown by a collar over the tube, and after scaling a properly embedded
planar surface in the unit ball whose boundary circles are the parallels `T (t, q l)`, any `r` of
them reversed.

## Main result

* `Kirby.ExoticTrace.exists_planarSurface_of_sphere`.
-/

open Set Metric Function Filter
open AlgebraicTopology (singularChainMap)
open scoped Topology ContDiff Manifold ComplexConjugate

noncomputable section

namespace Kirby.ExoticTrace

/-- Points near the origin are moved to it by injective immersions of the plane which keep the
unit disc and are the identity outside its middle half. -/
theorem exists_recentring :
    ∃ ε > 0, ∀ a₀ : ℂ, ‖a₀‖ < ε → ∃ τ : ℂ → ℂ, ContDiff ℝ ∞ τ ∧ Injective τ ∧
      (∀ a, Injective (fderiv ℝ τ a)) ∧ (∀ a : ℂ, 1 / 2 ≤ ‖a‖ → τ a = a) ∧
      (∀ a : ℂ, ‖a‖ < 1 → ‖τ a‖ < 1) ∧ ∀ w : ℂ, ‖w‖ ≤ 1 / 8 → τ (a₀ + w) = w := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := (χ.contDiff (n := (⊤ : ℕ∞))).lipschitzWith_of_hasCompactSupport
    χ.hasCompactSupport (by simp)
  refine ⟨min (1 / 8) (1 / ((C : ℝ) + 1)), lt_min (by norm_num) (by positivity), fun a₀ ha => ?_⟩
  have hC1 : (C : ℝ) * ‖a₀‖ < 1 := by
    have h := (lt_div_iff₀ (show (0 : ℝ) < C + 1 by positivity)).1
      (ha.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg a₀, C.coe_nonneg]
  have hout : ∀ a : ℂ, 1 / 2 ≤ ‖a‖ → χ a = 0 := fun a h =>
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact h)
  have hinj : Injective fun a : ℂ => a - χ a • a₀ := fun a b e => by
    have e' : a - χ a • a₀ = b - χ b • a₀ := e
    have h : a - b = (χ a - χ b) • a₀ := by
      rw [sub_smul]
      linear_combination (norm := module) e'
    by_contra hne
    have hl := hC.dist_le_mul a b
    rw [Real.dist_eq, dist_eq_norm] at hl
    have hn : ‖a - b‖ = |χ a - χ b| * ‖a₀‖ := by rw [h, norm_smul, Real.norm_eq_abs]
    have h0 : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith [norm_nonneg a₀]
  refine ⟨fun a => a - χ a • a₀, contDiff_id.sub (χ.contDiff.smul contDiff_const), hinj,
    fun a => ?_, fun a h => by simp [hout a h], fun a h => ?_, fun w hw => ?_⟩
  · have hd : DifferentiableAt ℝ χ a := (χ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) a
    have h1 : HasFDerivAt (fun a => a - χ a • a₀)
        (ContinuousLinearMap.id ℝ ℂ - (fderiv ℝ χ a).smulRight a₀) a :=
      (hasFDerivAt_id a).sub (hd.hasFDerivAt.smul_const a₀)
    rw [h1.fderiv]
    intro v w e
    by_contra hne
    have h2 : v - w = fderiv ℝ χ a (v - w) • a₀ := by
      have e' : v - fderiv ℝ χ a v • a₀ = w - fderiv ℝ χ a w • a₀ := e
      rw [map_sub, sub_smul]
      linear_combination (norm := module) e'
    have h3 : |fderiv ℝ χ a (v - w)| ≤ C * ‖v - w‖ := by
      have h := (fderiv ℝ χ a).le_opNorm (v - w)
      rw [Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg _))
    have hn : ‖v - w‖ = |fderiv ℝ χ a (v - w)| * ‖a₀‖ := by
      conv_lhs => rw [h2]
      rw [norm_smul, Real.norm_eq_abs]
    have h0 : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith [norm_nonneg a₀]
  · by_contra h1
    simp only [not_lt] at h1
    have h2 : (a - χ a • a₀) - χ (a - χ a • a₀) • a₀ = a - χ a • a₀ := by
      rw [hout (a - χ a • a₀) (by linarith), zero_smul, sub_zero]
    have h3 : a - χ a • a₀ = a := hinj h2
    rw [h3] at h1
    linarith
  · have h : χ (a₀ + w) = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      have := ha.trans_le (min_le_left _ _)
      show ‖a₀ + w‖ ≤ 1 / 4
      linarith [norm_add_le a₀ w])
    simp [h]

/-- On a circle about the origin the collar is the scaled parallel. -/
theorem collarMap_mul_exp {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube K} {η : ℝ} (hη : 0 < η) (θ : ℝ) (b : ℂ) :
    collarMap T 0 ((η : ℂ) * Complex.exp (θ * Complex.I), b) =
      (2 - η) • (T 0 (θ, b) : EuclideanSpace ℝ (Fin 4)) := by
  have hn : ‖(η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = η := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hη.le,
      mul_one]
  rw [collarMap]
  simp only [hn]
  simp only [Complex.arg_real_mul _ hη, ← Circle.coe_exp]
  exact congrArg ((2 - η) • ·) (tubePoint_exp T θ b)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] (G : TraceGluing T W)

include G in
/-- A sphere in the interior meets the attaching region within a radius below one. -/
theorem exists_seamRadius (S : InteriorSphere W) :
    ∃ r < 1, ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ 1 → G.ball (tubePoint T (a, b)) ∈ range S.toFun →
      ‖b‖ ≤ r := by
  have := G.t2Space
  have hc : Continuous fun p : Circle × closedBall (0 : ℂ) 1 =>
      G.ball (tubePoint T (p.1, (p.2 : ℂ))) :=
    G.continuousOn_ball.comp_continuous ((continuous_tubePoint T).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) fun p =>
      mem_closedBall_zero_iff.2 (norm_tubePoint T _).le
  set B := (fun p : Circle × closedBall (0 : ℂ) 1 => G.ball (tubePoint T (p.1, (p.2 : ℂ)))) ⁻¹'
    range S.toFun
  have hB : IsCompact B := ((isCompact_range S.continuous).isClosed.preimage hc).isCompact
  rcases B.eq_empty_or_nonempty with h | h
  · exact ⟨0, zero_lt_one, fun a b hb hm =>
      absurd (show (a, ⟨b, mem_closedBall_zero_iff.2 hb⟩) ∈ B from hm) (by simp [h])⟩
  · obtain ⟨p, hp, hmax⟩ := hB.exists_isMaxOn h
      (continuous_subtype_val.comp continuous_snd).norm.continuousOn
    refine ⟨‖(p.2 : ℂ)‖, ?_, fun a b hb hm =>
      hmax (show (a, ⟨b, mem_closedBall_zero_iff.2 hb⟩) ∈ B from hm)⟩
    obtain ⟨x, hx⟩ : G.ball (tubePoint T (p.1, (p.2 : ℂ))) ∈ range S.toFun := hp
    refine norm_snd_lt_one G (q := ((p.1 : ℂ), (p.2 : ℂ))) p.1.norm_coe.le
      (mem_closedBall_zero_iff.1 p.2.2) ?_
    rw [← G.ball_tubePoint (mem_closedBall_zero_iff.1 p.2.2), ← hx]
    exact S.mem_interior x

/-- Along a curve the derivative of the square of the norm is read from a formula that holds
nearby. -/
theorem fderiv_norm_sq_of_curve {D : ℂ → EuclideanSpace ℝ (Fin 4)} {z w : ℂ}
    (hD : DifferentiableAt ℝ D z) {y : ℝ → ℂ} (hy : HasDerivAt y w 1) (hy1 : y 1 = z) {f : ℝ → ℝ}
    {d : ℝ} (hf : HasDerivAt f d 1) (e : ∀ᶠ t in 𝓝 (1 : ℝ), ‖D (y t)‖ ^ 2 = f t) :
    fderiv ℝ (fun x => ‖D x‖ ^ 2) z w = d := by
  have h : HasFDerivAt (fun x => ‖D x‖ ^ 2) (fderiv ℝ (fun x => ‖D x‖ ^ 2) z) (y 1) :=
    hy1 ▸ ((hD.norm_sq ℝ)).hasFDerivAt
  exact (h.comp_hasDerivAt (1 : ℝ) hy).unique (hf.congr_of_eventuallyEq e)

/-- Multiplication by a positive number into a coordinate of the plane has injective
differential. -/
theorem injective_fderiv_div_real {η : ℝ} (hη : η ≠ 0) (z : ℂ) :
    Injective (fderiv ℝ (fun y : ℂ => η⁻¹ • y) z) := by
  have h : HasFDerivAt (fun y : ℂ => η⁻¹ • y) (η⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul η⁻¹
  rw [h.fderiv]
  exact fun v w e => smul_right_injective ℂ (inv_ne_zero hη) e

include G in
/-- **The planar surface.**  If a sphere in the interior generates the second homology of the trace
then there is an `r` such that for all different points `q l` and every set `R` of `r` labels
without the first there is a properly embedded holed disc in the unit ball whose boundary circles
run along the parallels `T (t, q l)`, backwards exactly for the labels in `R`. -/
theorem exists_planarSurface_of_sphere (S₀ : InteriorSphere W)
    (hS₀ : Surjective (HomologicalComplex.homologyMap
      (singularChainMap ℤ (⟨S₀.toFun, S₀.continuous⟩ : C(OnePoint ℂ, W))) 2).hom) :
    ∃ r : ℕ, ∀ q : Fin (2 * r + 1) → ℂ, Injective q →
      ∀ R : Finset (Fin (2 * r + 1)), R.card = r → 0 ∉ R →
        ∃ (c : Fin (2 * r) → ℂ) (rad : Fin (2 * r) → ℝ) (U : Set ℂ)
          (D : ℂ → EuclideanSpace ℝ (Fin 4)),
          IsRoundHoledDisc c rad ∧ IsOpen U ∧ roundHoledDisc c rad ⊆ U ∧ ContDiffOn ℝ ∞ D U ∧
          InjOn D (roundHoledDisc c rad) ∧
          (∀ z ∈ roundHoledDisc c rad, Injective (fderiv ℝ D z)) ∧
          (∀ z ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (rad j), ‖D z‖ < 1) ∧
          (∀ l t, D (holeCircle c rad l t) =
            (T 0 (if l ∈ R then -t else t, q l) : EuclideanSpace ℝ (Fin 4))) ∧
          (∀ z ∈ sphere (0 : ℂ) 1, 0 < fderiv ℝ (fun w => ‖D w‖ ^ 2) z z) ∧
          ∀ j, ∀ z ∈ sphere (c j) (rad j),
            fderiv ℝ (fun w => ‖D w‖ ^ 2) z (z - c j) < 0 := by
  classical
  obtain ⟨ε, hε, hτ⟩ := exists_recentring
  obtain ⟨S, a₀, r, z₀, P, ha, ha1, hz₀, hP, hsign, hhit, honly⟩ :=
    exists_transverse_cocore G S₀ (fun _ h => surjective_localClass_of_surjective G hS₀ h)
      (lt_min hε (show (0 : ℝ) < 1 / 8 by norm_num))
  obtain ⟨τ, hτs, hτi, hτd, hτid, hτlt, hτw⟩ := hτ a₀ (ha.trans_le (min_le_left _ _))
  have ha8 : ‖a₀‖ < 1 / 8 := ha.trans_le (min_le_right _ _)
  refine ⟨r, fun q hq R hR h0 => ?_⟩
  -- the labels
  have hcard : Fintype.card {l // l ∈ R} = Fintype.card {i // P i} := by
    rw [Fintype.card_coe, hR, ← Nat.card_eq_fintype_card, hP]
  set π := (Fintype.equivOfCardEq hcard).extendSubtype
  have hπ : ∀ l, P (π l) ↔ l ∈ R := fun l => ⟨fun h => by
      by_contra hl
      exact Equiv.extendSubtype_not_mem _ l hl h,
    fun h => Equiv.extendSubtype_mem _ l h⟩
  -- the coordinates on the sphere
  obtain ⟨γ, cc, h, ρ, hρ, hρ2, hcci, hcc1, hgood, hγi, hγS, hhinj, hhs, hbox, hin, hout,
    η₀, hη₀, hgap⟩ := exists_cocoreCoordinates G S ha1 (z := z₀ ∘ π) (hz₀.comp π.injective)
      (R := R) h0 (fun l => ⟨(hsign (π l)).1, (hsign (π l)).2.trans (hπ l)⟩)
      (fun l => hhit (π l)) fun x b hb e => by
        obtain ⟨i, hi⟩ := honly x b hb e
        exact ⟨π.symm i, by simpa using hi⟩
  -- the map of the handle coordinates
  obtain ⟨F, hF, hFh⟩ := exists_straightening (a₀ := a₀) (δ := 1 / 8) (by norm_num) hhs hhinj hq
  obtain ⟨F', hFs, hFs', hFl, -, hF1, hFid⟩ := id hF
  set M : ℂ × ℂ → ℂ × ℂ := fun x => (τ (F x).1, (F x).2) with hM
  have hM1 : ∀ x, (M x).1 = τ x.1 := fun x => congrArg τ (hF1 x)
  have hMs : ContDiff ℝ ∞ M := (hτs.comp (contDiff_fst.comp hFs)).prodMk (contDiff_snd.comp hFs)
  have hMd : ∀ x, Injective (fderiv ℝ M x) := fun x => by
    have hp : HasFDerivAt (fun y : ℂ × ℂ => (τ y.1, y.2))
        (((fderiv ℝ τ (F x).1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
          (ContinuousLinearMap.snd ℝ ℂ ℂ)) (F x) :=
      ((hτs.differentiable (by simp) _).hasFDerivAt.comp _ hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have hd : HasFDerivAt M ((((fderiv ℝ τ (F x).1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)).comp (fderiv ℝ F x)) x :=
      hp.comp x (hFs.differentiable (by simp) x).hasFDerivAt
    rw [hd.fderiv]
    intro v w e
    exact hF.injective_fderiv x (Prod.ext (hτd (F x).1 (congrArg Prod.fst e :))
      (congrArg Prod.snd e :))
  have hMinj : Injective M := fun x y e => by
    have h1 : (F x).1 = (F y).1 := hτi (congrArg Prod.fst e :)
    exact hFl.injective (Prod.ext h1 (congrArg Prod.snd e :))
  have hMid : ∀ x : ℂ × ℂ, 1 / 2 ≤ ‖x.1‖ → M x = x := fun x hx => by
    have hd : 1 / 8 ≤ dist x.1 a₀ := by
      rw [dist_eq_norm]
      linarith [norm_sub_norm_le x.1 a₀]
    rw [hM]
    simp only [hFid x hd, hτid x.1 hx]
  obtain ⟨ρ₁, hρ₁, hρ₁e⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hFh)
  -- the seam and the projection
  obtain ⟨rs, hrs, hseam⟩ := exists_seamRadius G S
  obtain ⟨Pr, hPh, hPb, hPgood⟩ :=
    exists_ballProjection G hrs hMs hMd hMid fun x hx => by rw [hM1]; exact hτlt _ hx
  -- the radius
  have hsep : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ p : Fin (2 * r) × Fin (2 * r), p.1 ≠ p.2 →
      2 * η < ‖cc p.1 - cc p.2‖ := eventually_all.2 fun p => by
    rcases eq_or_ne p.1 p.2 with he | he
    · exact .of_forall fun _ hne => absurd he hne
    · have h : ∀ᶠ η : ℝ in 𝓝 0, 2 * η < ‖cc p.1 - cc p.2‖ :=
        (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
          (by simpa using sub_ne_zero.2 (hcci.ne he))
      exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ hd _ => hd
  obtain ⟨η, ⟨hηsep, hη8, hηρ, hηρ₁, hηη₀⟩, hη⟩ := ((hsep.and (nhdsWithin_le_nhds
    ((gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)).and ((gt_mem_nhds hρ).and
      ((gt_mem_nhds hρ₁).and (gt_mem_nhds hη₀)))))).and self_mem_nhdsWithin).exists
  replace hη : 0 < η := hη
  -- the values near the boundary
  have hstraight : ∀ l (w : ℂ), ‖w‖ < ρ₁ → ‖w‖ ≤ 1 / 8 →
      M (a₀ + w, h l (a₀ + w)) = (w, q l) := fun l w hw hw8 => by
    rw [hM]
    simp only [hρ₁e (y := a₀ + w) (by simpa using hw) l, hτw w hw8]
  set ρ₂ := min (min ρ ρ₁) (1 / 8)
  have hηρ₂ : η < ρ₂ := lt_min (lt_min hηρ hηρ₁) hη8
  have hval : ∀ (l : Fin (2 * r + 1)) (v : ℂ), ‖v‖ < ρ₂ →
      Pr (G.handle (a₀ + v, h l (a₀ + v))) = collarMap T 0 (v, q l) := fun l v hv => by
    obtain ⟨h1, h2⟩ := hbox l v (hv.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    rw [hPh _ h1 h2.le, hstraight l v (hv.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (hv.le.trans (min_le_right _ _))]
  have hvalin : ∀ j v, ‖v‖ < ρ₂ →
      Pr (γ (cc j + v)) = collarMap T 0 (signedCoord R j.succ v, q j.succ) := fun j v hv => by
    rw [hin j v (hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      hval _ _ (by rwa [norm_signedCoord])]
  have hρ₂ρ : ρ₂ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hvalout : ∀ u : ℂ, 1 / ρ₂ < ‖u‖ → Pr (γ u) = collarMap T 0 (conj u⁻¹, q 0) := fun u hu => by
    have hρ₂0 : 0 < ρ₂ := hη.trans hηρ₂
    rw [hout u ((one_div_le_one_div_of_le hρ₂0 hρ₂ρ).trans_lt hu), hval]
    rw [Complex.norm_conj, norm_inv, inv_lt_comm₀ ((one_div_pos.2 hρ₂0).trans hu) hρ₂0,
      inv_eq_one_div]
    exact hu
  -- where the projected first coordinate is small
  have hsmall : ∀ u (x : ℂ × ℂ), ‖x.1‖ < 1 → ‖x.2‖ ≤ 1 → G.handle x = γ u → ‖(M x).1‖ ≤ η →
      (∃ j, ‖u - cc j‖ ≤ η ∧ ((M x).1 = 0 → u = cc j)) ∨ 1 / η ≤ ‖u‖ ∧ (M x).1 ≠ 0 := by
    intro u x h1 h2 e hm
    rw [hM1] at hm ⊢
    have hm8 : ‖τ x.1‖ ≤ 1 / 8 := hm.trans hη8.le
    have hx : x.1 = a₀ + τ x.1 := hτi (hτw _ hm8).symm
    have hxd : ‖x.1 - a₀‖ < η₀ := by
      rw [hx, add_sub_cancel_left]
      exact hm.trans_lt hηη₀
    rcases hgap u x.1 x.2 hxd h2 e.symm with ⟨j, hj⟩ | hu
    · refine Or.inl ⟨j, ?_⟩
      obtain ⟨v, rfl⟩ : ∃ v, u = cc j + v := ⟨u - cc j, (add_sub_cancel _ _).symm⟩
      rw [add_sub_cancel_left] at hj ⊢
      obtain ⟨hb1, hb2⟩ := hbox j.succ (signedCoord R j.succ v) (by rwa [norm_signedCoord])
      have hx' := G.injOn_handle (show x ∈ closedBox from
        ⟨mem_closedBall_zero_iff.2 h1.le, mem_closedBall_zero_iff.2 h2⟩)
        (show (_, _) ∈ closedBox from
          ⟨mem_closedBall_zero_iff.2 hb1.le, mem_closedBall_zero_iff.2 hb2.le⟩)
        (e.trans (hin j v hj))
      have hv : τ x.1 = signedCoord R j.succ v :=
        add_left_cancel (hx.symm.trans (congrArg Prod.fst hx'))
      rw [hv]
      rw [hv, norm_signedCoord] at hm
      exact ⟨hm, fun h0 => by simp [(map_eq_zero_iff _ (signedCoord R j.succ).injective).1 h0]⟩
    · refine Or.inr ?_
      have hu0 : 0 < ‖u‖ := (one_div_pos.2 hρ).trans hu
      have hn : ‖conj u⁻¹‖ < ρ := by
        rw [Complex.norm_conj, norm_inv, inv_lt_comm₀ hu0 hρ, inv_eq_one_div]
        exact hu
      obtain ⟨hb1, hb2⟩ := hbox 0 (conj u⁻¹) hn
      have hx' := G.injOn_handle (show x ∈ closedBox from
        ⟨mem_closedBall_zero_iff.2 h1.le, mem_closedBall_zero_iff.2 h2⟩)
        (show (_, _) ∈ closedBox from
          ⟨mem_closedBall_zero_iff.2 hb1.le, mem_closedBall_zero_iff.2 hb2.le⟩)
        (e.trans (hout u hu))
      have hv : τ x.1 = conj u⁻¹ := add_left_cancel (hx.symm.trans (congrArg Prod.fst hx'))
      rw [hv]
      rw [hv, Complex.norm_conj, norm_inv, inv_le_comm₀ hu0 hη, inv_eq_one_div] at hm
      refine ⟨hm, ?_⟩
      rw [← norm_pos_iff, Complex.norm_conj, norm_inv]
      exact inv_pos.2 hu0
  have hM0 : ∀ u, u ∉ range cc → ∀ x : ℂ × ℂ, ‖x.1‖ < 1 → ‖x.2‖ ≤ 1 → G.handle x = γ u →
      (M x).1 ≠ 0 := fun u hu x h1 h2 e hz => by
    rcases hsmall u x h1 h2 e (by rw [hz, norm_zero]; exact hη.le) with ⟨j, -, hj⟩ | ⟨-, hne⟩
    · exact hu ⟨j, (hj hz).symm⟩
    · exact hne hz
  have hsplit : ∀ u, (∃ x : ℂ × ℂ, ‖x.1‖ < 1 ∧ ‖x.2‖ ≤ 1 ∧ G.handle x = γ u) ∨
      ∃ p, ‖p‖ ≤ 1 ∧ G.ball p = γ u := fun u => by
    rcases G.exists_ball_or_handle (γ u) with h | ⟨x, h1, h2, e⟩
    · exact Or.inr h
    · rcases h1.lt_or_eq with h | h
      · exact Or.inl ⟨x, h, h2, e⟩
      · exact Or.inr ⟨_, (norm_tubePoint T _).le,
          (G.ball_tubePoint (a := ⟨x.1, mem_sphere_zero_iff_norm.2 h⟩) (b := x.2) h2).trans e⟩
  have hcollar : ∀ u, u ∉ range cc → ∀ x : ℂ × ℂ, ‖x.1‖ < 1 → ‖x.2‖ ≤ 1 → G.handle x = γ u →
      Pr (γ u) = collarMap T 0 (M x) ∧ M x ∈ {x : ℂ × ℂ | 0 < ‖x.1‖ ∧ ‖x.1‖ < 2} ∧
        ‖Pr (γ u)‖ = 2 - ‖(M x).1‖ ∧ 1 < ‖Pr (γ u)‖ := fun u hu x h1 h2 e => by
    have h3 : ‖(M x).1‖ < 1 := by rw [hM1]; exact hτlt _ h1
    have e' : Pr (γ u) = collarMap T 0 (M x) := by rw [← e, hPh x h1 h2]
    refine ⟨e', ⟨norm_pos_iff.2 (hM0 u hu x h1 h2 e), h3.trans one_lt_two⟩, ?_, ?_⟩ <;>
      rw [e', norm_collarMap T 0 (h3.trans one_lt_two).le]
    linarith
  -- the surface
  set s := 2 - η
  have hs : 1 < s := by linarith
  set D : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => s⁻¹ • Pr (γ (η⁻¹ • z)) with hD
  set U : Set ℂ := (range fun j => η • cc j)ᶜ
  have hUc : ∀ z ∈ U, η⁻¹ • z ∉ range cc := fun z hz ⟨j, e⟩ =>
    hz ⟨j, show η • cc j = z by rw [e, smul_smul, mul_inv_cancel₀ hη.ne', one_smul]⟩
  have hsmooth : ∀ z ∈ U, ContDiffAt ℝ ∞ D z ∧ Injective (fderiv ℝ D z) := fun z hz => by
    obtain ⟨x, hx⟩ := hγS (mem_range_self (η⁻¹ • z))
    have hint : (𝓡∂ 4).IsInteriorPoint (γ (η⁻¹ • z)) := hx ▸ S.mem_interior x
    obtain ⟨hP1, hP2⟩ := hPgood _ hint
      (fun x h1 h2 e => hM0 _ (hUc z hz) x h1 h2 e) fun a b hb e => hseam a b hb (e ▸ hγS (mem_range_self _))
    have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (Pr ∘ γ) (η⁻¹ • z) :=
      hP1.comp _ (hgood _).1
    have hci : Injective (fderiv ℝ (Pr ∘ γ) (η⁻¹ • z)) := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hP1.mdifferentiableAt (by simp))
        ((hgood _).1.mdifferentiableAt (by simp))]
      exact hP2.comp (hgood _).2
    have hsm : ContDiff ℝ ∞ fun y : ℂ => η⁻¹ • y := contDiff_id.const_smul η⁻¹
    refine ⟨(hc.contDiffAt.comp z hsm.contDiffAt).const_smul s⁻¹, ?_⟩
    rw [show D = fun y => s⁻¹ • ((Pr ∘ γ) ∘ fun y : ℂ => η⁻¹ • y) y from rfl, fderiv_fun_const_smul
      ((hc.contDiffAt.comp z hsm.contDiffAt).differentiableAt (by simp)),
      fderiv_comp z (hc.contDiffAt.differentiableAt (by simp)) (hsm.differentiable (by simp) z)]
    intro v w e
    refine injective_fderiv_div_real hη.ne' z (hci ?_)
    exact smul_right_injective _ (inv_ne_zero (zero_lt_one.trans hs).ne') e
  have hsub : roundHoledDisc (fun j => η • cc j) (fun _ => η ^ 2) ⊆ U := by
    rintro z ⟨-, hz⟩ ⟨j, rfl⟩
    exact hz (mem_iUnion.2 ⟨j, mem_ball_self (by positivity)⟩)
  have hUopen : IsOpen U := (finite_range _).isClosed.isOpen_compl
  have hinj : InjOn D (roundHoledDisc (fun j => η • cc j) (fun _ => η ^ 2)) := by
    intro z hz w hw e
    have e' : Pr (γ (η⁻¹ • z)) = Pr (γ (η⁻¹ • w)) :=
      smul_right_injective _ (inv_ne_zero (zero_lt_one.trans hs).ne') e
    have hzU := hUc z (hsub hz)
    have hwU := hUc w (hsub hw)
    suffices hγ : γ (η⁻¹ • z) = γ (η⁻¹ • w) from
      smul_right_injective ℂ (inv_ne_zero hη.ne') (hγi hγ)
    rcases hsplit (η⁻¹ • z) with ⟨x, h1, h2, ex⟩ | ⟨p, hp, ep⟩ <;>
      rcases hsplit (η⁻¹ • w) with ⟨y, k1, k2, ey⟩ | ⟨p', hp', ep'⟩
    · obtain ⟨c1, c2, -⟩ := hcollar _ hzU x h1 h2 ex
      obtain ⟨d1, d2, -⟩ := hcollar _ hwU y k1 k2 ey
      rw [c1, d1] at e'
      rw [← ex, ← ey, hMinj (injOn_collarMap T 0 c2 d2 e')]
    · obtain ⟨-, -, -, c4⟩ := hcollar _ hzU x h1 h2 ex
      rw [e', ← ep'] at c4
      exact absurd (hPb p' p' hp' hp').1 c4.not_ge
    · obtain ⟨-, -, -, c4⟩ := hcollar _ hwU y k1 k2 ey
      rw [← e', ← ep] at c4
      exact absurd (hPb p p hp hp).1 c4.not_ge
    · rw [← ep, ← ep'] at e'
      rw [← ep, ← ep', (hPb p p' hp hp').2 e']
  have hholes : IsRoundHoledDisc (fun j => η • cc j) fun _ : Fin (2 * r) => η ^ 2 := by
    refine ⟨fun _ => by positivity, fun j z hz => ?_, fun i j hij => ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h1 : ‖η • cc j‖ ≤ η := by
        rw [norm_smul, Real.norm_of_nonneg hη.le]
        exact mul_le_of_le_one_right hη.le (hcc1 j)
      nlinarith [norm_le_norm_add_norm_sub' z (η • cc j)]
    · refine closedBall_disjoint_closedBall ?_
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hη.le]
      nlinarith [hηsep (i, j) hij]
  have hlt : ∀ z ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (η • cc j) (η ^ 2), ‖D z‖ < 1 := by
    rintro z ⟨hz1, hz2⟩
    have hnot : ∀ j, η < ‖η⁻¹ • z - cc j‖ := fun j => by
      by_contra hle
      refine hz2 (mem_iUnion.2 ⟨j, ?_⟩)
      rw [mem_closedBall, dist_eq_norm,
        show z - η • cc j = η • (η⁻¹ • z - cc j) by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hη.ne', one_smul],
        norm_smul, Real.norm_of_nonneg hη.le, sq]
      exact mul_le_mul_of_nonneg_left (not_lt.1 hle) hη.le
    have hu1 : ‖η⁻¹ • z‖ < 1 / η := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.le), one_div]
      exact mul_lt_of_lt_one_right (inv_pos.2 hη) (mem_ball_zero_iff.1 hz1)
    have hu : η⁻¹ • z ∉ range cc := fun ⟨j, e⟩ => by
      have := hnot j
      rw [← e, sub_self, norm_zero] at this
      linarith
    have key : ‖Pr (γ (η⁻¹ • z))‖ < s := by
      rcases hsplit (η⁻¹ • z) with ⟨x, h1, h2, ex⟩ | ⟨p, hp, ep⟩
      · obtain ⟨-, -, c3, -⟩ := hcollar _ hu x h1 h2 ex
        rw [c3]
        have : η < ‖(M x).1‖ := by
          by_contra hle
          rcases hsmall _ x h1 h2 ex (not_lt.1 hle) with ⟨j, hj, -⟩ | ⟨hbig, -⟩
          · exact (hnot j).not_ge hj
          · exact hu1.not_ge hbig
        linarith
      · rw [← ep]
        exact (hPb p p hp hp).1.trans_lt hs
    rw [hD]
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zero_lt_one.trans hs).le)]
    rwa [inv_mul_lt_iff₀ (zero_lt_one.trans hs), mul_one]
  -- values near the circles
  have hDin : ∀ j (v : ℂ), ‖v‖ < ρ₂ →
      D (η • (cc j + v)) = s⁻¹ • collarMap T 0 (signedCoord R j.succ v, q j.succ) := fun j v hv => by
    rw [hD]
    simp only [smul_smul, inv_mul_cancel₀ hη.ne', one_smul, hvalin j v hv]
  have hDout : ∀ z : ℂ, η / ρ₂ < ‖z‖ → D z = s⁻¹ • collarMap T 0 (conj (η • z⁻¹), q 0) :=
    fun z hz => by
    rw [hD]
    simp only
    rw [hvalout _ (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.le), inv_mul_eq_div, lt_div_iff₀ hη,
        one_div_mul_eq_div]
      exact hz)]
    rw [show (η⁻¹ • z)⁻¹ = η • z⁻¹ by simp [Complex.real_smul, mul_comm]]
  have hs0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
  have hquot : η / ρ₂ < 1 := (div_lt_one (hη.trans hηρ₂)).2 hηρ₂
  refine ⟨fun j => η • cc j, fun _ => η ^ 2, U, D, hholes, hUopen, hsub,
    fun z hz => (hsmooth z hz).1.contDiffWithinAt, hinj, fun z hz => (hsmooth z (hsub hz)).2, hlt,
    fun l t => ?_, fun z hz => ?_, fun j z hz => ?_⟩
  · -- on the circles
    induction l using Fin.cases with
    | zero =>
      rw [if_neg h0, show holeCircle (fun j => η • cc j) (fun _ => η ^ 2) 0 t =
          Complex.exp (t * Complex.I) from rfl,
        hDout _ (by rw [Complex.norm_exp_ofReal_mul_I]; exact hquot)]
      rw [show conj (η • (Complex.exp ((t : ℂ) * Complex.I))⁻¹) =
          (η : ℂ) * Complex.exp ((t : ℂ) * Complex.I) by
        rw [Complex.real_smul, map_mul, Complex.conj_ofReal, ← Complex.exp_neg, ← Complex.exp_conj,
          map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
        simp,
        collarMap_mul_exp hη, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    | succ j =>
      rw [show holeCircle (fun j => η • cc j) (fun _ => η ^ 2) j.succ t =
          η • (cc j + (η : ℂ) * Complex.exp (-((t : ℂ) * Complex.I))) by
        simp only [holeCircle, Fin.cons_succ, Complex.real_smul]
        push_cast
        ring]
      rw [hDin j _ (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le, ← neg_mul,
          ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hηρ₂)]
      rw [show signedCoord R j.succ ((η : ℂ) * Complex.exp (-((t : ℂ) * Complex.I))) =
          (η : ℂ) * Complex.exp (((if j.succ ∈ R then -t else t : ℝ) : ℂ) * Complex.I) by
        by_cases hj : j.succ ∈ R
        · simp [signedCoord, hj]
        · simp [signedCoord, hj, ← Complex.exp_conj],
        collarMap_mul_exp hη, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  · -- at the outer circle
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hzU : z ∈ U := hsub ⟨mem_closedBall_zero_iff.2 hz1.le, fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      have := hholes.subset j (ball_subset_closedBall hj)
      rw [mem_ball_zero_iff, hz1] at this
      exact lt_irrefl _ this⟩
    have hy : HasDerivAt (fun t : ℝ => t • z) z 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
    have hf : HasDerivAt (fun t : ℝ => (s⁻¹ * (2 - η * t⁻¹)) ^ 2) (2 * η * s⁻¹) 1 := by
      refine ((((hasDerivAt_inv one_ne_zero).const_mul η).const_sub 2).const_mul
        s⁻¹ |>.pow 2).congr_deriv ?_
      simp only [inv_one, one_pow, mul_one, mul_neg, neg_neg]
      show 2 * (s⁻¹ * s) ^ (2 - 1) * (s⁻¹ * η) = 2 * η * s⁻¹
      rw [inv_mul_cancel₀ hs0]
      ring
    rw [fderiv_norm_sq_of_curve ((hsmooth z hzU).1.differentiableAt (by simp)) hy (one_smul ℝ z) hf]
    · positivity
    filter_upwards [gt_mem_nhds (show (1 : ℝ) < 2 by norm_num), lt_mem_nhds hquot] with t ht2 htq
    have ht0 : 0 < t := (div_pos hη (hη.trans hηρ₂)).trans htq
    have hn : ‖t • z‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0.le, hz1, mul_one]
    rw [hDout _ (by rw [hn]; exact htq), norm_smul, norm_collarMap T 0]
    · rw [Real.norm_of_nonneg (inv_nonneg.2 (zero_lt_one.trans hs).le)]
      simp only [Complex.norm_conj, norm_smul, Real.norm_of_nonneg hη.le, norm_inv, hz1,
        Real.norm_of_nonneg ht0.le, mul_one]
    · simp only [Complex.norm_conj, norm_smul, Real.norm_of_nonneg hη.le, norm_inv, hz1,
        Real.norm_of_nonneg ht0.le, mul_one]
      have : η * t⁻¹ < ρ₂ := by
        rw [← div_eq_mul_inv, div_lt_iff₀ ht0]
        have := (div_lt_iff₀ (hη.trans hηρ₂)).1 htq
        linarith
      linarith [min_le_right (min ρ ρ₁) (1 / 8 : ℝ)]
  · -- at an inner circle
    obtain ⟨v, hv, rfl⟩ : ∃ v : ℂ, ‖v‖ = η ∧ z = η • (cc j + v) := ⟨η⁻¹ • z - cc j, by
      rw [show η⁻¹ • z - cc j = η⁻¹ • (z - η • cc j) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hη.ne', one_smul],
        norm_smul, ← dist_eq_norm, mem_sphere.1 hz, Real.norm_of_nonneg (inv_nonneg.2 hη.le)]
      field_simp, by rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hη.ne', one_smul]⟩
    have hzU : η • (cc j + v) ∈ U := hsub ⟨ball_subset_closedBall (hholes.subset j
      (sphere_subset_closedBall hz)), fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      rcases eq_or_ne i j with rfl | hij
      · exact (mem_sphere.1 hz).not_lt (mem_ball.1 hi)
      · exact Set.disjoint_left.1 (hholes.disjoint hij) (ball_subset_closedBall hi)
          (sphere_subset_closedBall hz)⟩
    have hy : HasDerivAt (fun t : ℝ => η • (cc j + t • v)) (η • v) 1 := by
      have h := ((((hasDerivAt_id (1 : ℝ)).smul_const v).const_add (cc j)).const_smul η).congr_deriv
        (show η • ((1 : ℝ) • v) = η • v by rw [one_smul])
      exact h
    have hf : HasDerivAt (fun t : ℝ => (s⁻¹ * (2 - η * t)) ^ 2) (-(2 * η * s⁻¹)) 1 := by
      refine ((((hasDerivAt_id (1 : ℝ)).const_mul η).const_sub 2).const_mul
        s⁻¹ |>.pow 2).congr_deriv ?_
      simp only [id_eq, mul_one]
      show 2 * (s⁻¹ * s) ^ (2 - 1) * (s⁻¹ * -η) = -(2 * η * s⁻¹)
      rw [inv_mul_cancel₀ hs0]
      ring
    rw [show η • (cc j + v) - η • cc j = η • v by rw [← smul_sub, add_sub_cancel_left],
      fderiv_norm_sq_of_curve ((hsmooth _ hzU).1.differentiableAt (by simp)) hy (by simp) hf]
    · rw [neg_lt_zero]
      positivity
    filter_upwards [gt_mem_nhds (show (1 : ℝ) < ρ₂ / η from (one_lt_div hη).2 hηρ₂),
      lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with t ht ht0
    have hn : ‖t • v‖ = η * t := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le, hv, mul_comm]
    have hlt' : η * t < ρ₂ := by
      have := (lt_div_iff₀ hη).1 ht
      linarith
    rw [hDin j _ (by rw [hn]; exact hlt'), norm_smul, norm_collarMap T 0]
    · rw [Real.norm_of_nonneg (inv_nonneg.2 (zero_lt_one.trans hs).le)]
      simp only [norm_signedCoord, hn]
    · simp only [norm_signedCoord, hn]
      linarith [min_le_right (min ρ ρ₁) (1 / 8 : ℝ)]

end Kirby.ExoticTrace

end
