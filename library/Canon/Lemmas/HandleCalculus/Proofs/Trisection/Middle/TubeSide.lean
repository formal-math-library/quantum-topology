/-
The side of a middle piece from a side in normal form in a copy of the level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.LevelCopy
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.Data
import Canon.Other.Proofs.Lemmas.TQFT.Surface.StandardModels

/-!
# Sides near the level

A function on a copy of the level `{f = -a}` which is `‖squash w‖² - A` near the cores of tubes on
the orbits through the sides of the boxes extends to a function which is constant along the orbits
near the level.  It is then a side of a middle piece: in the boxes it is `B ‖x‖² ‖y‖² - A`, and its
critical points below zero elsewhere are lifts of those of the function on the copy.

## Main results

* `HandleCalculus.Trisect.isLowLift_comp`: lifts of low critical points along a projection.
* `HandleCalculus.Trisect.exists_isTubeSide`: the side of a middle piece.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {N : ClosedOrientedManifold 3} {X : M → E4} {φ : ℝ → M → M}

/-- A non-degenerate low critical point of `u` lifts along a map `R` onto the copy which is
constant along the orbit and has a section through the point. -/
theorem isLowLift_comp (hφ : IsFlowOf φ X) {u : N.carrier → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {ν : M → ℝ} {x : M} {R : M → N.carrier}
    {L : N.carrier → M} (hR : ContMDiffAt (𝓡 4) (𝓡 3) ∞ R x) (hL : ContMDiff (𝓡 3) (𝓡 4) ∞ L)
    (hLx : L (R x) = x) (hRL : ∀ q, R (L q) = q) (hflow : ∀ t, R (φ t x) = R x) (hX : X x ≠ 0)
    (he : ν =ᶠ[𝓝 x] u ∘ R) (hnd : IsNondegenerateCriticalPoint (𝓡 3) u (R x))
    (hlow : IsLowCritical u (R x)) : IsLowLift ν (X x) x := by
  obtain ⟨-, h2, hc, hnd⟩ := hnd
  set q := R x
  set c := extChartAt (𝓡 3) q
  set P : M → E3 := fun y => c (R y)
  set G : E3 → ℝ := u ∘ c.symm
  have hP : ContMDiffAt (𝓡 4) 𝓘(ℝ, E3) ∞ P x :=
    (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := q)).comp x hR
  have hG : ContDiffAt ℝ 2 G (c q) :=
    contDiffAt_comp_extChartAt_symm BoundarylessManifold.isInteriorPoint h2
  have hG0 : fderiv ℝ G (c q) = 0 :=
    (isCriticalPoint_iff_fderiv_eq_zero BoundarylessManifold.isInteriorPoint
      (hu.mdifferentiableAt (by simp))).1 hc
  have hν : ν =ᶠ[𝓝 x] G ∘ P := by
    filter_upwards [he, hR.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 3) q)]
      with y hy hys
    rw [hy]
    exact congrArg u (c.left_inv hys).symm
  let D : E4 →L[ℝ] E3 := differential (𝓡 4) 𝓘(ℝ, E3) P x
  have hH : ∀ v w, chartHessian (𝓡 4) ν x v w = chartHessian (𝓡 3) u q (D v) (D w) := fun v w => by
    rw [chartHessian_congr_of_eventuallyEq hν, chartHessian_comp_apply
      BoundarylessManifold.isInteriorPoint (hP.of_le (WithTop.coe_le_coe.2 le_top)) hG hG0]
    rfl
  -- the chart is the projection on the section
  have hsurj : Surjective D := by
    let K : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) L q
    have e : (fun p => P (L p)) = c := funext fun p => by simp only [P, hRL]
    have hd := mfderiv_comp q (I := 𝓡 3) (I' := 𝓡 4) (I'' := 𝓘(ℝ, E3)) (g := P) (f := L)
      (by rw [hLx]; exact hP.mdifferentiableAt (by simp)) (hL.mdifferentiableAt (by simp))
    rw [show P ∘ L = c from e, hLx] at hd
    intro w
    obtain ⟨v, hv⟩ :=
      (isInvertible_mfderiv_extChartAt (I := 𝓡 3) (mem_extChartAt_source q)).bijective.2 w
    exact ⟨K v, by rw [← hv, hd]; rfl⟩
  have hDX : D (X x) = 0 := by
    have hc' := HasMFDerivAt.comp (I' := 𝓡 4) (g := P) (f := fun t => φ t x) (0 : ℝ)
      (show HasMFDerivAt (𝓡 4) 𝓘(ℝ, E3) P (φ 0 x) D by
        rw [hφ.map_zero]; exact (hP.mdifferentiableAt (by simp)).hasMFDerivAt)
      (hφ.isIntegralCurve x 0)
    have h0 := hasMFDerivAt_unique hc'
      ((hasMFDerivAt_const (P x) (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [P, q, hflow]))
    exact (congrArg D ((congrArg X (hφ.map_zero x)).symm.trans (one_smul ℝ _).symm)).trans
      (DFunLike.congr_fun h0 (1 : ℝ))
  refine ⟨fun w => ⟨by rw [hH, hDX, map_zero, zero_apply],
    by rw [hH, hDX, map_zero]⟩, fun w hw => ?_, ?_⟩
  · have hDw : D w = 0 := hnd _ fun b => by
      obtain ⟨v, rfl⟩ := hsurj b
      rw [← hH]
      exact hw v
    have hker : Module.finrank ℝ D.toLinearMap.ker = 1 := by
      have := D.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at this
      simp only [finrank_euclideanSpace_fin] at this
      omega
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (⟨X x, hDX⟩ : D.toLinearMap.ker)
      fun e => hX (congrArg Subtype.val e)).1 hker ⟨w, hDw⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  · obtain ⟨-, L₂, hL₂⟩ := hlow
    obtain ⟨S, hS⟩ := D.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hsurj)
    refine ⟨(LinearMap.toContinuousLinearMap S).comp L₂, fun v hv => ?_⟩
    rw [hH]
    have e : ∀ b, D (S b) = b := fun b => DFunLike.congr_fun hS b
    simpa [e] using hL₂ v hv

variable [T2Space M] [CompactSpace M] {m : ℕ} {f : M → ℝ} {C : Fin m → ℂ × ℂ → M} {a δ₀ A : ℝ}
  {κ : N.carrier → M} {S : Fin m → ℝ × ℂ → N.carrier} {u : N.carrier → ℝ} {K : Set N.carrier}

/-- **The side of a middle piece**, equal on the copy to the given function. -/
theorem exists_isTubeSide [Nonempty N.carrier] (hD : IsBoxData f X φ C a)
    (hh : IsFlowCut X fun x => f x + a) (hκ : IsLevelCopy κ fun x => f x + a) (hδ : 0 < δ₀)
    (hS : ∀ l s w, ∃ t,
      φ t (C l (Real.sqrt a • (Circle.exp s : ℂ), δ₀ • squash w)) = κ (S l (s, w)))
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hA : 0 < A)
    (hreg : ∀ q, IsCriticalPoint (𝓡 3) u q → u q ≠ 0)
    (hgerm : ∀ l s w, ‖w‖ ^ 2 ≤ 1 / 8 → u (S l (s, w)) = ‖squash w‖ ^ 2 - A)
    (hlow : ∀ q, IsCriticalPoint (𝓡 3) u q → u q < 0 → (∀ l s, S l (s, 0) ≠ q) →
      IsNondegenerateCriticalPoint (𝓡 3) u q ∧ IsLowCritical u q)
    (hK : IsCompact K) (hKc : IsConnected K) (hKu : K ⊆ {q | u q < 0})
    (hKS : ∀ l s, S l (s, 0) ∈ K) (hKcrit : ∀ q, IsCriticalPoint (𝓡 3) u q → u q < 0 → q ∈ K) :
    ∃ (ν : M → ℝ) (τ η B : ℝ), IsTubeSide f X φ C a ν τ η A B ∧ ∀ q, ν (κ q) = u q := by
  have ha := hD.pos
  have ha4 := hD.lt_quarter
  set h : M → ℝ := fun x => f x + a
  have hφ := hD.isFlow
  have hlev : {x | h x = 0} ⊆ IsFlowCut.crossed φ h := fun x hx => ⟨0, by rwa [hφ.map_zero]⟩
  have hC : IsCompact {x | h x = 0} :=
    (isClosed_eq hh.contMDiff.continuous continuous_const).isCompact
  obtain ⟨W, hW, hCW, hWD⟩ := exists_compact_between hC (isOpen_crossed hh hφ) hlev
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
    (n := (⊤ : ℕ∞)) (isOpen_interior (s := W)).isClosed_compl hC.isClosed
    (disjoint_left.2 fun y hy hyC => hy (hCW hyC))
  set R : M → N.carrier := invFun κ ∘ crossPoint φ h
  have hRs : ∀ {y}, y ∈ IsFlowCut.crossed φ h → ContMDiffAt (𝓡 4) (𝓡 3) ∞ R y := fun {y} hy =>
    (hκ.contMDiffOn_invFun hh (fun z hz => (contMDiffAt_crossPoint hh hφ hz).contMDiffWithinAt)
      fun z hz => apply_crossPoint hz).contMDiffAt ((isOpen_crossed hh hφ).mem_nhds hy)
  have hκR : ∀ {y}, y ∈ IsFlowCut.crossed φ h → κ (R y) = crossPoint φ h y := fun hy =>
    hκ.apply_invFun (apply_crossPoint hy)
  have hRκ : ∀ q t, R (φ t (κ q)) = q := fun q t => by
    have h0 := hκ.apply_eq_zero q
    show invFun κ (crossPoint φ h (φ t (κ q))) = q
    rw [crossPoint_flow hh hφ (hlev h0), (crossPoint_eq_of_flow_eq hh hφ (hφ.map_zero _) h0).2,
      hκ.invFun_apply]
  set ν : M → ℝ := fun y => ρ y * u (R y)
  have hνs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν := contMDiff_of_tsupport fun y hy => by
    have hyW : y ∈ W := by
      refine closure_minimal (fun (z : M) (hz : ρ z ≠ 0) => show z ∈ W from ?_)
        hW.isClosed (tsupport_mul_subset_left hy)
      by_contra hzW
      exact hz ((eventually_nhdsSet_iff_forall.1 hρ0 z
        fun hzi => hzW (interior_subset hzi)).self_of_nhds)
    exact ρ.contMDiff.contMDiffAt.mul ((hu _).comp y (hRs (hWD hyW)))
  have hνκ : ∀ q, ν (κ q) = u q := fun q => by
    have e := hRκ q 0
    rw [hφ.map_zero] at e
    show ρ (κ q) * u (R (κ q)) = u q
    rw [e, (eventually_nhdsSet_iff_forall.1 hρ1 (κ q) (hκ.apply_eq_zero q)).self_of_nhds, one_mul]
  obtain ⟨O, hO, hCO, hρO⟩ := eventually_nhdsSet_iff_exists.1 hρ1
  obtain ⟨d, hd, hdO⟩ : ∃ d, 0 < d ∧ ∀ y, |h y| < d → y ∈ O ∩ IsFlowCut.crossed φ h := by
    set Z := (O ∩ IsFlowCut.crossed φ h)ᶜ
    rcases Z.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y _ => not_notMem.1 fun hy => he.subset hy⟩
    obtain ⟨y₀, hy₀, hmin⟩ :=
      (hO.inter (isOpen_crossed hh hφ)).isClosed_compl.isCompact.exists_isMinOn hne
        hh.contMDiff.continuous.abs.continuousOn
    exact ⟨|h y₀|, abs_pos.2 fun e => hy₀ ⟨hCO e, hlev e⟩,
      fun y hy => not_notMem.1 fun hyZ => (hmin hyZ : |h y₀| ≤ |h y|).not_gt hy⟩
  set η := min d (a / 2)
  have hη : 0 < η := lt_min hd (by linarith)
  have hcr : ∀ {y}, |f y + a| < η → y ∈ IsFlowCut.crossed φ h := fun hy =>
    (hdO _ (hy.trans_le (min_le_left _ _))).2
  have heq : ∀ {y}, |f y + a| < η → ν =ᶠ[𝓝 y] u ∘ R := fun {y} hy => by
    filter_upwards [hO.mem_nhds (hdO y (hy.trans_le (min_le_left _ _))).1] with z hz
    simp [ν, hρO z hz]
  set τ := min a (δ₀ ^ 2 / 27)
  have hτ : 0 < τ := lt_min ha (by positivity)
  set B := (a * δ₀ ^ 2)⁻¹
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  -- in the boxes
  have hbox : ∀ i, ∀ z ∈ boxDomain, |f (C i z) + a| < η → ‖z.2‖ ^ 2 ≤ τ →
      ν (C i z) = boxTube A B z := by
    intro i z hz hcol hY
    obtain ⟨c1, c2⟩ := abs_lt.1 hcol
    rw [hD.apply_box i z hz] at c1 c2
    have hηa : η ≤ a / 2 := min_le_right _ _
    have hτa : τ ≤ a := min_le_left _ _
    have hX0 : 0 < ‖z.1‖ := by nlinarith [norm_nonneg z.1, sq_nonneg ‖z.2‖]
    have hX3 : ‖z.1‖ ^ 2 ≤ 3 * a := by linarith
    set v : ℂ := (‖z.1‖ / (Real.sqrt a * δ₀)) • z.2
    have hv : ‖v‖ ^ 2 = B * (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, mul_pow, hsa2]
      simp only [B]
      field_simp
    have hv9 : ‖v‖ ^ 2 ≤ 1 / 9 := by
      rw [hv]
      simp only [B]
      rw [inv_mul_le_iff₀ (by positivity)]
      have : ‖z.2‖ ^ 2 ≤ δ₀ ^ 2 / 27 := hY.trans (min_le_right _ _)
      nlinarith [mul_le_mul hX3 this (sq_nonneg _) (by positivity)]
    have hv1 : ‖v‖ < 1 := by nlinarith [norm_nonneg v]
    set w := unsquash v
    have hw : squash w = v := squash_unsquash hv1
    have hw8 : ‖w‖ ^ 2 ≤ 1 / 8 := by
      have e := one_sub_norm_squash w
      rw [hw] at e
      have hpos : 0 < 1 + ‖w‖ ^ 2 := by positivity
      have : (1 + ‖w‖ ^ 2)⁻¹ * (1 + ‖w‖ ^ 2) = 1 := inv_mul_cancel₀ hpos.ne'
      nlinarith
    set s := Complex.arg z.1
    have hs : ‖z.1‖ • (Circle.exp s : ℂ) = z.1 := by
      rw [Circle.coe_exp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    set t := Real.log (‖z.1‖ / Real.sqrt a)
    have het : Real.exp t = ‖z.1‖ / Real.sqrt a := Real.exp_log (by positivity)
    set z' : ℂ × ℂ := (Real.sqrt a • (Circle.exp s : ℂ), δ₀ • squash w)
    have hbf : boxFlow t z = z' := by
      rw [boxFlow_apply, Real.exp_neg, het, inv_div]
      refine Prod.ext ?_ ?_
      · show (Real.sqrt a / ‖z.1‖) • z.1 = Real.sqrt a • (Circle.exp s : ℂ)
        nth_rw 2 [← hs]
        rw [smul_smul, div_mul_cancel₀ _ hX0.ne']
      · show (‖z.1‖ / Real.sqrt a) • z.2 = δ₀ • squash w
        rw [hw, smul_smul]
        congr 1
        field_simp
    have hz' : z' ∈ (boxDomain : Set (ℂ × ℂ)) := by
      refine mem_boxDomain_of_sq ?_ ?_
      · rw [norm_smul, Real.norm_of_nonneg hsa.le, Circle.norm_coe, mul_one, hsa2]
        linarith
      · have e : ‖z'.2‖ ^ 2 = ‖z.1‖ ^ 2 / a * ‖z.2‖ ^ 2 := by
          rw [← hbf, (norm_sq_boxFlow t z).2, two_mul, Real.exp_add, het]
          rw [div_mul_div_comm, ← sq, ← sq, hsa2]
        rw [e]
        have : ‖z.1‖ ^ 2 / a ≤ 3 := (div_le_iff₀ ha).2 hX3
        nlinarith [sq_nonneg ‖z.2‖]
    have hfl : φ t (C i z) = C i z' := by
      rw [(hD.box i).flow_eq z hz t (by rw [hbf]; exact hz'), hbf]
    obtain ⟨t', ht'⟩ := hS i s w
    have hq : R (C i z) = S i (s, w) := by
      have e := hRκ (S i (s, w)) (-t + -t')
      rwa [hφ.map_add, ← ht', hφ.neg_apply, ← hfl, hφ.neg_apply] at e
    rw [(heq hcol).eq_of_nhds, Function.comp_apply, hq, hgerm i s w hw8, hw, hv]
    rfl
  -- elsewhere
  have hcritu : ∀ {x}, |f x + a| < η → IsCriticalPoint (𝓡 4) ν x →
      IsCriticalPoint (𝓡 3) u (R x) := fun {x} hcol hx => by
    have hxc := hcr hcol
    set L : N.carrier → M := fun q => φ (IsFlowCut.crossTime φ h x) (κ q)
    have hLx : L (R x) = x := by
      show φ _ (κ (R x)) = x
      rw [hκR hxc]
      exact hφ.apply_neg _ _
    have hLs : ContMDiff (𝓡 3) (𝓡 4) ∞ L :=
      (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).comp hκ.contMDiff
    have hev : u =ᶠ[𝓝 (R x)] ν ∘ L := by
      have := hLs.continuous.continuousAt.tendsto (x := R x)
      rw [hLx] at this
      filter_upwards [this.eventually (heq hcol)] with q hq
      rw [Function.comp_apply, hq, Function.comp_apply, hRκ]
    refine (isCriticalPoint_iff_of_eventuallyEq hev).2
      ⟨(hνs.comp hLs).mdifferentiableAt (by simp), ?_⟩
    rw [mfderiv_comp _ (hνs.mdifferentiableAt (by simp)) (hLs.mdifferentiableAt (by simp)), hLx,
      hx.2]
    exact ContinuousLinearMap.zero_comp _
  have hval : ∀ {x}, |f x + a| < η → ν x = u (R x) := fun hcol => (heq hcol).eq_of_nhds
  have hrate : ∀ x, |f x + a| < η → differential (𝓡 4) 𝓘(ℝ, ℝ) ν x (X x) = 0 := fun x hcol => by
    refine hφ.differential_eq_of_hasDerivAt hνs
      ((hasDerivAt_const (0 : ℝ) (ν x)).congr_of_eventuallyEq ?_)
    have ht : Tendsto (fun r => φ r x) (𝓝 (0 : ℝ)) (𝓝 x) :=
      (hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x (hφ.map_zero x)
    filter_upwards [ht.eventually (heq hcol)] with r hr
    rw [hr, hval hcol]
    exact congrArg (fun p => u (invFun κ p)) (crossPoint_flow hh hφ (hcr hcol) r)
  refine ⟨ν, τ, η, B, ⟨hνs, hτ, min_le_left _ _, hη, (min_le_right _ _).trans (by linarith),
    by positivity, hA, hrate, hbox, fun x hcol hx => ?_, fun x hcol hneg hx hout => ?_, ?_⟩, hνκ⟩
  · rw [hval hcol]
    exact hreg _ (hcritu hcol hx)
  · -- the points over the cores are in the boxes
    have hcore : ∀ l s, S l (s, 0) ≠ R x := fun l s e => by
      obtain ⟨t, ht⟩ := hS l s 0
      rw [show squash 0 = 0 by simp [squash], smul_zero] at ht
      set p : ℂ × ℂ := (Real.sqrt a • (Circle.exp s : ℂ), 0)
      have hpn : ‖p.1‖ ^ 2 = a := by
        rw [norm_smul, Real.norm_of_nonneg hsa.le, Circle.norm_coe, mul_one, hsa2]
      set r := IsFlowCut.crossTime φ h x + t
      have hxp : φ r (C l p) = x := by
        rw [hφ.map_add, ht, e, hκR (hcr hcol)]
        exact hφ.apply_neg _ _
      have hin : ∀ r', Real.exp (-(2 * r')) ≤ 3 → boxFlow r' p ∈ (boxDomain : Set (ℂ × ℂ)) ∧
          φ r' (C l p) = C l (boxFlow r' p) := fun r' he => by
        obtain ⟨e1, e2⟩ := norm_sq_boxFlow r' p
        have hm : boxFlow r' p ∈ (boxDomain : Set (ℂ × ℂ)) := mem_boxDomain_of_sq
          (by rw [e1, hpn]; nlinarith) (by rw [e2]; simp [p])
        exact ⟨hm, (hD.box l).flow_eq p
          (mem_boxDomain_of_sq (by linarith) (by simp [p])) r' hm⟩
      have h3 : Real.exp (-(2 * r)) ≤ 3 := by
        by_contra! hlt
        set r₁ := -(Real.log 3 / 2)
        have he1 : Real.exp (-(2 * r₁)) = 3 := by
          rw [show -(2 * r₁) = Real.log 3 by simp only [r₁]; ring]
          exact Real.exp_log (by norm_num)
        obtain ⟨hm, hf1⟩ := hin r₁ he1.le
        have hrr : r ≤ r₁ := by
          have := Real.exp_lt_exp.1 (he1.trans_lt hlt)
          linarith
        have hmono : f (φ r (C l p)) ≤ f (φ r₁ (C l p)) := hD.monotone_height _ hrr
        rw [hxp, hf1, hD.apply_box l _ hm, (norm_sq_boxFlow r₁ p).1, (norm_sq_boxFlow r₁ p).2,
          he1, hpn] at hmono
        simp [p] at hmono
        linarith [(abs_lt.1 hcol).1, show η ≤ a / 2 from min_le_right _ _]
      obtain ⟨hm, hf'⟩ := hin r h3
      refine hout l _ hm ?_ (hf'.symm.trans hxp)
      rw [(norm_sq_boxFlow r p).2]
      simp [p, hτ.le]
    obtain ⟨hnd, hl⟩ := hlow _ (hcritu hcol hx) (by rwa [← hval hcol]) hcore
    refine isLowLift_comp hφ hu (L := fun q => φ (IsFlowCut.crossTime φ h x) (κ q))
      (hRs (hcr hcol)) ((hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).comp hκ.contMDiff)
      (by rw [hκR (hcr hcol)]; exact hφ.apply_neg _ _) (fun q => hRκ q _)
      (fun r => congrArg (invFun κ) (crossPoint_flow hh hφ (hcr hcol) r)) (fun e => ?_)
      (heq hcol) hnd hl
    obtain ⟨i, hi⟩ := hD.exists_eq_center x
      (hD.pseudoGradient.eq_zero_iff.1 e) (by linarith [(abs_lt.1 hcol).1, min_le_right d (a / 2)])
      (by linarith [(abs_lt.1 hcol).2, min_le_right d (a / 2)])
    refine hout i 0 (by simp [boxDomain]) ?_ hi
    simp [hτ.le]
  · obtain ⟨q₀, hq₀, hmax⟩ := hK.exists_isMaxOn hKc.nonempty hu.continuous.continuousOn
    refine ⟨-u q₀, neg_pos.2 (hKu hq₀), κ '' K,
      hKc.image κ hκ.contMDiff.continuous.continuousOn, ?_, fun i => ?_, fun x hcol hneg hx _ => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨by linarith [show f (κ q) + a = 0 from hκ.apply_eq_zero q],
        by rw [hνκ, neg_neg]; exact hmax hq⟩
    · obtain ⟨t, ht⟩ := hS i 0 0
      rw [show squash 0 = 0 by simp [squash], smul_zero, Circle.exp_zero, Circle.coe_one,
        Complex.real_smul, mul_one] at ht
      have hp : ((Real.sqrt a : ℂ), (0 : ℂ)) ∈ (boxDomain : Set (ℂ × ℂ)) :=
        mem_boxDomain_of_sq (by simp [hsa2]; linarith) (by simp)
      have h0 : h (C i ((Real.sqrt a : ℂ), 0)) = 0 := by
        show f _ + a = 0
        rw [hD.apply_box i _ hp]
        simp [hsa2]
      refine ⟨S i (0, 0), hKS i 0, ?_⟩
      rw [← (crossPoint_eq_of_flow_eq hh hφ (hφ.map_zero _) h0).2,
        (crossPoint_eq_of_flow_eq hh hφ ht (hκ.apply_eq_zero _)).2]
    · refine ⟨-IsFlowCut.crossTime φ h x,
        R x, hKcrit _ (hcritu hcol hx) (by rwa [← hval hcol]), hκR (hcr hcol)⟩

end HandleCalculus.Trisect

end
