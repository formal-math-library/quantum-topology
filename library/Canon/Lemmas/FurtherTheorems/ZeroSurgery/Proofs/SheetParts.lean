/-
A sheet with a class has a component with a class.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.UnfilledSheet

/-!
# The components of a sheet

A compact part of a sheet that is closed off from the rest is a sheet of its own, which is minus one
outside a given neighbourhood.  The class of a sheet is the sum of those of its components, so a
sheet of a class that is not zero has a component of such a class.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_sheet_eq_part`
* `FurtherTheorems.ZeroSurgery.exists_component_not_isNullSheet`
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- The turn that makes a sheet of a part of a sheet moves no value of positive real part to
one. -/
private theorem mul_exp_ne_one {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) :
    z * Circle.exp (2 * π * (1 - riseWindow ε z.im)) ≠ 1 := by
  intro h
  have hπ := Real.pi_pos
  have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have he : z = Circle.exp (Complex.arg z) := by
    rw [Circle.coe_exp, ← one_mul (Complex.exp _), ← Complex.ofReal_one, ← hz,
      Complex.norm_mul_exp_arg_mul_I]
  rw [he, ← Circle.coe_mul, ← Circle.exp_add, Circle.coe_eq_one, Circle.exp_eq_one] at h
  obtain ⟨n, hn⟩ := h
  rw [← he] at hn
  obtain ⟨h0, h1⟩ := riseWindow_mem_Icc (w := ε) z.im
  have hm : ∀ {m : ℤ}, (m : ℝ) < 0 → (m : ℝ) ≤ -1 := fun {m} h => by
    have : m < 0 := by exact_mod_cast h
    exact_mod_cast (by omega : m ≤ -1)
  have key : Complex.arg z = 2 * π * ((n - 1 : ℤ) + riseWindow ε z.im) := by
    push_cast
    linarith
  have h2 : ((n - 1 : ℤ) : ℝ) + riseWindow ε z.im < 1 / 4 := by nlinarith
  have h3 : -(1 / 4) < ((n - 1 : ℤ) : ℝ) + riseWindow ε z.im := by nlinarith
  rcases lt_or_ge z.im 0 with hi | hi
  · have h4 := (monotone_riseWindow hε hi.le).trans_eq riseWindow_zero
    have h5 := Complex.arg_neg_iff.2 hi
    have := hm (m := n - 1) (by nlinarith)
    linarith
  · have h4 := riseWindow_zero.symm.trans_le (monotone_riseWindow hε hi)
    have h5 := Complex.arg_nonneg_iff.2 hi
    have h6 := hm (m := n - 1) (by linarith)
    have h7 : Complex.arg z = 0 := by nlinarith
    rw [(Complex.arg_eq_zero_iff.1 h7).2, riseWindow_zero] at h3
    linarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- A surjective derivative stays so when a map with surjective derivative follows. -/
private theorem surjective_mfderiv_of_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : N → V} {x : N} {G : V → V} {G' : V →L[ℝ] V} (hG : HasFDerivAt G G' (f x))
    (hG' : Surjective G') (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f x) (hg : g =ᶠ[𝓝 x] G ∘ f)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) f x)) : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) g x) := by
  rw [hg.mfderiv_eq, (hG.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv]
  exact hG'.comp h

variable [T2Space N]

/-- **A part of a sheet**, closed off from the rest, is a sheet of its own.  It is minus one outside
a given neighbourhood, and minus the product of the two maps is one only on the rest. -/
theorem exists_sheet_eq_part (hφ : P.IsSheet φ) {C : Set N} (hC : C ⊆ P.sheet φ)
    (hCc : IsCompact C) (hrest : IsCompact (P.sheet φ \ C)) {O : Set N} (hO : IsOpen O)
    (hCO : C ⊆ O) :
    ∃ ψ : N → ℂ, P.IsSheet ψ ∧ P.sheet ψ = C ∧ (∀ x ∉ O, ψ x = -1) ∧
      ∀ x ∈ P.side, -(φ x * ψ x) = 1 → x ∈ P.sheet φ \ C := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hφc := hφ.contMDiff.continuous
  have him := Complex.continuous_im.comp hφc
  obtain ⟨V, hV, hCV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hCc
    (((isOpen_lt continuous_const (Complex.continuous_re.comp hφc)).inter
      hrest.isClosed.isOpen_compl).inter hO)
    fun x hx => ⟨⟨show 0 < (φ x).re by simp [(hC hx).2], fun h => h.2 hx⟩, hCO hx⟩
  -- off the part the map is not real on the frontier
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ x ∈ frontier V ∩ P.side, ε < |(φ x).im| := by
    have hne : ∀ x ∈ frontier V ∩ P.side, 0 < |(φ x).im| := fun x hx => abs_pos.2 fun h0 => by
      have hU := hVU (frontier_subset_closure hx.1)
      have hxS : x ∈ P.sheet φ := ⟨hx.2, hφ.eq_one_of_im_eq_zero hx.2 h0 hU.1.1.le⟩
      exact hx.1.2 (hV.interior_eq.symm ▸ hCV (by_contra fun h => hU.1.2 ⟨hxS, h⟩))
    rcases (frontier V ∩ P.side).eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := ((hVc.of_isClosed_subset isClosed_frontier
        frontier_subset_closure).inter_right P.isCompact_side.isClosed).exists_isMinOn hn
          him.abs.continuousOn
      exact ⟨|(φ x₀).im| / 2, half_pos (hne x₀ hx₀), fun x hx =>
        (half_lt_self (hne x₀ hx₀)).trans_le (hmin hx)⟩
  have hW : IsOpen {x | ε < |(φ x).im|} := isOpen_lt continuous_const him.abs
  obtain ⟨η, hη, hηL⟩ : ∃ η > 0, ∀ x ∈ frontier V, ¬ ε < |(φ x).im| → P.height x < -η := by
    have hL : IsCompact (frontier V \ {x | ε < |(φ x).im|}) :=
      (hVc.of_isClosed_subset isClosed_frontier frontier_subset_closure).diff hW
    rcases (frontier V \ {x | ε < |(φ x).im|}).eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, fun x hx h => absurd ⟨hx, h⟩ (he ▸ notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hL.exists_isMaxOn hn P.continuous_height.continuousOn
      have h0 : P.height x₀ < 0 := not_le.1 fun h => hx₀.2 (hεV x₀ ⟨hx₀.1, h⟩)
      exact ⟨-P.height x₀ / 2, by linarith, fun x hx h => by
        have : P.height x ≤ P.height x₀ := hmax ⟨hx, h⟩
        linarith⟩
  let T : N → Circle := fun x => Circle.exp (2 * π * (1 - riseWindow ε (φ x).im))
  let χ : N → ℝ := fun x => Real.smoothTransition (2 * (P.height x + η) / η)
  let ψ : N → ℂ := fun x => if x ∈ V then -1 + χ x * (1 - T x) else -1
  have hout : ∀ x ∉ V, ψ =ᶠ[𝓝 x] fun _ => -1 := fun x hx => by
    by_cases hxV : x ∈ closure V
    · by_cases hxW : ε < |(φ x).im|
      · filter_upwards [hW.mem_nhds hxW] with y hy
        have : T y = 1 := by
          rcases lt_abs.1 (show ε < |(φ y).im| from hy) with h | h
          · simp only [T, riseWindow_of_ge hε h.le, sub_self, mul_zero, Circle.exp_zero]
          · simp only [T, riseWindow_of_le hε (by linarith : (φ y).im ≤ -ε), sub_zero, mul_one,
              Circle.exp_two_pi]
        simp [ψ, this]
      · filter_upwards [(isOpen_lt P.continuous_height continuous_const).mem_nhds
          (hηL x ⟨hxV, fun h => hx (interior_subset h)⟩ hxW)] with y hy
        have hy : P.height y < -η := hy
        have : χ y = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
        simp [ψ, this]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxV] with y hy
      exact if_neg fun h => hy (subset_closure h)
  have hin : ∀ x ∈ V, ψ =ᶠ[𝓝 x] fun y => -1 + χ y * (1 - T y) := fun x hx => by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact if_pos hy
  have hside : ∀ x ∈ V, x ∈ P.side → ψ =ᶠ[𝓝 x] fun y => -(T y : ℂ) := fun x hx hxs => by
    filter_upwards [hin x hx, (isOpen_lt continuous_const P.continuous_height).mem_nhds
      (show -(η / 2) < P.height x from (neg_neg_of_pos (half_pos hη)).trans_le hxs)] with y hy hyη
    have hyη : -(η / 2) < P.height y := hyη
    have : χ y = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith))
    rw [hy, this]
    push_cast
    ring
  have hψs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := fun x => by
    by_cases hx : x ∈ V
    · have hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ := (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const η)).contMDiff.comp
          P.isCompactSide.contMDiff
      have hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (T x : ℂ) :=
        (show ContDiff ℝ ∞ fun t => ((Circle.exp (2 * π * (1 - riseWindow ε t)) : Circle) : ℂ) by
          simp only [Circle.coe_exp]
          exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.sub
            contDiff_riseWindow))).mul contDiff_const).cexp).contMDiff.comp hφ.contMDiff_im
      exact (((contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        (contDiff_const.sub contDiff_snd))).contMDiff (n := ∞)).comp (hχ.prodMk_space hT) x
        ).congr_of_eventuallyEq (hin x hx)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hout x hx)
  have hψ0 : ∀ x ∉ V, ψ x = -1 := fun x hx => if_neg hx
  have hone : ∀ x ∈ V, x ∈ P.side → (ψ x = 1 ↔ x ∈ C) := fun x hx hxs => by
    have hneg : -(T x : ℂ) = Circle.exp (π - 2 * π * riseWindow ε (φ x).im) := by
      rw [show π - 2 * π * riseWindow ε (φ x).im = 2 * π * (1 - riseWindow ε (φ x).im) + -π by ring,
        Circle.exp_add, Circle.coe_mul, Circle.coe_exp (-π), Complex.ofReal_neg, neg_mul,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num [T]
    have hU := hVU (subset_closure hx)
    rw [show ψ x = _ from (hside x hx hxs).self_of_nhds.trans hneg]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [Circle.coe_eq_one, Circle.exp_eq_one] at h
      obtain ⟨n, hn⟩ := h
      obtain ⟨h0, h1⟩ := riseWindow_mem_Icc (w := ε) (φ x).im
      have hlo : ((-1 : ℤ) : ℝ) < n := by push_cast; nlinarith [Real.pi_pos]
      have hhi : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
      have := Int.cast_lt.1 hlo
      have := Int.cast_lt.1 hhi
      obtain rfl : n = 0 := by omega
      rw [Int.cast_zero, zero_mul] at hn
      by_contra hxC
      exact hU.1.2 ⟨⟨hxs, hφ.eq_one_of_im_eq_zero hxs
        (eq_zero_of_riseWindow_eq_half hε (by nlinarith [Real.pi_pos])) hU.1.1.le⟩, hxC⟩
    · rw [(hC h).2, Complex.one_im, riseWindow_zero, show π - 2 * π * (1 / 2) = 0 by ring,
        Circle.exp_zero, Circle.coe_one]
  have hmem : ∀ x ∈ P.side, ψ x = 1 → x ∈ C := fun x hxs h =>
    (hone x (by_contra fun hx => by rw [hψ0 x hx] at h; norm_num at h) hxs).1 h
  -- near the part the imaginary part is a function of the given one
  let F : ℝ → ℝ := fun t => Real.sin (2 * π * riseWindow ε t)
  obtain ⟨c, hc, hF⟩ : ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt F c 0 := by
    have hd := ((contDiff_riseWindow (w := ε)).differentiable (by simp) 0).hasDerivAt
    refine ⟨_, ?_, (hd.const_mul (2 * π)).sin⟩
    rw [riseWindow_zero, show 2 * π * (1 / 2) = π by ring, Real.cos_pi, deriv_riseWindow, zero_div,
      zero_add]
    have := deriv_smoothTransition_pos (x := 1 / 2) (by norm_num) (by norm_num)
    have := Real.pi_pos
    exact (mul_neg_of_neg_of_pos (by norm_num) (by positivity)).ne
  have hev : ∀ x ∈ C, (fun y => (ψ y).im) =ᶠ[𝓝 x] F ∘ fun y => (φ y).im := fun x hx => by
    filter_upwards [hside x (hCV hx) (hC hx).1] with y hy
    rw [hy, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, mul_sub, mul_one,
      Real.sin_two_pi_sub, neg_neg, comp_apply]
  have hF' : ∀ x ∈ C, HasDerivAt F c (φ x).im := fun x hx => by
    rwa [(hC hx).2, Complex.one_im]
  have hcs : Surjective (ContinuousLinearMap.toSpanSingleton ℝ c) := fun t =>
    ⟨t / c, by simp [hc]⟩
  refine ⟨ψ, ⟨hψs, fun x hx => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx hs h => ?_,
    fun x hx h => ?_⟩, ?_, fun x hx => hψ0 x fun h => hx (hVU (subset_closure h)).2,
    fun x hx h => ?_⟩
  · by_cases hxV : x ∈ V
    · rw [(hside x hxV hx).self_of_nhds, norm_neg, Circle.norm_coe]
    · rw [hψ0 x hxV, norm_neg, norm_one]
  · have hx' := hmem x hx h
    rw [(hev x hx').mfderiv_eq, ((hF' x hx').hasFDerivAt.hasMFDerivAt.comp x
      (hφ.contMDiff_im.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    refine fun h0 => hφ.regular x hx (hC hx').2 (ContinuousLinearMap.ext fun v => ?_)
    have h1 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v) * c = 0 :=
      DFunLike.congr_fun h0 v
    exact (mul_eq_zero.1 h1).resolve_right hc
  · have hx' := hmem x hx.ge h
    exact surjective_mfderiv_of_comp (G := Prod.map id F)
      (HasFDerivAt.prodMap (P.height x, (φ x).im) (hasFDerivAt_id _) (hF' x hx').hasFDerivAt)
      (surjective_id.prodMap hcs)
      ((P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im).mdifferentiableAt (by simp))
      ((hev x hx').mono fun y hy => Prod.ext rfl hy) (hφ.transverse x hx (hC hx').2)
  · have hx' := hmem x hx.ge h
    exact surjective_mfderiv_of_comp (G := Prod.map id (Prod.map id F))
      (HasFDerivAt.prodMap (P.height x, P.sign x, (φ x).im) (hasFDerivAt_id _)
        (HasFDerivAt.prodMap (P.sign x, (φ x).im) (hasFDerivAt_id _) (hF' x hx').hasFDerivAt))
      (surjective_id.prodMap (surjective_id.prodMap hcs))
      ((P.isCompactSide.contMDiff.prodMk_space
        (P.contMDiff_sign.prodMk_space hφ.contMDiff_im)).mdifferentiableAt (by simp))
      ((hev x hx').mono fun y hy => Prod.ext rfl (Prod.ext rfl hy))
      (hφ.transverse_sutures x hx hs (hC hx').2)
  · exact hφ.ne_one_of_filled x hx (hC (hmem x (P.filled_subset hx).1.ge h)).2
  · ext x
    exact ⟨fun h => hmem x h.1 h.2, fun h => ⟨(hC h).1, (hone x (hCV h) (hC h).1).2 h⟩⟩
  · by_cases hxV : x ∈ V
    · rw [(hside x hxV hx).self_of_nhds, mul_neg, neg_neg] at h
      exact absurd h (mul_exp_ne_one hε (hφ.norm_eq_one x hx) (hVU (subset_closure hxV)).1.1)
    · rw [hψ0 x hxV, mul_neg, mul_one, neg_neg] at h
      exact ⟨⟨hx, h⟩, fun hC' => hxV (hCV hC')⟩

variable [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- **A sheet of a class that is not zero** has a component of such a class: the component is the
sheet of a map that is minus one outside a given neighbourhood of the sheet. -/
theorem exists_component_not_isNullSheet (hφ : P.IsSheet φ) (hne : ¬ IsNullSheet P φ) {O : Set N}
    (hO : IsOpen O) (hφO : P.sheet φ ⊆ O) :
    ∃ x ∈ P.sheet φ, ∃ ψ : N → ℂ, P.IsSheet ψ ∧
      P.sheet ψ = connectedComponentIn (P.sheet φ) x ∧ (∀ y ∉ O, ψ y = -1) ∧
        ¬ IsNullSheet P ψ := by
  classical
  by_contra! hno
  have := hφ.isTopologicalManifoldWithBoundary_sheet.1.locallyPathConnectedSpace
  let κ : Type := ↥(connectedComponentIn (P.sheet φ) '' P.sheet φ)
  have : Finite κ := finite_image_connectedComponentIn_of_locallyConnected hφ.isCompact_sheet
  have : Fintype κ := Fintype.ofFinite κ
  have hmem : ∀ C : κ, {x | x ∈ P.sheet φ ∧ connectedComponentIn (P.sheet φ) x = C} = C := by
    rintro ⟨_, x, hx, rfl⟩
    ext y
    exact ⟨fun h => h.2.le (mem_connectedComponentIn h.1), fun h =>
      ⟨connectedComponentIn_subset _ _ h, (connectedComponentIn_eq h).symm⟩⟩
  have hCc : ∀ C : κ, IsCompact (C : Set N) := fun C =>
    hmem C ▸ hφ.isCompact_setOf_component (· = (C : Set N))
  have hrest : ∀ C : κ, IsCompact (P.sheet φ \ (C : Set N)) := fun C => by
    convert hφ.isCompact_setOf_component (· ≠ (C : Set N)) using 1
    conv_lhs => rw [← hmem C]
    ext y
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩
  have hsub : ∀ C : κ, (C : Set N) ⊆ P.sheet φ := fun C => hmem C ▸ fun _ h => h.1
  have hdisj : Pairwise fun C C' : κ => Disjoint (𝓝ˢ (C : Set N)) (𝓝ˢ (C' : Set N)) :=
    fun C C' h => (SeparatedNhds.of_isCompact_isCompact (hCc C) (hCc C')
      (disjoint_left.2 fun y hy hy' => h (Subtype.ext (by
        rw [← hmem C] at hy
        rw [← hmem C'] at hy'
        exact hy.2.symm.trans hy'.2)))).disjoint_nhdsSet
  obtain ⟨U, hU, hUd⟩ := hdisj.exists_mem_filter_of_disjoint
  choose ψ hψ hsheet hψO hprod using fun C : κ => exists_sheet_eq_part hφ (hsub C) (hCc C)
    (hrest C) (hO.inter isOpen_interior)
    (subset_inter ((hsub C).trans hφO) (subset_interior_iff_mem_nhdsSet.2 (hU C)))
  have hnull : ∀ C, IsNullSheet P (ψ C) := fun C => by
    obtain ⟨x, hx, hxC⟩ := C.2
    exact hno x hx (ψ C) (hψ C) ((hsheet C).trans hxC.symm) fun y hy => hψO C y fun h => hy h.1
  choose θ hθ hθψ using hnull
  -- the product with the turns is never one
  let F : N → ℂ := fun x => φ x * ∏ C, -ψ C x
  have hF1 : ∀ x ∈ P.side, F x ≠ 1 := fun x hx h => by
    have hS : ∀ hxS : x ∈ P.sheet φ, x ∈ O ∩ interior (U ⟨_, x, hxS, rfl⟩) := fun hxS =>
      ⟨hφO hxS, subset_interior_iff_mem_nhdsSet.2 (hU _) (mem_connectedComponentIn hxS)⟩
    by_cases hex : ∃ C, x ∈ O ∩ interior (U C)
    · obtain ⟨C, hC⟩ := hex
      have h1 : F x = -(φ x * ψ C x) := by
        rw [← mul_neg]
        refine congrArg (φ x * ·) (Finset.prod_eq_single C (fun C' _ hne => ?_) (by simp))
        rw [hψO C' x fun h' => disjoint_left.1 (hUd hne) (interior_subset h'.2)
          (interior_subset hC.2), neg_neg]
      obtain ⟨hxS, hxC⟩ := hprod C x hx (h1.symm.trans h)
      refine disjoint_left.1 (hUd (i := ⟨_, x, hxS, rfl⟩) (j := C) fun he => hxC ?_)
        (interior_subset (hS hxS).2) (interior_subset hC.2)
      exact he ▸ mem_connectedComponentIn hxS
    · push Not at hex
      have h1 : F x = φ x := (congrArg (φ x * ·) (Finset.prod_eq_one fun C _ => by
        rw [hψO C x (hex C), neg_neg])).trans (mul_one _)
      exact hex _ (hS ⟨hx, h1.symm.trans h⟩)
  have hFn : ∀ x ∈ P.side, ‖F x‖ = 1 := fun x hx => by
    simp only [F, norm_mul, norm_prod, norm_neg, hφ.norm_eq_one x hx, (hψ _).norm_eq_one x hx,
      Finset.prod_const_one, mul_one]
  have hFc : Continuous F := hφ.contMDiff.continuous.mul
    (continuous_finsetProd _ fun C _ => (hψ C).contMDiff.continuous.neg)
  refine hne ⟨fun x => Complex.arg (-F x) + π - ∑ C, (θ C x + π), ?_, fun x hx => ?_⟩
  · refine (ContinuousOn.add (fun x hx => (ContinuousAt.comp (Complex.continuousAt_arg ?_)
      hFc.neg.continuousAt).continuousWithinAt) continuousOn_const).sub
        (continuousOn_finsetSum _ fun C _ => (hθ C).add continuousOn_const)
    rw [Complex.mem_slitPlane_iff]
    by_contra! hc
    have h2 := Complex.normSq_eq_norm_sq (F x)
    rw [hFn x hx, Complex.normSq_apply] at h2
    have h3 : 0 ≤ (F x).re := by simpa using hc.1
    have h4 : (F x).im = 0 := by simpa using hc.2
    exact hF1 x hx (Complex.ext (by rw [Complex.one_re]; nlinarith) h4)
  · have h1 := Complex.norm_mul_exp_arg_mul_I (-F x)
    rw [norm_neg, hFn x hx, Complex.ofReal_one, one_mul] at h1
    have h2 : ∏ C, -ψ C x ≠ 0 := Finset.prod_ne_zero_iff.2 fun C _ h => by
      have := (hψ C).norm_eq_one x hx
      rw [neg_eq_zero.1 h, norm_zero] at this
      exact zero_ne_one this
    push_cast
    rw [sub_mul, Complex.exp_sub, add_mul, Complex.exp_add, h1, Complex.exp_pi_mul_I,
      Finset.sum_mul, Complex.exp_sum, Finset.prod_congr rfl fun C _ => by
        rw [add_mul, Complex.exp_add, hθψ C x hx, Complex.exp_pi_mul_I, mul_neg_one],
      mul_neg_one, neg_neg, mul_div_cancel_right₀ _ h2]

end FurtherTheorems.ZeroSurgery

end
