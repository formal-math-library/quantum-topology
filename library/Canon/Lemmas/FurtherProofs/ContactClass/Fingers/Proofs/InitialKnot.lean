/-
A closed curve near a page of an open book is isotopic to a knot that is threaded through it.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.BentField
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Displacement
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.FeetExist
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.FingeredKnot
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.NodesExist
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.ParkedImmersed
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.ParkedInjective
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.ParkedStart
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Proofs.Threading
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.RootOff

/-!
# The initial state

A leg system is parked, and then the binding is displaced, so that the fingers reach over it.  The
result is a knot that is threaded through the open book.  A null push of the curve goes along.

## Main results

* `FurtherProofs.ContactClass.IsLegSystem.exists_isThreadedKnot`: the threaded knot.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {q : ℝ → M} {t Θ W : ℝ → ℝ}
  {N m : ℕ} {l : ℕ → ℝ} {b ρ : ℤ → ℝ} {δ r c s₀ K Ξ : ℝ} {O : Set ℝ}

/-- Every parameter is equivalent to one in the period. -/
theorem exists_mem_Ico_add (u : ℝ) :
    ∃ x ∈ Ico 0 (2 * Real.pi), ∃ k : ℤ, u = x + k * (2 * Real.pi) := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos u 0
  rw [zero_add, zsmul_eq_mul] at hk
  exact ⟨_, hk, k, by ring⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Near the levels the slope of the height is bounded below. -/
theorem IsLegSystem.exists_one_lt (hL : IsLegSystem π T V Φ q t N l δ r s₀ O) :
    ∃ Ξ : ℝ, ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → 1 < Ξ * deriv t u ^ 2 := by
  have hcl : IsClosed (⋃ i ∈ Iic N, {u | |t u - l i| ≤ δ}) :=
    (finite_Iic N).isClosed_biUnion fun i _ =>
      isClosed_le (hL.contDiff_height.continuous.sub continuous_const).abs continuous_const
  have hd : Continuous (deriv t) := (contDiff_infty_iff_deriv.1 hL.contDiff_height).2.continuous
  obtain ⟨a, ha, hat⟩ : ∃ a > 0, ∀ u ∈ Icc 0 (2 * Real.pi) ∩ ⋃ i ∈ Iic N, {u | |t u - l i| ≤ δ},
      a ≤ deriv t u ^ 2 := by
    rcases (Icc 0 (2 * Real.pi) ∩
      ⋃ i ∈ Iic N, {u | |t u - l i| ≤ δ}).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun u hu => (notMem_empty u (h ▸ hu)).elim⟩
    · obtain ⟨x, hx, hmin⟩ := (isCompact_Icc.inter_right hcl).exists_isMinOn h
        (hd.pow 2).continuousOn
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx.2
      exact ⟨_, (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 (hL.deriv_ne_zero i hi x hxi)), hmin⟩
  refine ⟨2 / a, fun i hi u hu => ?_⟩
  obtain ⟨x, hx, k, rfl⟩ := exists_mem_Ico_add u
  have ht : Periodic t (2 * Real.pi) := hL.height_add
  have hdt : Periodic (deriv t) (2 * Real.pi) := fun u =>
    (deriv_comp_add_const t (2 * Real.pi) u).symm.trans
      (congrArg (deriv · u) (funext fun u => hL.height_add u))
  rw [ht.int_mul k] at hu
  rw [hdt.int_mul k]
  have h1 := hat x ⟨Ico_subset_Icc_self hx, mem_iUnion₂.2 ⟨i, hi, hu⟩⟩
  rw [div_mul_eq_mul_div, one_lt_div ha]
  linarith

/-- **Null pushes go along** when the fingers are parked. -/
theorem hasNullPush_parkedCurve [T2Space M] [CompactSpace M] (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hL : IsLegSystem π T V Φ q t N l δ r s₀ ∅)
    (ht : ∀ u, |t u| < 1 / 4) (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ W)
    (hslab : ∀ u u' x x', IsNear b ρ u x → IsNear b ρ u' x' → ∀ θ ∈ Icc (0 : ℝ) 1,
      (1 - θ) * t u + θ * Θ u = (1 - θ) * t u' + θ * Θ u' →
        ∃ i < N, t x ∈ Icc (l i - δ) (l (i + 1) + δ) ∧ t x' ∈ Icc (l i - δ) (l (i + 1) + δ))
    (hK : 0 < K) (hΞ : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → 1 < Ξ * deriv t u ^ 2)
    (h0 : HasNullPush fun p : ℝ × ℝ => H (t p.1 + p.2) (q p.1)) :
    HasNullPush (parkedCurve H Φ q t Θ W b ρ K Ξ 1) := by
  refine HasNullPush.of_isotopy (A := parkedCurve H Φ q t Θ W b ρ K Ξ)
    (contMDiff_parkedCurve h hΦ hL.contMDiff hL.contDiff_height hN)
    (fun a u s => parkedCurve_add hL.periodic hL.height_add hN a u s)
    (fun a ha u v huv => (eq_of_parkedCurve_eq h hΦ hL ht hN hslab hK ha huv).resolve_right
      fun h => h.1)
    (fun a ha u => injective_mfderiv_parkedCurve h hΦ hL hN hK hΞ ha (notMem_empty u))
    (hasNullPush_parkedCurve_zero h hΦ hL (fun u v huv => ?_) hN hΞ h0)
  refine (eq_of_parkedCurve_eq (Ξ := Ξ) h hΦ hL ht hN hslab hK (a := 0) (by simp)
    ?_).resolve_right fun h => h.1
  simpa [parkedCurve, parkedPlace, legMap, hΦ.zero] using huv

omit [IsManifold (𝓡 3) ∞ M] in
/-- Thin tubes about a compact part of a link avoid a closed set. -/
theorem exists_pos_forall_notMem [T2Space M] (T : Knot.Tube L) {A C : Set M} (hA : IsClosed A)
    (hC : IsCompact C) (hCA : Disjoint C A) :
    ∃ η > 0, ∀ i x w, T i (x, 0) ∈ C → ‖w‖ < η → T i (x, w) ∉ A := by
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ i, ∀ x ∈ Icc 0 (2 * Real.pi) ∩ {x | T i (x, 0) ∈ C},
      T i (x, w) ∉ A := by
    refine eventually_all.2 fun i => ?_
    have hcl : IsClosed {x : ℝ | T i (x, 0) ∈ C} :=
      hC.isClosed.preimage ((T.continuous i).comp (continuous_id.prodMk continuous_const))
    refine (isCompact_Icc.inter_right hcl).eventually_forall_of_forall_eventually fun x hx => ?_
    have h2 : Continuous fun p : ℂ × ℝ => T i (p.2, p.1) :=
      (T.continuous i).comp (continuous_snd.prodMk continuous_fst)
    exact (h2.continuousAt (x := (0, x))).eventually
      (hA.isOpen_compl.mem_nhds (disjoint_left.1 hCA (show T i (x, 0) ∈ C from hx.2)))
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨η, hη, fun i x w hx hw => ?_⟩
  obtain ⟨y, hy, k, rfl⟩ := exists_mem_Ico_add x
  have h3 : ∀ w : ℂ, T i (y + k * (2 * Real.pi), w) = T i (y, w) := fun w =>
    T.apply_eq_iff.2 ⟨rfl, rfl, k, by ring⟩
  rw [h3] at hx ⊢
  exact h2 (by rwa [dist_zero_right]) i y ⟨Ico_subset_Icc_self hy, hx⟩

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace Space3 M] in
/-- Bumps about the binding that are small against the slopes of given phases. -/
theorem exists_bump {ψ : Fin n → ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hψ' : ∀ i e, ψ i (e + 2 * Real.pi) = ψ i e) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ w, 0 ≤ χ w) ∧ (∀ w, ‖w‖ < ε → 0 < χ w) ∧
      (∀ w, ε ≤ ‖w‖ → χ w = 0) ∧ ∀ w i e, χ w * deriv (ψ i) e < 1 := by
  have h1 : ∀ i, ∃ C, ∀ e, deriv (ψ i) e ≤ C := fun i => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := 2 * Real.pi)).bddAbove_image
      (contDiff_infty_iff_deriv.1 (hψ i)).2.continuous.continuousOn
    refine ⟨C, fun e => ?_⟩
    obtain ⟨x, hx, k, rfl⟩ := exists_mem_Ico_add e
    have h2 : Periodic (deriv (ψ i)) (2 * Real.pi) := fun u =>
      (deriv_comp_add_const (ψ i) (2 * Real.pi) u).symm.trans
        (congrArg (deriv · u) (funext fun u => hψ' i u))
    rw [h2.int_mul k]
    exact hC (mem_image_of_mem _ (Ico_subset_Icc_self hx))
  choose C hC using h1
  obtain ⟨D, hD⟩ := (finite_range C).bddAbove
  have hD' : ∀ i e, deriv (ψ i) e ≤ max D 0 := fun i e =>
    (hC i e).trans ((hD (mem_range_self i)).trans (le_max_left _ _))
  have hD0 : 0 < max D 0 + 1 := by positivity
  refine ⟨fun w => (max D 0 + 1)⁻¹ * Real.smoothTransition (ε ^ 2 - ‖w‖ ^ 2),
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_norm_sq ℝ))), fun w => ?_, fun w hw => ?_, fun w hw => ?_,
    fun w i e => ?_⟩
  · exact mul_nonneg (inv_nonneg.2 hD0.le) (Real.smoothTransition.nonneg _)
  · exact mul_pos (inv_pos.2 hD0) (Real.smoothTransition.pos_of_pos
      (sub_pos.2 (pow_lt_pow_left₀ hw (norm_nonneg w) two_ne_zero)))
  · exact mul_eq_zero_of_right _
      (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hε.le hw 2)))
  · have h2 := Real.smoothTransition.nonneg (ε ^ 2 - ‖w‖ ^ 2)
    have h3 := Real.smoothTransition.le_one (ε ^ 2 - ‖w‖ ^ 2)
    rw [mul_assoc, inv_mul_lt_iff₀ hD0, mul_one]
    have h4 := mul_le_mul_of_nonneg_left (hD' i e) h2
    have h5 := mul_le_of_le_one_left (le_max_right D 0) h3
    linarith

/-- **The threaded knot.**  A closed curve near a page that is a leg system for some levels and has
a null push along the page turn is isotopic to a knot that is threaded through the open book and has
a forward null field.  The knot avoids a given closed part of the page that meets the binding in
finitely many points. -/
theorem IsLegSystem.exists_isThreadedKnot [T2Space M] [CompactSpace M]
    (hL : IsLegSystem π T V Φ q t N l δ r s₀ ∅) (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hδ : 0 < δ) (ht : ∀ u, |t u| < 1 / 4)
    (h0 : ∃ i ≤ N, ∃ u, t u = l i) (hpush : HasNullPush fun p : ℝ × ℝ => H (t p.1 + p.2) (q p.1))
    {A : Set M} (hA : IsClosed A) (hAπ : ∀ x ∈ A, x ∉ (⋃ i, range (L i)) → π x = -1)
    (hAL : (A ∩ ⋃ i, range (L i)).Finite) :
    ∃ (Γ : Knot.Link (𝓡 3) M 1) (a b : ℝ) (ϕ : M → ℝ) (Z : Finset ℤ) (g : ℤ → ℝ → M) (τ : ℤ → ℝ),
      Disjoint (range (Γ 0)) A ∧ (∃ v, IsTurningField (⋃ i, range (L i)) π v ∧
        IsThreadedKnot (⋃ i, range (L i)) π v Γ a b ϕ Z g τ) ∧ (∀ k ∈ Z, τ k ≠ 0) ∧
      ∃ X, IsForward o (⋃ i, range (L i)) π (range (Γ 0)) ϕ X ∧ IsNullField Γ X := by
  -- the nodes and the feet
  obtain ⟨m, b, ρ, Θ, W, hN, hroot, hslab, hfeet, hzoneA, hrootA⟩ := exists_isNodes
    hL.contDiff_height
    hL.height_add hδ hL.lt hL.height_mem hL.deriv_ne_zero h0 (f := legFoot T Φ q s₀)
    (fun i hi u hu => hL.continuousAt_legFoot hΦ hi hu)
    (fun u => congrArg (fun x => T.fibrePush (fun _ _ _ => 0) (Φ s₀ x)) (hL.periodic u))
    (fun i hi u u' hu hu' => hL.eq_of_legFoot_eq hΦ hi hu hu') hAL
  obtain ⟨ι, E, R, ψ, hF⟩ := exists_isFeet hL hδ hN fun k k' u u' hu hu' i e w w' h1 h2 =>
    hfeet k k' u u' hu hu' (by rw [legFoot_eq h1, legFoot_eq h2])
  obtain ⟨Ξ, hΞ⟩ := hL.exists_one_lt
  have hfootL : ∀ {u}, (∃ i ≤ N, |t u - l i| ≤ δ) →
      legFoot T Φ q s₀ u ∈ ⋃ i, range (L i) := fun {u} ⟨i, hi, hu⟩ => by
    obtain ⟨k, x, R, -, -, h1⟩ := hL.exists_eq hi hu
    rw [legFoot_eq h1, T.core k x]
    exact mem_iUnion.2 ⟨k, mem_range_self x⟩
  -- the root will be near its feet
  obtain ⟨η, hη, hηA⟩ : ∃ η > 0, ∀ i x w, T i (x, 0) ∈
      legFoot T Φ q s₀ '' Icc (b 0 - 5 * ρ 0) (b 1 + 5 * ρ 1) → ‖w‖ < η → T i (x, w) ∉ A := by
    refine exists_pos_forall_notMem T hA (isCompact_Icc.image_of_continuousOn fun u hu => ?_) ?_
    · obtain ⟨i, hi, hu⟩ := (hroot.depth_root u hu).1
      exact (hL.continuousAt_legFoot hΦ hi hu).continuousWithinAt
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ hA
      exact hrootA u hu ⟨hA, hfootL (hroot.depth_root u hu).1⟩
  obtain ⟨K, hK0, hKs, hK2, hK3, hK4⟩ : ∃ K > 0, s₀ < K ∧
      r * Real.exp (s₀ - 15 * K) < Real.exp (-(10 * K)) ∧
      16 * Real.exp (-(10 * K)) < r * Real.exp (-(8 * K)) ∧
      Real.exp (s₀ - K) * r + Real.exp (-(10 * K)) < η := by
    have h1 : Tendsto (fun K => Real.exp (s₀ - K) * r + Real.exp (-(10 * K))) atTop (𝓝 0) := by
      have h2 := (Real.tendsto_exp_comp_nhds_zero.2
        (tendsto_atBot_add_const_left atTop s₀ tendsto_neg_atTop_atBot)).mul_const r
      have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (show (0 : ℝ) < 10 by norm_num))
      simpa [sub_eq_add_neg] using h2.add h3
    have h2 := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (zero_lt_two' ℝ))
    obtain ⟨K, h3, h4, h5, h6⟩ := ((h1.eventually_lt_const hη).and ((h2.eventually_gt_atTop
      (16 / r)).and ((eventually_gt_atTop 0).and (eventually_gt_atTop s₀)))).exists
    have hr := hΦ.radius_pos
    refine ⟨K, h5, h6, ?_, ?_, h3⟩
    · exact (mul_le_of_le_one_left (Real.exp_pos _).le hΦ.radius_le).trans_lt
        (Real.exp_lt_exp.2 (by linarith))
    · rw [comp_apply, id, div_lt_iff₀' hr] at h4
      rw [show -(8 * K) = 2 * K + -(10 * K) by ring, Real.exp_add, ← mul_assoc]
      exact mul_lt_mul_of_pos_right h4 (Real.exp_pos _)
  have hK1 : s₀ < 7 * K := by linarith
  set ε := Real.exp (-(10 * K)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  -- the displacement of the binding
  obtain ⟨f, β, hf⟩ : ∃ f β, IsDisplacement T ψ ε β f := by
    obtain ⟨f, β, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_tube_displacement T
      (D := fun i e => ε * Complex.exp (ψ i e * Complex.I)) (fun i => contDiff_const.mul
        (((Complex.ofRealCLM.contDiff.comp (hF.contDiff_phase i)).mul contDiff_const).cexp))
      (fun i e => by rw [hF.phase_add]) hε0 fun i e => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hε0.le]
    exact ⟨f, β, hε0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  -- the knot
  have hps : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (parkedCurve H Φ q t Θ W b ρ K Ξ 1) :=
    (contMDiff_parkedCurve h hΦ hL.contMDiff hL.contDiff_height hN).comp
      (contDiff_const.prodMk contDiff_id).contMDiff
  have himm := fun u => injective_mfderiv_parkedCurve h hΦ hL hN hK0 hΞ (a := 1) (by simp)
    (notMem_empty u)
  let Γ : Knot.Link (𝓡 3) M 1 :=
    { toFun := fun _ u => f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0))
      contMDiff' := fun _ => hf.contMDiff.comp
        (hps.comp (contDiff_id.prodMk contDiff_const).contMDiff)
      periodic' := fun _ u => congrArg f (parkedCurve_add hL.periodic hL.height_add hN 1 u 0)
      mfderiv_ne_zero' := fun _ u h1 => by
        have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (u, (0 : ℝ))) u
            (ContinuousLinearMap.inl ℝ ℝ ℝ) := (hasFDerivAt_prodMk_left u (0 : ℝ)).hasMFDerivAt
        have h3 := ((hf.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp (u, (0 : ℝ))
          (hps.mdifferentiableAt (by simp)).hasMFDerivAt).comp u h2
        have h4 := congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) (h3.mfderiv.symm.trans h1)
        have h5 := himm u (hf.injective_mfderiv _ (h4.trans (map_zero _).symm) |>.trans
          (map_zero _).symm)
        exact one_ne_zero (congrArg Prod.fst h5)
      injective' := fun i k u v h1 => ⟨Subsingleton.elim i k,
        (eq_of_parkedCurve_eq h hΦ hL ht hN hslab hK0 (by simp) (hf.injective h1)).resolve_right
          fun h => h.1⟩ }
  obtain ⟨x, y, hfin, hxy⟩ := exists_isFingered h hΦ hL hN hF hf hK0 hK1 hK2 hK3 (Γ := Γ 0)
    fun _ => rfl
  obtain ⟨v, hv, hvH, hvT, hbent⟩ := exists_bentField h
  have hτ : ∀ k ∈ Ioo (0 : ℤ) m, Θ (b k + ρ k) ≠ 0 := fun k hk h1 =>
    (Int.le_of_dvd hk.1 (hroot.dvd_of_phase_eq k h1)).not_gt hk.2
  obtain ⟨ϕ, hthr, hfor⟩ := hfin.exists_isThreadedKnot h.isOpenBook h.preservesOrientation
    h.angle_tube hv hvT hroot.phase_root hτ
  -- the points of the knot near the binding
  have hnear : ∀ u, (∃ i ≤ N, |t (fingerFold b ρ u) - l i| ≤ δ) →
      s₀ ≤ K * (W u + fingerRise b ρ u) → ∃ i y w, Γ 0 u = T i (y, w) ∧
        T i (y, 0) = legFoot T Φ q s₀ (fingerFold b ρ u) ∧
          ‖w‖ ≤ Real.exp (s₀ - K * (W u + fingerRise b ρ u)) * r + ε := fun u ⟨a, ha, hu⟩ hs => by
    obtain ⟨i, y, R, hR, hRr, h1⟩ := hL.exists_eq ha hu
    obtain ⟨w, hw, hw'⟩ := hΦ.exists_displaced_eq h hf hR hRr h1 (g := Θ u) hs
    refine ⟨i, y, w, hw ▸ ?_, (legFoot_eq h1).symm, hw'⟩
    simp [Γ, parkedCurve, parkedPlace, legMap]
  -- the knot meets the binding in feet at the nodes
  have hend : ∀ k u, |u - b k| ≤ 3 * ρ k → Γ 0 u ∈ (⋃ i, range (L i)) → Γ 0 u ∉ A :=
    fun k u hu hΓ hA => by
    have h1 := hN.radius_pos k
    have h2 := hN.abs_fold_sub_le hu
    obtain ⟨i, y, w, h3, h4, -⟩ := hnear u (hN.mem k _ (by linarith))
      (by nlinarith [hN.le_depth_add_rise hu])
    obtain ⟨a, z, ha⟩ := mem_iUnion.1 hΓ
    rw [← T.core, h3] at ha
    have h5 := (T.injective ha).2.1
    rw [h3, ← h5, h4] at hA
    exact hzoneA k _ (by linarith) ⟨hA, hfootL (hN.mem k _ (by linarith))⟩
  have hpi := Real.pi_gt_three
  refine ⟨Γ, _, _, ϕ, _, _, _, disjoint_left.2 ?_, ⟨v, hv, hthr⟩,
    fun k hk => hτ k (Finset.mem_Ioo.1 hk), ?_⟩
  · rintro z hz hzA
    rcases hthr.isThreaded.cover z hz with ⟨u, hu, rfl⟩ | hz | ⟨k, hk, s, hs, rfl⟩
    · have h1 : u ∈ Icc (b 0 - 5 * ρ 0) (b (0 + 1) + 5 * ρ (0 + 1)) :=
        ⟨by linarith [hu.1, (hxy 0).2.1, hN.radius_pos 0],
          by rw [zero_add]; linarith [hu.2, (hxy 1).1.2, hN.radius_pos 1]⟩
      have h2 := hN.fold_mem h1
      rw [zero_add] at h1 h2
      have h3 : 1 ≤ W u + fingerRise b ρ u := by
        rw [(hroot.depth_root u h1).2]
        exact le_add_of_nonneg_right (riseProfile_nonneg _)
      have h4 : K ≤ K * (W u + fingerRise b ρ u) := le_mul_of_one_le_right hK0.le h3
      obtain ⟨i, a, w, h5, h6, hw⟩ := hnear u (hroot.depth_root _ h2).1 (hKs.le.trans h4)
      rw [h5] at hzA
      refine hηA i a w (h6 ▸ mem_image_of_mem _ h2) (hw.trans_lt (lt_of_le_of_lt ?_ hK4)) hzA
      have := hΦ.radius_pos.le
      gcongr
    · refine exp_mul_I_ne_neg (a := ϕ z) (b := 0) ?_ ?_
      · rw [sub_zero]
        linarith [hthr.isThreaded.abs_phase_lt z hz.1]
      · rw [← hz.2.2, hAπ z hzA hz.2.1]
        simp
    · have h1 := hthr.isThreaded.isChord k hk
      beta_reduce at hzA
      rcases hs.1.eq_or_lt with rfl | h2
      · have h3 := h1.apply_zero_mem
        rw [zero_mul, add_zero] at h3 hzA
        exact hend k _ (abs_le.2 ⟨by linarith [(hxy k).2.1, hN.radius_pos k],
          by linarith [(hxy k).2.2]⟩) h3 hzA
      rcases hs.2.eq_or_lt with rfl | h3
      · have h3 := h1.apply_one_mem
        rw [one_mul, add_sub_cancel] at h3 hzA
        exact hend (k + 1) _ (abs_le.2 ⟨by linarith [(hxy (k + 1)).1.1],
          by linarith [(hxy (k + 1)).1.2, hN.radius_pos (k + 1)]⟩) h3 hzA
      · obtain ⟨h4, h5⟩ := h1.page s ⟨h2, h3⟩
        refine hτ k (Finset.mem_Ioo.1 hk) (eq_of_exp_mul_I_eq (b := 0) ?_ ?_)
        · rw [sub_zero]
          linarith [hN.abs_phase_lt (b k + ρ k)]
        · rw [← neg_inj, ← h5, hAπ _ hzA h4]
          simp
  · obtain ⟨χ, hχ, hχ0, hχε, hχε', hχψ⟩ := exists_bump hF.contDiff_phase hF.phase_add hε0
    have hε2 := hfin.radius_le
    obtain ⟨X, hX, hXT, hXv⟩ := hbent χ hχ fun w hw => hχε' w (by linarith)
    exact ⟨X, hfor hX hXT hXv (hχε 0 (by simpa using hε0)) hχψ,
      isNullField_displaced h hΦ hL hN hF hf hK0 hK1 hK2 hK3 hΞ himm
        (hasNullPush_parkedCurve h hΦ hL ht hN hslab hK0 hΞ hpush) (fun _ => rfl) hvH hX hXT hXv
        hχ0 hχε hχε' hχψ⟩

end FurtherProofs.ContactClass
