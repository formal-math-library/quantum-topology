/-
Morse functions which are affine in the cut near the frontier of a splitting set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Restrict
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SplittingCriterion
import Canon.Other.Proofs.Lemmas.Manifold.LocalExtremum

/-!
# Splitting sets with a prescribed function near the frontier

If a smooth function `k` has the splitting set of a Morse function as its negative part and is
regular where it vanishes, then for every large constant `d` the set is also the splitting set of
a Morse function which is `k + d` near the zeros of `k` and the given one near any prescribed
compact part of the set.

## Main results

* `HandleCalculus.mem_closure_setOf_neg`: a regular zero is in the closure of the negative part;
* `HandleCalculus.exists_isSplittingSet_eq_add`: the normalised function.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {f k : M → ℝ} {U : Set M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A regular zero is in the closure of the negative part. -/
theorem mem_closure_setOf_neg {x : M} (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x) (hx : k x = 0)
    (hreg : ¬IsCriticalPoint (𝓡 3) k x) : x ∈ closure {y | k y < 0} := by
  by_contra hn
  refine hreg ⟨hk, IsLocalMin.mfderiv_eq_zero (f := k) ?_⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
  rw [hx]
  exact not_lt.1 fun hlt => hy (subset_closure hlt)

variable [T2Space M] [CompactSpace M]

/-- At a zero of a regular function whose negative part is a splitting set the field of the
splitting does not decrease it. -/
theorem differential_nonneg_of_isSplitting {X : M → E3} {h : M → ℝ} (hs : IsSplitting f X h)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hneg : {x | k x < 0} = {x | h x < 0}) {x : M}
    (hx : k x = 0) (hreg : ¬IsCriticalPoint (𝓡 3) k x) :
    h x = 0 ∧ 0 ≤ differential (𝓡 3) 𝓘(ℝ, ℝ) k x (X x) := by
  have hh : h x = 0 := by
    refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
    · exact closure_lt_subset_le hs.cut.contMDiff.continuous continuous_const
        (hneg ▸ mem_closure_setOf_neg (hk.mdifferentiableAt (by simp)) hx hreg)
    · exact (hneg.superset hlt : k x < 0).ne hx
  refine ⟨hh, ?_⟩
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hs.pseudoGradient.contMDiff_field
  have hd := hφ.hasDerivAt_comp (hk.mdifferentiable (by simp)) x 0
  rw [hφ.map_zero] at hd
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (s := Ioi (0 : ℝ)) 0 fun v hv => ne_of_gt hv)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
  have hpos := hs.cut.pos_of_lt hφ (s := 0) (x := x) (by rw [hφ.map_zero, hh]) ht
  have hge : 0 ≤ k (φ t x) := not_lt.1 fun hlt => (hneg.subset hlt : h _ < 0).not_gt hpos
  rw [slope_def_field, hφ.map_zero, hx, sub_zero, sub_zero]
  exact div_nonneg hge ht.le

/-- The splitting set is, for every large `d`, that of a Morse function which is `k + d` near
the zeros of `k` and the given function near a compact part of the set. -/
theorem exists_isSplittingSet_eq_add (hf : IsMorseFunction (𝓡 3) f) (hU : IsSplittingSet f U)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hneg : {x | k x < 0} = U)
    (hreg : ∀ x, k x = 0 → ¬IsCriticalPoint (𝓡 3) k x) {D : Set M} (hD : IsClosed D)
    (hDU : D ⊆ U) :
    ∃ d₀ : ℝ, ∀ d, d₀ ≤ d → ∃ f', IsMorseFunction (𝓡 3) f' ∧ IsSplittingSet f' U ∧
      (∀ x ∈ D, f' =ᶠ[𝓝 x] f) ∧ ∀ x, k x = 0 → f' =ᶠ[𝓝 x] fun y => k y + d := by
  obtain ⟨X, h, hs, rfl⟩ := hU
  have hX := hs.pseudoGradient
  -- a field along which both functions increase at the zeros
  set t : (x : M) → Set (TangentSpace (𝓡 3) x) := fun x =>
    {v | k x = 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x v}
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab hx => by
    refine lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (hu hx) (hv hx) ha hb hab) ?_
    exact ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).symm
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := ⊤)
    (TangentSpace (𝓡 3) : M → Type _) t ht fun x₀ => by
    by_cases hx : k x₀ = 0
    · obtain ⟨W, hW, V, hV, hVp⟩ := exists_local_field_pos hk (hreg x₀ hx)
      exact ⟨W, hW, V, hV, fun y hy _ => hVp y hy⟩
    · obtain ⟨V, hV, -⟩ := exists_chartField (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) x₀)
        (v := fun _ => (0 : E3)) contDiff_const
      exact ⟨_, inter_mem ((chartAt E3 x₀).open_source.mem_nhds (mem_chart_source _ x₀))
        ((isClosed_eq hk.continuous continuous_const).isOpen_compl.mem_nhds hx), V,
        hV.mono inter_subset_left, fun y hy hy0 => absurd hy0 hy.2⟩
  set fX := fun x => differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x)
  set fV := fun x => differential (𝓡 3) 𝓘(ℝ, ℝ) f x (V x)
  set kX := fun x => differential (𝓡 3) 𝓘(ℝ, ℝ) k x (X x)
  set kV := fun x => differential (𝓡 3) 𝓘(ℝ, ℝ) k x (V x)
  have cfX : Continuous fX := continuous_differential_apply hX.contMDiff_field hf.1
  have cfV : Continuous fV := continuous_differential_apply V.contMDiff hf.1
  have ckX : Continuous kX := continuous_differential_apply hX.contMDiff_field hk
  have ckV : Continuous kV := continuous_differential_apply V.contMDiff hk
  have hZ : IsCompact {x | k x = 0} := (isClosed_eq hk.continuous continuous_const).isCompact
  obtain ⟨ε, hε, hεp⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ {x | k x = 0}, 0 < fX x + ε * fV x := by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ {x | k x = 0}, 0 < fX x + ε * fV x := by
      refine hZ.eventually_forall_of_forall_eventually fun x hx => ?_
      refine (Continuous.tendsto' (f := fun z : ℝ × M => fX z.2 + z.1 * fV z.2) (by fun_prop)
        ((0 : ℝ), x) (fX x) (by simp)).eventually (eventually_gt_nhds ?_)
      exact hX.pos x fun hc => hs.cut.ne_zero_of_field_eq_zero (hX.eq_zero x hc)
        (differential_nonneg_of_isSplitting hs hk hneg hx (hreg x hx)).1
    obtain ⟨ε, he, hε⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      self_mem_nhdsWithin).exists
    exact ⟨ε, hε, he⟩
  -- a band about the zeros, off the compact set
  obtain ⟨δ, hδ, hband⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x, |k x| ≤ 2 * δ →
      (0 < fX x + ε * fV x ∧ 0 < kX x + ε * kV x) ∧ x ∉ D := by
    set A := {x | fX x + ε * fV x ≤ 0} ∪ {x | kX x + ε * kV x ≤ 0} ∪ D
    have hA : IsCompact A :=
      (((isClosed_le (by fun_prop) continuous_const).union
        (isClosed_le (by fun_prop) continuous_const)).union hD).isCompact
    have hne : ∀ x ∈ A, k x ≠ 0 := by
      rintro x ((hx | hx) | hx) hx0
      · exact absurd (hεp x hx0) (not_lt.2 hx)
      · exact absurd hx (not_le.2 (add_pos_of_nonneg_of_pos
          (differential_nonneg_of_isSplitting hs hk hneg hx0 (hreg x hx0)).2
              (mul_pos hε (hV x hx0))))
      · exact (hneg.superset (hDU hx) : k x < 0).ne hx0
    rcases A.eq_empty_or_nonempty with hA0 | hAn
    · refine ⟨1, one_pos, fun x _ => ?_⟩
      have hx : x ∉ A := hA0 ▸ notMem_empty x
      simp only [A, mem_union, mem_ofPred_eq, not_or, not_le] at hx
      exact hx
    obtain ⟨x₀, hx₀, hmin⟩ := hA.exists_isMinOn hAn hk.continuous.abs.continuousOn
    have h0 := abs_pos.2 (hne x₀ hx₀)
    refine ⟨|k x₀| / 3, by positivity, fun x hx => ?_⟩
    have hxA : x ∉ A := fun hxA => by linarith [isMinOn_iff.1 hmin x hxA]
    simp only [A, mem_union, mem_ofPred_eq, not_or, not_le] at hxA
    exact hxA
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  refine ⟨2 * δ + R + 1, fun d hd => ?_⟩
  set L := 2 * δ + |d| + R + 1
  have hfR : ∀ x, -R ≤ f x ∧ f x ≤ R := fun x => abs_le.1 (hR x trivial)
  -- the blend
  set s : ℝ → ℝ := fun u => smoothTransition ((u + δ) / (2 * δ))
  set ρ : ℝ → ℝ := fun u => smoothTransition ((4 * δ ^ 2 - u ^ 2) / (3 * δ ^ 2))
  have hsd : ContDiff ℝ ∞ s := smoothTransition.contDiff.comp (by fun_prop)
  have hρd : ContDiff ℝ ∞ ρ := smoothTransition.contDiff.comp (by fun_prop)
  have hsder : ∀ u, 0 ≤ deriv s u := fun u => (smoothTransition.monotone.comp fun a b hab => by
    show (a + δ) / (2 * δ) ≤ (b + δ) / (2 * δ)
    gcongr : Monotone s).deriv_nonneg
  have hρ1 : ∀ u, |u| ≤ δ → ρ u = 1 := fun u hu => smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_abs u, abs_nonneg u])
  have hρ0 : ∀ u, 2 * δ ≤ |u| → ρ u = 0 := fun u hu => smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs u, abs_nonneg u]) (by positivity))
  set Φ : ℝ × ℝ → ℝ := fun p => (1 - ρ p.2) * (p.1 + L * s p.2) + ρ p.2 * (p.2 + d)
  set f' : M → ℝ := fun x => Φ (f x, k x)
  have hf's : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' := by
    refine ContMDiff.comp (g := Φ) ?_ (hf.1.prodMk_space hk)
    exact (((contDiff_const.sub (hρd.comp contDiff_snd)).mul (contDiff_fst.add
      (contDiff_const.mul (hsd.comp contDiff_snd)))).add
        ((hρd.comp contDiff_snd).mul (contDiff_snd.add contDiff_const))).contMDiff
  have hzero : ∀ x, k x = 0 → f' =ᶠ[𝓝 x] fun y => k y + d := fun x hx => by
    filter_upwards [(hk.continuous.abs.continuousAt (x := x)).eventually
      (eventually_lt_nhds (b := δ) (by simpa [hx] using hδ))] with y hy
    simp [f', Φ, hρ1 _ hy.le]
  have hout : ∀ x, 2 * δ < |k x| → ∃ c, f' =ᶠ[𝓝 x] (fun y => c + f y) ∧ (k x < 0 → c = 0) := by
    intro x hx
    rcases lt_trichotomy (k x) 0 with h0 | h0 | h0
    · refine ⟨0, ?_, fun _ => rfl⟩
      filter_upwards [(hk.continuous.tendsto x).eventually
        (eventually_lt_nhds (b := -(2 * δ)) (by rw [abs_of_neg h0] at hx; linarith))] with y hy
      have h1 : s (k y) = 0 := smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      simp [f', Φ, hρ0 (k y) (le_abs.2 (Or.inr (by linarith))), h1]
    · rw [h0, abs_zero] at hx; linarith
    · refine ⟨L, ?_, fun h' => absurd h' h0.not_gt⟩
      filter_upwards [(hk.continuous.tendsto x).eventually
        (eventually_gt_nhds (show 2 * δ < k x by rw [abs_of_pos h0] at hx; exact hx))] with y hy
      have h1 : s (k y) = 1 := smoothTransition.one_of_one_le (by
        rw [le_div_iff₀ (by positivity)]; linarith)
      simp [f', Φ, hρ0 (k y) (le_abs.2 (Or.inl hy.le)), h1, add_comm]
  -- in the band the field makes the blend increase
  have hinb : ∀ x, |k x| ≤ 2 * δ → ¬IsCriticalPoint (𝓡 3) f' x := fun x hx hc => by
    obtain ⟨⟨hwf, hwk⟩, -⟩ := hband x hx
    let v : E3 := V x
    set w : E3 := X x + ε • v
    set a : ℝ := differential (𝓡 3) 𝓘(ℝ, ℝ) f x w
    set b : ℝ := differential (𝓡 3) 𝓘(ℝ, ℝ) k x w
    have ha : 0 < a := lt_of_lt_of_eq hwf ((map_add _ _ _).trans
      (congrArg (fX x + ·) (map_smul _ _ _))).symm
    have hb : 0 < b := lt_of_lt_of_eq hwk ((map_add _ _ _).trans
      (congrArg (kX x + ·) (map_smul _ _ _))).symm
    set u := k x
    have hsu : HasDerivAt s (deriv s u) u := ((hsd.differentiable (by simp)) u).hasDerivAt
    have hρu : HasDerivAt ρ (deriv ρ u) u := ((hρd.differentiable (by simp)) u).hasDerivAt
    have hΦ := (((hρu.comp_hasFDerivAt (f := Prod.snd) (f x, u) hasFDerivAt_snd).const_sub 1).mul
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (f x, u))).add
        ((hsu.comp_hasFDerivAt (f := Prod.snd) (f x, u) hasFDerivAt_snd).const_mul L))).add
      ((hρu.comp_hasFDerivAt (f := Prod.snd) (f x, u) hasFDerivAt_snd).mul
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := (f x, u))).add_const d))
    have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, k y)) x :=
      (hf.1.mdifferentiableAt (by simp)).prodMk_space (hk.mdifferentiableAt (by simp))
    set P : ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, k y)) x w
    have hP1 : a = P.1 := DFunLike.congr_fun
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt.comp x hp.hasMFDerivAt).mfderiv w
    have hP2 : b = P.2 := DFunLike.congr_fun
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt.comp x hp.hasMFDerivAt).mfderiv w
    have h1 := DFunLike.congr_fun
      ((hΦ.hasMFDerivAt.comp x hp.hasMFDerivAt).mfderiv.symm.trans hc.2) w
    change (1 - ρ u) * (P.1 + L * (deriv s u * P.2)) + (f x + L * s u) * (-(deriv ρ u * P.2)) +
      (ρ u * P.2 + (u + d) * (deriv ρ u * P.2)) = 0 at h1
    rw [← hP1, ← hP2] at h1
    have hG : 0 ≤ deriv ρ u * (u + d - f x - L * s u) := by
      have hρmono : ∀ v : ℝ, 0 ≤ -(v * deriv ρ v) := fun v => by
        have hv : HasDerivAt (fun v : ℝ => (4 * δ ^ 2 - v ^ 2) / (3 * δ ^ 2))
            (-(2 * v) / (3 * δ ^ 2)) v := by
          simpa using (((hasDerivAt_id v).pow 2).const_sub (4 * δ ^ 2)).div_const (3 * δ ^ 2)
        have hst := ((smoothTransition.contDiff (n := 1)).differentiable (by simp))
          ((4 * δ ^ 2 - v ^ 2) / (3 * δ ^ 2))
        rw [show ρ = smoothTransition ∘ fun v => (4 * δ ^ 2 - v ^ 2) / (3 * δ ^ 2) from rfl,
          (hst.hasDerivAt.comp v hv).deriv]
        have h0 : 0 ≤ deriv smoothTransition ((4 * δ ^ 2 - v ^ 2) / (3 * δ ^ 2)) :=
          smoothTransition.monotone.deriv_nonneg
        calc (0 : ℝ) ≤ deriv smoothTransition ((4 * δ ^ 2 - v ^ 2) / (3 * δ ^ 2)) *
              (2 * v ^ 2 / (3 * δ ^ 2)) := mul_nonneg h0 (by positivity)
          _ = _ := by ring
      rcases lt_or_ge |u| δ with hlt | hge
      · have : deriv ρ u = 0 := by
          have he : ρ =ᶠ[𝓝 u] fun _ => 1 := eventually_of_mem
            ((isOpen_lt continuous_abs continuous_const).mem_nhds hlt) fun v (hv : |v| < δ) =>
              hρ1 v hv.le
          rw [he.deriv_eq, deriv_const]
        simp [this]
      obtain ⟨hlo, hhi⟩ := abs_le.1 hx
      rcases le_abs.1 hge with hp | hn
      · have hs1 : s u = 1 := smoothTransition.one_of_one_le (by
          rw [le_div_iff₀ (by positivity)]; linarith)
        refine mul_nonneg_of_nonpos_of_nonpos (by nlinarith [hρmono u]) ?_
        rw [hs1]
        linarith [le_abs_self d, (hfR x).1]
      · have hs0 : s u = 0 := smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        refine mul_nonneg (by nlinarith [hρmono u]) ?_
        rw [hs0]
        linarith [(hfR x).2]
    have hL : 0 ≤ L := by
      have := abs_nonneg d
      linarith [(hfR x).1, (hfR x).2]
    have h2 : 0 < (1 - ρ u) * (a + L * (deriv s u * b)) + ρ u * b :=
      convex_Ioi (0 : ℝ) (mem_Ioi.2 (add_pos_of_pos_of_nonneg ha
        (mul_nonneg hL (mul_nonneg (hsder u) hb.le)))) (mem_Ioi.2 hb)
        (sub_nonneg.2 (smoothTransition.le_one _)) (smoothTransition.nonneg _) (by ring)
    nlinarith [mul_nonneg hG hb.le]
  have hcrit : ∀ x, IsCriticalPoint (𝓡 3) f' x →
      IsCriticalPoint (𝓡 3) f x ∧ IsNondegenerateCriticalPoint (𝓡 3) f' x ∧
        (IsLowCritical f' x ↔ IsLowCritical f x) := fun x hx => by
    obtain ⟨c, hc, -⟩ := hout x (not_le.1 fun hle => hinb x hle hx)
    have hcx := (isCriticalPoint_const_add_iff hf.1 c x).1
      ((isCriticalPoint_iff_of_eventuallyEq hc).1 hx)
    refine ⟨hcx, ?_, ?_⟩
    · have := isNondegenerateCriticalPoint_affine (hf.2 x hcx) c (one_ne_zero (α := ℝ))
      simp only [one_mul] at this
      exact this.congr_of_eventuallyEq hc
    · rw [← isLowCritical_const_add_iff hf.1 c x]
      exact and_congr (isCriticalPoint_iff_of_eventuallyEq hc)
        (by rw [chartHessian_congr_of_eventuallyEq hc])
  have hm : IsMorseFunction (𝓡 3) f' := ⟨hf's, fun x hx => (hcrit x hx).2.1⟩
  refine ⟨f', hm, hneg ▸ isSplittingSet_of_forall hm hk (fun x hx => ?_) (fun p hp => ?_),
    fun x hx => ?_, hzero⟩
  · refine ⟨V x, ?_, hV x hx⟩
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f' x = differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => k y + d) x
      from (hzero x hx).mfderiv_eq]
    refine lt_of_lt_of_eq (hV x hx) ?_
    have hkd := (hk.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    exact congrArg (fun D : E3 →L[ℝ] ℝ => D (V x))
      ((hkd.add (hasMFDerivAt_const d x)).mfderiv.trans (add_zero _)).symm
  · rw [(hcrit p hp).2.2, ← hs.neg_iff p (hcrit p hp).1]
    exact Set.ext_iff.1 hneg p
  · obtain ⟨c, hc, hc0⟩ := hout x (not_le.1 fun hle => (hband x hle).2 hx)
    rw [hc0 (hneg.superset (hDU hx))] at hc
    simpa using hc

end HandleCalculus

end
