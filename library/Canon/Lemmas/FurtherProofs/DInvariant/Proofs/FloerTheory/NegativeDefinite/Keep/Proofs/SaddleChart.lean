import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSide.RadialChange
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Generation.Morse.NormalForm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.OneTwo
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Order.CompletePartialOrder

/-!
# A standard saddle

A bordism of one two-handle has an adapted Morse function whose critical point is the centre of
an open embedding of `ℂ × ℂ` in which, on the bidisc of radius two, the function is its value
there plus a multiple of `-‖z₁‖² + ‖z₂‖²`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Saddle`: the function and the chart.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.nonempty_saddle`: every bordism of one
  two-handle has one. -/

open Set Function Filter Topology

open scoped Manifold ContDiff

open FurtherProofs.DInvariant.BordismPresentation FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- An adapted Morse function with a standard saddle as its only critical point. -/
structure Saddle (W : BordismB M N) where
  /-- The function. -/
  fn : BordismB.AdaptedMorseFunction W
  /-- The chart. -/
  chart : ℂ × ℂ → W.carrier
  /-- The size of the chart. -/
  scale : ℝ
  scale_pos : 0 < scale
  isLocalDiffeomorph_chart : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ chart
  injective_chart : Injective chart
  fn_chart : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ 2 → ‖z.2‖ ≤ 2 →
    fn.toFun (chart z) = fn.toFun (chart 0) + scale * (-‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  eq_of_isCriticalPoint : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) fn.toFun x → x = chart 0

namespace Saddle

variable {W : BordismB M N} (S : Saddle W)

/-- The chart lies in the interior. -/
theorem isInteriorPoint_chart (z : ℂ × ℂ) : (𝓡∂ 4).IsInteriorPoint (S.chart z) :=
  ((S.isLocalDiffeomorph_chart z).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

/-- The values on the chart are strictly between zero and one. -/
theorem fn_chart_mem_Ioo (z : ℂ × ℂ) : S.fn.toFun (S.chart z) ∈ Ioo (0 : ℝ) 1 := by
  have hb : S.chart z ∉ (𝓡∂ 4).boundary W.carrier :=
    ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left (S.isInteriorPoint_chart z)
  rw [W.boundary_eq, ← S.fn.preimage_zero, ← S.fn.preimage_one] at hb
  exact ⟨(S.fn.mem_Icc _).1.lt_of_ne fun e => hb (Or.inl e.symm),
    (S.fn.mem_Icc _).2.lt_of_ne fun e => hb (Or.inr e)⟩

/-- The value at the saddle is away from zero and one by four times the size. -/
theorem value_bounds :
    0 < S.fn.toFun (S.chart 0) - 4 * S.scale ∧ S.fn.toFun (S.chart 0) + 4 * S.scale < 1 := by
  have h₁ := (S.fn_chart_mem_Ioo ((2 : ℂ), 0)).1
  have h₂ := (S.fn_chart_mem_Ioo (0, (2 : ℂ))).2
  rw [S.fn_chart _ (by simp) (by simp)] at h₁ h₂
  simp only [norm_zero, RCLike.norm_ofNat] at h₁ h₂
  exact ⟨by linarith, by linarith⟩

end Saddle

section SecondOrder

variable {m : ℕ} {G : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {c : EuclideanSpace ℝ (Fin m)}

/-- On a subspace on which the second derivative is positive a function grows from a critical
point at least by a multiple of the square of the distance. -/
private theorem exists_growth_subspace (hU : IsOpen U) (hc : c ∈ U) (hG : ContDiffOn ℝ ∞ G U)
    (h0 : fderiv ℝ G c = 0) {V : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hV : ∀ v ∈ V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ G) c v v) :
    ∃ a : ℝ, 0 < a ∧ ∀ v ∈ V, ∀ᶠ t in 𝓝 (0 : ℝ), G c + a * ‖t • v‖ ^ 2 ≤ G (c + t • v) := by
  set ι : V →L[ℝ] EuclideanSpace ℝ (Fin m) := V.subtypeL
  have hS : IsOpen ((fun y : V => c + ι y) ⁻¹' U) :=
    hU.preimage (continuous_const.add ι.continuous)
  have hs : ContDiffOn ℝ ∞ (fun y : V => G (c + ι y)) ((fun y : V => c + ι y) ⁻¹' U) :=
    hG.comp (contDiff_const.add ι.contDiff).contDiffOn Subset.rfl
  have hd : ∀ y ∈ (fun y : V => c + ι y) ⁻¹' U,
      fderiv ℝ (fun y : V => G (c + ι y)) y = (fderiv ℝ G (c + ι y)).comp ι := fun y hy =>
    (((hG.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)).hasFDerivAt.comp y
      (ι.hasFDerivAt.const_add c)).fderiv
  have hd' : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) c) c :=
    (((hG.contDiffAt (hU.mem_nhds hc)).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).hasFDerivAt
  have h0S : (0 : V) ∈ (fun y : V => c + ι y) ⁻¹' U := by simpa using hc
  have hdd : ∀ v : V,
      fderiv ℝ (fderiv ℝ fun y : V => G (c + ι y)) 0 v v =
        fderiv ℝ (fderiv ℝ G) c v v := fun v => by
    have h1 := (HasFDerivAt.comp (0 : V) (by simpa using hd')
        (ι.hasFDerivAt.const_add c)).clm_comp (hasFDerivAt_const ι (0 : V))
    rw [(h1.congr_of_eventuallyEq (eventuallyEq_of_mem (hS.mem_nhds h0S) hd)).fderiv]
    simp [ι]
  obtain ⟨r, hr, a, ha, -, hlow⟩ := FloerAnalysis.KnotSplit.exists_quadratic_lower hS h0S hs
    (by rw [hd 0 h0S, map_zero, add_zero, h0, ContinuousLinearMap.zero_comp])
    fun v hv => by
      rw [hdd v]
      exact hV v v.2 fun h => hv (Subtype.ext h)
  refine ⟨a, ha, fun v hv => ?_⟩
  have ht : Tendsto (fun t : ℝ => t • (⟨v, hv⟩ : V)) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℝ _)
  filter_upwards [ht.eventually (Metric.closedBall_mem_nhds 0 hr)] with t ht
  rcases eq_or_ne (t • (⟨v, hv⟩ : V)) 0 with h | h
  · rw [show t • v = 0 from congrArg Subtype.val h]
    simp
  · simpa [ι] using (hlow _ ht h).2

/-- A linear map sees the growth of a form along the rays of a map with that derivative. -/
private theorem mul_quad_apply_le {k l : ℕ} {v : EuclideanSpace ℝ (Fin m)} {s d : ℝ}
    {z : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)}
    (hz : HasFDerivAt z L c) (hz0 : z c = 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), s * Handle.quad (z (c + t • v)) ≤ d * ‖t • v‖ ^ 2) :
    s * Handle.quad (L v) ≤ d * ‖v‖ ^ 2 := by
  have hl : Tendsto (fun t : ℝ => t⁻¹ • z (c + t • v)) (𝓝[≠] 0) (𝓝 (L v)) := by
    simpa [hz0] using (hz.hasLineDerivAt v).tendsto_slope_zero
  have hq : Continuous
      fun w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) => s * Handle.quad w := by
    unfold Handle.quad
    fun_prop
  refine le_of_tendsto ((hq.tendsto _).comp hl) ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
  have ht0' : t ≠ 0 := ht0
  have hs : Handle.quad (z (c + t • v)) = t ^ 2 * Handle.quad (t⁻¹ • z (c + t • v)) := by
    simp only [Handle.quad, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_inv, mul_pow, inv_pow,
      Real.norm_eq_abs, sq_abs]
    field_simp
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs, mul_left_comm,
    mul_left_comm d (t ^ 2)] at ht
  exact le_of_mul_le_mul_left ht (pow_two_pos_of_ne_zero ht0')

/-- The two factors of coordinates in which a function is nearly the standard form have at least
the dimensions of subspaces on which it grows, and falls, as the square of the distance. -/
private theorem finrank_le_of_near {k l : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {a : ℝ}
    (ha : 0 < a)
    {z : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)}
    (hz : HasFDerivAt z L c) (hz0 : z c = 0)
    (hnear : ∀ v, ∀ᶠ t in 𝓝 (0 : ℝ),
      |Handle.quad (z (c + t • v)) - (f (c + t • v) - f c)| ≤ a / 2 * ‖t • v‖ ^ 2)
    {V V' : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hV : ∀ v ∈ V, ∀ᶠ t in 𝓝 (0 : ℝ), f c + a * ‖t • v‖ ^ 2 ≤ f (c + t • v))
    (hV' : ∀ v ∈ V', ∀ᶠ t in 𝓝 (0 : ℝ), f (c + t • v) ≤ f c - a * ‖t • v‖ ^ 2) :
    Module.finrank ℝ V ≤ l ∧ Module.finrank ℝ V' ≤ k := by
  refine ⟨(LinearMap.finrank_le_finrank_of_injective
    (f := ((ContinuousLinearMap.snd ℝ _ _).comp L).toLinearMap.comp V.subtype)
    ((injective_iff_map_eq_zero _).2 fun v hv => ?_)).trans_eq finrank_euclideanSpace_fin,
    (LinearMap.finrank_le_finrank_of_injective
    (f := ((ContinuousLinearMap.fst ℝ _ _).comp L).toLinearMap.comp V'.subtype)
    ((injective_iff_map_eq_zero _).2 fun v hv => ?_)).trans_eq finrank_euclideanSpace_fin⟩
  · have h := mul_quad_apply_le (s := -1) (d := -(a / 2)) (v := v.1) hz hz0 (by
      filter_upwards [hV v v.2, hnear v] with t h1 h2
      linarith [(abs_le.1 h2).1])
    rw [Handle.quad, show (L v).2 = 0 from hv, norm_zero] at h
    by_contra hne
    have hn : 0 < ‖(v : EuclideanSpace ℝ (Fin m))‖ := norm_pos_iff.2 fun e => hne (Subtype.ext e)
    nlinarith [mul_pos ha (pow_pos hn 2), sq_nonneg ‖(L v).1‖]
  · have h := mul_quad_apply_le (s := 1) (d := -(a / 2)) (v := v.1) hz hz0 (by
      filter_upwards [hV' v v.2, hnear v] with t h1 h2
      linarith [(abs_le.1 h2).2])
    rw [Handle.quad, show (L v).1 = 0 from hv, norm_zero] at h
    by_contra hne
    have hn : 0 < ‖(v : EuclideanSpace ℝ (Fin m))‖ := norm_pos_iff.2 fun e => hne (Subtype.ext e)
    nlinarith [mul_pos ha (pow_pos hn 2), sq_nonneg ‖(L v).2‖]

end SecondOrder

/-- An adapted Morse function with one critical point, of index two, can be made the sum of
squares with two negative ones in a chart there. -/
theorem exists_hasQuadraticChart {W : BordismB M N} (F : BordismB.AdaptedMorseFunction W)
    {p : W.carrier} (hp : Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun p)
    (hi : Manifold.morseIndexB (𝓡∂ 4) F.toFun p = 2)
    (huniq : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x → x = p) :
    ∃ G : BordismB.AdaptedMorseFunction W,
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x → x = p) ∧
      HasQuadraticChart (𝓡∂ 4) G.toFun p 2 2 := by
  set φ := extChartAt (𝓡∂ 4) p with hφ
  set c := φ p with hc
  have hip := F.isInteriorPoint p hp
  have hcU : c ∈ interior φ.target := ModelWithCorners.isInteriorPoint_iff.1 hip
  have hcp : φ.symm c = p := φ.left_inv (mem_extChartAt_source p)
  set f := F.toFun ∘ φ.symm with hfdef
  have hfs : ContDiffOn ℝ ∞ f (interior φ.target) :=
    Manifold.contDiffOn_comp_extChartAt_symm F.contMDiff_toFun p
  have hf0 : fderiv ℝ f c = 0 :=
    (Manifold.isCriticalPoint_extChartAt_symm_iff F.contMDiff_toFun p hcU).1 (by rwa [hcp])
  have hH : Manifold.chartHessianB (𝓡∂ 4) F.toFun p = fderiv ℝ (fderiv ℝ f) c :=
    Manifold.chartHessian_eq_of_eventuallyEq
      ((hfs.contDiffAt (isOpen_interior.mem_nhds hcU)).of_le (WithTop.coe_le_coe.2 le_top))
      EventuallyEq.rfl
  set Q := LinearMap.BilinMap.toQuadraticMap
    (Manifold.chartHessianB (𝓡∂ 4) F.toFun p).toLinearMap₁₂
  have hneg : sigNeg Q = 2 := (Manifold.morseIndex_eq_sigNeg F.toFun hip).symm.trans hi
  have hpos : sigPos Q = 2 := by
    have h := Manifold.morseIndex_const_sub_add hip
      ((F.contMDiff_toFun p).of_le (WithTop.coe_le_coe.2 le_top)) (F.nondegenerate p hp) 1
    rw [Manifold.morseIndex_const_sub _ hip, hi, finrank_euclideanSpace_fin] at h
    exact Nat.add_right_cancel h
  obtain ⟨V, hVdim, hV⟩ := exists_finrank_eq_sigPos_and_posDef (Q := Q)
  obtain ⟨V', hVdim', hV'⟩ := exists_finrank_eq_sigNeg_and_negDef (Q := Q)
  obtain ⟨a₁, ha₁, hgrow⟩ := exists_growth_subspace isOpen_interior hcU hfs hf0 (V := V)
    fun v hv hv0 => hH ▸ hV ⟨v, hv⟩ fun e => hv0 (congrArg Subtype.val e)
  obtain ⟨a₂, ha₂, hgrow'⟩ := exists_growth_subspace (G := fun y => -f y) isOpen_interior hcU
    hfs.neg (by rw [fderiv_fun_neg, hf0, neg_zero]) (V := V') fun v hv hv0 => by
      rw [show (fderiv ℝ fun y => -f y) = fun y => -fderiv ℝ f y from
        funext fun y => fderiv_fun_neg, fderiv_fun_neg, ← hH]
      exact hV' ⟨v, hv⟩ fun e => hv0 (congrArg Subtype.val e)
  have ha : 0 < min a₁ a₂ := lt_min ha₁ ha₂
  have hint : ∀ x, F.toFun x ∈ Ioo (0 : ℝ) 1 ↔ (𝓡∂ 4).IsInteriorPoint x := fun x => by
    rw [(𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint]
    show _ ↔ x ∉ (𝓡∂ 4).boundary W.carrier
    rw [W.boundary_eq, ← F.preimage_zero, ← F.preimage_one]
    refine ⟨fun hx h => h.elim hx.1.ne' hx.2.ne, fun h => ?_⟩
    exact ⟨(F.mem_Icc _).1.lt_of_ne fun e => h (Or.inl e.symm),
      (F.mem_Icc _).2.lt_of_ne fun e => h (Or.inr e)⟩
  obtain ⟨hp0, hp1⟩ := (hint p).2 (F.isInteriorPoint p hp)
  set η : ℝ := min (F.toFun p) (1 - F.toFun p) / 3 with hηdef
  have hη : 0 < η := by
    have := lt_min hp0 (sub_pos.2 hp1)
    positivity
  have hη0 : 3 * η ≤ F.toFun p := by linarith [min_le_left (F.toFun p) (1 - F.toFun p)]
  have hη1 : 3 * η ≤ 1 - F.toFun p := by linarith [min_le_right (F.toFun p) (1 - F.toFun p)]
  obtain ⟨g, Z, hgs, hZc, hZN, hoff, hclose, hle, hgp, hgc, hgnd, k', l', hkl'', hq⟩ :=
    exists_quadratic_near_le F.contMDiff_toFun (F.nondegenerate p hp)
      (isOpen_Ioo.preimage F.contMDiff_toFun.continuous)
      (show p ∈ F.toFun ⁻¹' Ioo (2 * η) (1 - 2 * η) from ⟨by linarith, by linarith⟩)
      (fun x _ hx => huniq x hx) hη (half_pos ha)
  have hmem : ∀ x ∈ Z, g x ∈ Ioo (0 : ℝ) 1 ∧ F.toFun x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    obtain ⟨h1, h2⟩ := hZN hx
    obtain ⟨h3, h4⟩ := abs_lt.1 (hclose x)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpre : ∀ a : ℝ, a ∉ Ioo (0 : ℝ) 1 → g ⁻¹' {a} = F.toFun ⁻¹' {a} := fun a ha => by
    ext x
    show g x = a ↔ F.toFun x = a
    by_cases hx : x ∈ Z
    · exact iff_of_false (fun e => ha (e ▸ (hmem x hx).1)) fun e => ha (e ▸ (hmem x hx).2)
    · rw [hoff x hx]
  let G : BordismB.AdaptedMorseFunction W :=
    { toFun := g
      contMDiff_toFun := hgs
      preimage_zero := (hpre 0 (by simp)).trans F.preimage_zero
      preimage_one := (hpre 1 (by simp)).trans F.preimage_one
      mem_Icc := fun x => by
        by_cases hx : x ∈ Z
        · exact Ioo_subset_Icc_self (hmem x hx).1
        · rw [hoff x hx]
          exact F.mem_Icc x
      nondegenerate := fun x hx => huniq x ((hgc x).1 hx) ▸ hgnd
      isInteriorPoint := fun x hx => F.isInteriorPoint x ((hgc x).1 hx)
      injOn := fun x hx y hy _ =>
        (huniq x ((hgc x).1 hx)).trans (huniq y ((hgc y).1 hy)).symm }
  obtain ⟨χ, ρ, hpχ, hp0χ, -, -, hsm, -, hform⟩ := id hq
  set z := χ ∘ φ.symm with hz
  have hzd : HasFDerivAt z (fderiv ℝ z c) c := by
    refine (mdifferentiableAt_iff_differentiableAt.1 ?_).hasFDerivAt
    refine MDifferentiableAt.comp (I' := 𝓡∂ 4) (g := χ) (f := φ.symm) c ?_ ?_
    · rw [hcp]
      exact (hsm.contMDiffAt (χ.open_source.mem_nhds hpχ)).mdifferentiableAt (by simp)
    · exact ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        (mem_interior_iff_mem_nhds.1 hcU)).mdifferentiableAt (by simp)
  have hz0 : z c = 0 := by rw [hz, Function.comp_apply, hcp, hp0χ]
  have hnear : ∀ v : EuclideanSpace ℝ (Fin 4), ∀ᶠ t in 𝓝 (0 : ℝ),
      |Handle.quad (z (c + t • v)) - (f (c + t • v) - f c)| ≤
        min a₁ a₂ / 2 * ‖t • v‖ ^ 2 := fun v => by
    have hlim : Tendsto (fun t : ℝ => c + t • v) (𝓝 0) (𝓝 c) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _
        (show c + (0 : ℝ) • v = c by rw [zero_smul, add_zero])
    filter_upwards [hlim.eventually (isOpen_interior.mem_nhds hcU),
      hlim.eventually ((continuousAt_extChartAt_symm p).preimage_mem_nhds
        (χ.open_source.mem_nhds (show φ.symm c ∈ χ.source from hcp.symm ▸ hpχ)))] with t htU htχ
    have h1 := hform _ (χ.map_source htχ)
    rw [χ.left_inv htχ] at h1
    have h2 := hle (φ.symm (c + t • v))
    rw [φ.right_inv (interior_subset htU), show c + t • v - φ p = t • v from
      add_sub_cancel_left c _] at h2
    show |Handle.quad (χ (φ.symm (c + t • v))) - (F.toFun (φ.symm (c + t • v)) -
      F.toFun (φ.symm c))| ≤ _
    rw [hcp, ← hgp]
    convert h2 using 2
    linarith
  obtain ⟨hl, hk⟩ := finrank_le_of_near ha hzd hz0 hnear
    (fun v hv => (hgrow v hv).mono fun t ht => le_trans (by
      gcongr
      exact min_le_left _ _) ht)
    (fun v hv => (hgrow' v hv).mono fun t ht => by
      nlinarith [min_le_right a₁ a₂, sq_nonneg ‖t • v‖])
  rw [hVdim, hpos] at hl
  rw [hVdim', hneg] at hk
  rw [finrank_euclideanSpace_fin] at hkl''
  obtain rfl : k' = 2 := by omega
  obtain rfl : l' = 2 := by omega
  exact ⟨G, fun x hx => huniq x ((hgc x).1 hx), hq⟩

/-- **A standard saddle.**  A bordism of one two-handle has an adapted Morse function with a
standard saddle as its only critical point. -/
theorem nonempty_saddle {W : BordismB M N} (h : HasTwoHandles W 1) : Nonempty (Saddle W) := by
  obtain ⟨F, hF, hcard⟩ := h
  obtain ⟨p, hC⟩ := ncard_eq_one.1 hcard
  have hp : Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun p := hC.ge (mem_singleton p)
  obtain ⟨G, hG, χ, ρ, hpχ, hp0, hρ, ht, hsm, hsm', hform⟩ :=
    exists_hasQuadraticChart F hp (hF p hp) fun x hx => hC.le hx
  obtain ⟨ψ, σ, hψ, hσ, hlt, hσψ, hψσ, hfix, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) (b := 3) (c := 2) zero_le_two (by norm_num)
  set L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  -- the radii
  obtain ⟨t, ht0, ht1⟩ : ∃ t : ℝ, 0 < t ∧ 18 * t ^ 2 < ρ := by
    refine ⟨min 1 (ρ / 19), lt_min one_pos (by positivity), ?_⟩
    have h1 : min 1 (ρ / 19) ^ 2 ≤ min 1 (ρ / 19) := by
      rw [sq]
      exact mul_le_of_le_one_left (le_min zero_le_one (by positivity)) (min_le_left _ _)
    linarith [min_le_right 1 (ρ / 19)]
  set ν : ℂ × ℂ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun z => (L (t • ψ z.1), L (t • ψ z.2)) with hν
  set ν' : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ × ℂ :=
    fun w => (σ (t⁻¹ • L.symm w.1), σ (t⁻¹ • L.symm w.2))
  have hn : ∀ z : ℂ, ‖L (t • ψ z)‖ = t * ‖ψ z‖ := fun z => by
    rw [L.norm_map, norm_smul, Real.norm_of_nonneg ht0.le]
  have hmaps : ∀ z, ν z ∈ χ.target := fun z => by
    rw [ht]
    show ‖(ν z).1‖ ^ 2 + ‖(ν z).2‖ ^ 2 < ρ
    simp only [hν, hn, mul_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg (ψ z.1)) (hlt z.1).le 2,
      pow_le_pow_left₀ (norm_nonneg (ψ z.2)) (hlt z.2).le 2, sq_nonneg t]
  have hinv : ∀ z, ν' (ν z) = z := fun z => by
    simp only [ν, ν', L.symm_apply_apply, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul, hσψ]
  set i : ℂ × ℂ → W.carrier := χ.symm ∘ ν
  have hlt' : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ < 3 * t → ‖t⁻¹ • L.symm w‖ < 3 := fun w hw => by
    rw [norm_smul, L.symm.norm_map, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_lt_iff₀ ht0]
    linarith
  set B : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    {w | ‖w.1‖ < 3 * t ∧ ‖w.2‖ < 3 * t}
  have hBo : IsOpen B := (isOpen_lt (continuous_fst.norm) continuous_const).inter
    (isOpen_lt (continuous_snd.norm) continuous_const)
  have hνs : ContDiff ℝ ∞ ν := ((L.toContinuousLinearEquiv.contDiff.comp
      ((hψ.comp contDiff_fst).const_smul t))).prodMk
    (L.toContinuousLinearEquiv.contDiff.comp ((hψ.comp contDiff_snd).const_smul t))
  have hν's : ContDiffOn ℝ ∞ ν' B :=
    ((hσ.comp ((L.symm.toContinuousLinearEquiv.contDiff.comp contDiff_fst).const_smul
        t⁻¹).contDiffOn fun w hw => mem_ball_zero_iff.2 (hlt' _ hw.1))).prodMk
      (hσ.comp ((L.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd).const_smul
        t⁻¹).contDiffOn fun w hw => mem_ball_zero_iff.2 (hlt' _ hw.2))
  have hνB : ∀ z, ν z ∈ B := fun z => by
    constructor <;>
      (simp only [hν, hn]; rw [mul_comm 3 t]; exact mul_lt_mul_of_pos_left (hlt _) ht0)
  have hνν' : ∀ w ∈ B, ν (ν' w) = w := fun w hw => by
    simp only [ν, ν', hψσ _ (hlt' _ hw.1), hψσ _ (hlt' _ hw.2), smul_smul,
      mul_inv_cancel₀ ht0.ne', one_smul, L.apply_symm_apply]
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ i := by
    intro z
    let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (ℂ × ℂ)
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ∞ :=
      { toFun := ν
        invFun := ν'
        source := univ
        target := B
        map_source' := fun z _ => hνB z
        map_target' := fun _ _ => mem_univ _
        left_inv' := fun z _ => hinv z
        right_inv' := hνν'
        open_source := isOpen_univ
        open_target := hBo
        contMDiffOn_toFun := hνs.contMDiff.contMDiffOn
        contMDiffOn_invFun := hν's.contMDiffOn }
    let Χ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4)
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) W.carrier ∞ :=
      { χ.symm.toPartialEquiv with
        open_source := χ.open_target
        open_target := χ.open_source
        contMDiffOn_toFun := hsm'
        contMDiffOn_invFun := hsm }
    exact IsLocalDiffeomorphAt.comp _ _ (show IsLocalDiffeomorphAt _ _ ∞ ν z from
      ⟨Φ, mem_univ z, fun _ _ => rfl⟩) ⟨Χ, hmaps z, fun _ _ => rfl⟩
  have hν0 : ν 0 = 0 := by simp [hν, hfix]
  have hi0 : i 0 = p := by
    show χ.symm (ν 0) = p
    rw [hν0, ← hp0, χ.left_inv hpχ]
  refine ⟨{
    fn := G
    chart := i
    scale := t ^ 2
    scale_pos := by positivity
    isLocalDiffeomorph_chart := hloc
    injective_chart := fun z z' h => ?_
    fn_chart := fun z h1 h2 => ?_
    eq_of_isCriticalPoint := fun x hx => (hG x hx).trans hi0.symm }⟩
  · rw [← hinv z, χ.symm.injOn (hmaps z) (hmaps z') h, hinv z']
  · rw [hi0]
    show G.toFun (χ.symm (ν z)) = _
    rw [hform _ (hmaps z)]
    simp only [Handle.quad, hν, hn, mul_pow]
    rw [hfix _ h1, hfix _ h2]
    ring

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
