/-
Local equations of sheets in the product of the line and the 3-sphere.
-/
import Canon.Lemmas.InstantonFloer.SurfaceCurves
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Equations of sheets

A sheet for a surface `S` in `ℝ × S³` is an embedded surface near each of its points off `S`.  There
it is the set of zeros of a complex function whose differential is onto.

## Main result

* `SingularInstanton.IsSheet.exists_isSurfaceFunctionOn`: the equation.
-/

open Filter Function Metric Set
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SingularInstanton

/-- A subspace of codimension two has a complementary plane. -/
private theorem exists_plane {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : Module.finrank ℝ F = Module.finrank ℝ E + 2) {B : E →L[ℝ] F} (hB : Injective B) :
    ∃ K : ℂ →L[ℝ] F, ∀ v z, B v + K z = 0 → v = 0 ∧ z = 0 := by
  obtain ⟨W, hW⟩ := (LinearMap.range B.toLinearMap).exists_isCompl
  have h1 := Submodule.finrank_add_eq_of_isCompl hW
  rw [LinearMap.finrank_range_of_inj hB, h, Nat.add_left_cancel_iff] at h1
  let e : ℂ ≃ₗ[ℝ] W := .ofFinrankEq _ _ (by rw [h1, Complex.finrank_real_complex])
  refine ⟨(W.subtype.comp e.toLinearMap).toContinuousLinearMap, fun v z h2 => ?_⟩
  have h3 : B v = -(e z : F) := eq_neg_of_add_eq_zero_left h2
  have h4 : B v = 0 := (Submodule.mem_bot ℝ).1 (hW.inf_eq_bot.le ⟨⟨v, rfl⟩, h3 ▸ W.neg_mem (e z).2⟩)
  exact ⟨hB (h4.trans (map_zero B).symm), e.map_eq_zero_iff.1 (Subtype.ext
    (neg_eq_zero.1 (h3.symm.trans h4)))⟩

variable {S P : Set (ℝ × ℍ[ℝ])}

/-- **The local equation of a sheet.** -/
theorem IsSheet.exists_isSurfaceFunctionOn (h : IsSheet S P) {p : ℝ × ℍ[ℝ]} (hp : p ∈ P \ S) :
    ∃ V ζ, p ∈ V ∧ IsSurfaceFunctionOn P V ζ := by
  obtain ⟨φ, U, ε, hε, hU, hpU, hφ, h0, hd, hinj, h1⟩ := h.2.2 p hp.1
  replace h1 : P ∩ U = φ '' ball 0 ε ∩ U := by
    obtain h1 | ⟨-, h1, -⟩ := h1
    · exact h1.1
    · exact (hp.2 (h0 ▸ (h1 0 ⟨mem_ball_self hε, le_refl (0 : ℝ)⟩).2 rfl)).elim
  have hP : ∀ᶠ v in 𝓝 0, φ v ∈ P := by
    filter_upwards [hφ.continuous.continuousAt.eventually (hU.mem_nhds (h0.symm ▸ hpU)),
      ball_mem_nhds 0 hε] with v h2 h3
    exact (h1.symm.subset ⟨⟨v, h3, rfl⟩, h2⟩).1
  have hφd (v) : HasFDerivAt φ (fderiv ℝ φ v) v := (hφ.differentiable (by simp) v).hasFDerivAt
  have ht (v : ℝ × ℝ) : ⟪p.2, (fderiv ℝ φ 0 v).2⟫ = 0 := by
    have h2 := (hφd 0).snd.norm_sq.unique ((hasFDerivAt_const (1 : ℝ)
      (0 : ℝ × ℝ)).congr_of_eventuallyEq (hP.mono fun v hv => by simp [h.2.1 _ hv]))
    have h3 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h2
    simpa [h0] using h3
  have hpn := h.2.1 p hp.1
  -- coordinates along the sheet, along the rays and in a transverse plane
  obtain ⟨K, hK⟩ := exists_plane (B := (fderiv ℝ φ 0).coprod
    (ContinuousLinearMap.toSpanSingleton ℝ ((0 : ℝ), p.2))) (by simp [Module.finrank_prod,
      Quaternion.finrank_eq_four]) ((injective_iff_map_eq_zero _).2 fun v hv => by
        have h2 := congrArg (fun q : ℝ × ℍ[ℝ] => ⟪p.2, q.2⟫) hv
        have h3 : v.2 = 0 := by simpa [inner_add_right, inner_smul_right, ht, hpn] using h2
        exact Prod.ext (hd (by simpa [h3] using hv)) h3)
  let H (q : ((ℝ × ℝ) × ℝ) × ℂ) : ℝ × ℍ[ℝ] := ((φ q.1.1 + K q.2).1, q.1.2 • (φ q.1.1 + K q.2).2)
  have hH : ContDiff ℝ ∞ H := by fun_prop
  have hHd (v : ℝ × ℝ) (w : ((ℝ × ℝ) × ℝ) × ℂ) : fderiv ℝ H ((v, 1), 0) w =
      fderiv ℝ φ v w.1.1 + w.1.2 • (0, (φ v).2) + K w.2 := by
    have h2 : HasFDerivAt (fun q : ((ℝ × ℝ) × ℝ) × ℂ => φ q.1.1 + K q.2) _ ((v, 1), 0) :=
      (HasFDerivAt.comp (g := φ) (f := fun q : ((ℝ × ℝ) × ℝ) × ℂ => q.1.1) _ (hφd v)
        (hasFDerivAt_fst.comp _ hasFDerivAt_fst)).add (K.hasFDerivAt.comp _ hasFDerivAt_snd)
    have h3 : HasFDerivAt H _ ((v, 1), 0) := h2.fst.prodMk (HasFDerivAt.smul (𝕜 := ℝ) (𝕜' := ℝ)
      (c := fun q : ((ℝ × ℝ) × ℝ) × ℂ => q.1.2) (hasFDerivAt_snd.comp _ hasFDerivAt_fst) h2.snd)
    rw [h3.fderiv]
    ext : 1 <;> simp [add_right_comm]
  let L : (((ℝ × ℝ) × ℝ) × ℂ) ≃L[ℝ] ℝ × ℍ[ℝ] := (LinearMap.linearEquivOfInjective
    (fderiv ℝ H ((0, 1), 0)).toLinearMap ((injective_iff_map_eq_zero _).2 fun v hv => by
      obtain ⟨h2, h3⟩ := hK v.1 v.2 (by simpa [hHd, h0] using hv)
      exact Prod.ext h2 h3) (by simp [Module.finrank_prod, Complex.finrank_real_complex,
          Quaternion.finrank_eq_four])).toContinuousLinearEquiv
  obtain ⟨Φ, hΦs, -, hΦ, hΦ1, hΦ2⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn isOpen_univ
    (mem_univ ((0, 1), 0)) hH.contDiffOn (A := L)
      (hH.differentiable (by simp) ((0, 1), 0)).hasFDerivAt
  have h2 : Continuous fun v : ℝ × ℝ => (((v, 1), 0) : ((ℝ × ℝ) × ℝ) × ℂ) := by fun_prop
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.mem_nhds_iff.1 (h2.continuousAt.preimage_mem_nhds
    (Φ.open_source.mem_nhds hΦs))
  obtain ⟨κ, hκ, hκP⟩ := Metric.mem_nhds_iff.1 hP
  have hΦc {v : ℝ × ℝ} : Φ ((v, 1), 0) = φ v := by simp [hΦ, H]
  have hC : IsClosed (φ '' (closedBall 0 ε \ ball 0 δ)) :=
    (((isCompact_closedBall _ _).diff isOpen_ball).image hφ.continuous).isClosed
  have hxt {q} (hq : q ∉ φ '' (closedBall 0 ε \ ball 0 δ)) (hqP : q ∈ P ∩ U) :
      ∃ v, ((v, 1), 0) ∈ Φ.source ∧ φ v = q := by
    obtain ⟨v, hv, rfl⟩ := (h1.subset hqP).1
    exact ⟨v, hδΦ (by_contra fun h => hq ⟨v, ⟨ball_subset_closedBall hv, h⟩, rfl⟩), rfl⟩
  refine ⟨(Φ.target ∩ Φ.symm ⁻¹' ((ball 0 κ ×ˢ Ioi 0) ×ˢ univ)) ∩
    ((φ '' (closedBall 0 ε \ ball 0 δ))ᶜ ∩ U), fun t x => (Φ.symm (t, x)).2, ⟨⟨?_, ?_⟩, ?_, hpU⟩,
      (Φ.symm.isOpen_inter_preimage ((isOpen_ball.prod isOpen_Ioi).prod isOpen_univ)).inter
        (hC.isOpen_compl.inter hU), ?_, fun t x hx hq => ⟨fun h2 => ?_, fun h2 => ?_⟩,
          fun q hq z => ?_⟩
  · exact h0 ▸ hΦc ▸ Φ.map_source hΦs
  · rw [mem_preimage, ← h0, ← hΦc, Φ.left_inv hΦs]
    exact ⟨⟨mem_ball_self hκ, mem_Ioi.2 one_pos⟩, mem_univ _⟩
  · rintro ⟨v, hv, h2⟩
    exact hv.2 (hinj hv.1 (mem_closedBall_self hε.le) (h2.trans h0.symm) ▸ mem_ball_self hδ)
  · exact (contDiff_snd.comp_contDiffOn hΦ2).comp (contDiffOn_toCylinder.mono fun q hq => hq.1)
      fun q hq => hq.2.1.1
  · have h3 := (Φ.right_inv hq.1.1).symm.trans (hΦ _)
    obtain ⟨⟨h4, h5⟩, -⟩ := hq.1.2
    simp only [H, h2, map_zero, add_zero] at h3
    have h6 := hκP h4
    have h7 : (Φ.symm (t, x)).1.2 = 1 := by
      have h8 := congrArg (fun q : ℝ × ℍ[ℝ] => ‖q.2‖) h3
      rwa [norm_smul, h.2.1 _ h6, mul_one, hx, Real.norm_of_nonneg (le_of_lt h5), eq_comm] at h8
    rw [h3, h7, one_smul]
    exact h6
  · obtain ⟨v, hv, h3⟩ := hxt hq.2.1 ⟨h2, hq.2.2⟩
    change (Φ.symm (t, x)).2 = 0
    rw [← h3, ← hΦc, Φ.left_inv hv]
  · obtain ⟨v, hv, rfl⟩ := hxt hq.2.2.1 ⟨hq.1, hq.2.2.2⟩
    have h2 := h.2.1 _ hq.1
    obtain ⟨c, hc, -⟩ := exists_ofComponents_eq h2 (v := -⟪(φ v).2, (K z).2⟫ • (0, (φ v).2) + K z)
      (by simp [inner_add_right, inner_smul_right, h2])
    have h3 : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm (φ v)) (Φ ((v, 1), 0)) :=
      hΦc.symm ▸ ((hΦ2.contDiffAt (Φ.open_target.mem_nhds hq.2.1.1)).differentiableAt
        (by simp)).hasFDerivAt
    have h4 : HasFDerivAt Φ (fderiv ℝ H ((v, 1), 0)) ((v, 1), 0) :=
      (hH.differentiable (by simp) _).hasFDerivAt.congr_of_eventuallyEq (.of_forall hΦ)
    have h5 := (h3.comp _ h4).unique ((hasFDerivAt_id _).congr_of_eventuallyEq
      (mem_of_superset (Φ.open_source.mem_nhds hv) fun q hq => Φ.left_inv hq))
    rw [hΦc] at h3
    refine ⟨c, (surfaceDeriv_eq_of_hasFDerivAt (hasFDerivAt_snd.comp (φ v) h3) c).trans ?_⟩
    have h6 := congrArg (fun M : ((ℝ × ℝ) × ℝ) × ℂ →L[ℝ] ((ℝ × ℝ) × ℝ) × ℂ =>
      (M ((0, -⟪(φ v).2, (K z).2⟫), z)).2) h5
    simpa [hc, hHd] using h6

end SingularInstanton
