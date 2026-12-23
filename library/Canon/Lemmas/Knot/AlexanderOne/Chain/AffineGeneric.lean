/-
Regular zeros, or none, for almost all values of a parameter that enters affinely.
-/
import Canon.Lemmas.DiscEmbedding.GeneralPositionCutoff

/-!
# Regular zeros of an affine family of equations

A family `u ↦ F u + Λ u t` of systems of as many equations as unknowns, affine in the parameter
`t`, has only regular zeros for almost every `t` on every open set on which one block of the
parameter enters by an invertible scalar.  The zeros are the graph of `t` as a function of `u` and
the other blocks, and the critical values of that function form a null set.  With more equations
than unknowns there are no zeros at all where a block enters invertibly.

## Main results

* `Knot.AlexanderOne.Chain.ae_forall_injective_fderiv_affine`
* `Knot.AlexanderOne.Chain.ae_forall_ne_zero_affine`
* `Knot.AlexanderOne.Chain.ae_forall_ne_zero_of_surjective`
-/

open Set MeasureTheory Function Module

namespace Knot.AlexanderOne.Chain

variable {P W T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] [MeasurableSpace T]
  [BorelSpace T]

omit [FiniteDimensional ℝ W] in
/-- For almost every parameter all zeros in `S` of the affine family are regular, if on the image
of `i`, which has the left inverse `π`, the parameter enters by the nonzero scalar `c u`. -/
theorem ae_forall_injective_fderiv_affine (μ : Measure T) [μ.IsAddHaarMeasure] {S : Set P}
    (hS : IsOpen S) {F : P → W} {Λ : P → T →L[ℝ] W} {c : P → ℝ} (hF : DifferentiableOn ℝ F S)
    (hΛ : DifferentiableOn ℝ Λ S) (hc : DifferentiableOn ℝ c S) (hc0 : ∀ u ∈ S, c u ≠ 0)
    (i : W →L[ℝ] T) (π : T →L[ℝ] W) (hπ : ∀ w, π (i w) = w)
    (hi : ∀ u ∈ S, ∀ w, Λ u (i w) = c u • w) (hdim : finrank ℝ P = finrank ℝ W) :
    ∀ᵐ t ∂μ, ∀ u ∈ S, F u + Λ u t = 0 → Injective (fderiv ℝ (fun u => F u + Λ u t) u) := by
  have hsurj : Surjective π := fun w => ⟨i w, hπ w⟩
  have hrank : finrank ℝ (P × LinearMap.ker (π : T →ₗ[ℝ] W)) = finrank ℝ T := by
    rw [finrank_prod, hdim, ← LinearMap.finrank_range_add_finrank_ker (π : T →ₗ[ℝ] W),
      LinearMap.range_eq_top.2 hsurj, finrank_top]
  set O := LinearMap.ker (π : T →ₗ[ℝ] W)
  set K : P × O → W := fun p => (c p.1)⁻¹ • (F p.1 + Λ p.1 (p.2 : T)) with hK
  set Φ : P × O → T := fun p => (p.2 : T) - i (K p) with hΦ
  have hSo : IsOpen (S ×ˢ (univ : Set O)) := hS.prod isOpen_univ
  have hKd : ∀ p ∈ S ×ˢ (univ : Set O), DifferentiableAt ℝ K p := fun p hp => by
    have hn := hS.mem_nhds hp.1
    exact (((hc.differentiableAt hn).comp p differentiableAt_fst).fun_inv (hc0 _ hp.1)).smul
      (((hF.differentiableAt hn).comp p differentiableAt_fst).add
        (((hΛ.differentiableAt hn).comp p differentiableAt_fst).clm_apply
          (O.subtypeL.differentiableAt.comp p differentiableAt_snd)))
  have hΦd : DifferentiableOn ℝ Φ (S ×ˢ univ) := fun p hp =>
    ((O.subtypeL.differentiableAt.comp p differentiableAt_snd).sub
      (i.differentiableAt.comp p (hKd p hp))).differentiableWithinAt
  filter_upwards [DiscEmbedding.ae_forall_injective_fderiv μ hSo hΦd hrank] with t ht u hu hzero
  have ho : t - i (π t) ∈ O := by
    show π (t - i (π t)) = 0
    rw [map_sub, hπ, sub_self]
  set p : P × O := (u, ⟨t - i (π t), ho⟩) with hp
  have hsplit : ∀ v ∈ S, Λ v t = Λ v (t - i (π t)) + c v • π t := fun v hv => by
    rw [map_sub, hi v hv, sub_add_cancel]
  have hKt : K p + π t = 0 := by
    have h : F u + Λ u (t - i (π t)) = -(c u • π t) := by
      rw [eq_neg_iff_add_eq_zero, add_assoc, ← hsplit u hu, hzero]
    simp only [hK, hp]
    rw [h, smul_neg, smul_smul, inv_mul_cancel₀ (hc0 u hu), one_smul, neg_add_cancel]
  have hΦp : Φ p = t := by
    simp only [hΦ, hp] at hKt ⊢
    rw [eq_neg_of_add_eq_zero_left hKt, map_neg]
    abel
  have hinj := ht p ⟨hu, mem_univ _⟩ hΦp
  set K' := (fderiv ℝ K p).comp (ContinuousLinearMap.inl ℝ P O)
  have hk : HasFDerivAt (fun v => K (v, p.2)) K' u :=
    (hKd p ⟨hu, mem_univ _⟩).hasFDerivAt.comp (f := fun v => (v, p.2)) u
      (hasFDerivAt_prodMk_left u p.2)
  have hcd := (hc.differentiableAt (hS.mem_nhds hu)).hasFDerivAt
  have hD : HasFDerivAt (fun v => F v + Λ v t) (c u • K') u := by
    have h := hcd.fun_smul (hk.add_const (π t))
    have hz : K (u, p.2) + π t = 0 := hKt
    rw [hz] at h
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext v
      simp
    · filter_upwards [hS.mem_nhds hu] with v hv
      simp only [hK, hp]
      rw [hsplit v hv, smul_add, smul_smul, mul_inv_cancel₀ (hc0 v hv), one_smul, add_assoc]
  have hΦu : HasFDerivAt (fun v => Φ (v, p.2))
      ((fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ P O)) u :=
    (hΦd.differentiableAt (hSo.mem_nhds ⟨hu, mem_univ _⟩)).hasFDerivAt.comp
      (f := fun v => (v, p.2)) u (hasFDerivAt_prodMk_left u p.2)
  have heq := hΦu.unique ((hasFDerivAt_const (p.2 : T) u).sub (i.hasFDerivAt.comp u hk))
  rw [hD.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : K' v = 0 := (smul_eq_zero.1 (by simpa using hv)).resolve_left (hc0 u hu)
  have h := hinj (a₁ := (v, 0)) (a₂ := 0) (by
    rw [map_zero]
    have := congrArg (fun L : P →L[ℝ] T => L v) heq
    simpa [hv'] using this)
  exact congrArg Prod.fst h

omit [FiniteDimensional ℝ W] in
/-- For almost every parameter the affine family has no zero in `S`, if it has more equations than
unknowns and `J` inverts, differentiably on `S`, the way in which the parameter enters on the
image of `i`, which has the left inverse `π`. -/
theorem ae_forall_ne_zero_affine (μ : Measure T) [μ.IsAddHaarMeasure] {S : Set P}
    (hS : IsOpen S) {F : P → W} {Λ : P → T →L[ℝ] W} {J : P → W →L[ℝ] W}
    (hF : DifferentiableOn ℝ F S) (hΛ : DifferentiableOn ℝ Λ S) (hJ : DifferentiableOn ℝ J S)
    (i : W →L[ℝ] T) (π : T →L[ℝ] W) (hπ : ∀ w, π (i w) = w)
    (hi : ∀ u ∈ S, ∀ w, J u (Λ u (i w)) = w) (hdim : finrank ℝ P < finrank ℝ W) :
    ∀ᵐ t ∂μ, ∀ u ∈ S, F u + Λ u t ≠ 0 := by
  have hsurj : Surjective π := fun w => ⟨i w, hπ w⟩
  set O := LinearMap.ker (π : T →ₗ[ℝ] W)
  have hrank : finrank ℝ (P × O) < finrank ℝ T := by
    rw [finrank_prod, ← LinearMap.finrank_range_add_finrank_ker (π : T →ₗ[ℝ] W),
      LinearMap.range_eq_top.2 hsurj, finrank_top]
    exact Nat.add_lt_add_right hdim _
  set Φ : P × O → T := fun p => (p.2 : T) - i (J p.1 (F p.1 + Λ p.1 (p.2 : T))) with hΦ
  have hΦd : DifferentiableOn ℝ Φ (S ×ˢ univ) := fun p hp => by
    have hn := hS.mem_nhds hp.1
    exact ((O.subtypeL.differentiableAt.comp p differentiableAt_snd).sub
      (i.differentiableAt.comp p (((hJ.differentiableAt hn).comp p differentiableAt_fst).clm_apply
        (((hF.differentiableAt hn).comp p differentiableAt_fst).add
          (((hΛ.differentiableAt hn).comp p differentiableAt_fst).clm_apply
            (O.subtypeL.differentiableAt.comp p differentiableAt_snd)))))).differentiableWithinAt
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (DiscEmbedding.measure_image_eq_zero_of_finrank_lt μ (hS.prod isOpen_univ) hΦd hrank)]
    with t ht u hu hzero
  have ho : t - i (π t) ∈ O := by
    show π (t - i (π t)) = 0
    rw [map_sub, hπ, sub_self]
  refine ht ⟨(u, ⟨t - i (π t), ho⟩), ⟨hu, mem_univ _⟩, ?_⟩
  have h : F u + Λ u (t - i (π t)) = -Λ u (i (π t)) := by
    rw [map_sub, ← add_sub_assoc, hzero, zero_sub]
  show t - i (π t) - i (J u (F u + Λ u (t - i (π t)))) = t
  rw [h, map_neg, map_neg, hi u hu, sub_neg_eq_add, sub_add_cancel]

/-- **More equations than unknowns.**  For almost every parameter the affine family has no zero at
which the parameter enters surjectively. -/
theorem ae_forall_ne_zero_of_surjective (μ : Measure T) [μ.IsAddHaarMeasure] {S : Set P}
    (hS : IsOpen S) {F : P → W} {Λ : P → T →L[ℝ] W}
    (hF : DifferentiableOn ℝ F S) (hΛ : DifferentiableOn ℝ Λ S)
    (hdim : finrank ℝ P < finrank ℝ W) :
    ∀ᵐ t ∂μ, ∀ u ∈ S, Surjective (Λ u) → F u + Λ u t ≠ 0 := by
  let b := finBasis ℝ T
  let b' := finBasis ℝ W
  -- the block of the parameter spanned by some vectors of the basis
  let i : (Fin (finrank ℝ W) → Fin (finrank ℝ T)) → W →L[ℝ] T :=
    fun σ => (b'.constr ℝ (b ∘ σ)).toContinuousLinearMap
  have key : ∀ᵐ t ∂μ, ∀ σ, ∀ u ∈ S, IsUnit ((Λ u).comp (i σ)) → F u + Λ u t ≠ 0 := by
    refine ae_all_iff.2 fun σ => ?_
    by_cases hσ : Injective (i σ)
    · obtain ⟨π, hπ⟩ :=
        LinearMap.exists_leftInverse_of_injective (i σ).toLinearMap (LinearMap.ker_eq_bot.2 hσ)
      have hA : DifferentiableOn ℝ (fun u => (Λ u).comp (i σ)) S :=
        hΛ.clm_comp (differentiableOn_const _)
      have h := ae_forall_ne_zero_affine μ (S := S ∩ {u | IsUnit ((Λ u).comp (i σ))})
        (J := fun u => Ring.inverse ((Λ u).comp (i σ)))
        (hA.continuousOn.isOpen_inter_preimage hS Units.isOpen)
        (hF.mono inter_subset_left) (hΛ.mono inter_subset_left)
        (fun u hu => (DifferentiableAt.comp (g := Ring.inverse) u
          (differentiableAt_inverse (𝕜 := ℝ) hu.2)
          (hA.differentiableAt (hS.mem_nhds hu.1))).differentiableWithinAt)
        (i σ) π.toContinuousLinearMap (fun w => LinearMap.congr_fun hπ w)
        (fun u hu w => DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu.2) w) hdim
      filter_upwards [h] with t h u hu hunit using h u ⟨hu, hunit⟩
    · exact ae_of_all μ fun t u _ hunit => absurd (Injective.of_comp (f := Λ u)
        (ContinuousLinearMap.isUnit_iff_bijective.1 hunit).1) hσ
  filter_upwards [key] with t ht u hu hsurj
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ (Λ u ∘ b)
  rw [show Λ u ∘ b = (Λ u).toLinearMap ∘ b from rfl, range_comp _ b, Submodule.span_image,
    b.span_eq, Submodule.map_top, LinearMap.range_eq_top.2 hsurj] at hspan
  let B := Basis.mk hli hspan.ge
  let e := b'.indexEquiv B
  refine ht (a ∘ e) u hu (ContinuousLinearMap.isUnit_iff_bijective.2 ?_)
  rw [show ⇑((Λ u).comp (i (a ∘ e))) = ⇑(b'.equiv B e) from funext (DFunLike.congr_fun
    (show ((Λ u).comp (i (a ∘ e))).toLinearMap = (b'.equiv B e).toLinearMap from
      b'.ext fun k => by simp [i, B, Basis.equiv_apply]))]
  exact (b'.equiv B e).bijective

end Knot.AlexanderOne.Chain
