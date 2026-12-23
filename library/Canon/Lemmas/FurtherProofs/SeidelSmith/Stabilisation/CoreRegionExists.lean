import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.BlockPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterSphere
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CoreChart
import Canon.Lemmas.StatementNotions.Tubes.Chart

/-!
# The region near the double locus exists

The coordinates near the double locus are defined on a neighbourhood of any bounded part of it.
When the three points are close enough, this neighbourhood contains the points of the fibre that are
not too far away and where the value of the polynomial at the place of the three points is small,
and it contains the sphere bundles.

## Main results

* `SeidelSmith.exists_isCoreRegion`
-/

open Filter Function Matrix Metric Polynomial FurtherProofs.SeidelSmith Set SymplecticKhovanov
  Topology
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {i : Fin n} {A : Set (Slice n)}

/-- The matrices of the spheres are small when the three points are close. -/
theorem eventually_clusterMatrix_mem (i : Fin n) (ε : ℝ) (hA : IsCompact A)
    {W : Set (Slice n × Matrix (Fin 2) (Fin 2) ℂ)} (hW : IsOpen W) (hAW : ∀ Q ∈ A, (Q, 0) ∈ W) :
    ∀ᶠ η : ℝ in 𝓝 0, ∀ x ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (x.1, clusterMatrix ε η (coreProjection i x.1) x.2) ∈ W := by
  have h1 : Continuous fun x : ℝ × (Slice n × EuclideanSpace ℝ (Fin 3)) =>
      coreProjection i x.2.1 :=
    (contDiff_coreProjection i).continuous.comp (continuous_fst.comp continuous_snd)
  have h2 := contDiff_splitPauli.continuous.comp (h1.prodMk (continuous_snd.comp continuous_snd))
  have h3 := contDiff_splitEntry.continuous.comp (h1.prodMk (continuous_snd.comp continuous_snd))
  simp only [comp_def] at h2 h3
  have h4 : Continuous fun x : ℝ × (Slice n × EuclideanSpace ℝ (Fin 3)) =>
      (x.2.1, clusterMatrix ε x.1 (coreProjection i x.2.1) x.2.2) := by
    simp only [clusterMatrix, blockMatrix]
    fun_prop
  refine (hA.prod (isCompact_sphere 0 1)).eventually_forall_of_forall_eventually fun x hx =>
    h4.continuousAt.preimage_mem_nhds (hW.mem_nhds ?_)
  have h5 : clusterMatrix ε 0 (coreProjection i x.1) x.2 = 0 := by
    simp [clusterMatrix, blockMatrix]
  rw [h5]
  exact hAW x.1 hx.1

/-- The sum over a tuple with a pair inserted. -/
theorem sum_insertPair (z : Fin (2 * n) → ℂ) (p q : ℂ) :
    ∑ k, insertPair z p q k = p + q + ∑ k, z k :=
  Multiplicative.ofAdd.injective (by
    simpa only [ofAdd_sum, ofAdd_add] using prod_insertPair Multiplicative.ofAdd z p q)

/-- The other points are roots of the determinant. -/
theorem eval_det_closePoints {η : ℝ} {y : Slice (n + 1)}
    (hy : y ∈ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ))) {k : Fin (2 * n)}
    (hk : k ≠ ⟨i.val, by omega⟩) :
    (blockPolynomial y).det.eval (withPoint i 0 k + place (withPoint i 0)) = 0 := by
  have hs : ∑ k, insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ) k = ∑ k, withPoint i 0 k := by
    rw [sum_insertPair, withPoint, withPoint, Finset.sum_update_of_mem (Finset.mem_univ _),
      Finset.sum_update_of_mem (Finset.mem_univ _)]
    ring
  rw [det_blockPolynomial_of_mem_fibre hy hs, prod_closePoints]
  refine (taylor_eval _ _ _).trans ?_
  rw [add_neg_cancel_right, eval_mul, eval_prod,
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) (by simp), mul_zero]

/-- **The coordinates near a compact part of the double locus.** -/
theorem exists_isClusterRegion (hi : Injective (withPoint i 0)) (hA : IsCompact A)
    (hA' : A ⊆ fibre n (withPoint i 0)) :
    ∃ (W : Set (Slice n × Matrix (Fin 2) (Fin 2) ℂ))
      (G : Slice (n + 1) → Slice n × Matrix (Fin 2) (Fin 2) ℂ), IsOpen W ∧
      (∀ Q ∈ A, (Q, 0) ∈ W) ∧ IsClusterRegion i (coreChart i '' W) G ∧
        ∀ z ∈ W, G (coreChart i z) = z := by
  have hn : 1 ≤ n := by have := i.2; omega
  have h0 : withPoint i 0 ⟨i.val, by omega⟩ = 0 := withPoint_self i 0
  have hf := contDiff_coreChart i
  have hfr : ContDiff ℝ ∞ (coreChart i) := (hf.restrict_scalars ℝ).of_le le_top
  have hr : ∀ z, fderiv ℝ (coreChart i) z = (fderiv ℂ (coreChart i) z).restrictScalars ℝ :=
    fun z => (hf.differentiable (by simp) z).fderiv_restrictScalars ℝ
  have hnear : ∀ z ∈ A ×ˢ {(0 : Matrix (Fin 2) (Fin 2) ℂ)}, z ∈ interior
      {z : Slice n × Matrix (Fin 2) (Fin 2) ℂ | (∀ k ≠ (⟨i.val, by omega⟩ : Fin (2 * n)),
        (blockPolynomial (coreChart i z)).det.eval (withPoint i 0 k + place (withPoint i 0)) = 0) →
          z.1 ∈ fibre n (withPoint i 0)} := by
    rintro ⟨Q, m⟩ ⟨hQ, hm⟩
    obtain rfl : m = 0 := hm
    have h1 := eventually_mem_fibre_of_eval hn hi (fun k hk h => hk (hi (h.trans h0.symm))) (hA' hQ)
    rw [h0] at h1
    exact mem_interior_iff_mem_nhds.2 h1
  have hb : ∀ z ∈ A ×ˢ {(0 : Matrix (Fin 2) (Fin 2) ℂ)}, Bijective (fderiv ℝ (coreChart i) z) := by
    rintro ⟨Q, m⟩ ⟨hQ, hm⟩
    obtain rfl : m = 0 := hm
    rw [hr]
    exact (isCoreChart_coreChart hi).bijective 0 ⟨le_rfl, zero_le_one⟩ Q (hA' hQ)
  have hinj : InjOn (coreChart i) (A ×ˢ {(0 : Matrix (Fin 2) (Fin 2) ℂ)}) := by
    rintro ⟨Q, m⟩ ⟨-, hm⟩ ⟨Q', m'⟩ ⟨-, hm'⟩ h
    obtain rfl : m = 0 := hm
    obtain rfl : m' = 0 := hm'
    rw [coreChart, coreChart, cubicChart_zero (t := 0), cubicChart_zero (t := 0)] at h
    rw [injective_linearChart_zero hn _ _ _ _ h]
  obtain ⟨W, hW, hAW, hWO, hinj, hO, -, hG, hb⟩ := StatementNotions.Tubes.exists_chart_nhdsSet
    (hA.prod isCompact_singleton) (.of_forall fun z => hfr.contDiffAt) hb hinj isOpen_interior hnear
  have hGf : ∀ z ∈ W, invFunOn (coreChart i) W (coreChart i z) = z := fun z hz =>
    hinj.leftInvOn_invFunOn hz
  refine ⟨W, invFunOn (coreChart i) W, hW, fun Q hQ => hAW ⟨hQ, rfl⟩, ⟨hO, hG, ?_, ?_, ?_⟩, hGf⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : Bijective (fderiv ℝ (coreChart i) z) := hb z hz
    rw [hr] at h1
    let L := (LinearEquiv.ofBijective (fderiv ℂ (coreChart i) z).toLinearMap
      h1).toContinuousLinearEquiv
    have h2 : HasFDerivAt (coreChart i) (L : _ →L[ℂ] _)
        (invFunOn (coreChart i) W (coreChart i z)) := by
      rw [hGf z hz]
      exact (hf.differentiable (by simp) z).hasFDerivAt
    refine (HasFDerivAt.of_local_left_inverse (hG.continuousOn.continuousAt
      (hO.mem_nhds (mem_image_of_mem _ hz))) h2 ?_).differentiableAt.differentiableWithinAt
    filter_upwards [hO.mem_nhds (mem_image_of_mem _ hz)] with y hy
    exact invFunOn_eq hy
  · exact fun y hy => invFunOn_eq hy
  · rintro η _ ⟨⟨z, hz, rfl⟩, hy⟩
    rw [hGf z hz]
    exact interior_subset (hWO hz) fun k hk => eval_det_closePoints hy hk

/-- The polynomial in the limit. -/
theorem prod_closePoints_zero (i : Fin n) :
    ∏ k, (X - C (insertPair (withPoint i (-(0 : ℝ) : ℂ)) 0 ((0 : ℝ) : ℂ) k)) =
      X ^ 2 * ∏ k, (X - C (withPoint i 0 k)) := by
  rw [prod_closePoints, ← Finset.mul_prod_erase _ (fun k => X - C (withPoint i 0 k))
    (Finset.mem_univ (⟨i.val, by omega⟩ : Fin (2 * n))), withPoint_self]
  simp only [Complex.ofReal_zero, C_0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

/-- The points depend continuously on their distance. -/
theorem continuous_closePoints (i : Fin n) :
    Continuous fun η : ℝ => insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ) :=
  continuous_pi fun k => by
    have h1 : Continuous fun η : ℝ => withPoint i (-η : ℂ) :=
      continuous_const.update _ Complex.continuous_ofReal.neg
    unfold insertPair
    split_ifs
    · exact (continuous_apply _).comp h1
    · exact continuous_const
    · exact Complex.continuous_ofReal
    · exact (continuous_apply _).comp h1

/-- Bounded points of the fibres are near the double locus where the value of the polynomial at the
place of the three points is small. -/
theorem exists_mem_of_norm_placeValue (i : Fin n) (R : ℝ) :
    ∃ M : ℝ, ∀ O : Set (Slice (n + 1)), IsOpen O →
      (∀ Q ∈ fibre n (withPoint i 0), ‖Q‖ ≤ M → coreChart i (Q, 0) ∈ O) →
        ∃ δ > 0, ∀ η ∈ Icc (0 : ℝ) 1,
          ∀ y ∈ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)), ‖y‖ ≤ R →
            η + ‖placeValue (place (withPoint i 0)) y‖ < δ → y ∈ O := by
  obtain ⟨M, hM⟩ := exists_linearChart_eq_of_norm_le (P := Unit) (by have := i.2; omega)
    isCompact_univ (continuous_const (y := withPoint i 0)) (fun _ _ => prod_closePoints_zero i) R
  refine ⟨M, fun O hO hMO => ?_⟩
  have hT := (isCompact_fibre (Nat.le_add_left 1 n) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (continuous_closePoints i) R).inter_right (hO.isClosed_compl.preimage continuous_snd)
  have hv : Continuous fun x : ℝ × Slice (n + 1) =>
      x.1 + ‖placeValue (place (withPoint i 0)) x.2‖ :=
    continuous_fst.add (contDiff_placeValue.continuous.comp
      (continuous_const.prodMk continuous_snd)).norm
  obtain ⟨δ, hδ, h⟩ := hT.exists_forall_le' hv.continuousOn (a := 0)
    fun x ⟨⟨hx0, hx, hxR⟩, hxO⟩ => by
      refine (add_nonneg hx0.1 (norm_nonneg _)).lt_of_ne fun h0 => hxO ?_
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg hx0.1 (norm_nonneg _)).1 h0.symm
      rw [h1] at hx
      obtain ⟨Q, hQ, hQM, hQx⟩ := hM () trivial x.2 hx (norm_eq_zero.1 h2) hxR
      have h3 := hMO Q hQ hQM
      rw [coreChart, cubicChart_zero (t := 0), hQx] at h3
      exact h3
  exact ⟨δ, hδ, fun η hη y hy hyR hlt => by_contra fun hyO =>
    hlt.not_ge (h (η, y) ⟨⟨hη, hy, hyR⟩, hyO⟩)⟩

/-- **The region near the double locus**, with a function `Θ` that confines discs to it. -/
theorem exists_isCoreRegion (hi : Injective (withPoint i 0)) (hA : IsCompact A)
    (hA' : A ⊆ fibre n (withPoint i 0)) :
    ∃ (O : Set (Slice (n + 1))) (G : Slice (n + 1) → Slice n × Matrix (Fin 2) (Fin 2) ℂ)
      (Θ : Slice (n + 1) → Slice (n + 1) × EuclideanSpace ℂ (Fin 2 × Fin 2)) (R : ℝ),
      IsClusterRegion i O G ∧ Differentiable ℂ Θ ∧ (∀ y, ‖y‖ ≤ ‖Θ y‖) ∧ ∀ᶠ η : ℝ in 𝓝[>] 0,
        (∀ y ∈ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)), ‖Θ y‖ ≤ R → y ∈ O) ∧
        ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ B ⊆ A,
          LiesInRegion i O G ε η B ∧ ∀ y ∈ clusterSphere i ε η B, ‖Θ y‖ < R := by
  have hn : 1 ≤ n := by have := i.2; omega
  have hf := (contDiff_coreChart i).continuous
  obtain ⟨R, hR⟩ := hA.exists_bound_of_continuousOn (f := fun Q => coreChart i (Q, 0))
    (hf.comp (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨M, hM⟩ := exists_mem_of_norm_placeValue i (R + 1)
  obtain ⟨W, G, hW, hAW, hG, hGW⟩ := exists_isClusterRegion hi (A := A ∪ Prod.snd ''
    {x : Unit × Slice n | x.1 ∈ univ ∧ x.2 ∈ fibre n (withPoint i 0) ∧ ‖x.2‖ ≤ M})
    (hA.union ((isCompact_fibre hn isCompact_univ continuous_const M).image continuous_snd))
    (union_subset hA' (by
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2.1))
  obtain ⟨δ, hδ, h⟩ := hM _ hG.isOpen fun Q hQ hQM =>
    mem_image_of_mem _ (hAW Q (.inr ⟨((), Q), ⟨trivial, hQ, hQM⟩, rfl⟩))
  have hμ : 0 < (|R + 1| + 1) / (δ / 2) := by positivity
  obtain ⟨μ, hμδ⟩ : ∃ μ : ℂ, μ = ((|R + 1| + 1) / (δ / 2) : ℝ) := ⟨_, rfl⟩
  have hv : Differentiable ℂ fun y : Slice (n + 1) => placeValue (place (withPoint i 0)) y :=
    (contDiff_placeValue.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Slice (n + 1) → Slice (n + 1) × EuclideanSpace ℂ (Fin 2 × Fin 2),
      ∀ y, Θ y = (y, μ • placeValue (place (withPoint i 0)) y) := ⟨_, fun _ => rfl⟩
  have hΘd : Differentiable ℂ Θ := by
    rw [funext hΘ]
    exact differentiable_id.prodMk (hv.const_smul μ)
  refine ⟨_, G, Θ, R + 1, hG, hΘd, fun y => ?_, ?_⟩
  · rw [hΘ]
    exact norm_fst_le (y, μ • placeValue (place (withPoint i 0)) y)
  have hW' : IsOpen (W ∩ {z | ‖Θ (coreChart i z)‖ < R + 1}) :=
    hW.inter (isOpen_lt (hΘd.continuous.comp hf).norm continuous_const)
  have hAW' : ∀ Q ∈ A, (Q, 0) ∈ W ∩ {z | ‖Θ (coreChart i z)‖ < R + 1} := fun Q hQ => by
    have h1 : placeValue (place (withPoint i 0)) (coreChart i (Q, 0)) = 0 := by
      rw [coreChart, cubicChart_zero (t := 0)]
      ext a
      simp [placeValue, blockPolynomial_linearChart_zero hn]
    have h2 : ‖coreChart i (Q, 0)‖ ≤ R := hR Q hQ
    refine ⟨hAW Q (.inl hQ), ?_⟩
    rw [mem_ofPred_eq, hΘ, h1, smul_zero, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    linarith
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_clusterMatrix_mem i 1 hA hW' hAW'),
    nhdsWithin_le_nhds (eventually_clusterMatrix_mem i (-1) hA hW' hAW'),
    nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hδ)), nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
    with η hη h1 h2 h3 h4
  refine ⟨fun y hy hyR => ?_, fun ε hε B hB => ?_⟩
  · rw [hΘ, Prod.norm_mk, max_le_iff, norm_smul, hμδ, Complex.norm_of_nonneg hμ.le] at hyR
    refine h η ⟨le_of_lt hη, le_of_lt h4⟩ y hy hyR.1 ?_
    have h5 : ‖placeValue (place (withPoint i 0)) y‖ < δ / 2 := by
      by_contra! h5
      have h6 := (mul_le_mul_of_nonneg_left h5 hμ.le).trans hyR.2
      rw [div_mul_cancel₀ _ (half_pos hδ).ne'] at h6
      linarith [le_abs_self (R + 1)]
    have h6 : η < δ / 2 := h3
    linarith
  · have h5 : ∀ x ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (x.1, clusterMatrix ε η (coreProjection i x.1) x.2) ∈
          W ∩ {z | ‖Θ (coreChart i z)‖ < R + 1} := by
      rcases hε with rfl | rfl
      · exact h1
      · exact h2
    rw [LiesInRegion, clusterSphere_eq_image hi hε hη (hB.trans hA')]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hxA := h5 x ⟨hB hx.1, hx.2⟩
      obtain ⟨h6, h7⟩ := coreProjection_spec hi (hA' (hB hx.1))
      simp only [hGW _ hxA.1]
      exact ⟨mem_image_of_mem _ hxA.1, hx.1,
        clusterMatrix_spec h6 h7 hε hη (mem_sphere_zero_iff_norm.1 hx.2)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (h5 x ⟨hB hx.1, hx.2⟩).2

end SeidelSmith
