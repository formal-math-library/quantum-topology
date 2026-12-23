/-
Regions with Legendrian edge on surfaces.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.LiouvilleField

/-!
# Regions with Legendrian edge

Where the derivative of a one-form on a closed surface is an area form, loops on which the one-form
vanishes do not bound a region: the Liouville field is tangent to them, so its flow, which enlarges
the area, would carry the region into itself.

## Main results

* `FurtherProofs.ContactClass.not_closure_subset_of_legendrian`: there is no such region.
-/

open Set Function Filter Module Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace X]

/-- **Legendrian loops do not close off a region.**  In the open set `U` of a closed surface the
derivative of the one-form `b` has no zeros, and there are loops in `U` on which `b` vanishes.  Then
the closure of a component of the rest of `U` leaves `U`.  A loop may have a corner at its end, but
no cusp. -/
theorem not_closure_subset_of_legendrian (o : Manifold.Orientation (𝓡 2) X)
    {b : (x : X) → TangentSpace (𝓡 2) x [⋀^Fin 1]→L[ℝ] ℝ} (hb : Manifold.IsSmoothForm (𝓡 2) b)
    {U : Set X} (hU : IsOpen U) (hD : ∀ x ∈ U, Manifold.extDeriv (𝓡 2) b x ≠ 0) {κ : Type*}
    [Finite κ] {γ : κ → ℝ → X} (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ i))
    (hγ' : ∀ i u, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ i) u (1 : ℝ) ≠ 0) (hγU : ∀ i u, γ i u ∈ U)
    (h01 : ∀ i, γ i 1 = γ i 0)
    (hleg : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, b (γ i u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ i) u (1 : ℝ)] = 0)
    (hs : ∀ i, (∃ r : ℝ, (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ i) 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      r • (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ i) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) →
        ∀ᶠ s in 𝓝 (0 : ℝ), γ i (1 + s) = γ i s)
    {x : X} (hx : x ∈ U \ ⋃ i, γ i '' Icc 0 1) :
    ¬closure (connectedComponentIn (U \ ⋃ i, γ i '' Icc 0 1) x) ⊆ U := fun hWU => by
  have hΓc : IsClosed (⋃ i, γ i '' Icc (0 : ℝ) 1) := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image (hγ i).continuous).isClosed
  set Γ := ⋃ i, γ i '' Icc (0 : ℝ) 1
  set W := connectedComponentIn (U \ Γ) x
  have hΓU : Γ ⊆ U := iUnion_subset fun i => by
    rintro _ ⟨u, -, rfl⟩
    exact hγU i u
  obtain ⟨Y, hY, hbY⟩ := exists_liouvilleField hb (isClosed_closure.union hΓc)
    fun y hy => hD y (union_subset hWU hΓU hy)
  obtain ⟨φ, hφ, hφ0, hφc, hadd, -, -, hun⟩ := Manifold.exists_contMDiff_flow hY isCompact_univ
    (fun y _ => BoundarylessManifold.isInteriorPoint) fun y hy => absurd (mem_univ y) hy
  -- the flow keeps the loops
  have htan : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∃ c : ℝ,
      Y (γ i u) = c • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ i) u (1 : ℝ) := fun i u hu => by
    have h2 : γ i u ∈ Γ := mem_iUnion.2 ⟨i, u, hu, rfl⟩
    exact exists_eq_smul_of_apply_eq_zero (hD _ (hΓU h2)) (hγ' i u)
      ((hbY _ (.inr h2) _).trans (hleg i u hu))
  have hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, γ i u ∈ Γ := fun i u hu => mem_iUnion.2 ⟨i, u, hu, rfl⟩
  have hΓ : ∀ y ∈ Γ, ∀ᶠ s in 𝓝 (0 : ℝ), φ s y ∈ Γ := by
    intro y hy
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hy
    by_cases hu' : u ∈ Ioo (0 : ℝ) 1
    · refine (eventually_mem_image_of_tangent hY hun (hγ i) (hγ' i u) ?_
        (Icc_mem_nhds hu'.1 hu'.2)).mono ?_
      · filter_upwards [Ioo_mem_nhds hu'.1 hu'.2] with v hv using htan i v (Ioo_subset_Icc_self hv)
      · rintro s ⟨v, hv, hs⟩
        exact hs ▸ hmem i v hv
    have huw : γ i u = γ i 0 := by
      rcases hu.1.eq_or_lt with h | h
      · rw [← h]
      · rw [hu.2.eq_of_not_lt fun h' => hu' ⟨h, h'⟩, h01]
    rw [huw] at hy ⊢
    by_cases hY0 : Y (γ i 0) = 0
    · refine .of_forall fun s => ?_
      have h2 := hun (fun _ => γ i 0) (-(|s| + 1)) (|s| + 1)
          ⟨neg_lt_zero.2 (add_pos_of_nonneg_of_pos (abs_nonneg s) zero_lt_one),
        add_pos_of_nonneg_of_pos (abs_nonneg s) zero_lt_one⟩
            ((isMIntegralCurve_const hY0).isMIntegralCurveOn _) s
          ⟨neg_lt.2 (lt_add_of_le_of_pos (neg_le.2 (neg_abs_le s)) zero_lt_one), lt_add_of_le_of_pos
              (le_abs_self s) zero_lt_one⟩
      exact h2 ▸ hy
    have hper : ∀ᶠ s in 𝓝 (0 : ℝ), γ i (1 + s) = γ i s := by
      obtain ⟨c, hc⟩ := htan i 0 ⟨le_rfl, zero_le_one⟩
      obtain ⟨d, hd⟩ := htan i 1 ⟨zero_le_one, le_rfl⟩
      have h2 : (Y (γ i 1) : EuclideanSpace ℝ (Fin 2)) = Y (γ i 0) :=
        congrArg (fun z => (Y z : EuclideanSpace ℝ (Fin 2))) (h01 i)
      have h3 : d ≠ 0 := fun h3 => hY0 (h2.symm.trans (hd.trans (by rw [h3, zero_smul]; rfl)))
      refine hs i ⟨d⁻¹ * c, ?_⟩
      rw [mul_smul]
      exact (eq_inv_smul_iff₀ h3).2 (hd.symm.trans (h2.trans hc))
    have hI : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) one_pos
    have hN : ∀ᶠ s in 𝓝 (0 : ℝ), γ i s ∈ Γ := by
      filter_upwards [hper, hI] with s hs hs1
      rcases le_total 0 s with h | h
      · exact hmem i s ⟨h, hs1.2.le⟩
      · exact hs ▸ hmem i (1 + s)
          ⟨neg_le_iff_add_nonneg'.1 hs1.1.le, add_le_of_le_of_nonpos (by norm_num) h⟩
    refine (eventually_mem_image_of_tangent hY hun (hγ i) (hγ' i 0) ?_ hN).mono ?_
    · filter_upwards [hper.eventually_nhds, hI] with s hs hs1
      rcases le_total 0 s with h | h
      · exact htan i s ⟨h, hs1.2.le⟩
      obtain ⟨c, hc⟩ := htan i (1 + s)
          ⟨neg_le_iff_add_nonneg'.1 hs1.1.le, add_le_of_le_of_nonpos (by norm_num) h⟩
      have h2 := ((((hγ i).mdifferentiableAt (x := 1 + s) (by simp)).hasMFDerivAt.comp s
        ((hasFDerivAt_id s).const_add 1).hasMFDerivAt).congr_of_eventuallyEq
          (EventuallyEq.symm hs)).mfderiv
      refine ⟨c, ?_⟩
      rw [h2]
      exact (congrArg (fun z => (Y z : EuclideanSpace ℝ (Fin 2))) hs.self_of_nhds).symm.trans hc
    · rintro s ⟨v, hv, hs⟩
      exact hs ▸ hv
  have hφt : ∀ y, Continuous fun t => φ t y := fun y =>
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have hopen : ∀ {A : Set X}, (∀ y ∈ A, ∀ᶠ s in 𝓝 (0 : ℝ), φ s y ∈ A) → ∀ y,
      IsOpen {t | φ t y ∈ A} := fun {A} hA y => isOpen_iff_mem_nhds.2 fun t ht => by
    have h2 : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto t (f := fun s => s - t)
    filter_upwards [h2.eventually (hA _ ht)] with s hs
    rwa [← hadd, sub_add_cancel] at hs
  have hΓ' : ∀ y ∈ Γ, ∀ t, φ t y ∈ Γ := fun y hy t => by
    have h2 : IsClopen {t | φ t y ∈ Γ} := ⟨hΓc.preimage (hφt y), hopen hΓ y⟩
    exact (h2.eq_univ ⟨0, by rwa [mem_ofPred_eq, hφ0]⟩).ge (mem_univ t)
  -- so it keeps the region
  have hconn : LocallyConnectedSpace X :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have hWo : IsOpen W := (hU.sdiff hΓc).connectedComponentIn
  have hWc : ∀ y ∈ closure W, y ∉ Γ → y ∈ W := fun y hy hyΓ => by
    have h2 : y ∈ U \ Γ := ⟨hWU hy, hyΓ⟩
    obtain ⟨z, hz, hzW⟩ := mem_closure_iff.1 hy _ (hU.sdiff hΓc).connectedComponentIn
      (mem_connectedComponentIn h2)
    rw [show W = connectedComponentIn (U \ Γ) y from
      (connectedComponentIn_eq hzW).trans (connectedComponentIn_eq hz).symm]
    exact mem_connectedComponentIn h2
  have hinv : ∀ t, ∀ y ∈ W, φ t y ∈ W := fun t y hy => by
    have h2 : IsClosed {t | φ t y ∈ W} := isClosed_of_closure_subset fun s hs => by
      refine hWc _ (map_mem_closure (f := fun t => φ t y) (hφt y) hs fun r hr => hr) fun h3 => ?_
      have h4 := hΓ' _ h3 (-s)
      rw [← hadd, neg_add_cancel, hφ0] at h4
      exact (connectedComponentIn_subset _ _ hy).2 h4
    exact (IsClopen.eq_univ ⟨h2, hWo.preimage (hφt y)⟩ ⟨0, by rwa [mem_ofPred_eq, hφ0]⟩).ge
      (mem_univ t)
  -- which is impossible
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ y ∈ closure W, 0 < c * Manifold.formDensity (𝓡 2) o
      (Manifold.extDeriv (𝓡 2) b) hk (finBasis ℝ (EuclideanSpace ℝ (Fin 2))) y := by
    have h2 : ∀ c : ℝ, IsOpen {y | 0 < c * Manifold.formDensity (𝓡 2) o
        (Manifold.extDeriv (𝓡 2) b) hk (finBasis ℝ (EuclideanSpace ℝ (Fin 2))) y} := fun c => by
      convert isOpen_setOf_formDensity_pos o (hb.extDeriv.const_smul c).continuousInCharts hk
        using 4 with y
      exact (formDensity_fun_smul o (fun _ => c) hk y).symm
    refine (isPreconnected_connectedComponentIn.closure.subset_or_subset (h2 1) (h2 (-1)) ?_
      fun y hy => ?_).elim (fun h => ⟨1, h⟩) fun h => ⟨-1, h⟩
    · refine disjoint_left.2 fun y h3 h4 => ?_
      simp only [mem_ofPred_eq] at h3 h4
      linarith
    · have h3 := formDensity_ne_zero o hk (hD y (hWU hy))
      rcases h3.lt_or_gt with h | h
      · exact .inr (by simpa using h)
      · exact .inl (by simpa using h)
  have hcD := Manifold.extDeriv_smul (I := 𝓡 2) c b
  refine not_forall_mem_of_liouville o (hb.const_smul c) hY hφ hφ0 hadd hφc hWo
    ⟨x, mem_connectedComponentIn hx⟩ (fun y hy v => ?_) (fun y hy => ?_) hinv
  · rw [hcD]
    exact congrArg (c * ·) (hbY y (.inl (subset_closure hy)) v)
  · rw [hcD]
    exact (hc y hy).trans_eq (formDensity_fun_smul o (fun _ => c) hk y).symm

end FurtherProofs.ContactClass
