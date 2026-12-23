/-
The slices of solutions are irreducible, and so are those of nearby connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.SlowCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.IrreducibleEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceTransfer

/-!
# Irreducible slices

The limits of solutions at the ends of a four-manifold are irreducible if they are regular.  By
unique continuation the slices of the solutions are irreducible as well, far out on the ends and
everywhere on a cylinder.  At the times in a compact set this holds for all nearby connections.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsNeighbourhood.iInter`: finite intersections of
  neighbourhoods.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_isNeighbourhood`: slices
  of the ends.
* `FurtherProofs.InstantonKnot.SliceDatum.isNeighbourhood_slice`: slices of a cylinder.
* `FurtherProofs.InstantonKnot.SliceDatum.isNeighbourhood_slice_of_hasGap`: the same for solutions
  with a gap instead of limits.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace QuaternionBundle

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Finite intersections of neighbourhoods** are neighbourhoods. -/
theorem IsNeighbourhood.iInter {κ : Type*} [Finite κ]
    {𝒟 : κ → Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} (h : ∀ k, F.IsNeighbourhood (𝒟 k) A) :
    F.IsNeighbourhood (⋂ k, 𝒟 k) A := by
  choose K hK m δ hδ h using h
  cases nonempty_fintype κ
  refine ⟨⋃ k, K k, isCompact_iUnion hK, Finset.univ.sup m, Finset.univ.inf δ,
    (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun k _ => hδ k, fun B hB hBA =>
      mem_iInter.2 fun k => h k B hB fun x hx => ?_⟩
  exact (MetricBundle.orderSize_le_orderSize (Finset.le_sup (Finset.mem_univ k))).trans
    ((hBA x (mem_iUnion_of_mem k hx)).trans (Finset.inf_le (Finset.mem_univ k)))

end

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T}

/-- Connections near an irreducible one are irreducible. -/
private theorem exists_forall_mem_irreducibles {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : A ∈ F.irreducibles) : ∃ δ > 0, ∀ B, F.IsConnection B → (∀ y, ‖B y - A y‖ ≤ δ) →
      B ∈ F.irreducibles := by
  obtain ⟨C, hC⟩ := hA.1.exists_hasGap fun φ hφ => hA.2 φ hφ.isSmooth hφ.re_eq_zero
  refine ⟨((4 * (C + 1))⁻¹ : ℝ≥0), by positivity, fun B hB h => ⟨hB, fun φ hφ hφ' h0 => ?_⟩⟩
  have h1 : F.HasGap B (2 * C) := hC.of_norm_sub_le (fun K hK => hA.1.1.memLp_restrict ∞ hK)
    hB.1.stronglyMeasurable.aestronglyMeasurable h (by
      rw [mul_left_comm, mul_inv, mul_inv_cancel_left₀ four_ne_zero]
      exact mul_inv_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) zero_le)
  have h2 := h1 φ ⟨hφ, .of_compactSpace φ, hφ'⟩
  rw [h0, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff hφ.stronglyMeasurable.aestronglyMeasurable two_ne_zero] at h2
  exact funext fun y => norm_eq_zero.1 (congrFun ((hφ.continuous_norm.ae_eq_iff_eq T.volume
    continuous_const).1 (h2.mono fun y hy => by simp [hy])) y)

/-- One distance suffices for the slices at the times in a compact set. -/
private theorem exists_forall_timeSlice {A : ℝ × N → FormSpace} (hA : F.cylinder.IsConnection A)
    {S : Set ℝ} (hS : IsCompact S) (h : ∀ t ∈ S, timeSlice A t ∈ F.irreducibles) :
    ∃ δ > 0, ∀ t ∈ S, ∀ B, F.IsConnection B → (∀ y, ‖B y - timeSlice A t y‖ ≤ δ) →
      B ∈ F.irreducibles := by
  refine hS.induction_on (p := fun S => ∃ δ > 0, ∀ t ∈ S, ∀ B, F.IsConnection B →
    (∀ y, ‖B y - timeSlice A t y‖ ≤ δ) → B ∈ F.irreducibles) ⟨1, one_pos, fun _ h => h.elim⟩
      (fun S S' hS ⟨δ, hδ, h⟩ => ⟨δ, hδ, fun t ht => h t (hS ht)⟩)
      (fun S S' ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ => ⟨min δ δ', lt_min hδ hδ', fun t ht B hB hBA => ?_⟩)
      fun t ht => ?_
  · rcases ht with ht | ht
    · exact h t ht B hB fun y => (hBA y).trans (min_le_left _ _)
    · exact h' t ht B hB fun y => (hBA y).trans (min_le_right _ _)
  · obtain ⟨δ, hδ, h1⟩ := exists_forall_mem_irreducibles (h t ht)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds
      (hA.isConnectionPath_timeSlice.isSmooth.eventually_norm_sub_le t (half_pos hδ)), δ / 2,
        half_pos hδ, fun s hs B hB hBA => h1 B hB fun y => ?_⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (hBA y) (hs y)).trans_eq (add_halves δ))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {T' : MetricFrame I' M 4}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Connections near one with irreducible slices** have irreducible slices. -/
theorem IsConnection.isNeighbourhood_slice {A : M → FormSpace} (hA : F'.IsConnection A)
    (hj : F.toMetricBundle.cylinder.IsIdentification F'.toMetricBundle j) {O S : Set ℝ}
    (hO : j.source = O ×ˢ univ) (hS : IsCompact S) (hSO : S ⊆ O)
    (h : ∀ t ∈ S, sliceForm j t A ∈ F.irreducibles) :
    F'.IsNeighbourhood {B | ∀ t ∈ S, sliceForm j t B ∈ F.irreducibles} A := by
  have hj' {t : ℝ} (ht : t ∈ S) (y : N) : (t, y) ∈ j.source := hO ▸ ⟨hSO ht, mem_univ y⟩
  obtain ⟨D, hD, hDA⟩ := exists_isConnection_cylinder hj hO hA hS.isClosed hSO
  have h1 {t : ℝ} (ht : t ∈ S) : timeSlice D t = sliceForm j t A := funext fun y => by
    rw [timeSlice, (hDA (t, y) ht).eq_of_nhds]
    rfl
  obtain ⟨δ, hδ, h2⟩ := exists_forall_timeSlice hD hS fun t ht => h1 ht ▸ h t ht
  refine ⟨j '' S ×ˢ univ, (hS.prod isCompact_univ).image_of_continuousOn
    (j.continuousOn.mono fun p hp => hj' hp.1 p.2), 0, .ofReal δ, ENNReal.ofReal_pos.2 hδ,
      fun B hB hBA t ht => h2 t ht _ (isConnection_slice hj (hj' ht) hB) fun y => ?_⟩
  have h3 := hBA _ ⟨(t, y), ⟨ht, mem_univ y⟩, rfl⟩
  rw [MetricBundle.orderSize_zero, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ.le] at h3
  refine le_trans ?_ h3
  rw [h1 ht]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Slice

end QuaternionBundle

/-- **A slice term has the symmetries of the connection.** -/
theorem SliceTerm.hasSymmetries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
    {F : QuaternionBundle T} (S : SliceTerm F) {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnection A) : F.HasSymmetries A (S.toFun A) S.majorant.bound := by
  simpa using QuaternionBundle.hasSymmetries_tsum (fun _ : Unit => S) (c := fun _ => 1)
    (hasSum_fintype _).summable hA

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F} {A : M → FormSpace}
  {d : ℤ}

/-- The solutions with limits solve the equation. -/
theorem isSolution_of_mem_solutions (hA : A ∈ W.solutions P) : F.IsSolution P.toFun A := by
  obtain ⟨x, hz, -⟩ := hA
  refine ⟨hz.isField.1, fun i y => ?_⟩
  refine Eq.trans ?_ (congrArg (fun a : FormSpace => a i.succ) (congrFun hz.equation_eq_zero y))
  show _ = (F.theory.equation 1 A y + (P.family Unit).term () A y) i.succ
  rw [equation_of_eq_one (fun _ => rfl) (hz.isField.1.1.isSmoothAt y), P.family_term]
  rfl

variable [BoundarylessManifold I M] [J.Boundaryless]

/-- **Far out the slices of solutions are irreducible.** -/
theorem sliceForm_mem_irreducibles (hA : A ∈ W.solutions P) {k : κ} (hN : (N k).term.IsRegular)
    {R t : ℝ} (hR : 0 ≤ R) (hP : (W.toEnd k).IsSliceTermAfter P.toFun R) (ht : R < ε k * t) :
    sliceForm (W.endAt k).map t A ∈ (N k).bundle.irreducibles := by
  have hs := isSolution_of_mem_solutions hA
  obtain ⟨x, -, A₀, R₀, -, hn, hx⟩ := hA
  have h1 {r : ℝ} (hr : R < ε k * r) := (W.toEnd k).isConnection_slice hs.isConnection
    (hR.trans_lt hr)
  refine ⟨h1 ht, fun φ hφ hφ' h0 => hs.eq_zero_of_covForm_slice (e := W.toEnd k) hn (hx k)
    (fun B _ ψ hψ hψ0 => hN.eq_zero_of_covForm B.2 hψ hψ0) hR
    (q := fun r => (N k).term.toFun ((W.toEnd k).slice A r)) (fun r hr =>
      ⟨(N k).term.majorant.bound, ?_⟩)
    (fun r hr y i => congrArg (fun a : FormSpace => a i.succ) (hP A hs.isConnection r y hr)) ht
    ⟨hφ, .of_compactSpace φ, hφ'⟩ h0⟩
  filter_upwards [(isOpen_lt continuous_const (continuous_const_mul (ε k))).mem_nhds hr] with r hr
  exact (N k).term.hasSymmetries (h1 hr)

/-- **At the times in a compact set far out** the slices of a solution and of all nearby connections
are irreducible. -/
theorem IsRegularUpTo.exists_isNeighbourhood [Finite κ] (hW : W.IsRegularUpTo P d) :
    ∃ R : ℝ, ∀ S : Set ℝ, IsCompact S → S ⊆ Ioi R → ∀ A ∈ W.solutions P,
      F.IsNeighbourhood (W.irreducibleOn S) A := by
  obtain ⟨R, hR⟩ := hW.isCylindrical.isAdapted
  refine ⟨max R 0, fun S hS hSR A hA => ?_⟩
  have h1 (k : κ) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h2 (k : κ) := (isSolution_of_mem_solutions hA).isConnection.isNeighbourhood_slice
    (W.endAt k).isIdentification (O := {t | 0 < ε k * t}) (S := (ε k * ·) '' S)
    (Set.ext fun p => ((W.endAt k).mem_source_map p).trans (by simp))
    (hS.image (continuous_const_mul (ε k))) (image_subset_iff.2 fun t ht =>
      ((le_max_right R 0).trans_lt (hSR ht)).trans_eq (h1 k t).symm) (forall_mem_image.2 fun t ht =>
      sliceForm_mem_irreducibles hA (hW.isMorse k).isRegular (le_max_right R 0)
        (fun A hA t y ht => hR k A hA t y ((le_max_left _ _).trans_lt ht)) ((h1 k t).symm ▸ hSR ht))
  convert IsNeighbourhood.iInter h2 using 1
  ext B
  simp [irreducibleOn]

end QuaternionBundle.Ends

/-- **The slices of a solution on a cylinder** and of all nearby connections are irreducible. -/
theorem SliceDatum.isNeighbourhood_slice [J.Boundaryless] {N : SliceDatum J} {d : ℤ}
    (hN : N.cylinder.IsRegularUpTo N.perturbation d) {S : Set ℝ} (hS : IsCompact S)
    {A : ℝ × N.Slice → FormSpace} (hA : A ∈ N.cylinder.solutions N.perturbation) :
    N.bundle.cylinder.IsNeighbourhood
      {A | ∀ t ∈ S, QuaternionBundle.sliceForm id t A ∈ N.bundle.irreducibles} A := by
  have hs := QuaternionBundle.Ends.isSolution_of_mem_solutions hA
  have h1 (t : ℝ) : N.bundle.IsConnection (timeSlice A t) :=
    hs.isConnection.isConnectionPath_timeSlice.isConnection t
  obtain ⟨R, hR⟩ := hN.isCylindrical.isAdapted
  have h2 := QuaternionBundle.Ends.sliceForm_mem_irreducibles (k := .inr 0) hA
    (hN.isMorse (.inr 0)).isRegular (t := max R 0 + 1) (le_max_right R 0)
    (fun A hA t y ht => hR (.inr 0) A hA t y ((le_max_left _ _).trans_lt ht))
    ((lt_add_one _).trans_eq (one_mul _).symm)
  have h3 (p : ℝ × N.Slice) : N.perturbation.toFun A p =
      liftForm (N.term.toFun (timeSlice A p.1) p.2) := one_smul ℝ _
  refine hs.isConnection.isNeighbourhood_slice (j := .refl _)
    N.bundle.cylinder.toMetricBundle.isIdentification_refl univ_prod_univ.symm hS (subset_univ S)
    fun t _ => ⟨h1 t, fun φ hφ hφ' h0 => ?_⟩
  obtain ⟨ψ, hψ, hψφ, hψ0⟩ := hs.isConnection.exists_covForm_timeSlice isOpen_univ ordConnected_univ
    (q := fun r => N.term.toFun (timeSlice A r))
    (fun r _ => ⟨_, .of_forall fun r => N.term.hasSymmetries (h1 r)⟩)
    (fun r _ y i => (congrArg (fun a : FormSpace => _ + a i.succ) (h3 (r, y)).symm).trans
      (hs.selfDualCurvature_add i (r, y))) (mem_univ t)
    (mem_univ (max R 0 + 1 + 1)) ⟨hφ, .of_compactSpace φ, hφ'⟩ h0
  exact funext fun y => norm_eq_zero.1 ((hψφ y).symm.trans (norm_eq_zero.2
    (congrFun (h2.2 ψ hψ.isSmooth hψ.re_eq_zero hψ0) y)))

/-- **The slices of a solution on a cylinder with a gap** and of all nearby connections are
irreducible. -/
theorem SliceDatum.isNeighbourhood_slice_of_hasGap [J.Boundaryless] {N : SliceDatum J}
    {A : ℝ × N.Slice → FormSpace} (hA : N.bundle.cylinder.IsSolution N.perturbation.toFun A)
    {C : ℝ≥0} (hC : N.bundle.cylinder.HasGap A C) {S : Set ℝ} (hS : IsCompact S) :
    N.bundle.cylinder.IsNeighbourhood
      {A | ∀ t ∈ S, QuaternionBundle.sliceForm id t A ∈ N.bundle.irreducibles} A := by
  have h1 (t : ℝ) : N.bundle.IsConnection (timeSlice A t) :=
    hA.isConnection.isConnectionPath_timeSlice.isConnection t
  have h2 (p : ℝ × N.Slice) : N.perturbation.toFun A p =
      liftForm (N.term.toFun (timeSlice A p.1) p.2) := one_smul ℝ _
  refine hA.isConnection.isNeighbourhood_slice (j := .refl _)
    N.bundle.cylinder.toMetricBundle.isIdentification_refl univ_prod_univ.symm hS (subset_univ S)
    fun t _ => ⟨h1 t, fun φ hφ hφ' h0 => ?_⟩
  obtain ⟨ψ, hψ, hψ', hψφ, hψ0⟩ := hA.isConnection.exists_covForm_eq_zero isOpen_univ
    ordConnected_univ (q := fun r => N.term.toFun (timeSlice A r))
    (fun r _ => ⟨_, .of_forall fun r => N.term.hasSymmetries (h1 r)⟩)
    (fun r _ y i => (congrArg (fun a : FormSpace => _ + a i.succ) (h2 (r, y)).symm).trans
      (hA.selfDualCurvature_add i (r, y))) (mem_univ t) ⟨hφ, .of_compactSpace φ, hφ'⟩ h0
  -- a bounded parallel section vanishes
  obtain ⟨K, hK⟩ := (isCompact_range hφ.continuous_norm).bddAbove
  have hK0 : 0 < max K 1 := lt_max_of_lt_right one_pos
  have hf : N.bundle.cylinder.IsSmooth ((max K 1)⁻¹ • ψ) := hψ.const_smul _
  have h3 : N.bundle.cylinder.covForm A ((max K 1)⁻¹ • ψ) = 0 := by
    rw [QuaternionBundle.covForm_smul A hψ, funext fun p => hψ0 p (mem_univ p.1)]
    exact smul_zero _
  obtain ⟨χ, hχ⟩ := N.cylinder.isEndSystem.exists_isSlowCutoff (T := N.frame.cylinder)
  have h4 := hχ.eLpNorm_le (f := (max K 1)⁻¹ • ψ) ⟨hf, fun p => ?_,
    fun p => by simp [hψ' p], h3 ▸ MemLp.zero⟩ hC
  · rw [h3, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
      eLpNorm_eq_zero_iff hf.stronglyMeasurable.aestronglyMeasurable two_ne_zero] at h4
    have h5 := (hf.continuous_norm.ae_eq_iff_eq (g := fun _ => 0) N.frame.cylinder.volume
      continuous_const).1 (h4.mono fun p hp => (congrArg norm hp).trans norm_zero)
    refine funext fun y => norm_eq_zero.1 ((hψφ (t, y)).symm.trans (norm_eq_zero.2 ?_))
    exact (smul_eq_zero_iff_right (inv_ne_zero hK0.ne')).1 (norm_eq_zero.1 (congrFun h5 (t, y)))
  · rw [Pi.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hK0.le, hψφ]
    exact (inv_mul_le_one₀ hK0).2 ((hK ⟨p.2, rfl⟩).trans (le_max_left _ _))

end FurtherProofs.InstantonKnot
