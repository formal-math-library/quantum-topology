/-
A thick disc that misses a knot on the frontier, pushed off a tube.
-/
import Canon.Lemmas.Knot.TubeUnique
import Canon.Lemmas.Topology.CircleDegree
import Canon.Manifold3.TorusDecomposition.Proofs.ThickDisc

/-!
# A thick disc off a tube

A thick disc of a body that misses a knot of its frontier is carried off the tube of radius two
of the knot, by a homeomorphism of the space that keeps the body, whose tube meets it in a half
plane of each disc.

## Main results

* `FurtherProofs.LensRecognition.exists_disc_off_tube`: the disc.
-/

open Set Metric Topology
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.LensRecognition

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {k : Knot.Link (𝓡 3) M 1}

/-- The factor of the squeeze: small up to radius two, one from radius four on. -/
def squeezeFactor (ε s : ℝ) : ℝ := min 1 (max (ε / 2) (s - 3))

/-- The squeeze of the plane is a bijection. -/
theorem bijective_squeeze {ε : ℝ} (hε : 0 < ε) :
    Function.Bijective fun w : ℂ => squeezeFactor ε ‖w‖ • w := by
  have hpos : ∀ s, 0 < squeezeFactor ε s := fun s =>
    lt_min one_pos (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  have hmono : StrictMonoOn (fun s => squeezeFactor ε s * s) (Ici 0) := fun s hs t _ hst =>
    mul_lt_mul' (min_le_min le_rfl (max_le_max le_rfl (by linarith))) hst hs (hpos t)
  have hnorm : ∀ w : ℂ, ‖squeezeFactor ε ‖w‖ • w‖ = squeezeFactor ε ‖w‖ * ‖w‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg (hpos _).le]
  refine ⟨fun v w h => ?_, fun v => ?_⟩
  · have hn := congrArg norm h
    simp only [hnorm] at hn
    have := hmono.injOn (mem_Ici.2 (norm_nonneg v)) (mem_Ici.2 (norm_nonneg w)) hn
    simp only [this] at h
    exact smul_right_injective ℂ (hpos _).ne' h
  · have hc : Continuous fun s => squeezeFactor ε s * s := by unfold squeezeFactor; fun_prop
    have htop : squeezeFactor ε (‖v‖ + 4) = 1 := by
      refine min_eq_left (le_max_of_le_right ?_)
      linarith [norm_nonneg v]
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ ‖v‖ + 4)
      hc.continuousOn (show ‖v‖ ∈ Icc _ _ by
        constructor
        · simp
        · simp only [htop, one_mul]; linarith)
    rcases eq_or_ne v 0 with rfl | hv
    · exact ⟨0, by simp⟩
    have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    refine ⟨(s / ‖v‖) • v, ?_⟩
    have hn : ‖(s / ‖v‖) • v‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 (norm_nonneg v)), div_mul_cancel₀ _ hv']
    show squeezeFactor ε ‖(s / ‖v‖) • v‖ • (s / ‖v‖) • v = v
    simp only at hsv
    rw [hn, smul_smul, ← mul_div_assoc, hsv, div_self hv', one_smul]

/-- **A homeomorphism that squeezes the tube of radius two into a thin one**, keeping a set that
meets the tube in a half plane of each disc. -/
theorem exists_homeomorph_squeeze {H : Set M} (U : Knot.Tube k)
    (hU : (∀ t w, U 0 (t, w) ∈ H ↔ w.im ≤ 0) ∨ (∀ t w, U 0 (t, w) ∈ H ↔ 0 ≤ w.im)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h : M ≃ₜ M, (∀ x, h x ∈ H ↔ x ∈ H) ∧
      ∀ t w, ‖w‖ ≤ 2 → ∃ w', ‖w'‖ ≤ ε ∧ h (U 0 (t, w)) = U 0 (t, w') := by
  have hpos : ∀ s, 0 < squeezeFactor ε s := fun s =>
    lt_min one_pos (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  obtain ⟨h, hh⟩ := U.exists_homeomorph_fibrePush
    (φ := fun _ _ w => squeezeFactor ε ‖w‖ • w) (R := fun _ => 4) (fun _ _ _ => rfl)
    (fun _ => by
      unfold squeezeFactor
      exact (continuous_const.min (continuous_const.max
        ((continuous_norm.comp continuous_snd).sub continuous_const))).smul continuous_snd)
    (fun _ _ => bijective_squeeze hε)
    (fun _ _ w hw => by
      rw [show squeezeFactor ε ‖w‖ = 1 from min_eq_left (le_max_of_le_right (by linarith)),
        one_smul])
  refine ⟨h, fun x => ?_, fun t w hw => ⟨squeezeFactor ε ‖w‖ • w, ?_, ?_⟩⟩
  · by_cases hx : ∃ i, ∃ p : ℝ × ℂ, U i p = x
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := hx
      rw [Subsingleton.elim i 0, hh, U.fibrePush_apply (fun _ _ _ => rfl)]
      have him : (squeezeFactor ε ‖w‖ • w).im = squeezeFactor ε ‖w‖ * w.im := by simp
      rcases hU with hU | hU <;> rw [hU, hU, him]
      · exact ⟨fun h => nonpos_of_mul_nonpos_right h (hpos _),
          fun h => mul_nonpos_of_nonneg_of_nonpos (hpos _).le h⟩
      · exact ⟨fun h => nonneg_of_mul_nonneg_right h (hpos _), fun h => mul_nonneg (hpos _).le h⟩
    · rw [hh, U.fibrePush_of_forall_ne _ fun i p hp => hx ⟨i, p, hp⟩]
  · rw [norm_smul, Real.norm_of_nonneg (hpos _).le]
    calc squeezeFactor ε ‖w‖ * ‖w‖ ≤ (ε / 2) * 2 := by
          refine mul_le_mul ((min_le_right _ _).trans (max_le le_rfl ?_)) hw (norm_nonneg w)
            (by linarith)
          linarith
      _ = ε := by ring
  · rw [hh, U.fibrePush_apply (fun _ _ _ => rfl)]

/-- An open embedding of space into a bounded part of itself, keeping the unit discs. -/
theorem exists_shrink_space :
    ∃ ι : ℂ × ℝ → ℂ × ℝ, IsOpenEmbedding ι ∧
      range ι ⊆ closedBall (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1 ∧
      (∀ p, ‖(ι p).1‖ ≤ 1 ↔ ‖p.1‖ ≤ 1) ∧ (∀ p, ‖(ι p).1‖ = 1 ↔ ‖p.1‖ = 1) ∧
      ∀ z : Circle, ι ((z : ℂ), 0) = ((z : ℂ), 0) := by
  obtain ⟨ψ, hψ1, hψle, hψiso⟩ := Canon.exists_homeomorph_ball_two
  let L := Complex.orthonormalBasisOneI.repr
  let g : ℝ → ℝ := fun t => (orderIsoIooNegOneOne ℝ t : Ioo (-1 : ℝ) 1)
  have hg0 : g 0 = 0 := by simp [g, orderIsoIooNegOneOne, Set.codRestrict]
  refine ⟨fun p => (L.symm (ψ p.1), g p.2),
    (L.symm.toHomeomorph.isOpenEmbedding.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.comp ψ.isOpenEmbedding)).prodMap
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding), ?_, fun p => ?_, fun p => ?_,
    fun z => ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨mem_closedBall_zero_iff.2 ((L.symm.norm_map _).trans_le
        (mem_ball_zero_iff.1 (ψ p.1).2).le),
      Ioo_subset_Icc_self (orderIsoIooNegOneOne ℝ p.2).2⟩
  · show ‖L.symm _‖ ≤ 1 ↔ _
    rw [L.symm.norm_map, hψle]
  · show ‖L.symm _‖ = 1 ↔ _
    rw [L.symm.norm_map, hψ1]
  · refine Prod.ext ?_ hg0
    show L.symm (ψ (z : ℂ)) = _
    rw [hψiso _ (Circle.norm_coe z), L.symm_apply_apply]

/-- **A thick disc missing the knot is pushed off the tube of radius two.** -/
theorem exists_disc_off_tube [CompactSpace M] {H : Set M} (U : Knot.Tube k)
    (hU : (∀ t w, U 0 (t, w) ∈ H ↔ w.im ≤ 0) ∨ (∀ t w, U 0 (t, w) ∈ H ↔ 0 ≤ w.im))
    {d : ℂ × ℝ → M} (hd : IsOpenEmbedding d) (hdk : Disjoint (range d) k.carrier)
    (hdH : ∀ q, d q ∈ H ↔ ‖q.1‖ ≤ 1) (hdF : ∀ q, d q ∈ frontier H ↔ ‖q.1‖ = 1)
    {ρ : C(frontier H, Circle)} {r : C(Circle, frontier H)}
    (hr : ∀ z : Circle, (r z : M) = d ((z : ℂ), 0)) (hρ : Circle.degree (ρ.comp r) ≠ 0) :
    ∃ d' : ℂ × ℝ → M, IsOpenEmbedding d' ∧ (∀ q, d' q ∈ H ↔ ‖q.1‖ ≤ 1) ∧
      (∀ q, d' q ∈ frontier H ↔ ‖q.1‖ = 1) ∧
      (∀ q t w, ‖w‖ ≤ 2 → d' q ≠ U 0 (t, w)) ∧
      ∃ (ρ' : C(frontier H, Circle)) (r' : C(Circle, frontier H)),
        (∀ z : Circle, (r' z : M) = d' ((z : ℂ), 0)) ∧ Circle.degree (ρ'.comp r') ≠ 0 := by
  obtain ⟨ι, hι, hιr, hι1, hι2, hι0⟩ := exists_shrink_space
  -- the bounded part misses a thin tube
  set K := d '' (closedBall (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1)
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod isCompact_Icc).image hd.continuous
  have hO : IsOpen (U 0 ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage (U.contMDiff 0).continuous
  obtain ⟨u, v, -, hv, huI, h0v, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO
    (show Icc (0 : ℝ) (2 * π) ×ˢ {(0 : ℂ)} ⊆ U 0 ⁻¹' Kᶜ by
      rintro ⟨t, w⟩ ⟨-, rfl⟩ hm
      exact disjoint_left.1 hdk (image_subset_range _ _ hm)
        (mem_iUnion.2 ⟨0, ⟨t, (U.core 0 t).symm⟩⟩))
  obtain ⟨ε, hε, hεv⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hv.mem_nhds (h0v (mem_singleton _)))
  have hthin : ∀ t w, ‖w‖ ≤ ε → U 0 (t, w) ∉ K := fun t w hw => by
    have hper : Function.Periodic (fun s => U 0 (s, w)) (2 * π) := fun s => U.periodic 0 s w
    obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
    show U 0 (t, w) ∈ Kᶜ
    rw [show U 0 (t, w) = U 0 (s, w) from hst]
    exact huv ⟨huI ⟨hs.1, hs.2.le⟩, hεv (mem_closedBall_zero_iff.2 hw)⟩
  obtain ⟨h, hhH, hh⟩ := exists_homeomorph_squeeze U hU hε
  have hpre : h ⁻¹' H = H := Set.ext hhH
  have hhF : ∀ x, h x ∈ frontier H ↔ x ∈ frontier H := fun x => by
    rw [← mem_preimage, h.preimage_frontier, hpre]
  have hH' : ∀ x, h.symm x ∈ H ↔ x ∈ H := fun x => by rw [← hhH, h.apply_symm_apply]
  have hF' : ∀ x, h.symm x ∈ frontier H ↔ x ∈ frontier H := fun x => by
    rw [← hhF, h.apply_symm_apply]
  refine ⟨fun q => h.symm (d (ι q)), h.symm.isOpenEmbedding.comp (hd.comp hι),
    fun q => (hH' _).trans ((hdH _).trans (hι1 q)),
    fun q => (hF' _).trans ((hdF _).trans (hι2 q)), fun q t w hw e => ?_,
    ρ.comp ⟨fun x => ⟨h x, (hhF x).2 x.2⟩, (h.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    ⟨fun z => ⟨h.symm (r z), (hF' _).2 (r z).2⟩,
      (h.symm.continuous.comp (continuous_subtype_val.comp r.continuous)).subtype_mk _⟩,
    fun z => ?_, ?_⟩
  · obtain ⟨w', hw', he⟩ := hh t w hw
    refine hthin t w' hw' ⟨ι q, hιr (mem_range_self q), ?_⟩
    rw [← he, ← e, h.apply_symm_apply]
  · show h.symm (r z) = h.symm (d (ι ((z : ℂ), 0)))
    rw [hι0, hr]
  · rw [ContinuousMap.comp_assoc]
    convert hρ using 4
    ext z
    exact h.apply_symm_apply _

end FurtherProofs.LensRecognition
