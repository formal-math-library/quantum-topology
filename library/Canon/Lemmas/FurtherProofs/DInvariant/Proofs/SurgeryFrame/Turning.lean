import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.Characteristic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.Longitude
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.Phase

/-!
# Turning the frame of space at a link

The frame of space, turned by a complex function on the complement of a link, has lifts to spinors
along the boundaries of the new meridian discs of a surgery.  The function is the product of the
phases of the components of a characteristic sublink.

## Main results

* `FurtherProofs.DInvariant.SurgeryFrame.HasRootSign.of_homotopy`: the signs of loops and
  homotopies.
* `FurtherProofs.DInvariant.SurgeryFrame.exists_turning`: the function for a family of tubes. -/

open Set Function Metric Filter

open scoped Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryFrame

open FurtherProofs.DInvariant

/-- The signs of a product of functions. -/
theorem HasRootSign.prod {ι : Type*} {f : ι → ℝ → ℂ} {ε : ι → ℂ} (h : ∀ i, HasRootSign (f i) (ε i))
    (s : Finset ι) : HasRootSign (fun t => ∏ i ∈ s, f i t) (∏ i ∈ s, ε i) := by
  choose r hr hrf hr1 using h
  exact ⟨fun t => ∏ i ∈ s, r i t, continuous_finsetProd _ fun i _ => hr i, fun t ht =>
    ⟨Finset.prod_ne_zero_iff.2 fun i _ => (hrf i t ht).1, by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => (hrf i t ht).2⟩, by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hr1 i⟩

/-- The sign does not change along a homotopy. -/
theorem HasRootSign.of_homotopy {H : ℝ × ℝ → ℂ} (hH : Continuous H)
    (h0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ≠ 0)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, H (t, 1) = H (t, 0)) {ε : ℂ}
    (h : HasRootSign (fun s => H (0, s)) ε) : HasRootSign (fun s => H (1, s)) ε := by
  obtain ⟨r, hr, hrH, hr1⟩ := h
  have hP : ∀ t, (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t => Subtype.prop _
  have hPc : Continuous fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  obtain ⟨q, hq, hqH⟩ := exists_continuous_sqrt
    (hH.comp ((hPc.comp continuous_fst).prodMk (hPc.comp continuous_snd)))
    fun p => h0 _ ⟨hP _, hP _⟩
  have hq2 : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, q (t, s) ^ 2 = H (projIcc (0 : ℝ) 1 zero_le_one t, s) :=
    fun t s hs => by simpa [projIcc_of_mem zero_le_one hs] using (hqH (t, s)).2
  obtain ⟨η, hη⟩ : ∃ η : ℂ, ∀ t, q (t, 1) = η * q (t, 0) := by
    rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq (f := fun t : ℝ => q (t, 1))
      (g := fun t => q (t, 0)) (by fun_prop) (by fun_prop) (fun t _ => by
        simp only [Pi.pow_apply, hq2 t 1 (right_mem_Icc.2 zero_le_one),
          hq2 t 0 (left_mem_Icc.2 zero_le_one), h1 _ (hP t)]) (fun _ => (hqH _).1) with e | e
    · exact ⟨1, fun t => (e (mem_univ t)).trans (one_mul _).symm⟩
    · exact ⟨-1, fun t => (e (mem_univ t)).trans (neg_one_mul _).symm⟩
  have hε : ε = η := by
    have h2 : q (0, 1) = ε * q (0, 0) := by
      rcases isPreconnected_Icc.eq_or_eq_neg_of_sq_eq (f := fun s : ℝ => q (0, s))
        (g := r) (S := Icc (0 : ℝ) 1) (by fun_prop) hr.continuousOn (fun s hs => by
          simp only [Pi.pow_apply, hq2 0 s hs, (hrH s hs).2, projIcc_left])
        (fun hs => (hrH _ hs).1) with e | e
      · exact (e (right_mem_Icc.2 zero_le_one)).trans
          (hr1.trans (congrArg _ (e (left_mem_Icc.2 zero_le_one)).symm))
      · have e1 := e (right_mem_Icc.2 zero_le_one)
        have e0 := e (left_mem_Icc.2 zero_le_one)
        simp only [Pi.neg_apply] at e0 e1
        rw [e1, e0, hr1, mul_neg]
    exact mul_right_cancel₀ (hqH (0, 0)).1 (h2.symm.trans (hη 0))
  exact ⟨fun s => q (1, s), by fun_prop, fun s hs => ⟨(hqH _).1, by
    simpa using hq2 1 s hs⟩, hε ▸ hη 1⟩

/-- Tubes are open maps. -/
theorem IsTube.isOpenMap {τ : ℝ × ℂ → ℝ × ℂ} (h : IsTube τ) : IsOpenMap τ := by
  refine isOpenMap_iff_nhds_le.2 fun p => ?_
  have h1 : HasStrictFDerivAt τ (fderiv ℝ τ p) p :=
    h.contDiff.contDiffAt.hasStrictFDerivAt one_ne_zero
  exact (h1.map_nhds_eq_of_surj (LinearMap.range_eq_top.2
    (LinearMap.injective_iff_surjective.1 (h.injective_fderiv p)))).ge

/-- The core of a tube has a positive distance from the complement of a thinner tube. -/
theorem IsTube.exists_le_norm_sub {τ : ℝ × ℂ → ℝ × ℂ} (h : IsTube τ) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ x, (∀ t (z : ℂ), ‖z‖ < r → τ (t, z) ≠ x) → ∀ t, δ ≤ ‖τ (t, 0) - x‖ := by
  have hK : IsCompact ((fun t => τ (t, 0)) '' Icc 0 1) :=
    isCompact_Icc.image (h.contDiff.continuous.comp (by fun_prop))
  have hU : IsOpen (τ '' {q | ‖q.2‖ < r}) :=
    h.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hU (by
    rintro _ ⟨t, -, rfl⟩
    exact ⟨(t, 0), by simpa using hr, rfl⟩)
  refine ⟨δ, hδ, fun x hx t => not_lt.1 fun hlt => ?_⟩
  obtain ⟨⟨t', z⟩, hz, hzx⟩ := hsub (mem_thickening_iff.2 ⟨τ (Int.fract t, 0),
    ⟨Int.fract t, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, (by
      rw [dist_comm, dist_eq_norm, Int.fract]
      have h1 : τ (t - ⌊t⌋, 0) = τ (t, 0) := by
        simpa using (show Periodic (fun t => τ (t, 0)) 1 from
          fun t => h.periodic t 0).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [h1] : dist x (τ (Int.fract t, 0)) < δ)⟩)
  exact hx t' z hz hzx

/-- **Turning the frame of space at a link.**  For disjoint tubes there is a complex function on
space, equal to one far away and without zeros off the thin tubes, such that the frame `T` turned by
the function has lifts to spinors along the boundaries of the new meridian discs. -/
theorem exists_turning {n : ℕ} {τ : Fin n → ℝ × ℂ → ℝ × ℂ} (hτ : ∀ i, IsTube (τ i))
    (hdisj : ∀ i j p q, τ i p = τ j q → i = j) {T : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ}
    (hT : Continuous T) (hTi : ∀ x, Injective (T x)) (hT0 : T 0 = ContinuousLinearMap.id ℝ _) :
    ∃ r > (0 : ℝ), ∃ g : ℝ × ℂ → ℂ, Continuous g ∧ (∃ R : ℝ, ∀ x, R ≤ ‖x‖ → g x = 1) ∧
      (∀ x, (∀ i t (z : ℂ), ‖z‖ < r → τ i (t, z) ≠ x) → g x ≠ 0) ∧
      ∀ i, ∃ s : ℝ → ℂ × ℂ, ContinuousOn s (Icc 0 1) ∧ s 1 = s 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1,
        let x := τ i (u, r * Complex.I)
        let D := (turn (g x)).comp ((T x).comp (fderiv ℝ (τ i) (u, r * Complex.I)))
        IsFrameSpinor (D (0, ((-(2 * π * r) : ℝ) : ℂ)))
          (D (-(Real.sin (2 * π * u) / (2 * π * r)), Real.cos (2 * π * u) * Complex.I)) (s u) := by
  choose r₀ hr₀ hframe using fun i => (hτ i).exists_frameSpinor_longitude
  obtain ⟨r, hr0, hr⟩ : ∃ r > (0 : ℝ), ∀ i, r ≤ r₀ i := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r ≤ r₀ i := eventually_all.2 fun i =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hr₀ i))
    obtain ⟨r, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, h3, h2⟩
  have hcont : ∀ i, Continuous (τ i) := fun i => (hτ i).contDiff.continuous
  choose δ hδ0 hδ using fun j => (hτ j).exists_le_norm_sub hr0
  -- the signs of the pairs of components
  set V : Fin n → Fin n → ℝ × ℝ → ℝ × ℂ := fun i j p =>
    τ j (p.2, 0) - τ i (p.1, ((if i = j then r else 0 : ℝ) : ℂ)) with hVdef
  have hlift : ∀ i j, ∃ S α β ν, IsSquareLift (V i j) S α β ν := by
    intro i j
    refine exists_isSquareLift (by fun_prop) (fun p _ => sub_ne_zero.2 fun e => ?_) (fun t _ => ?_)
      fun s _ => ?_
    · obtain rfl := hdisj _ _ _ _ e
      have h2 := ((hτ j).eq_imp _ _ e).1
      rw [if_pos rfl] at h2
      exact hr0.ne (Complex.ofReal_injective h2)
    · have h2 := (hτ i).periodic 0 ((if i = j then r else 0 : ℝ) : ℂ)
      rw [zero_add] at h2
      simp only [hVdef, h2]
    · have h2 := (hτ j).periodic 0 0
      rw [zero_add] at h2
      simp only [hVdef, h2]
  choose S α β ν hν using hlift
  have hsymm : ∃ ν : Fin n → Fin n → ℂ, (∀ i j, ν i j = ν j i) ∧
      ∀ i j, ∃ S α β, IsSquareLift (V i j) S α β (ν i j) := by
    refine ⟨fun i j => if i ≤ j then ν i j else ν j i, fun i j => ?_, fun i j => ?_⟩
    · rcases lt_trichotomy i j with h | rfl | h
      · simp [h.le, h.not_ge]
      · rfl
      · simp [h.le, h.not_ge]
    · by_cases h : i ≤ j
      · exact ⟨_, _, _, by simpa [h] using hν i j⟩
      · have h1 := (hν j i).swap
        have hij : i ≠ j := fun e => h e.le
        rw [show (fun p : ℝ × ℝ => -V j i (p.2, p.1)) = V i j from funext fun p => by
          simp only [hVdef, if_neg hij, if_neg hij.symm, neg_sub, Complex.ofReal_zero]] at h1
        exact ⟨_, _, _, by simpa only [if_neg h] using h1⟩
  clear! S α β ν
  obtain ⟨ν, hsymm, hν⟩ := hsymm
  choose S α β hν using hν
  -- the functions with these signs along the longitudes
  have hg : ∀ j, ∃ g : ℝ × ℂ → ℂ, Continuous g ∧ (∀ x, (∀ t, δ j ≤ ‖τ j (t, 0) - x‖) → g x ≠ 0) ∧
      (∃ R : ℝ, ∀ x, R ≤ ‖x‖ → g x = 1) ∧ ∀ i,
        HasRootSign (fun s => g (τ i (s, ((if i = j then r else 0 : ℝ) : ℂ)))) (ν i j) := by
    intro j
    refine exists_phase (K := fun t => τ j (t, 0)) (by fun_prop) (fun t => (hτ j).periodic t 0)
      (hδ0 j) (c := fun i s => τ i (s, ((if i = j then r else 0 : ℝ) : ℂ))) (by fun_prop)
      (fun i => ?_) fun i => hν i j
    have h2 := (hτ i).periodic 0 ((if i = j then r else 0 : ℝ) : ℂ)
    rwa [zero_add] at h2
  choose g hg hg0 hg1 hgs using hg
  have hgs' : ∀ i j, HasRootSign (fun s => g j (τ i (s, (r : ℂ)))) (ν i j) := by
    intro i j
    by_cases h : i = j
    · simpa only [if_pos h] using hgs j i
    · have h1 := HasRootSign.of_homotopy (H := fun p => g j (τ i (p.2, ((p.1 * r : ℝ) : ℂ))))
        (by fun_prop) (fun p _ => hg0 j _ (hδ j _ fun t z _ e => h (hdisj _ _ _ _ e).symm))
        (fun t _ => by
          have h2 := (hτ i).periodic 0 ((t * r : ℝ) : ℂ)
          rw [zero_add] at h2
          simp only [h2]) (ε := ν i j) (by simpa only [if_neg h, zero_mul] using hgs j i)
      simpa only [one_mul] using h1
  obtain ⟨Y, hY⟩ := exists_prod_eq_diag (fun i j => (hν i j).sign) hsymm
  choose R hR using hg1
  obtain ⟨R', hR'⟩ := (finite_range R).bddAbove
  have hne : ∀ x, (∀ i t (z : ℂ), ‖z‖ < r → τ i (t, z) ≠ x) → ∏ j ∈ Y, g j x ≠ 0 := fun x hx =>
    Finset.prod_ne_zero_iff.2 fun j _ => hg0 j x (hδ j x (hx j))
  have hgc : Continuous fun x => ∏ j ∈ Y, g j x := continuous_finsetProd _ fun j _ => hg j
  refine ⟨r, hr0, fun x => ∏ j ∈ Y, g j x, hgc,
    ⟨R', fun x hx => Finset.prod_eq_one fun j _ => hR j x ((hR' ⟨j, rfl⟩).trans hx)⟩, hne,
    fun i => ?_⟩
  refine hframe i r ⟨hr0, hr i⟩ (S i i) (α i i) (β i i) (ν i i) (by simpa [hVdef] using hν i i) _
    hgc (fun u θ => hne _ fun j t z hz e => ?_) ?_ T hT hTi hT0
  · obtain rfl := hdisj _ _ _ _ e
    have h1 : z = r * Complex.exp (θ * Complex.I) := ((hτ j).eq_imp _ _ e).1
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0] at hz
    exact hz.false
  · rw [← hY i]
    exact HasRootSign.prod (fun j => hgs' i j) Y

end FurtherProofs.DInvariant.SurgeryFrame
