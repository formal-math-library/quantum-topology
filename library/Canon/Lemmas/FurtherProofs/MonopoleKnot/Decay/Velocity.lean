/-
The velocities of trajectories that converge are bounded by their energy.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabBounds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.PathDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.VelocityEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Elliptic

/-!
# The velocity of a trajectory

The velocities of trajectories that converge are bounded in every order by their `L²` norm on a
slightly longer piece.

## Main results

* `FurtherProofs.MonopoleKnot.exists_sobolevSize_succ_le_sum`: the interior estimate.
* `FurtherProofs.MonopoleKnot.TendsToPath.exists_pathNormNat_timeDeriv_le`: the bounds.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Filter MonopoleFloer
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The `L²` norm of the section of a path over a piece of the cylinder. -/
theorem sobolevSize_zero_fieldSection_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e
    univ) {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) {a b : ℝ} (hab : a ≤ b) :
    sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) 0 (fun p => fieldSection (cylinderField v p)) ≤
      ENNReal.ofReal √(∫ t in a..b, fieldNorm e 0 (v t) ^ 2) := by
  have hD : Continuous fun p : ℝ × Y => ‖(v p.1).2 p.2‖ ^ 2 + ∑ i, (v p.1).1 p.2 i ^ 2 :=
    (hv.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hv.1.continuous).pow 2)
  refine (eLpNorm_slab_le he (fieldSection.continuous.comp (contMDiff_cylinderField hv).continuous)
    hD two_ne_zero hab (fun p _ => ?_) le_rfl).trans_eq ?_
  · change ‖fieldSection (cylinderField v (p.1, p.2))‖ ^ 2 ≤ _
    rw [fieldSection_cylinderField, ← real_inner_self_eq_norm_sq, inner_extendedSection,
      real_inner_self_eq_norm_sq]
    have h : 0 ≤ ∑ k, (v p.1).1 p.2 k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    simp only [Pi.zero_apply, ← sq]
    linarith
  · simp only [fieldNorm_zero_sq, Real.sqrt_eq_rpow, Nat.cast_ofNat, one_div]

/-- **The interior estimate** for the symbol of the equation of the velocity. -/
theorem exists_sobolevSize_succ_le_sum (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e
    univ) {K K' : Set (ℝ × Y)} (hK : IsCompact K) (hK' : IsCompact K') (h : K ⊆ interior K')
    (k : ℕ) : ∃ C : ℝ≥0, ∀ v, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ v →
      sobolevSize (cylinderFrame e) K (k + 1) v ≤ C * (sobolevSize (cylinderFrame e) K' k v +
        sobolevSize (cylinderFrame e) K' k fun p => ∑ i, (Fin.cons (.id ℝ SpinorPair) sliceSymbol :
          Fin 4 → SpinorPair →L[ℝ] SpinorPair) i (frameDeriv (cylinderFrame e) i v p)) := by
  obtain ⟨C, hC⟩ := exists_sobolevSize_succ_le (by simp) (isLocalFrameOn_cylinderFrame he)
    (isDiracSymbol_cons isCliffordSystem_sliceSymbol) (Z := fun _ => 0) contMDiff_const
    (0 : ℝ →L[ℝ] SpinorPair →L[ℝ] SpinorPair) hK hK' h (S := {fun _ => 0})
    (by rintro _ rfl; exact contMDiff_const)
    (fun x _ ε _ => ⟨univ, Filter.univ_mem, by rintro _ rfl; simp⟩) k (D := 0)
    (by rintro _ rfl; exact sobolevSize_fun_zero.le)
  exact ⟨C, fun v hv => by simpa using hC _ rfl v hv⟩

/-- Sizes bounded by multiples of those of one sequence. -/
private theorem exists_add_le {N f g : ℕ → ℝ≥0∞} (hf : ∃ C : ℝ≥0, ∀ n, f n ≤ C * N n)
    (hg : ∃ C : ℝ≥0, ∀ n, g n ≤ C * N n) : ∃ C : ℝ≥0, ∀ n, f n + g n ≤ C * N n := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun n => (add_le_add (hC n) (hD n)).trans_eq (by push_cast; rw [add_mul])⟩

/-- Multiples of sizes bounded by multiples of those of one sequence. -/
private theorem exists_mul_le {N f g : ℕ → ℝ≥0∞} {A : ℝ≥0} (hf : ∀ n, f n ≤ A * g n)
    (hg : ∃ C : ℝ≥0, ∀ n, g n ≤ C * N n) : ∃ C : ℝ≥0, ∀ n, f n ≤ C * N n := by
  obtain ⟨D, hD⟩ := hg
  exact ⟨A * D, fun n => (hf n).trans ((mul_le_mul' le_rfl (hD n)).trans_eq
    (by push_cast; rw [mul_assoc]))⟩

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- The norms over pieces of length one, by induction on the order. -/
private theorem exists_sobolevSize_velocity_le {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w)
    (hz : ∀ n, IsFlowOn he u (fun _ => q) (Icc (-1) 2) (z n))
    (h : TendsToPath e (Icc (-1) 2) z w) (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (-1) 1) :
    ∃ C : ℝ≥0, ∀ n, sobolevSize (cylinderFrame e) (Icc s (s + 1) ×ˢ univ) k
      (fun p => fieldSection (cylinderField (timeDeriv 1 (z n)) p)) ≤
        C * sobolevSize (cylinderFrame e) (Icc (-1) 2 ×ˢ univ) 0
          fun p => fieldSection (cylinderField (timeDeriv 1 (z n)) p) := by
  have hce := isLocalFrameOn_cylinderFrame he
  have hv (n : ℕ) := MonopoleFloer.isSmoothFamily_timeDeriv (hz n).1 1
  set F : ℕ → ℝ × Y → SpinorPair := fun n p => fieldSection (cylinderField (timeDeriv 1 (z n)) p)
  have hFs (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (F n) :=
    fieldSection.contMDiff.comp (contMDiff_cylinderField (hv n))
  set N : ℕ → ℝ≥0∞ := fun n => sobolevSize (cylinderFrame e) (Icc (-1) 2 ×ˢ univ) 0 (F n)
  induction k generalizing s with
  | zero =>
    refine ⟨1, fun n => ?_⟩
    rw [ENNReal.coe_one, one_mul]
    exact sobolevSize_mono (prod_mono_left (Icc_subset_Icc hs.1.le (by linarith [hs.2])))
  | succ k ih =>
    obtain ⟨hs1, hs2⟩ := hs
    obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ > 0, -1 < s - δ ∧ s + δ < 1 ∧ δ ≤ 1 / 2 := by
      have h1 := min_le_left ((s + 1) / 2) (min ((1 - s) / 2) (1 / 2))
      have h2 := min_le_right ((s + 1) / 2) (min ((1 - s) / 2) (1 / 2))
      have h3 := min_le_left ((1 - s) / 2) (1 / 2)
      exact ⟨_, lt_min (by linarith) (lt_min (by linarith) one_half_pos), by linarith, by linarith,
        h2.trans (min_le_right _ _)⟩
    set K' : Set (ℝ × Y) := Icc (s - δ) (s + 1 + δ) ×ˢ univ
    have hK' : IsCompact K' := isCompact_Icc.prod isCompact_univ
    have hKK' : Icc s (s + 1) ×ˢ univ ⊆ interior K' := by
      rw [interior_prod_eq, interior_Icc, interior_univ]
      exact prod_mono_left fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hKU : K' ⊆ Ioo (-1) 2 ×ˢ univ :=
      prod_mono_left fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨A, hA⟩ := exists_sobolevSize_succ_le_sum he
      (isCompact_Icc.prod isCompact_univ) hK' hKK' k
    obtain ⟨B, hB⟩ := h.exists_sliceTerm_le (he := he) hu hu0 (fun n => (hz n).1) hw (by norm_num)
      hK' hKU k
    have hcov (G : ℝ × Y → SpinorPair) : sobolevSize (cylinderFrame e) K' k G ≤
        sobolevSize (cylinderFrame e) (Icc (s - δ) (s - δ + 1) ×ˢ univ) k G +
          sobolevSize (cylinderFrame e) (Icc (s + δ) (s + δ + 1) ×ˢ univ) k G := by
      refine (sobolevSize_mono ?_).trans (sobolevSize_union_le _ _ k G)
      rw [← union_prod]
      exact prod_mono_left fun t ht => (le_total t (s - δ + 1)).imp (fun h => ⟨ht.1, h⟩)
        fun h => ⟨by linarith, by linarith [ht.2]⟩
    have hi₁ := ih (s := s - δ) ⟨hδ1, by linarith⟩
    have hi₂ := ih (s := s + δ) ⟨by linarith, hδ2⟩
    have hFK' := exists_mul_le (A := 1) (fun n => by simpa using hcov (F n)) (exists_add_le hi₁ hi₂)
    -- the perturbation
    set Q : ℕ → ℝ × Y → SpinorPair := fun n p =>
      fieldSection (cylinderField (slicewiseDerivative q ![timeDeriv 1 (z n)] (z n)) p)
    have hQs (n : ℕ) : IsSmoothFamily (slicewiseDerivative q ![timeDeriv 1 (z n)] (z n)) :=
      isSmoothFamily_slicewiseDerivative hq.smooth (hv n) (hz n).1
    have hQ {r : ℝ} (hr : -1 ≤ r) (hr' : r + 1 ≤ 2) (hi : ∃ C : ℝ≥0, ∀ n,
        sobolevSize (cylinderFrame e) (Icc r (r + 1) ×ˢ univ) k (F n) ≤ C * N n) : ∃ C : ℝ≥0, ∀ n,
          sobolevSize (cylinderFrame e) (Icc r (r + 1) ×ˢ univ) k (Q n) ≤ C * N n := by
      have hK : IsCompact (Icc r (r + 1) ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
      have hsub : Icc r (r + 1) ⊆ Icc (-1 : ℝ) 2 := Icc_subset_Icc hr hr'
      obtain ⟨C₁, h1⟩ := exists_sobolevSize_apply_le hce hK (contMDiff_const (c := fieldSection)) k
      obtain ⟨C₂, h2⟩ := exists_sobolevSize_apply_le hce hK (contMDiff_const (c := sectionField)) k
      obtain ⟨C₃, h3⟩ := TendsToPath.exists_slicewiseDerivative_le hq (fun n => (hz n).1) hw
        (fun a ha b hb => h a (hsub ha) b (hsub hb)) k
      refine exists_mul_le (fun n => h1 _ (contMDiff_cylinderField (hQs n)))
        (exists_mul_le (fun n => h3 n _ (hv n)) (exists_mul_le (A := C₂) (fun n => ?_) hi))
      simpa only [F, sectionField_fieldSection] using h2 _ (hFs n)
    have hQK' := exists_mul_le (A := 1) (fun n => by simpa using hcov (Q n)) (exists_add_le
      (hQ hδ1.le (by linarith) hi₁) (hQ (by linarith) (by linarith) hi₂))
    -- the equation
    obtain ⟨C, hC⟩ := exists_sobolevSize_apply_le hce hK'
      (contMDiff_const (c := -ContinuousLinearMap.id ℝ SpinorPair)) k
    refine exists_mul_le (fun n => hA _ (hFs n)) (exists_add_le hFK' (exists_mul_le (A := C)
      (fun n => ?_) (exists_add_le (exists_mul_le (fun n => (hB n _ (hFs n)).2) hFK') hQK')))
    have hT := (hB n _ (hFs n)).1
    have hQn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (Q n) :=
      fieldSection.contMDiff.comp (contMDiff_cylinderField (hQs n))
    refine le_trans (le_of_eq (sobolevSize_congr_of_subset hK'.measurableSet
      (isOpen_Ioo.prod isOpen_univ) hKU (fun p hp => ?_) k))
        ((hC _ (hT.add hQn)).trans (mul_le_mul' le_rfl (sobolevSize_add_le hce hT hQn)))
    refine sum_frameDeriv_velocity hu hu0 hq (hz n).1 ?_
    filter_upwards [Ioo_mem_nhds hp.1.1 hp.1.2] with t ht
    exact (hz n).2 t (Ioo_subset_Icc_self ht)

/-- **The velocities of trajectories that converge** are bounded in every order by their `L²` norm
on a slightly longer piece. -/
theorem TendsToPath.exists_pathNormNat_timeDeriv_le {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {w : ℝ → MonopoleFloer.Field Y} (h : TendsToPath e (Icc (-1) 2) z w) (hw : IsSmoothFamily w)
    (hz : ∀ n, IsFlowOn he u (fun _ => q) (Icc (-1) 2) (z n)) (k : ℕ) : ∃ C : ℝ, ∀ n,
      pathNormNat e k (timeDeriv 1 (z n)) ≤
        C * √(∫ t in (-1)..2, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2) := by
  have hv (n : ℕ) := MonopoleFloer.isSmoothFamily_timeDeriv (hz n).1 1
  obtain ⟨A, hA⟩ := exists_sobolevSize_velocity_le hu hu0 hq hw hz h k (s := 0) (by norm_num)
  obtain ⟨B, hB⟩ := exists_sobolevSize_apply_le (isLocalFrameOn_cylinderFrame he)
    (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set Y)))
      (contMDiff_const (c := sectionField)) k
  obtain ⟨C, hC⟩ := exists_pathNormNat_le he k
  refine ⟨(C * B * A : ℝ≥0), fun n => ?_⟩
  have h1 := hB _ (fieldSection.contMDiff.comp (contMDiff_cylinderField (hv n)))
  simp only [Function.comp_apply, sectionField_fieldSection] at h1
  have h2 := (hA n).trans (mul_le_mul' le_rfl (sobolevSize_zero_fieldSection_le he (hv n)
    (by norm_num : (-1 : ℝ) ≤ 2)))
  rw [zero_add] at h2
  have h3 := (hC _ (hv n)).1.trans (mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl h2)))
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.coe_mul, ← ENNReal.coe_mul] at h3
  rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3

end FurtherProofs.MonopoleKnot
