/-
The approximate primitive of a one-form on a box in a gauge with a small connection.
-/
import Canon.Lemmas.Gauge.CylinderDecay.BoxHomotopy
import Canon.Lemmas.Gauge.CylinderDecay.Integral
import Canon.Lemmas.Gauge.CylinderDecay.Model
import Canon.Lemmas.Manifold.GermExtension

/-!
# Primitives on a box in a nearly flat gauge

In a gauge `k` in which the connection is `a'`, small on a box, a one-form `u` with components
`k w` has the rotation of `w` equal to its covariant rotation up to `a' • w`; so `w` is the
differential of a function bounded by `u`, up to the covariant rotation and `|a'| |u|`.

## Main results

* `Gauge.CylinderDecay.exists_local_primitive`: the approximate primitive.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Function

noncomputable section

namespace Gauge.CylinderDecay

/-- The transpose of an endomorphism of the fibre, read in the standard basis. -/
def transposeApply (L : Fib →L[ℝ] Fib) (v : Fib) : Fib :=
  ∑ j, ⟪L (EuclideanSpace.single j 1), v⟫ • EuclideanSpace.single j (1 : ℝ)

/-- Smooth rotations and sections give smooth transposed sections. -/
theorem contDiffOn_transposeApply {s : Set Coord} {k : Coord → (Fib →L[ℝ] Fib)}
    {v : Coord → Fib} (hk : ContDiffOn ℝ ∞ k s) (hv : ContDiffOn ℝ ∞ v s) :
    ContDiffOn ℝ ∞ (fun x => transposeApply (k x) (v x)) s :=
  ContDiffOn.sum fun _ _ => ((hk.clm_apply contDiffOn_const).inner ℝ hv).smul contDiffOn_const

/-- The transpose of a rotation undoes it. -/
theorem IsRot.transposeApply_apply {L : Fib →L[ℝ] Fib} (h : IsRot L) (v : Fib) :
    transposeApply L (L v) = v := by
  ext i
  simp [transposeApply, h.inner_map, EuclideanSpace.inner_single_left, Pi.single_apply]

/-- A rotation undoes its transpose. -/
theorem IsRot.apply_transposeApply {L : Fib →L[ℝ] Fib} (h : IsRot L) (v : Fib) :
    L (transposeApply L v) = v := by
  obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1
    (show Function.Injective L.toLinearMap from h.injective) v
  show L (transposeApply L (L w)) = L w
  rw [h.transposeApply_apply]

/-- A closed box and the open box have the same integrals. -/
theorem setIntegral_openBox_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (lo hi : Coord) (f : Coord → V) : ∫ x in openBox lo hi, f x = ∫ x in Icc lo hi, f x :=
  setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc

/-- Integrals over a closed box of continuous functions compare if the functions compare inside. -/
theorem setIntegral_box_mono {lo hi : Coord} {f g : Coord → ℝ}
    (hf : ContinuousOn f (Icc lo hi)) (hg : ContinuousOn g (Icc lo hi))
    (h : ∀ x ∈ openBox lo hi, f x ≤ g x) : ∫ x in Icc lo hi, f x ≤ ∫ x in Icc lo hi, g x := by
  rw [← setIntegral_openBox_eq, ← setIntegral_openBox_eq]
  exact setIntegral_mono_on ((hf.integrableOn_compact isCompact_Icc).mono_set
      (openBox_subset_Icc lo hi))
    ((hg.integrableOn_compact isCompact_Icc).mono_set (openBox_subset_Icc lo hi))
    (isOpen_openBox lo hi).measurableSet h

/-- The Leibniz rule for the application of a family of linear maps. -/
theorem pd_clm_apply {k : Coord → (Fib →L[ℝ] Fib)} {v : Coord → Fib} {x : Coord}
    (hk : DifferentiableAt ℝ k x) (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    pd i (fun y => k y (v y)) x = pd i k x (v x) + k x (pd i v x) := by
  simp [pd, fderiv_clm_apply hk hv, add_comm]

/-- The covariant derivative in a gauge in which the connection is `a'`. -/
theorem covd_gauge {a : Fin 3 → Coord → Fib} {a' : Fin 3 → Coord → Fib}
    {k : Coord → (Fib →L[ℝ] Fib)} {v : Coord → Fib} {x : Coord} (hk : DifferentiableAt ℝ k x)
    (hv : DifferentiableAt ℝ v x) {i : Fin 3}
    (h : ∀ w, pd i k x w + br (a i x) (k x w) = k x (br (a' i x) w)) :
    covd a i (fun y => k y (v y)) x = k x (pd i v x + br (a' i x) (v x)) := by
  rw [covd, pd_clm_apply hk hv, map_add, ← h]
  abel

/-- **The approximate primitive in a nearly flat gauge.** -/
theorem exists_local_primitive {Q : Set Coord} (hQ : IsOpen Q) {lo hi : Coord}
    (h : ∀ i, lo i < hi i) (hsub : Icc lo hi ⊆ Q) :
    ∃ C, 0 ≤ C ∧ ∀ (a a' : Fin 3 → Coord → Fib) (k : Coord → (Fib →L[ℝ] Fib))
      (u : Fin 3 → Coord → Fib) (ε : ℝ),
      (∀ i, ContDiffOn ℝ ∞ (a i) Q) → (∀ i, ContDiffOn ℝ ∞ (u i) Q) → ContDiff ℝ ∞ k →
      (∀ x ∈ Icc lo hi, IsRot (k x) ∧
        ∀ i v, pd i k x v + br (a i x) (k x v) = k x (br (a' i x) v)) →
      (∀ i, ∀ x ∈ Icc lo hi, ‖a' i x‖ ≤ ε) →
      ∃ (w : Fin 3 → Coord → Fib) (ξ : Coord → Fib),
        (∀ i, ContDiff ℝ ∞ (w i)) ∧ ContDiff ℝ ∞ ξ ∧
        (∀ x ∈ Icc lo hi, ∀ i, k x (w i x) = u i x) ∧
        (∫ x in Icc lo hi, ‖ξ x‖ ^ 2) ≤ C * ∫ x in Icc lo hi, ∑ i, ‖u i x‖ ^ 2 ∧
        (∫ x in Icc lo hi, ∑ i, ‖pd i ξ x - w i x‖ ^ 2) ≤
          C * ((∑ i, ∫ x in Icc lo hi, ‖covRot a u i x‖ ^ 2) +
            ε ^ 2 * ∫ x in Icc lo hi, ∑ i, ‖u i x‖ ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := exists_box_primitive h
  obtain ⟨χ, hχ, -, hχ1, L, hL, hLQ, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near isCompact_Icc hQ hsub
  have hsupp : tsupport χ ⊆ Q :=
    (closure_minimal (fun x hx => by_contra fun hn => (mem_support.1 hx) (hχ0 x hn)) hL.isClosed).trans hLQ
  refine ⟨9 * max C₀ 0, by positivity, fun a a' k u ε ha hu hk hrel ha' => ?_⟩
  set w : Fin 3 → Coord → Fib := fun i x => χ x • transposeApply (k x) (u i x) with hwdef
  have hw : ∀ i, ContDiff ℝ ∞ (w i) := fun i =>
    contDiff_smul_of_tsupport_subset hQ hχ (contDiffOn_transposeApply hk.contDiffOn (hu i)) hsupp
  have hkw : ∀ x ∈ Icc lo hi, ∀ i, k x (w i x) = u i x := fun x hx i => by
    simp [hwdef, hχ1.self_of_nhdsSet x hx, (hrel x hx).1.apply_transposeApply]
  have hnorm : ∀ x ∈ Icc lo hi, ∀ i, ‖w i x‖ = ‖u i x‖ := fun x hx i => by
    rw [← (hrel x hx).1.norm_map, hkw x hx i]
  obtain ⟨ξ, hξ, hξ1, hξ2⟩ := hC₀ w hw
  set U := ∫ x in Icc lo hi, ∑ i, ‖u i x‖ ^ 2 with hU
  have hU0 : 0 ≤ U := integral_nonneg fun x => by positivity
  have hC : C₀ ≤ max C₀ 0 := le_max_left _ _
  refine ⟨w, ξ, hw, hξ, hkw, ?_, ?_⟩
  · have e : ∫ x in Icc lo hi, ∑ i, ‖w i x‖ ^ 2 = U :=
      setIntegral_congr_fun measurableSet_Icc fun x hx => by simp [hnorm x hx]
    rw [e] at hξ1
    nlinarith [mul_le_mul_of_nonneg_right hC hU0, le_max_right C₀ 0]
  have hci : ∀ i, ContinuousOn (fun x => ‖covRot a u i x‖ ^ 2) (Icc lo hi) := fun i =>
    ((((contDiffOn_covd hQ ha (hu _) _).sub (contDiffOn_covd hQ ha (hu _) _)).continuousOn.mono
      hsub).norm.pow 2)
  have hcu : ContinuousOn (fun x => ∑ i, ‖u i x‖ ^ 2) (Icc lo hi) :=
    continuousOn_finsetSum _ fun i _ => ((hu i).continuousOn.mono hsub).norm.pow 2
  have hcurl : ∀ i, ∫ x in Icc lo hi,
      ‖pd (i + 1) (w (i + 2)) x - pd (i + 2) (w (i + 1)) x‖ ^ 2 ≤
        3 * (∫ x in Icc lo hi, ‖covRot a u i x‖ ^ 2) + 3 * ε ^ 2 * U := by
    intro i
    have hcl : ContinuousOn (fun x => ‖pd (i + 1) (w (i + 2)) x - pd (i + 2) (w (i + 1)) x‖ ^ 2)
        (Icc lo hi) :=
      (((contDiff_pd (hw _) _).sub (contDiff_pd (hw _) _)).continuous.norm.pow 2).continuousOn
    have h3 : ContinuousOn (fun x => 3 * ‖covRot a u i x‖ ^ 2) (Icc lo hi) :=
      continuousOn_const.mul (hci i)
    have h4 : ContinuousOn (fun x => 3 * ε ^ 2 * ∑ j, ‖u j x‖ ^ 2) (Icc lo hi) :=
      continuousOn_const.mul hcu
    rw [hU, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h3.integrableOn_compact isCompact_Icc)
        (h4.integrableOn_compact isCompact_Icc)]
    refine setIntegral_box_mono hcl (h3.add h4) fun x hx => ?_
    have hx' := openBox_subset_Icc lo hi hx
    obtain ⟨hr, hrel'⟩ := hrel x hx'
    have he : ∀ j l, covd a j (u l) x = k x (pd j (w l) x + br (a' j x) (w l x)) := by
      intro j l
      have hev : u l =ᶠ[𝓝 x] fun y => k y (w l y) := by
        filter_upwards [(isOpen_openBox lo hi).mem_nhds hx] with y hy
        exact (hkw y (openBox_subset_Icc lo hi hy) l).symm
      rw [← covd_gauge (hk.differentiable (by simp) x) ((hw l).differentiable (by simp) x)
        (hrel' j), covd, covd, pd_congr hev j, hev.eq_of_nhds]
    set p := pd (i + 1) (w (i + 2)) x - pd (i + 2) (w (i + 1)) x
    set q₁ := br (a' (i + 1) x) (w (i + 2) x)
    set q₂ := br (a' (i + 2) x) (w (i + 1) x)
    have hcr : ‖covRot a u i x‖ = ‖p + (q₁ - q₂)‖ := by
      rw [covRot, he, he, ← map_sub, hr.norm_map]
      congr 1
      simp only [p, q₁, q₂]
      abel
    have hq1 : ‖q₁‖ ≤ ε * ‖u (i + 2) x‖ := by
      rw [← hnorm x hx']
      exact (norm_br_le _ _).trans (mul_le_mul_of_nonneg_right (ha' _ x hx') (norm_nonneg _))
    have hq2 : ‖q₂‖ ≤ ε * ‖u (i + 1) x‖ := by
      rw [← hnorm x hx']
      exact (norm_br_le _ _).trans (mul_le_mul_of_nonneg_right (ha' _ x hx') (norm_nonneg _))
    have hp : ‖p‖ ≤ ‖covRot a u i x‖ + ε * ‖u (i + 2) x‖ + ε * ‖u (i + 1) x‖ := by
      have h1 := norm_sub_le (p + (q₁ - q₂)) (q₁ - q₂)
      rw [add_sub_cancel_right] at h1
      rw [hcr]
      linarith [norm_sub_le q₁ q₂]
    have hsum : ‖u (i + 2) x‖ ^ 2 + ‖u (i + 1) x‖ ^ 2 ≤ ∑ j, ‖u j x‖ ^ 2 := by
      rw [Fin.sum_univ_three]
      fin_cases i <;> simp <;>
        linarith [sq_nonneg ‖u 0 x‖, sq_nonneg ‖u 1 x‖, sq_nonneg ‖u 2 x‖]
    show ‖p‖ ^ 2 ≤ 3 * ‖covRot a u i x‖ ^ 2 + 3 * ε ^ 2 * ∑ j, ‖u j x‖ ^ 2
    calc ‖p‖ ^ 2 ≤ (‖covRot a u i x‖ + ε * ‖u (i + 2) x‖ + ε * ‖u (i + 1) x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hp 2
      _ ≤ 3 * ‖covRot a u i x‖ ^ 2 + 3 * ε ^ 2 * (‖u (i + 2) x‖ ^ 2 + ‖u (i + 1) x‖ ^ 2) := by
          nlinarith [sq_nonneg (‖covRot a u i x‖ - ε * ‖u (i + 2) x‖),
            sq_nonneg (‖covRot a u i x‖ - ε * ‖u (i + 1) x‖),
            sq_nonneg (ε * ‖u (i + 2) x‖ - ε * ‖u (i + 1) x‖)]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 3 * ε ^ 2 by positivity)
          linarith
  have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcurl i
  have hint : ∀ i, IntegrableOn (fun x => ‖pd i ξ x - w i x‖ ^ 2) (Icc lo hi) := fun i =>
    (((contDiff_pd hξ i).sub (hw i)).continuous.norm.pow 2).integrableOn_Icc
  rw [integral_finsetSum _ fun i _ => hint i]
  refine hξ2.trans ?_
  refine (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun i _ =>
    integral_nonneg fun x => by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left hsum1 (le_max_right _ _)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hm : 0 ≤ max C₀ 0 := le_max_right _ _
  have hR0 : 0 ≤ ∑ i, ∫ x in Icc lo hi, ‖covRot a u i x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity
  push_cast
  nlinarith [mul_nonneg hm hR0, mul_nonneg hm (mul_nonneg (sq_nonneg ε) hU0)]

end Gauge.CylinderDecay

end
