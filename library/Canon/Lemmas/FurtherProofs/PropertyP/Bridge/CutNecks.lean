/-
The necks around the first and the last hole of a cut cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlanarLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TubePiece
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Necks in the cut cylinder

The cut cylinder has three holes.  The products of small annuli about the first and the last of them
with the fibre are necks.

## Main results

* `FurtherProofs.PropertyP.exists_firstNeck`, `FurtherProofs.PropertyP.exists_lastNeck`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- Next to the hole its function is the coordinate, up to a root of the angle and a small angle. -/
theorem holeFunction_mul_conj_pos {w : ℂ} (h0 : w ≠ 0) (h : |w.im| < Real.pi) :
    0 < (holeFunction w.re (Complex.exp (w.im * Complex.I)) *
      conj (-(Complex.exp (w.im / 2 * Complex.I) * w))).re := by
  have h1 : holeFunction w.re (Complex.exp (w.im * Complex.I)) *
      conj (-(Complex.exp (w.im / 2 * Complex.I) * w)) =
        (2 : ℝ) * (⟨w.re * Real.cos (w.im / 2), Real.sin (w.im / 2)⟩ * conj w) := by
    have h2 := Complex.mul_conj' (Complex.exp (w.im / 2 * Complex.I))
    rw [show (w.im / 2 : ℂ) = (w.im / 2 : ℝ) by push_cast; rfl, Complex.norm_exp_ofReal_mul_I] at h2
    rw [holeFunction_exp, map_neg, map_mul]
    push_cast at h2 ⊢
    linear_combination 2 * ⟨w.re * Real.cos (w.im / 2), Real.sin (w.im / 2)⟩ * conj w * h2
  obtain ⟨h2, h3⟩ := abs_lt.1 h
  have h4 : 0 < Real.cos (w.im / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [h1, Complex.re_ofReal_mul]
  refine mul_pos two_pos ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rcases lt_trichotomy w.im 0 with h5 | h5 | h5
  · have h6 := Real.sin_neg_of_neg_of_neg_pi_lt (x := w.im / 2) (by linarith) (by linarith)
    nlinarith [mul_pos_of_neg_of_neg h6 h5, mul_nonneg (mul_self_nonneg w.re) h4.le]
  · have h6 : w.re ≠ 0 := fun h6 => h0 (Complex.ext h6 h5)
    rw [h5]
    simpa using h6
  · have h6 := Real.sin_pos_of_pos_of_lt_pi (x := w.im / 2) (by linarith) (by linarith)
    nlinarith [mul_pos h6 h5, mul_nonneg (mul_self_nonneg w.re) h4.le]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ} {r δ : ℝ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  (H : IsStack a b [(0, E)]) {K : SurfaceNeck} {J : K × ℝ → N} (hJ : IsCollar E J r)
  (h : IsProductCollar J r K.normal K.tangent f v a b)
  (ha : ∀ s, a (J (s, 0)) = K.left s) (hb : ∀ s, b (J (s, 0)) = K.right s)
  (hδ : δ ∈ Ioo 0 1) (hδr : 3 * δ < r)
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)

include hJ h ha hb hδ hδr

/-- A map of an annulus to the plane about the angle `-2 * δ` gives a neck in the cut cylinder. -/
theorem exists_cutNeck {κ : ℝ} (hκ : κ = 0 ∨ κ = 2 * Real.pi) {γ c m : ℂ → ℂ}
    (hγ : ∀ z ∈ {z : ℂ | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1}, ContDiffAt ℝ ∞ γ z ∧
      HasDerivAt γ ((δ / 32 : ℝ) * (c z * c z)) z ∧ γ z ≠ 0 ∧ ‖γ z‖ < δ ∧ ContDiffAt ℝ ∞ c z ∧
      c z ≠ 0 ∧ ContinuousAt m z ∧ ∃ ρ : ℝ, 0 < ρ ∧ m z ^ 2 * z = -(ρ * γ z))
    (hγi : InjOn γ {z : ℂ | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1}) :
    ∃ k : K.piece → (H.cutCylinder hf δ).piece,
      (∀ x, H.cutPlane hf δ (k x) = κ - 2 * δ + Complex.I * conj (γ (K.plane x)) ∧
        CyclicCover.proj ((H.cutCylinder hf δ).base (k x)).2 =
          J ((K.base x).2, (H.cutPlane hf δ (k x)).re - κ)) ∧ Piece.IsPart k ∧
      Piece.CarriesField k (fun x => normalField K.normal (K.base x).2)
        fun x => v (CyclicCover.proj ((H.cutCylinder hf δ).base x).2) := by
  let t : ℂ × K → ℝ := fun p => (γ p.1).im - 2 * δ
  have ht : ∀ p ∈ K.region, t p ∈ Ioo (-r) r := fun p hp => by
    have h1 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (hγ p.1 hp).2.2.2.1)
    exact ⟨by simp only [t]; linarith, by simp only [t]; linarith [hδ.1]⟩
  have hne : Nonempty H.Cut := by
    obtain ⟨s⟩ : Nonempty K := inferInstance
    exact ⟨CyclicCover.mk (J (s, 0)) 0 (hJ.apply_eq s 0 ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩)⟩
  have hq : ∀ p ∈ K.region, ∃ q : H.Cut, q.proj = J (p.2, t p) ∧ q.height = t p + κ :=
    fun p hp => by
      refine ⟨CyclicCover.mk (J (p.2, t p)) (t p + κ) ?_, rfl, rfl⟩
      refine (hJ.apply_eq p.2 (t p) (ht p hp)).trans ?_
      rcases hκ with rfl | rfl
      · simp
      · push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  choose! q hq1 hq2 using hq
  let g : ℂ × K → ℝ × H.Cut := fun p => ((γ p.1).re, q p)
  let F : ℂ × K → ℂ := fun p => holeFunction (γ p.1).re (Complex.exp (t p * Complex.I))
  have hF : ∀ p ∈ K.region, 0 < (F p).im := fun p hp => by
    have h1 := (hγ p.1 hp).2.2.2.1
    have h2 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)
    have h3 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h1)
    rw [im_holeFunction_exp, ← mul_neg]
    refine mul_pos (by linarith [hδ.2]) (neg_pos.2 ?_)
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by simp only [t]; linarith [hδ.1])
      (by simp only [t]; linarith [hδ.2, Real.pi_gt_three])
  have hL : ∀ p ∈ K.region, stackHole [(0, E), (0, fun y => E y * Complex.exp (2 * δ * Complex.I))]
      ((g p).1, (g p).2.proj) = F p * holeFunction (γ p.1).re
        (Complex.exp ((γ p.1).im * Complex.I)) := fun p hp => by
    rw [stackHole_pair, hq1 p hp, hJ.apply_eq p.2 _ (ht p hp), ← Complex.exp_add]
    congr 3
    simp only [t]
    push_cast
    ring
  refine Exists.imp (fun k hk => ⟨?base, hk.2⟩) <|
    IsLabelling.exists_map_of_plane (hA := K.isLabelling)
    (hE := SurfaceNeck.finrank_neck) (he := K.isLocalFrameOn)
    (hA' := (H.cutCylinder hf δ).isLabelling) (hE' := HoledCylinder.finrank_cylinder)
    (he' := isLocalFrameOn_cylinderFrame (H.cutCylinder hf δ).isLocalFrameOn) (g := g)
    (s := fun p => normalField K.normal p.2) (s' := fun p => v (CyclicCover.proj p.2))
    (c := fun p => c p.1) (a := ![fun p => Complex.exp ((γ p.1).im / 4 * Complex.I) * m p.1 *
      holeFunction (γ p.1).re (Complex.exp (t p * Complex.I)) ^ (2⁻¹ : ℂ), fun _ => 1])
    (B := fun p => complexMatrix ((δ / 32 : ℝ) * (c p.1 * c p.1)))
    ?hg ?hs ?hs1 ?hB ?hgi ?hB0 ?hc ?hc0 ?hcB ?hs' ?ha ?haA
  case hg =>
    intro p hp
    have h1 := (hγ p.1 hp).2.2.2.1
    have h2 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)
    have h3 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h1)
    refine ⟨⟨⟨by simp only [g]; linarith [hδ.2], by simp only [g]; linarith [hδ.2]⟩, ?_⟩, ?_⟩
    · show (q p).height ∈ _
      rw [hq2 p hp]
      rcases hκ with rfl | rfl
      · exact ⟨by simp only [t]; linarith, by simp only [t]; linarith [hδ.2, Real.pi_gt_three]⟩
      · exact ⟨by simp only [t]; linarith [Real.pi_pos], by simp only [t]; linarith⟩
    · refine (hL p hp).trans_ne (mul_ne_zero (fun h4 => ?_) fun h4 => ?_)
      · have h5 := hF p hp
        simp [h4] at h5
      · have h5 := holeFunction_mul_conj_pos (hγ p.1 hp).2.2.1 (((Complex.abs_im_le_norm _).trans_lt
          h1).trans (hδ.2.trans (by linarith [Real.pi_gt_three])))
        simp [h4] at h5
  case hs => exact (h.isStableFrame.contMDiff_normalField.comp contMDiff_snd).contMDiffOn
  case hs1 => exact fun p _ => h.isStableFrame.normal_mul_self p.2
  case hB =>
    intro p hp
    obtain ⟨h1, h2, -⟩ := hγ p.1 hp
    have h3 := h.isPlaneAt_plane hJ (γ := fun z => γ z - 2 * δ * Complex.I)
      (h1.sub contDiffAt_const) (by simpa [t] using abs_lt.2 (ht p hp)) p.2
    rw [planeDeriv_eq_complexMatrix (h2.sub_const _)] at h3
    refine h3.lift (η := fun p => t p + κ) ?_ ?_
    · exact ((Complex.continuous_im.continuousAt.comp
        (h1.continuousAt.comp continuousAt_fst)).sub continuousAt_const).add continuousAt_const
    · filter_upwards [K.region.isOpen.mem_nhds hp] with p' hp'
      exact ⟨by simp [g], (hq1 p' hp').trans (by simp [t]), hq2 p' hp'⟩
  case hgi =>
    intro p hp p' hp' hpp
    have h1 : (γ p.1).re = (γ p'.1).re := congrArg Prod.fst hpp
    have h2 : q p = q p' := congrArg Prod.snd hpp
    have h3 : t p = t p' := by
      have h4 := congrArg CyclicCover.height h2
      rw [hq2 p hp, hq2 p' hp'] at h4
      linarith
    have h4 := congrArg CyclicCover.proj h2
    rw [hq1 p hp, hq1 p' hp'] at h4
    refine Prod.ext (hγi hp hp' (Complex.ext h1 (sub_left_injective h3))) ?_
    exact congrArg Prod.fst (hJ.injOn ⟨mem_univ _, ht p hp⟩ ⟨mem_univ _, ht p' hp'⟩ h4)
  case hB0 =>
    intro p hp
    rw [det_complexMatrix]
    refine pow_pos (norm_pos_iff.2 (mul_ne_zero ?_ ?_)) 2
    · exact Complex.ofReal_ne_zero.2 (by linarith [hδ.1])
    · exact mul_self_ne_zero.2 (hγ p.1 hp).2.2.2.2.2.1
  case hc => exact fun p hp => ((hγ p.1 hp).2.2.2.2.1.contMDiffAt.comp p
    contMDiffAt_fst).contMDiffWithinAt
  case hc0 => exact fun p hp => (hγ p.1 hp).2.2.2.2.2.1
  case hcB =>
    intro p hp
    rw [← complexMatrix_mul, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul]
    simpa [complexMatrix, Matrix.trace_fin_two] using
      mul_nonneg (div_nonneg hδ.1.le (by norm_num)) (mul_self_nonneg (Complex.normSq (c p.1)))
  case hs' =>
    intro p hp
    show v (q p).proj = _
    rw [hq1 p hp, h.field_eq p.2 _ (ht p hp)]
  case ha =>
    refine Fin.forall_fin_two.2 ⟨fun p hp => ContinuousAt.continuousWithinAt ?_,
      continuousOn_const⟩
    obtain ⟨h1, -, -, -, -, -, h2, -⟩ := hγ p.1 hp
    have h3 : ContinuousAt (fun p : ℂ × K => γ p.1) p := h1.continuousAt.comp continuousAt_fst
    have h4 : ContinuousAt F p := by
      simp only [F, holeFunction, t]
      fun_prop
    refine (ContinuousAt.mul ?_ (h2.comp continuousAt_fst)).mul
      ((continuousAt_cpow_const (Or.inr (hF p hp).ne')).comp h4)
    fun_prop
  case haA =>
    refine Fin.forall_fin_two.2 ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨-, -, h0, h1, -, -, -, ρ, hρ, h2⟩ := hγ p.1 hp
      have h3 : (H.cutCylinder hf δ).label 0 (g p) = a (q p).proj * stackHole [(0, E),
        (0, fun y => E y * Complex.exp (2 * δ * Complex.I))] ((g p).1, (g p).2.proj) := rfl
      have h4 : (Complex.exp ((γ p.1).im / 4 * Complex.I) * m p.1 * F p ^ (2⁻¹ : ℂ)) ^ 2 *
          (K.left p.2 * p.1) = K.left p.2 * F p * (ρ *
            -(Complex.exp ((γ p.1).im / 2 * Complex.I) * γ p.1)) := by
        have h5 : (F p ^ (2⁻¹ : ℂ)) ^ 2 = F p := Complex.cpow_nat_inv_pow _ two_ne_zero
        have h6 : Complex.exp ((γ p.1).im / 4 * Complex.I) ^ 2 =
            Complex.exp ((γ p.1).im / 2 * Complex.I) := by
          rw [← Complex.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [mul_pow, mul_pow, h5, h6]
        linear_combination K.left p.2 * F p * Complex.exp ((γ p.1).im / 2 * Complex.I) * h2
      have h5 := holeFunction_mul_conj_pos h0 (((Complex.abs_im_le_norm _).trans_lt h1).trans
        (hδ.2.trans (by linarith [Real.pi_gt_three])))
      have h6 : K.left p.2 * F p ≠ 0 := mul_ne_zero (norm_ne_zero_iff.1 (K.norm_left p.2 ▸
        one_ne_zero)) fun h7 => by simpa [h7] using hF p hp
      rw [h3, hL p hp, hq1 p hp, h.left_eq p.2 _ (ht p hp), ha]
      refine lt_of_lt_of_eq (mul_pos (mul_pos (pow_pos (norm_pos_iff.2 h6) 2) hρ) h5) ?_
      rw [← Complex.re_ofReal_mul]
      refine congrArg Complex.re (Eq.trans ?_ (congrArg (fun w => K.left p.2 * (F p *
        holeFunction (γ p.1).re (Complex.exp ((γ p.1).im * Complex.I))) * conj w) h4.symm))
      rw [map_mul conj (K.left p.2 * F p), map_mul conj (ρ : ℂ), Complex.conj_ofReal]
      push_cast
      rw [← Complex.mul_conj']
      ring
    · have h3 : (H.cutCylinder hf δ).label 1 (g p) = b (q p).proj := rfl
      rw [h3, hq1 p hp, h.right_eq p.2 _ (ht p hp), hb]
      have h4 := K.norm_right p.2
      show 0 < (K.right p.2 * conj ((1 : ℂ) ^ 2 * K.right p.2)).re
      rw [one_pow, one_mul, Complex.mul_conj', h4]
      simp
  case base =>
    intro x
    have h1 := SurfaceNeck.base_mem x
    have h2 : (H.cutCylinder hf δ).base (k x) = g (K.base x) := hk.1 x
    have h3 : H.cutPlane hf δ (k x) = κ - 2 * δ + Complex.I * conj (γ (K.plane x)) := by
      rw [IsStack.cutPlane, h2]
      show ((q (K.base x)).height : ℂ) + (γ (K.plane x)).re * Complex.I = _
      rw [hq2 _ h1]
      refine Complex.ext ?_ ?_ <;> simp [t, SurfaceNeck.plane]
      ring
    refine ⟨h3, ?_⟩
    rw [h2, h3]
    refine (hq1 _ h1).trans ?_
    congr 2
    simp [t, SurfaceNeck.plane]
    ring

/-- The neck around the first hole of the cut cylinder. -/
theorem exists_firstNeck : ∃ k : K.piece → (H.cutCylinder hf δ).piece,
    (∀ x, H.cutPlane hf δ (k x) = -(2 * δ) - (δ / 32 : ℝ) / conj (K.plane x) ∧
      CyclicCover.proj ((H.cutCylinder hf δ).base (k x)).2 =
        J ((K.base x).2, (H.cutPlane hf δ (k x)).re)) ∧ Piece.IsPart k ∧
    Piece.CarriesField k (fun x => normalField K.normal (K.base x).2)
      fun x => v (CyclicCover.proj ((H.cutCylinder hf δ).base x).2) := by
  obtain ⟨e, he⟩ : ∃ e : ℂ, e ^ 2 = Complex.I := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hδ1 := hδ.1
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ1.ne'
  have he0 : e ≠ 0 := fun h => Complex.I_ne_zero (by rw [← he, h, zero_pow two_ne_zero])
  have h0 : -((δ / 32 : ℝ) * Complex.I) ≠ 0 := neg_ne_zero.2 (mul_ne_zero
    (Complex.ofReal_ne_zero.2 (by positivity)) Complex.I_ne_zero)
  refine (exists_cutNeck H hJ h ha hb hδ hδr hf (.inl rfl)
    (γ := fun z => -((δ / 32 : ℝ) * Complex.I) * z⁻¹) (c := fun z => e * z⁻¹)
    (m := fun z => e * conj z) (fun z hz => ?_) ?_).imp fun k hk =>
      ⟨fun x => ⟨(hk.1 x).1.trans ?_, by simpa using (hk.1 x).2⟩, hk.2⟩
  · have hz0 : z ≠ 0 := fun h => by simpa [h] using (Real.exp_pos _).trans hz.1
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) z := contDiffAt_inv ℝ hz0
    refine ⟨contDiffAt_const.mul h1, ?_, mul_ne_zero h0 (inv_ne_zero hz0), ?_,
      contDiffAt_const.mul h1, mul_ne_zero he0 (inv_ne_zero hz0), by fun_prop,
      32 / δ * ‖z‖ ^ 4, by positivity, ?_⟩
    · refine ((hasDerivAt_inv hz0).const_mul (-((δ / 32 : ℝ) * Complex.I))).congr_deriv ?_
      rw [← inv_pow]
      linear_combination -((δ / 32 : ℝ) * z⁻¹ ^ 2) * he
    · have h2 : ‖z‖⁻¹ < 3 := (inv_lt_of_inv_lt₀ (Real.exp_pos 1)
        (Real.exp_neg 1 ▸ hz.1)).trans Real.exp_one_lt_three
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, norm_inv, Complex.norm_of_nonneg
        (by positivity)]
      nlinarith
    · have h2 := Complex.mul_conj' z
      push_cast
      field_simp
      linear_combination (conj z ^ 2 * z ^ 2) * he +
        Complex.I * (z * conj z + ‖z‖ ^ 2) * h2
  · exact fun z _ w _ hzw => inv_injective (mul_left_cancel₀ h0 hzw)
  · simp only [map_mul, map_neg, map_inv₀, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (δ / 32 * (conj (K.plane x))⁻¹) * Complex.I_sq

/-- The neck around the last hole of the cut cylinder. -/
theorem exists_lastNeck : ∃ k : K.piece → (H.cutCylinder hf δ).piece,
    (∀ x, H.cutPlane hf δ (k x) = 2 * Real.pi - 2 * δ + (δ / 32 : ℝ) * conj (K.plane x) ∧
      CyclicCover.proj ((H.cutCylinder hf δ).base (k x)).2 =
        J ((K.base x).2, (H.cutPlane hf δ (k x)).re - 2 * Real.pi)) ∧ Piece.IsPart k ∧
    Piece.CarriesField k (fun x => normalField K.normal (K.base x).2)
      fun x => v (CyclicCover.proj ((H.cutCylinder hf δ).base x).2) := by
  obtain ⟨e, he⟩ : ∃ e : ℂ, e ^ 2 = Complex.I := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hδ1 := hδ.1
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ1.ne'
  have he0 : e ≠ 0 := fun h => Complex.I_ne_zero (by rw [← he, h, zero_pow two_ne_zero])
  have h0 : (δ / 32 : ℝ) * Complex.I ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.2 (by positivity)) Complex.I_ne_zero
  refine (exists_cutNeck H hJ h ha hb hδ hδr hf (.inr rfl)
    (γ := fun z => (δ / 32 : ℝ) * Complex.I * z) (c := fun _ => e) (m := fun _ => e * Complex.I)
    (fun z hz => ?_) ?_).imp fun k hk => ⟨fun x => ⟨(hk.1 x).1.trans ?_, (hk.1 x).2⟩, hk.2⟩
  · have hz0 : z ≠ 0 := fun h => by simpa [h] using (Real.exp_pos _).trans hz.1
    refine ⟨contDiffAt_const.mul contDiffAt_id, ?_, mul_ne_zero h0 hz0, ?_, contDiffAt_const,
      he0, continuousAt_const, 32 / δ, by positivity, ?_⟩
    · simpa [← pow_two, he] using (hasDerivAt_id z).const_mul ((δ / 32 : ℝ) * Complex.I)
    · rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_of_nonneg (by positivity)]
      nlinarith [hz.2.trans Real.exp_one_lt_three]
    · push_cast
      field_simp
      linear_combination Complex.I * he + Complex.I_sq
  · exact fun z _ w _ hzw => mul_left_cancel₀ h0 hzw
  · simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (-(δ / 32) * conj (K.plane x)) * Complex.I_sq

end FurtherProofs.PropertyP
