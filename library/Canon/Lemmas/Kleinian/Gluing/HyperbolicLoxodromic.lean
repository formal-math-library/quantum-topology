/-
Loxodromic elements of a disc stabiliser are the hyperbolic elements in the chart of the disc.
-/
import Canon.Lemmas.Kleinian.Gluing.SetupCurves
import Canon.Lemmas.Kleinian.Uniformisation.JordanSphere
import Canon.Lemmas.Kleinian.Uniformisation.Unique.Marking

/-!
# Loxodromic and hyperbolic elements

A homeomorphism of the sphere that conjugates the action of a real matrix on the upper half-plane
to an isometry of upper half-space does so on the closed half-plane.  The isometry is therefore
loxodromic exactly when the matrix is hyperbolic: an elliptic matrix keeps orbits in compact
subsets of the half-plane, and a parabolic one moves them to one point in both directions of
time, while a loxodromic isometry has a source and a sink.  The chart of a deformed quasidisc
extends to such a homeomorphism, so for the stabiliser of a disc of a setting positive
translation lengths belong to loxodromic elements and these act as dilations.

## Main results

* `Kleinian.Gluing.isLoxodromic_iff_four_lt_trace_sq`: the criterion.
* `Kleinian.Gluing.Setup.IsNormalisation.isLoxodromic_of_le_dist`: displacement bounded below.
* `Kleinian.Gluing.Setup.IsNormalisation.exists_dilation_of_isLoxodromic`: dilations.
-/

noncomputable section

open Filter Function Hyperbolic Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint UpperHalfPlane
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning
open Kleinian.Uniformisation (complexMatrix closedUpper closure_coe_upper
  moebiusAtInfinity_complexMatrix infty_mem_closedUpper coe_mem_closedUpper)

namespace Kleinian.Gluing

variable {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} {H : OnePoint ℂ ≃ₜ OnePoint ℂ} {M : SL(2, ℝ)}

/-- The powers are intertwined with the powers. -/
theorem sphereMap_pow_apply_eq
    (h : ∀ w : ℍ, sphereMap g (H ((w : ℂ) : OnePoint ℂ)) = H (((M • w : ℍ) : ℂ) : OnePoint ℂ))
    (n : ℕ) (w : ℍ) :
    sphereMap (g ^ n) (H ((w : ℂ) : OnePoint ℂ)) =
      H (((M ^ n • w : ℍ) : ℂ) : OnePoint ℂ) := by
  induction n generalizing w with
  | zero => simp [sphereMap_one]
  | succ n ih => rw [pow_succ, pow_succ, sphereMap_mul, h, ih, mul_smul]

/-- The inverses are intertwined. -/
theorem sphereMap_inv_apply_eq
    (h : ∀ w : ℍ, sphereMap g (H ((w : ℂ) : OnePoint ℂ)) = H (((M • w : ℍ) : ℂ) : OnePoint ℂ))
    (w : ℍ) :
    sphereMap g⁻¹ (H ((w : ℂ) : OnePoint ℂ)) = H (((M⁻¹ • w : ℍ) : ℂ) : OnePoint ℂ) := by
  conv_lhs => rw [← smul_inv_smul M w, ← h, sphereMap_inv_apply]

/-- In moved coordinates the conjugate matrix is intertwined. -/
theorem sphereMap_conj_apply_eq
    (h : ∀ w : ℍ, sphereMap g (H ((w : ℂ) : OnePoint ℂ)) = H (((M • w : ℍ) : ℂ) : OnePoint ℂ))
    (P : SL(2, ℝ)) (w : ℍ) :
    sphereMap g (((moebiusHomeomorph (complexMatrix P)).trans H) ((w : ℂ) : OnePoint ℂ)) =
      ((moebiusHomeomorph (complexMatrix P)).trans H)
        ((((P⁻¹ * M * P) • w : ℍ) : ℂ) : OnePoint ℂ) := by
  simp only [Homeomorph.trans_apply, moebiusHomeomorph_apply, moebiusAtInfinity_complexMatrix,
    h, mul_smul, smul_inv_smul]

/-- The intertwining extends to the closed half-plane. -/
theorem sphereMap_apply_eq_of_mem_closedUpper
    (h : ∀ w : ℍ, sphereMap g (H ((w : ℂ) : OnePoint ℂ)) = H (((M • w : ℍ) : ℂ) : OnePoint ℂ))
    {x : OnePoint ℂ} (hx : x ∈ closedUpper) :
    sphereMap g (H x) = H (moebiusAtInfinity (complexMatrix M) x) := by
  rw [← closure_coe_upper] at hx
  refine closure_minimal ?_
    (isClosed_eq ((continuous_sphereMap g).comp H.continuous)
      (H.continuous.comp (moebiusHomeomorph (complexMatrix M)).continuous)) hx
  rintro _ ⟨z, hz, rfl⟩
  show sphereMap g (H z) = H (moebiusAtInfinity (complexMatrix M) z)
  rw [← show (((⟨z, hz⟩ : ℍ) : ℂ)) = z from rfl, moebiusAtInfinity_complexMatrix, h]

/-- Two points of the sphere are not the whole image of the half-plane. -/
theorem exists_apply_ne (H : OnePoint ℂ ≃ₜ OnePoint ℂ) (p q : OnePoint ℂ) :
    ∃ w : ℍ, H ((w : ℂ) : OnePoint ℂ) ≠ p ∧ H ((w : ℂ) : OnePoint ℂ) ≠ q := by
  let f : ℕ → OnePoint ℂ := fun n => H (((⟨⟨n, 1⟩, one_pos⟩ : ℍ) : ℂ) : OnePoint ℂ)
  have hf : Injective f := fun m n e => by
    have := congrArg Complex.re (OnePoint.coe_injective (H.injective e))
    simpa using this
  obtain ⟨n, hn⟩ := ((((finite_singleton q).insert p)).preimage hf.injOn).exists_notMem
  simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, not_or] at hn
  exact ⟨⟨⟨n, 1⟩, one_pos⟩, hn⟩

/-- A triangular matrix of trace `±2` fixes a point or moves it to infinity. -/
theorem smul_eq_or_tendsto_infty {N : SL(2, ℝ)} (hc : N 1 0 = 0)
    (ht : (N 0 0 + N 1 1) ^ 2 = 4) (w : ℍ) :
    N • w = w ∨
      Tendsto (fun n : ℕ => (((N ^ n • w : ℍ) : ℂ) : OnePoint ℂ)) atTop (𝓝 ∞) := by
  obtain ⟨had, hs⟩ := apply_eq_of_trace_sq hc ht
  set β : ℝ := N 0 1 * N 0 0
  have hstep : ∀ v : ℍ, ((N • v : ℍ) : ℂ) = v + β := fun v => by
    have hs' : ((N 0 0 : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    have h0 : ((N 0 0 : ℝ) : ℂ) ≠ 0 := fun e => by simp [e] at hs'
    rw [coe_specialLinearGroup_apply]
    simp only [hc, ← had, map_zero, zero_mul, zero_add, Algebra.algebraMap_self, RingHom.id_apply,
      Complex.ofReal_zero]
    rw [div_eq_iff h0]
    push_cast [β]
    linear_combination -((N 0 1 : ℝ) : ℂ) * hs'
  rcases eq_or_ne β 0 with hβ | hβ
  · exact Or.inl (UpperHalfPlane.ext (by rw [hstep, hβ, Complex.ofReal_zero, add_zero]))
  refine Or.inr ?_
  have hpow : ∀ n : ℕ, ((N ^ n • w : ℍ) : ℂ) = w + n * β := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, hstep, ih]; push_cast; ring
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) * |β| + -‖(w : ℂ)‖) (fun n => ?_)
    (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 hβ)))
  have := norm_sub_le ((w : ℂ) + n * β) w
  rw [add_sub_cancel_left, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs] at this
  rw [hpow]
  linarith

/-- **The criterion.**  An orientation-preserving isometry that a homeomorphism of the sphere
intertwines with a real matrix on the half-plane is loxodromic exactly when the matrix is
hyperbolic. -/
theorem isLoxodromic_iff_four_lt_trace_sq (hg : g ∈ orientationPreserving)
    (h : ∀ w : ℍ, sphereMap g (H ((w : ℂ) : OnePoint ℂ)) = H (((M • w : ℍ) : ℂ) : OnePoint ℂ)) :
    IsLoxodromic g ↔ 4 < (M 0 0 + M 1 1) ^ 2 := by
  constructor
  · intro hl
    obtain ⟨p, q, hpq, hp, hq, htend⟩ := hl.exists_tendsto_pow
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.1 hle) with hlt | heq
    · obtain ⟨w₀, hw₀, huniq⟩ := (existsUnique_smul_eq_self_iff M).2
        (by rw [Matrix.GeneralLinearGroup.IsElliptic, Matrix.IsElliptic, discr_coe]; linarith)
      obtain ⟨w, hwp, hwq⟩ := exists_apply_ne H p q
      set K : Set (OnePoint ℂ) :=
        H '' ((fun v : ℍ => ((v : ℂ) : OnePoint ℂ)) '' Metric.closedBall w₀ (dist w₀ w))
      have hK : IsClosed K :=
        (((isCompact_closedBall _ _).image
          (OnePoint.continuous_coe.comp UpperHalfPlane.continuous_coe)).image
            H.continuous).isClosed
      have hlim : ∀ (x : UpperHalfSpace ≃ᵢ UpperHalfSpace) (A : SL(2, ℝ)) (r : OnePoint ℂ),
          (∀ v : ℍ, sphereMap x (H ((v : ℂ) : OnePoint ℂ)) =
            H (((A • v : ℍ) : ℂ) : OnePoint ℂ)) → A • w₀ = w₀ → sphereMap g r = r →
          Tendsto (fun n : ℕ => sphereMap (x ^ n) (H ((w : ℂ) : OnePoint ℂ))) atTop (𝓝 r) →
          r = H ((w₀ : ℂ) : OnePoint ℂ) := by
        intro x A r hA hA₀ hr hx
        have hmem : r ∈ K := hK.mem_of_tendsto hx (.of_forall fun n => by
          refine ⟨_, ⟨A ^ n • w, ?_, rfl⟩, (sphereMap_pow_apply_eq hA n w).symm⟩
          have hfix : A ^ n • w₀ = w₀ := by
            induction n with
            | zero => rw [pow_zero, one_smul]
            | succ n ih => rw [pow_succ', mul_smul, ih, hA₀]
          rw [Metric.mem_closedBall, dist_comm]
          conv_lhs => rw [← hfix]
          rw [dist_smul])
        obtain ⟨_, ⟨v, -, rfl⟩, rfl⟩ := hmem
        rw [h] at hr
        rw [huniq v (UpperHalfPlane.ext (OnePoint.coe_injective (H.injective hr)))]
      exact hpq ((hlim g M p h hw₀ hp (htend _ hwp hwq).1).trans
        (hlim g⁻¹ M⁻¹ q (sphereMap_inv_apply_eq h) (inv_smul_eq_iff.2 hw₀.symm) hq
          (htend _ hwp hwq).2).symm)
    · obtain ⟨P, hP⟩ := exists_conj_apply_one_zero_eq_zero heq
      set φ := (moebiusHomeomorph (complexMatrix P)).trans H
      set N := P⁻¹ * M * P with hN
      have hφ : ∀ v : ℍ, sphereMap g (φ ((v : ℂ) : OnePoint ℂ)) =
          φ (((N • v : ℍ) : ℂ) : OnePoint ℂ) := sphereMap_conj_apply_eq h P
      have ht : (N 0 0 + N 1 1) ^ 2 = 4 := by
        rw [← heq, ← Matrix.trace_fin_two, ← Matrix.trace_fin_two, hN,
          Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
        simp
      obtain ⟨w, hwp, hwq⟩ := exists_apply_ne φ p q
      rcases smul_eq_or_tendsto_infty hP ht w with hfix | hinf
      · refine hwp (tendsto_nhds_unique (f := fun n : ℕ =>
          sphereMap (g ^ n) (φ ((w : ℂ) : OnePoint ℂ))) ?_ (htend _ hwp hwq).1)
        refine tendsto_const_nhds.congr fun n => ?_
        induction n with
        | zero => simp [sphereMap_one]
        | succ n ih => rw [pow_succ, sphereMap_mul, hφ, hfix, ← ih]
      · have hinv : Tendsto (fun n : ℕ => ((((N⁻¹) ^ n • w : ℍ) : ℂ) : OnePoint ℂ)) atTop
            (𝓝 ∞) := by
          refine (smul_eq_or_tendsto_infty (N := N⁻¹) ?_ ?_ w).resolve_left fun e => ?_
          · simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hP]
          · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, add_comm] using ht
          have hN' : ∀ n : ℕ, N ^ n • w = w := fun n => by
            induction n with
            | zero => rw [pow_zero, one_smul]
            | succ n ih => rw [pow_succ', mul_smul, ih]; exact (inv_smul_eq_iff.1 e).symm
          simp only [hN'] at hinf
          exact OnePoint.coe_ne_infty _ (tendsto_nhds_unique tendsto_const_nhds hinf)
        have key : ∀ {x : UpperHalfSpace ≃ᵢ UpperHalfSpace} {A : SL(2, ℝ)} {r : OnePoint ℂ},
            (∀ v : ℍ, sphereMap x (φ ((v : ℂ) : OnePoint ℂ)) =
              φ (((A • v : ℍ) : ℂ) : OnePoint ℂ)) →
            Tendsto (fun n : ℕ => (((A ^ n • w : ℍ) : ℂ) : OnePoint ℂ)) atTop (𝓝 ∞) →
            Tendsto (fun n : ℕ => sphereMap (x ^ n) (φ ((w : ℂ) : OnePoint ℂ))) atTop (𝓝 r) →
            r = φ ∞ := fun hA hlim hr => tendsto_nhds_unique hr
          (((φ.continuous.tendsto _).comp hlim).congr fun n =>
            (sphereMap_pow_apply_eq hA n w).symm)
        exact hpq ((key hφ hinf (htend _ hwp hwq).1).trans
          (key (sphereMap_inv_apply_eq hφ) hinv (htend _ hwp hwq).2).symm)
  · intro htr
    obtain ⟨P, a, ha, ha1, he⟩ := exists_conj_slDilation M htr
    set φ := (moebiusHomeomorph (complexMatrix P)).trans H
    set D := slDilation a ha
    have hD : P⁻¹ * M * P = D := by rw [he]; group
    have hφ : ∀ v : ℍ, sphereMap g (φ ((v : ℂ) : OnePoint ℂ)) =
        φ (((D • v : ℍ) : ℂ) : OnePoint ℂ) := hD ▸ sphereMap_conj_apply_eq h P
    obtain ⟨hD01, hD10, hD11⟩ : complexMatrix D 0 1 = 0 ∧ complexMatrix D 1 0 = 0 ∧
        complexMatrix D 1 1 ≠ 0 := by
      refine ⟨?_, ?_, ?_⟩
      · show ((D 0 1 : ℝ) : ℂ) = 0; simp [D, slDilation]
      · show ((D 1 0 : ℝ) : ℂ) = 0; simp [D, slDilation]
      · show ((D 1 1 : ℝ) : ℂ) ≠ 0; simp [D, slDilation, ha]
    have hinf : sphereMap g (φ ∞) = φ ∞ := by
      rw [sphereMap_apply_eq_of_mem_closedUpper hφ infty_mem_closedUpper,
        Deformation.moebiusAtInfinity_infty, if_pos hD10]
    have hzero : sphereMap g (φ ((0 : ℂ) : OnePoint ℂ)) = φ ((0 : ℂ) : OnePoint ℂ) := by
      rw [sphereMap_apply_eq_of_mem_closedUpper hφ (coe_mem_closedUpper.2 le_rfl),
        moebiusAtInfinity_coe_of_ne (by rwa [mul_zero, zero_add]), moebiusMap, mul_zero, mul_zero,
        zero_add, zero_add, hD01, zero_div]
    have hpow : ∀ n : ℕ, ((D ^ n • UpperHalfPlane.I : ℍ) : ℂ) =
        ((a ^ 2 : ℝ) : ℂ) ^ n * Complex.I := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_smul, coe_slDilation_smul, ih]; push_cast; ring
    have horbit : ∀ n : ℕ, φ ((((a ^ 2 : ℝ) : ℂ) ^ n * Complex.I : ℂ) : OnePoint ℂ) =
        sphereMap (g ^ n) (φ ((UpperHalfPlane.I : ℂ) : OnePoint ℂ)) := fun n => by
      rw [sphereMap_pow_apply_eq hφ, hpow]
    have hI0 : φ ((UpperHalfPlane.I : ℂ) : OnePoint ℂ) ≠ φ ((0 : ℂ) : OnePoint ℂ) :=
      φ.injective.ne fun e => UpperHalfPlane.ne_zero _ (OnePoint.coe_injective e)
    have hIinf : φ ((UpperHalfPlane.I : ℂ) : OnePoint ℂ) ≠ φ ∞ :=
      φ.injective.ne (OnePoint.coe_ne_infty _)
    have h2 : 0 < a ^ 2 := by positivity
    rcases lt_or_gt_of_ne ha1 with hlt | hgt
    · refine isLoxodromic_of_tendsto_pow hg (φ.injective.ne (OnePoint.coe_ne_infty _)) hzero hinf
        hI0 hIinf (((φ.continuous.tendsto _).comp ?_).congr horbit)
      refine (OnePoint.continuous_coe.tendsto _).comp ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2] :
          ‖((a ^ 2 : ℝ) : ℂ)‖ < 1)).mul_const Complex.I
    · refine isLoxodromic_of_tendsto_pow hg (φ.injective.ne (OnePoint.infty_ne_coe _)) hinf hzero
        hIinf hI0 (((φ.continuous.tendsto _).comp ?_).congr horbit)
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      simp only [norm_mul, norm_pow, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
      exact tendsto_pow_atTop_atTop_of_one_lt hgt

namespace Setup.IsNormalisation

variable {I J : Type*} {S : Setup I J} {ℋ : GluingData I J} {n : I → SL(2, ℂ)}
  {Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ} (hS : S.IsValid) (hN : S.IsNormalisation ℋ n Φ)
  (hop : ∀ i, ℋ.G i ≤ orientationPreserving) (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))
  {y : J} (z : Deformation (S.frame (S.piece y))) (g : ℋ.stab y)

/-- The chart of the deformed disc extends to a homeomorphism of the sphere that intertwines the
element with the matrix by which it acts in the chart. -/
theorem exists_sphere_intertwine :
    ∃ (H : OnePoint ℂ ≃ₜ OnePoint ℂ) (M : SL(2, ℝ)),
      (∀ w, discAct hS hQ z (stabHom hS hN hop y g) w = M • w) ∧
      ∀ w : ℍ, sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (H ((w : ℂ) : OnePoint ℂ)) =
        H (((M • w : ℍ) : ℂ) : OnePoint ℂ) := by
  set c := discChart hS hQ y z
  set a := stabHom hS hN hop y g
  obtain ⟨b, hb⟩ := z.exists_conjugates _ (discStab_le hS y a.2)
  obtain ⟨M, hM⟩ := exists_discAct_eq_smul hS hQ (z := z) a
  set C := c.map.onePointCongr.trans (moebiusHomeomorph c.moebius)
  have hC : ∀ w : ℍ, C ((w : ℂ) : OnePoint ℂ) = ((c.toFun w : ℂ) : OnePoint ℂ) := fun w => by
    rw [Homeomorph.trans_apply, onePointCongr_coe, moebiusHomeomorph_apply,
      moebiusAtInfinity_coe_of_ne (c.denom_ne_zero _ w.im_pos)]
    rfl
  set N := moebiusHomeomorph (n (ℋ.piece y))
  refine ⟨C.trans (z.map.onePointCongr.symm.trans N.symm), M, hM, fun w => N.injective ?_⟩
  have hNg : ∀ u, N (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) u) =
      sphereMoebius (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (N u) := fun u =>
    (sphereMoebius_stabMatrix hop g u).symm
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, hNg]
  refine z.map.onePointCongr.injective ?_
  rw [Homeomorph.apply_symm_apply, hb, Homeomorph.apply_symm_apply, hC, hC, ← hM,
    toFun_discAct hS hQ a hb]
  exact (planeMap_mem (map_discGroup_mapsTo hS) (mem_map_discGroup hS a.2 hb)
    (c.mapsTo w.im_pos)).2.2.symm

/-- **Positive translation length.**  An element of a stabiliser whose displacement in the chart
of a deformed disc is bounded below by a positive number is loxodromic. -/
theorem isLoxodromic_of_le_dist
    (hd : ∃ c > 0, ∀ w, c ≤ dist w (discAct hS hQ z (stabHom hS hN hop y g) w)) :
    IsLoxodromic (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) := by
  obtain ⟨H, M, hM, h⟩ := exists_sphere_intertwine hS hN hop hQ z g
  obtain ⟨c, hc, hd⟩ := hd
  simp only [hM] at hd
  refine (isLoxodromic_iff_four_lt_trace_sq (hop _ g.2.1) h).2 ?_
  rcases lt_trichotomy ((M 0 0 + M 1 1) ^ 2) 4 with hlt | heq | hgt
  · obtain ⟨w₀, hw₀, -⟩ := (existsUnique_smul_eq_self_iff M).2
      (by rw [Matrix.GeneralLinearGroup.IsElliptic, Matrix.IsElliptic, discr_coe]; linarith)
    have := hd w₀
    rw [hw₀, dist_self] at this
    linarith
  · exact absurd heq (trace_sq_ne_four_of_le_dist hc hd)
  · exact hgt

/-- **Loxodromic elements act as dilations** about an axis in the chart of a deformed disc. -/
theorem exists_dilation_of_isLoxodromic
    (hl : IsLoxodromic (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    ∃ (P : SL(2, ℝ)) (a : {x : ℝ // 0 < x}), (a : ℝ) ≠ 1 ∧
      ∀ w, discAct hS hQ z (stabHom hS hN hop y g) w = P • a • P⁻¹ • w := by
  obtain ⟨H, M, hM, h⟩ := exists_sphere_intertwine hS hN hop hQ z g
  obtain ⟨P, a, ha, ha1, he⟩ := exists_conj_slDilation M
    ((isLoxodromic_iff_four_lt_trace_sq (hop _ g.2.1) h).1 hl)
  refine ⟨P, ⟨a ^ 2, by positivity⟩, ha1, fun w => ?_⟩
  rw [hM, he, mul_smul, mul_smul]
  congr 1
  refine UpperHalfPlane.ext ?_
  rw [coe_slDilation_smul, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]

end Setup.IsNormalisation

end Kleinian.Gluing
