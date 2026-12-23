/-
Bundles over convex sets are trivial.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OneGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FixedSection
import Mathlib.Algebra.QuaternionBasis

/-!
# Bundles over convex sets

A bundle over a star-shaped open set of a normed space has a smooth section of norm one which is
orthogonal to given orthonormal sections, as long as these do not span the fibres.  So a bundle of
quaternion algebras has frames there.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_orthogonal_section`: one more section.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_frame_of_starConvex`: frames over
  star-shaped sets.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isCovered_of_orthonormal`: two orthonormal
  imaginary sections trivialise a bundle of quaternion algebras.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isCovered_trivial`: the bundle is trivial.
-/

open scoped ContDiff RealInnerProductSpace
open Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Finitely many smooth sections are a tight frame of each fibre, up to a factor which is positive
on a given compact set. -/
theorem exists_tightFrame (F : MetricBundle T V) {K : Set M} (hK : IsCompact K) :
    ∃ (ι : Type) (_ : Fintype ι) (σ : ι → M → V) (h : M → ℝ), (∀ i, F.IsSmooth (σ i)) ∧
      ContMDiff I 𝓘(ℝ) ∞ h ∧ (∀ y, 0 ≤ h y) ∧ (∀ y p, ∑ i, ⟪σ i y, p⟫ • σ i y = h y • p) ∧
        ∀ y ∈ K, 0 < h y := by
  refine hK.induction_on (p := fun K => ∃ (ι : Type) (_ : Fintype ι) (σ : ι → M → V) (h : M → ℝ),
    (∀ i, F.IsSmooth (σ i)) ∧ ContMDiff I 𝓘(ℝ) ∞ h ∧ (∀ y, 0 ≤ h y) ∧
      (∀ y p, ∑ i, ⟪σ i y, p⟫ • σ i y = h y • p) ∧ ∀ y ∈ K, 0 < h y) ?_ ?_ ?_ fun x _ => ?_
  · exact ⟨Empty, inferInstance, nofun, 0, nofun, contMDiff_const, fun _ => le_rfl,
      fun y p => by simp, fun _ h => h.elim⟩
  · rintro K K' hKK' ⟨ι, _, σ, h, h1, h2, h3, h4, h5⟩
    exact ⟨ι, _, σ, h, h1, h2, h3, h4, fun y hy => h5 y (hKK' hy)⟩
  · rintro K K' ⟨ι, _, σ, h, h1, h2, h3, h4, h5⟩ ⟨ι', _, σ', h', h1', h2', h3', h4', h5'⟩
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim σ σ', fun y => h y + h' y, Sum.rec h1 h1',
      h2.add h2', fun y => add_nonneg (h3 y) (h3' y), fun y p => ?_, ?_⟩
    · simp [h4, h4', add_smul]
    · rintro y (hy | hy)
      · exact add_pos_of_pos_of_nonneg (h5 y hy) (h3' y)
      · exact add_pos_of_nonneg_of_pos (h3 y) (h5' y hy)
  · set k := T.index x
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
      ((T.isOpen_source k).mem_nhds (T.mem_source_index x))
    let b := stdOrthonormalBasis ℝ V
    refine ⟨{y | 0 < f y}, mem_nhdsWithin_of_mem_nhds ?_, Fin (finrank ℝ V), inferInstance,
      fun i => F.ofGauge k (tsupport f) fun y => f y • b i, fun y => f y ^ 2, fun i => ?_,
      f.contMDiff.pow 2, fun y => sq_nonneg _, fun y p => ?_, fun y hy => pow_pos hy 2⟩
    · filter_upwards [f.eventuallyEq_one] with y hy
      simp [hy]
    · exact F.isSmooth_ofGauge (isClosed_tsupport f) hf
        (f.contMDiff.contMDiffOn.smul contMDiffOn_const) fun y _ hy => by
          rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    · have h1 (i) : F.ofGauge k (tsupport f) (fun y => f y • b i) y =
          f y • (F.turn k y).symm (b i) := by
        refine (F.turn k y).injective (Eq.trans (F.read_ofGauge fun hy => ?_) (by simp))
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      have h2 := (b.map (F.turn k y).symm).sum_repr' p
      simp only [h1, real_inner_smul_left, smul_smul]
      conv_rhs => rw [← h2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [OrthonormalBasis.map_apply, smul_smul]
      congr 1
      ring

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {j : OpenPartialHomeomorph P M}

/-- **One more section of norm one** over a star-shaped set, orthogonal to given ones. -/
theorem exists_orthogonal_section (F : MetricBundle T V) (hj : ContMDiffOn 𝓘(ℝ, P) I ∞ j j.source)
    (hj' : ContMDiffOn I 𝓘(ℝ, P) ∞ j.symm j.target) {x₀ : P} (hx₀ : x₀ ∈ j.source)
    (hc : StarConvex ℝ x₀ j.source) {K : Set M} (hK : IsCompact K) (hjK : j.target ⊆ K) {r : ℕ}
    (hr : r < finrank ℝ V) {e : Fin r → M → V}
    (he : ∀ y ∈ j.target, Orthonormal ℝ (e · y)) (hs : ∀ y ∈ j.target, ∀ a, F.IsSmoothAt (e a) y) :
    ∃ s : M → V, ∀ y ∈ j.target, F.IsSmoothAt s y ∧ ‖s y‖ = 1 ∧ ∀ a, ⟪e a y, s y⟫ = 0 := by
  obtain ⟨ι, _, σ, h, h1, h2, -, h4, h5⟩ := F.exists_tightFrame hK
  have hin {f g : M → V} {y : M} (hf : F.IsSmoothAt f y) (hg : F.IsSmoothAt g y) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ⟪f y, g y⟫) y := F.isParallelPairing_inner.isSmoothAt hf hg
  have hsum {κ : Type} [Fintype κ] {f : κ → M → V} {y : M} (hf : ∀ i, F.IsSmoothAt (f i) y) :
      F.IsSmoothAt (fun y => ∑ i, f i y) y :=
    (contMDiffAt_finsetSum fun i _ => hf i).congr_of_eventuallyEq
      (.of_forall fun y => map_sum _ _ _)
  -- the parts of the sections orthogonal to the given ones
  let τ (i : ι) (y : M) : V := σ i y - ∑ a, ⟪e a y, σ i y⟫ • e a y
  have hτ {y : M} (hy : y ∈ j.target) (i : ι) : F.IsSmoothAt (τ i) y :=
    (ContMDiffAt.sub ((h1 i).isSmoothAt y) (hsum fun a =>
      IsSmoothAt.smul (hin (hs y hy a) ((h1 i).isSmoothAt y)) (hs y hy a))).congr_of_eventuallyEq
        (.of_forall fun y => map_sub _ _ _)
  have hτe {y : M} (hy : y ∈ j.target) (i : ι) (a : Fin r) : ⟪e a y, τ i y⟫ = 0 := by
    rw [inner_sub_right, (he y hy).inner_right_fintype, sub_self]
  have hp {y : M} (hy : y ∈ j.target) {p : V} (hp : ∀ a, ⟪e a y, p⟫ = 0) :
      ∑ i, ⟪σ i y, p⟫ • τ i y = h y • p := by
    have h6 (a : Fin r) : ∑ i, ⟪σ i y, p⟫ * ⟪e a y, σ i y⟫ = 0 := by
      have h7 := congrArg (fun q => ⟪e a y, q⟫) (h4 y p)
      simpa [inner_sum, real_inner_smul_right, hp] using h7
    simp only [τ, smul_sub, Finset.sum_sub_distrib, h4, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h6, zero_smul, Finset.sum_const_zero, sub_zero]
  let N (x : P) : (ι → ℝ) →L[ℝ] ι → ℝ := LinearMap.toContinuousLinearMap
    ((2 * (h (j x))⁻¹) • (LinearMap.pi fun i => innerₗ V (σ i (j x))) ∘ₗ
      (Fintype.linearCombination ℝ fun l => τ l (j x)) - LinearMap.id)
  have hN (x v i) : N x v i =
      2 * (h (j x))⁻¹ * ⟪σ i (j x), ∑ l, v l • τ l (j x)⟫ - v i := by
    simp [N, Fintype.linearCombination_apply, inner_sum, real_inner_smul_right]
  have hh {y : M} (hy : y ∈ j.target) : h y ≠ 0 := (h5 y (hjK hy)).ne'
  have hN1 : ContDiffOn ℝ ∞ N j.source := by
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun i x hx => ?_
    have hy := j.map_source hx
    have h6 : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y => 2 * (h y)⁻¹ * ⟪σ i y, ∑ l, v l • τ l y⟫ - v i) (j x) :=
      ((contMDiffAt_const.mul (h2.contMDiffAt.inv₀ (hh hy))).mul (hin ((h1 i).isSmoothAt _)
        (hsum fun l => IsSmoothAt.smul contMDiffAt_const (hτ hy l)))).sub contMDiffAt_const
    simp only [hN]
    exact (h6.comp x (hj.contMDiffAt (j.open_source.mem_nhds hx))).contDiffAt.contDiffWithinAt
  have hN2 (x) (hx : x ∈ j.source) (v) : N x (N x v) = v := by
    have hy := j.map_source hx
    set p := ∑ l, v l • τ l (j x)
    have h6 : ∑ l, N x v l • τ l (j x) = p := by
      simp only [hN, sub_smul, Finset.sum_sub_distrib, mul_smul]
      rw [← Finset.smul_sum, ← Finset.smul_sum, hp hy fun a => ?_, inv_smul_smul₀ (hh hy), two_smul,
        add_sub_cancel_right]
      simp [inner_sum, real_inner_smul_right, hτe hy]
    funext i
    rw [hN, h6, hN, sub_sub_cancel]
  have hN3 (x) (hx : x ∈ j.source) : ∃ v, v ≠ 0 ∧ N x v = v := by
    have hy := j.map_source hx
    have h6 : (Submodule.span ℝ (range (e · (j x))))ᗮ ≠ ⊥ := fun h => by
      have h7 := finrank_range_le_card (R := ℝ) (e · (j x))
      rw [Set.finrank, Submodule.orthogonal_eq_bot_iff.1 h, finrank_top, Fintype.card_fin] at h7
      omega
    obtain ⟨p, hpe, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h6
    have h7 := hp hy (p := p) fun a => (Submodule.mem_orthogonal _ _).1 hpe _
      (Submodule.subset_span ⟨a, rfl⟩)
    refine ⟨fun i => ⟪σ i (j x), p⟫, fun h8 => ?_, funext fun i => ?_⟩
    · simp only [fun i => congrFun h8 i, Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h7
      exact smul_ne_zero (hh hy) hp0 h7.symm
    · rw [hN, h7, real_inner_smul_right]
      field_simp [hh hy]
      ring
  obtain ⟨w, hw, hw'⟩ := Official.exists_fixed_section_of_starConvex j.open_source hx₀ hc hN1 hN2
    hN3
  let s (y : M) : V := ∑ l, w (j.symm y) l • τ l y
  have hs1 {y : M} (hy : y ∈ j.target) : F.IsSmoothAt s y := hsum fun l => IsSmoothAt.smul
    (contMDiffAt_pi_space.1 ((hw.contDiffAt (j.open_source.mem_nhds
      (j.map_target hy))).comp_contMDiffAt (hj'.contMDiffAt (j.open_target.mem_nhds hy))) l)
        (hτ hy l)
  have hs0 {y : M} (hy : y ∈ j.target) : s y ≠ 0 := fun h0 => by
    obtain ⟨h6, h7⟩ := hw' _ (j.map_target hy)
    refine h6 (funext fun i => ?_)
    have h8 := congrFun h7 i
    rw [hN, j.right_inv hy, show ∑ l, w (j.symm y) l • τ l y = 0 from h0, inner_zero_right] at h8
    simp only [Pi.zero_apply]
    linarith
  refine ⟨fun y => ‖s y‖⁻¹ • s y, fun y hy => ⟨IsSmoothAt.smul ?_ (hs1 hy), ?_, fun a => ?_⟩⟩
  · have h6 : 0 < ⟪s y, s y⟫ := real_inner_self_pos.2 (hs0 hy)
    simp only [norm_eq_sqrt_real_inner]
    exact ((Real.contDiffAt_sqrt h6.ne').comp_contMDiffAt (f := fun y => ⟪s y, s y⟫)
      (hin (hs1 hy) (hs1 hy))).inv₀ (Real.sqrt_pos.2 h6).ne'
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hs0 hy))]
  · simp [s, inner_sum, real_inner_smul_right, hτe hy]

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.InstantonKnot

open scoped Quaternion

/-- Two orthogonal imaginary units are the images of `i` and `j` under an automorphism. -/
theorem exists_quaternionMap {u v : ℍ[ℝ]} (hu : u.re = 0) (hv : v.re = 0) (hu1 : ‖u‖ = 1)
    (hv1 : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) : ∃ U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ p q, U (p * q) = U p * U q) ∧
      ∀ p, U p = p.re • (1 : ℍ[ℝ]) + p.imI • u + p.imJ • v + p.imK • (u * v) := by
  have hsq {p : ℍ[ℝ]} (hp : p.re = 0) (hp1 : ‖p‖ = 1) : star p = -p ∧ p * p = -1 := by
    have h1 : star p = -p := Quaternion.star_eq_neg.2 hp
    refine ⟨h1, ?_⟩
    have h2 := Quaternion.self_mul_star p
    rw [h1, Quaternion.normSq_eq_norm_mul_self, hp1, mul_neg, neg_eq_iff_eq_neg] at h2
    simpa using h2
  obtain ⟨hu2, hu3⟩ := hsq hu hu1
  obtain ⟨hv2, hv3⟩ := hsq hv hv1
  have h1 : v * u = -(u * v) := by
    have h2 : (u * v).re = 0 := by
      rwa [Quaternion.inner_def, hv2, mul_neg, Quaternion.re_neg, neg_eq_zero] at huv
    rw [← Quaternion.star_eq_neg.2 h2, StarMul.star_mul, hu2, hv2, neg_mul_neg]
  let B : QuaternionAlgebra.Basis ℍ[ℝ] (-1 : ℝ) 0 (-1) :=
    { i := u
      j := v
      k := u * v
      i_mul_i := by simp [hu3]
      j_mul_j := by simp [hv3]
      i_mul_j := rfl
      j_mul_i := by simp [h1] }
  let L : ℍ[ℝ] →ₐ[ℝ] ℍ[ℝ] := B.liftHom
  have hL (p : ℍ[ℝ]) : L p =
      p.re • (1 : ℍ[ℝ]) + p.imI • u + p.imJ • v + p.imK • (u * v) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    rfl
  have hn (p : ℍ[ℝ]) : ‖L p‖ = ‖p‖ := by
    have hs : star (L p) = L (star p) := by simp [hL, hu2, hv2, h1]
    have h2 := Quaternion.self_mul_star (L p)
    rw [hs, ← map_mul, Quaternion.self_mul_star] at h2
    have h3 : Quaternion.normSq (L p) = Quaternion.normSq p := by
      simpa [hL, hu, hv] using (congrArg QuaternionAlgebra.re h2).symm
    rwa [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self,
      mul_self_inj (norm_nonneg _) (norm_nonneg _)] at h3
  exact ⟨(⟨L.toLinearMap, hn⟩ : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ]).toLinearIsometryEquiv rfl, map_mul L, hL⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- **Two orthonormal imaginary sections** give a frame of a bundle. -/
private theorem QuaternionBundle.exists_frame_of_orthonormal (F : QuaternionBundle T) {O : Set M}
    (hO : IsOpen O) {u v : M → ℍ[ℝ]} (hu : ∀ y ∈ O, F.IsSmoothAt u y ∧ ‖u y‖ = 1 ∧ (u y).re = 0)
    (hv : ∀ y ∈ O, F.IsSmoothAt v y ∧ ‖v y‖ = 1 ∧ (v y).re = 0) (huv : ∀ y ∈ O, ⟪u y, v y⟫ = 0) :
    ∃ U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ y p q, U y (p * q) = U y p * U y q) ∧
      ∀ y ∈ O, ∀ p, F.IsSmoothAt (fun z => U z p) y := by
  have hU (y : M) : ∃ U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ p q, U (p * q) = U p * U q) ∧ (y ∈ O →
      ∀ p, U p = p.re • (1 : ℍ[ℝ]) + p.imI • u y + p.imJ • v y + p.imK • (u y * v y)) := by
    by_cases hy : y ∈ O
    · obtain ⟨U, hU, hU'⟩ := exists_quaternionMap (hu y hy).2.2 (hv y hy).2.2 (hu y hy).2.1
        (hv y hy).2.1 (huv y hy)
      exact ⟨U, hU, fun _ => hU'⟩
    · exact ⟨.refl ℝ ℍ[ℝ], fun _ _ => rfl, fun h => absurd h hy⟩
  choose U hU hU' using hU
  refine ⟨U, hU, fun y hy p => MetricBundle.IsSmoothAt.congr_of_eventuallyEq (f := fun y =>
    p.re • (1 : ℍ[ℝ]) + p.imI • u y + p.imJ • v y + p.imK • (u y * v y)) ?_ ?_⟩
  · exact (((MetricBundle.IsSmoothAt.smul contMDiffAt_const (F.isSmooth_one.isSmoothAt _)).add
      (.smul contMDiffAt_const (hu _ hy).1)).add (.smul contMDiffAt_const (hv _ hy).1)).add
        (.smul contMDiffAt_const (isSmoothAt_mul (hu _ hy).1 (hv _ hy).1))
  · filter_upwards [hO.mem_nhds hy] with y hy using hU' y hy p

/-- A frame trivialises a bundle. -/
private theorem QuaternionBundle.isCovered_of_frame {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {F : QuaternionBundle T} {j : OpenPartialHomeomorph N M} (hj : ContMDiffOn I' I ∞ j j.source)
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ y ∈ j.target, ∀ p, F.IsSmoothAt (fun z => U z p) y)
    (T' : MetricFrame I' N n) :
    (QuaternionBundle.trivial T').IsCovered F.toMetricBundle j fun x => U (j x) :=
  fun _ _ x hx hk _ => contMDiffAt_clm_of_apply fun p => ((MetricBundle.isSmoothAt_iff hk).1
    (hU _ (j.map_source hx) p)).comp x (hj.contMDiffAt (j.open_source.mem_nhds hx))

/-- **Two orthonormal imaginary sections** trivialise a bundle. -/
theorem QuaternionBundle.exists_isCovered_of_orthonormal {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (F : QuaternionBundle T) {j : OpenPartialHomeomorph N M} (hj : ContMDiffOn I' I ∞ j j.source)
    {u v : M → ℍ[ℝ]} (hu : ∀ y ∈ j.target, F.IsSmoothAt u y ∧ ‖u y‖ = 1 ∧ (u y).re = 0)
    (hv : ∀ y ∈ j.target, F.IsSmoothAt v y ∧ ‖v y‖ = 1 ∧ (v y).re = 0)
    (huv : ∀ y ∈ j.target, ⟪u y, v y⟫ = 0) (T' : MetricFrame I' N n) :
    ∃ U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, U x (p * q) = U x p * U x q) ∧
      (QuaternionBundle.trivial T').IsCovered F.toMetricBundle j U :=
  let ⟨U, hU, h1⟩ := F.exists_frame_of_orthonormal j.open_target hu hv huv
  ⟨fun x => U (j x), fun x => hU (j x), isCovered_of_frame hj h1 T'⟩

variable [FiniteDimensional ℝ E] [T2Space M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {j : OpenPartialHomeomorph P M}

/-- **Bundles over star-shaped sets** have frames. -/
theorem QuaternionBundle.exists_frame_of_starConvex (F : QuaternionBundle T)
    (hj : ContMDiffOn 𝓘(ℝ, P) I ∞ j j.source) (hj' : ContMDiffOn I 𝓘(ℝ, P) ∞ j.symm j.target)
    {x₀ : P} (hx₀ : x₀ ∈ j.source) (hc : StarConvex ℝ x₀ j.source) {K : Set M} (hK : IsCompact K)
    (hjK : j.target ⊆ K) : ∃ U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ y p q, U y (p * q) = U y p * U y q) ∧
      ∀ y ∈ j.target, ∀ p, F.IsSmoothAt (fun z => U z p) y := by
  have h1 (y : M) : F.IsSmoothAt (fun _ => 1) y := F.isSmooth_one.isSmoothAt y
  have hin (p : ℍ[ℝ]) : ⟪(1 : ℍ[ℝ]), p⟫ = p.re := by simp [Quaternion.inner_def]
  obtain ⟨u, hu⟩ := F.exists_orthogonal_section hj hj' hx₀ hc hK hjK (r := 1) (e := fun _ _ => 1)
    (by simp [Quaternion.finrank_eq_four]) (fun y _ => ⟨fun _ => norm_one, Subsingleton.pairwise⟩)
    fun y _ _ => h1 y
  obtain ⟨v, hv⟩ := F.exists_orthogonal_section hj hj' hx₀ hc hK hjK (r := 2)
    (e := ![fun _ => 1, u]) (by simp [Quaternion.finrank_eq_four])
    (fun y hy => ⟨Fin.forall_fin_two.2 ⟨norm_one, (hu y hy).2.1⟩, fun a b hab => by
      have h2 := (hin _).symm.trans ((hu y hy).2.2 0)
      fin_cases a <;> fin_cases b <;> simp_all [Quaternion.inner_def]⟩)
    fun y hy => Fin.forall_fin_two.2 ⟨h1 y, (hu y hy).1⟩
  exact F.exists_frame_of_orthonormal j.open_target
    (fun y hy => ⟨(hu y hy).1, (hu y hy).2.1, (hin _).symm.trans ((hu y hy).2.2 0)⟩)
    (fun y hy => ⟨(hv y hy).1, (hv y hy).2.1, (hin _).symm.trans ((hv y hy).2.2 0)⟩)
    fun y hy => (hv y hy).2.2 1

/-- **Bundles over convex sets are trivial.** -/
theorem QuaternionBundle.exists_isCovered_trivial (F : QuaternionBundle T)
    (hj : ContMDiffOn 𝓘(ℝ, P) I ∞ j j.source) (hj' : ContMDiffOn I 𝓘(ℝ, P) ∞ j.symm j.target)
    (hc : Convex ℝ j.source) {K : Set M} (hK : IsCompact K) (hjK : j.target ⊆ K)
    (T' : MetricFrame 𝓘(ℝ, P) P n) : ∃ U : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ x p q, U x (p * q) = U x p * U x q) ∧
        (QuaternionBundle.trivial T').IsCovered F.toMetricBundle j U := by
  obtain h | ⟨x₀, hx₀⟩ := j.source.eq_empty_or_nonempty
  · exact ⟨fun _ => .refl ℝ ℍ[ℝ], fun _ _ _ => rfl, fun _ _ x hx => absurd hx (h ▸ notMem_empty x)⟩
  · obtain ⟨U, hU, h1⟩ := F.exists_frame_of_starConvex hj hj' hx₀ (hc.starConvex hx₀) hK hjK
    exact ⟨fun x => U (j x), fun x => hU (j x), isCovered_of_frame hj h1 T'⟩

end FurtherProofs.InstantonKnot
