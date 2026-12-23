/-
Operators on a punctured surface with nondegenerate limits at the punctures are Fredholm.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Gap
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Localisation
import Canon.Lemmas.FloerApplications.Taubes.Surface.SurfaceRellich

/-!
# Fredholm operators on a punctured surface

The operator `f ↦ df(X) + i df(iX) + A f` on functions on a punctured surface that tend to zero at
the punctures is Fredholm if the potential `A` has nondegenerate symmetric limits there.

## Main results

* `FarFloer.Taubes.isFredholm_surface`
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {z₀ z : v.Domain} {w : ℂ} {q : ℝ × ℝ} [CompactSpace v.Domain]
  [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)
  {K : Set v.Domain} {ρ : v.Domain → ℝ}

namespace IsTube

variable (hK : IsTube v z₀ w K) (hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hs : ∀ z ∉ K, ρ z = 0)
  (A : (testSpace hX).potentials)

/-- The defect of cutting. -/
theorem norm_defect_cut_le (h : annulus w (q.1 + q.2 * I) ∈ (chartAt ℂ z₀).target)
    (L : ℂ →L[ℝ] ℂ) :
    ‖L.comp ((hK.cut hX hρ hs).m q) + (hK.cut hX hρ hs).q q -
        ((hK.cut hX hρ hs).n q).comp (A.1 (tubePoint z₀ w q))‖ ≤
      |ρ (tubePoint z₀ w q)| *
          ‖tubeFactor X z₀ w (tubePoint z₀ w q) • A.1 (tubePoint z₀ w q) - L‖ +
        ‖tubeFactor X z₀ w (tubePoint z₀ w q) *
          surfaceOperator v X 0 (fun z => (ρ z : ℂ)) (tubePoint z₀ w q)‖ := by
  set z := tubePoint z₀ w q
  have h1 : L.comp ((hK.cut hX hρ hs).m q) + (hK.cut hX hρ hs).q q -
      ((hK.cut hX hρ hs).n q).comp (A.1 z) = -(ρ z • (tubeFactor X z₀ w z • A.1 z - L)) +
        (tubeFactor X z₀ w z * surfaceOperator v X 0 (fun z => (ρ z : ℂ)) z) • .id ℝ ℂ := by
    refine ContinuousLinearMap.ext fun c => ?_
    change L (tubeLift z₀ w (fun z => ρ z) q * c) + tubeLift z₀ w (fun z =>
      tubeFactor X z₀ w z * surfaceOperator v X 0 (fun z => (ρ z : ℂ)) z) q * c -
        tubeLift z₀ w (fun z => tubeFactor X z₀ w z * ρ z) q * A.1 z c = _
    rw [tubeLift_of_mem h, tubeLift_of_mem h, tubeLift_of_mem h, ← real_smul, map_smul]
    simp only [add_apply, neg_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply, real_smul,
      smul_eq_mul]
    ring
  rw [h1]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_neg, norm_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

/-- The defect of gluing. -/
theorem norm_defect_glue_le (hz : z ∈ K) (hi : z ∈ v.interior) (L : ℂ →L[ℝ] ℂ) :
    ‖(A.1 z).comp ((hK.glue hX hρ hs).m z) + (hK.glue hX hρ hs).q z -
        ((hK.glue hX hρ hs).n z).comp L‖ ≤
      ‖(tubeFactor X z₀ w z)⁻¹ * ρ z‖ * ‖tubeFactor X z₀ w z • A.1 z - L‖ +
        ‖surfaceOperator v X 0 (fun z => (ρ z : ℂ)) z‖ := by
  have h0 := (contMDiffAt_tubeFactor hX (hK.subset hz) hi ((hK.eq_iff hz).not.2 hi)).2
  have h1 : (A.1 z).comp ((hK.glue hX hρ hs).m z) + (hK.glue hX hρ hs).q z -
      ((hK.glue hX hρ hs).n z).comp L = ((tubeFactor X z₀ w z)⁻¹ * ρ z) •
        (tubeFactor X z₀ w z • A.1 z - L) +
          surfaceOperator v X 0 (fun z => (ρ z : ℂ)) z • .id ℝ ℂ := by
    refine ContinuousLinearMap.ext fun c => ?_
    change A.1 z (v.interior.indicator (fun z => (ρ z : ℂ)) z * c) +
      surfaceOperator v X 0 (fun z => (ρ z : ℂ)) z * c -
        (tubeFactor X z₀ w z)⁻¹ * ρ z * L c = _
    rw [indicator_of_mem hi, ← real_smul, map_smul]
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply, real_smul,
      smul_eq_mul]
    field_simp
    ring
  rw [h1]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one]

variable {A} {B : cylinderSpace.potentials}

include hK hρ in
/-- The defects are small near the punctures if the potentials have the same limit. -/
theorem eventually_defect_le (h : ∀ p ∈ K, p ∈ v.punctures → Tendsto (fun z =>
      tubeFactor X z₀ w z • A.1 z - B.1 (tubeCoordinate z₀ w z)) (𝓝[≠] p) (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ z in 𝓝ˢ (v.punctures : Set v.Domain), z ∈ K → z ∈ v.interior →
      |ρ z| * ‖tubeFactor X z₀ w z • A.1 z - B.1 (tubeCoordinate z₀ w z)‖ +
          ‖tubeFactor X z₀ w z * surfaceOperator v X 0 (fun z => (ρ z : ℂ)) z‖ ≤ ε ∧
        ‖(tubeFactor X z₀ w z)⁻¹ * ρ z‖ *
            ‖tubeFactor X z₀ w z • A.1 z - B.1 (tubeCoordinate z₀ w z)‖ +
          ‖surfaceOperator v X 0 (fun z => (ρ z : ℂ)) z‖ ≤ ε := by
  refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
  by_cases hpK : p ∈ K
  · obtain rfl := hK.eq_of_mem hpK hp
    obtain rfl := (hK.eq_iff hpK).2 hp
    have h1 := (continuous_surfaceOperator hX (ofRealCLM.contDiff.comp_contMDiff hρ)).tendsto p
    have h2 := (((hρ.continuous.tendsto p).mono_left nhdsWithin_le_nhds).abs.mul
      (h p hpK hp).norm).add (h1.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))).norm
    have h3 : surfaceOperator v X 0 (ofRealCLM ∘ ρ) p = 0 := surfaceOperator_of_mem_punctures hp
    rw [h3, norm_zero, norm_zero, mul_zero, add_zero] at h2
    filter_upwards [eventually_nhdsWithin_iff.1 (h2.eventually_le_const hε),
      eventually_nhdsWithin_iff.1 (eventually_tubeFactor hX hp)] with z h4 h5 hz hi
    have hzp : z ≠ p := fun h => hi (h ▸ hp)
    have h6 : ‖tubeFactor X p (chartAt ℂ p p) z‖ = 1 := by
      rw [h5 hzp, norm_mul, norm_endTurn, mul_one]
      rcases Int.units_eq_one_or (σ p) with h | h <;> simp [h]
    rw [norm_mul, h6, one_mul, norm_mul, norm_inv, h6, inv_one, one_mul, norm_real,
      Real.norm_eq_abs]
    exact ⟨h4 hzp, h4 hzp⟩
  · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with z hz hz'
    exact (hz hz').elim

include hK hρ hs in
theorem eventually_defect_cut_le (hB : ∀ s t (n : ℤ), B.1 (s, t + n) = B.1 (s, t))
    (h : ∀ p ∈ K, p ∈ v.punctures → Tendsto (fun z =>
      tubeFactor X z₀ w z • A.1 z - B.1 (tubeCoordinate z₀ w z)) (𝓝[≠] p) (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ z in 𝓝ˢ (v.punctures : Set v.Domain), ∀ q, (hK.cut hX hρ hs).map q = z →
      ‖(hK.cut hX hρ hs).defect A B q‖ ≤ ε := by
  filter_upwards [eventually_defect_le hX hK hρ h hε] with z hz q hq
  by_cases hq' : annulus w (q.1 + q.2 * I) ∈ (chartAt ℂ z₀).target
  · obtain rfl : tubePoint z₀ w q = z := hq
    by_cases hzK : tubePoint z₀ w q ∈ K
    · have h1 : chartAt ℂ z₀ (tubePoint z₀ w q) ≠ w := by
        rw [tubePoint, (chartAt ℂ z₀).right_inv hq']
        exact annulus_ne w _
      obtain ⟨n, hn⟩ := exists_tubeCoordinate_tubePoint hq'
      refine (hK.norm_defect_cut_le hX hρ hs A hq' _).trans ?_
      have h2 := (hz hzK ((hK.eq_iff hzK).not.1 h1)).1
      rwa [hn, hB] at h2
    · refine (hK.norm_defect_cut_le hX hρ hs A hq' _).trans ?_
      have h1 : (fun z => (ρ z : ℂ)) =ᶠ[𝓝 (tubePoint z₀ w q)] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
        rw [hs y hy, ofReal_zero, Pi.zero_apply]
      rw [surfaceOperator_eq_zero fun _ => h1, hs _ hzK, abs_zero, zero_mul, mul_zero, norm_zero,
        add_zero]
      exact hε.le
  · have h1 : (hK.cut hX hρ hs).defect A B q = 0 := by
      refine ContinuousLinearMap.ext fun c => ?_
      change B.1 q (tubeLift z₀ w (fun z => ρ z) q * c) + tubeLift z₀ w (fun z =>
        tubeFactor X z₀ w z * surfaceOperator v X 0 (fun z => (ρ z : ℂ)) z) q * c -
          tubeLift z₀ w (fun z => tubeFactor X z₀ w z * ρ z) q * A.1 (tubePoint z₀ w q) c = 0
      rw [tubeLift_of_notMem hq', tubeLift_of_notMem hq', tubeLift_of_notMem hq', zero_mul,
        zero_mul, map_zero, add_zero, sub_zero]
    rw [h1, norm_zero]
    exact hε.le

include hK hρ hs in
theorem eventually_defect_glue_le (h : ∀ p ∈ K, p ∈ v.punctures → Tendsto (fun z =>
      tubeFactor X z₀ w z • A.1 z - B.1 (tubeCoordinate z₀ w z)) (𝓝[≠] p) (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ q in cylinderEnds, ∀ z, (hK.glue hX hρ hs).map z = q →
      ‖(hK.glue hX hρ hs).defect B A z‖ ≤ ε := by
  obtain ⟨U, hU, hpU, hUε⟩ := mem_nhdsSet_iff_exists.1 (eventually_defect_le hX hK hρ h hε)
  have h1 : IsCompact (K \ U) := hK.isClosed.isCompact.diff hU
  have h2 : ContinuousOn (fun z => (tubeCoordinate z₀ w z).1) (K \ U) := by
    have h3 : ContinuousOn (fun z => -((2 * Real.pi)⁻¹ * Real.log ‖chartAt ℂ z₀ z - w‖))
        (K \ U) := by
      refine (((((chartAt ℂ z₀).continuousOn.mono (sdiff_subset.trans hK.subset)).sub
        continuousOn_const).norm.log fun z hz => ?_).const_mul _).neg
      exact norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hz.2 (hpU ((hK.eq_iff hz.1).1 h)))
    refine h3.congr fun z _ => ?_
    have h4 : -((2 * Real.pi : ℂ)⁻¹ * log (chartAt ℂ z₀ z - w)) =
        (-(2 * Real.pi)⁻¹ : ℝ) * log (chartAt ℂ z₀ z - w) := by
      push_cast
      ring
    change (-((2 * Real.pi : ℂ)⁻¹ * log (chartAt ℂ z₀ z - w))).re = _
    rw [h4, re_ofReal_mul, log_re, neg_mul]
  obtain ⟨R, hR⟩ := h1.exists_bound_of_continuousOn h2
  have h3 {z : v.Domain} (h : v.interior.indicator (fun z => (ρ z : ℂ)) z = 0)
      (h' : surfaceOperator v X 0 (fun z => (ρ z : ℂ)) z = 0)
      (h'' : (tubeFactor X z₀ w z)⁻¹ * ρ z = 0) : ‖(hK.glue hX hρ hs).defect B A z‖ ≤ ε := by
    have h4 : (hK.glue hX hρ hs).defect B A z = 0 := by
      refine ContinuousLinearMap.ext fun c => ?_
      change A.1 z (v.interior.indicator (fun z => (ρ z : ℂ)) z * c) +
        surfaceOperator v X 0 (fun z => (ρ z : ℂ)) z * c -
          (tubeFactor X z₀ w z)⁻¹ * ρ z * B.1 (tubeCoordinate z₀ w z) c = 0
      rw [h, h', h'', zero_mul, zero_mul, map_zero, add_zero, sub_zero]
    rw [h4, norm_zero]
    exact hε.le
  refine eventually_cylinderEnds.2 ⟨R + 1, fun q hq z hz => ?_⟩
  obtain rfl : tubeCoordinate z₀ w z = q := hz
  by_cases hzK : z ∈ K
  · by_cases hi : z ∈ v.punctures
    · refine h3 (indicator_of_notMem (not_not.2 hi : z ∉ v.interior) _)
        (surfaceOperator_of_mem_punctures hi) ?_
      rw [tubeFactor_eq_zero ((hK.eq_iff hzK).2 hi), inv_zero, zero_mul]
    · have hzU : z ∈ U := by_contra fun h3 => absurd (hR z ⟨hzK, h3⟩) (by
        rw [Real.norm_eq_abs]
        linarith)
      exact (hK.norm_defect_glue_le hX hρ hs A hzK hi _).trans (hUε hzU hzK hi).2
  · have h4 : (ρ z : ℂ) = 0 := by rw [hs z hzK, ofReal_zero]
    refine h3 (indicator_apply_eq_zero.2 fun _ => h4) (surfaceOperator_eq_zero fun _ => ?_) (by
      rw [h4, mul_zero])
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
    rw [hs y hy, ofReal_zero, Pi.zero_apply]

include hK in
/-- Cutting and gluing is the product with the cut-offs. -/
theorem glue_cut_apply {χ : v.Domain → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχs : ∀ z ∉ K, χ z = 0) {f : v.Domain → ℂ} (hf : f ∈ surfaceTests v) (z : v.Domain) :
    (hK.glue hX hχ hχs).m z ((hK.cut hX hρ hs).m ((hK.glue hX hχ hχs).map z)
        (f ((hK.cut hX hρ hs).map ((hK.glue hX hχ hχs).map z)))) = χ z * (ρ z * f z) ∧
      (hK.glue hX hχ hχs).n z ((hK.cut hX hρ hs).n ((hK.glue hX hχ hχs).map z)
        (f ((hK.cut hX hρ hs).map ((hK.glue hX hχ hχs).map z)))) = χ z * (ρ z * f z) := by
  change v.interior.indicator (fun z => (χ z : ℂ)) z *
    (tubeLift z₀ w (fun z => ρ z) (tubeCoordinate z₀ w z) *
      f (tubePoint z₀ w (tubeCoordinate z₀ w z))) = _ ∧ (tubeFactor X z₀ w z)⁻¹ * χ z *
    (tubeLift z₀ w (fun z => tubeFactor X z₀ w z * ρ z) (tubeCoordinate z₀ w z) *
      f (tubePoint z₀ w (tubeCoordinate z₀ w z))) = _
  by_cases hzK : z ∈ K
  · by_cases hz : z ∈ v.punctures
    · have h1 : f z = 0 := (hf.2 z hz).self_of_nhds
      rw [h1, indicator_of_notMem (not_not.2 hz : z ∉ v.interior),
        tubeFactor_eq_zero ((hK.eq_iff hzK).2 hz), inv_zero, zero_mul, zero_mul, mul_zero, zero_mul,
        mul_zero]
      exact ⟨rfl, rfl⟩
    · have hw := (hK.eq_iff hzK).not.2 hz
      have h1 : annulus w ((tubeCoordinate z₀ w z).1 + (tubeCoordinate z₀ w z).2 * I) ∈
          (chartAt ℂ z₀).target :=
        (annulus_tubeCoordinate hw).symm ▸ (chartAt ℂ z₀).map_source (hK.subset hzK)
      have h2 := (contMDiffAt_tubeFactor hX (hK.subset hzK) hz hw).2
      rw [indicator_of_mem (s := v.interior) hz, tubeLift_of_mem h1, tubeLift_of_mem h1,
        tubePoint_tubeCoordinate (hK.subset hzK) hw]
      exact ⟨rfl, by field_simp⟩
  · have h1 : v.interior.indicator (fun z => (χ z : ℂ)) z = 0 :=
      indicator_apply_eq_zero.2 fun _ => by rw [hχs z hzK, ofReal_zero]
    rw [h1, hχs z hzK, ofReal_zero, mul_zero, zero_mul, zero_mul, zero_mul]
    exact ⟨rfl, rfl⟩

end IsTube

theorem norm_units_smul_sub (s : ℤˣ) (t : ℂ) (A B : ℂ →L[ℝ] ℂ) :
    ‖(((s : ℤ) : ℂ) * t) • A - ((s : ℤ) : ℝ) • B‖ = ‖t • A - B‖ := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · have h : ((((-1 : ℤˣ) : ℤ) : ℂ) * t) • A - (((-1 : ℤˣ) : ℤ) : ℝ) • B = -(t • A - B) := by
      refine ContinuousLinearMap.ext fun c => ?_
      simp
      ring
    rw [h, norm_neg]

omit [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Every point has a neighbourhood that is a part of the cylinder with a nondegenerate loop of
symmetric maps, which is the limit of the potential at a puncture. -/
private theorem exists_isTube_loop (hX : IsSurfaceField v σ l X) {A : v.Domain → ℂ →L[ℝ] ℂ}
    {B : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hB : ∀ p ∈ v.punctures, Ends.IsSymmetricLoop (B p) ∧ IsNondegeneratePotential (B p) ∧
      Tendsto (fun z => endTurn v p (σ p) (l p) z • A z - B p (endCoordinate v p (σ p) z).im)
        (𝓝[≠] p) (𝓝 0)) (z : v.Domain) :
    ∃ w K, ∃ S : ℝ → ℂ →L[ℝ] ℂ, IsTube v z w K ∧ K ∈ 𝓝 z ∧ Ends.IsSymmetricLoop S ∧
      IsNondegeneratePotential S ∧ ∀ p ∈ K, p ∈ v.punctures → Tendsto
        (fun y => tubeFactor X z w y • A y - S (tubeCoordinate z w y).2) (𝓝[≠] p) (𝓝 0) := by
  obtain ⟨w, K, hK, hKz, hp⟩ := exists_isTube z
  by_cases hz : z ∈ v.punctures
  · obtain ⟨h1, h2, h3⟩ := hB z hz
    refine ⟨w, K, _, hK, hKz, isSymmetricLoop_units h1 (σ z), ?_, fun p hpK hp' => ?_⟩
    · have h4 (S : ℝ → ℂ →L[ℝ] ℂ) : (fun t => S t - (0 : ℝ) • ContinuousLinearMap.id ℝ ℂ) = S :=
        funext fun t => (congrArg (S t - ·) (zero_smul ℝ _)).trans (sub_zero _)
      have h5 := isNondegeneratePotential_units (c := 0) (σ z) (A := B z) (by rwa [mul_zero, h4])
      rwa [h4] at h5
    · obtain ⟨rfl, rfl⟩ := hp p hpK hp'
      refine tendsto_zero_iff_norm_tendsto_zero.2
        ((tendsto_zero_iff_norm_tendsto_zero.1 h3).congr' ?_)
      filter_upwards [eventually_tubeFactor hX hp'] with y hy
      have h4 : ((σ p : ℤ) : ℝ) * (tubeCoordinate p (chartAt ℂ p p) y).2 =
          (endCoordinate v p (σ p) y).im := by
        have h5 : endCoordinate v p (σ p) y = ((σ p : ℤ) : ℝ) *
            -((2 * Real.pi : ℂ)⁻¹ * log (chartAt ℂ p y - chartAt ℂ p p)) := by
          rw [endCoordinate]
          push_cast
          ring
        rw [h5, im_ofReal_mul]
        rfl
      rw [hy, ← h4]
      exact (norm_units_smul_sub _ _ _ _).symm
  · obtain ⟨ε, hε, h⟩ := exists_nondegenerate_sub (A := 0) contDiff_const (fun _ => rfl)
      fun _ _ _ => by simp
    refine ⟨w, K, _, hK, hKz, ⟨?_, ?_, ?_⟩, h ε hε.ne' (abs_of_pos hε).le, fun p hpK hp' =>
      (hz ((hp p hpK hp').1 ▸ hp')).elim⟩
    · have h1 : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℂ →L[ℝ] ℂ) - ε • .id ℝ ℂ := contDiff_const
      exact h1
    · exact fun _ => rfl
    · intro t v w
      simp
      ring

/-- Nondegenerate loops give Fredholm operators on the cylinder. -/
private theorem exists_potential {S : ℝ → ℂ →L[ℝ] ℂ} (hS : Ends.IsSymmetricLoop S)
    (hn : IsNondegeneratePotential S) : ∃ T : cylinderSpace.potentials,
      (∀ q, T.1 q = S q.2) ∧ (cylinderSpace.operator T).IsFredholm := by
  obtain ⟨e, he⟩ := isInvertible_cylinderSpace_operator hS.contDiff hS.periodic hS.inner_apply hn
  exact ⟨_, fun _ => rfl, he ▸ FloerAnalysis.isFredholm_equiv e⟩

/-- **Nondegenerate limits** at the punctures make the operator Fredholm. -/
theorem isFredholm_surface (A : (testSpace hX).potentials) {B : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hB : ∀ p ∈ v.punctures, Ends.IsSymmetricLoop (B p) ∧ IsNondegeneratePotential (B p) ∧
      Tendsto (fun z => endTurn v p (σ p) (l p) z • A.1 z - B p (endCoordinate v p (σ p) z).im)
        (𝓝[≠] p) (𝓝 0)) : ((testSpace hX).operator A).IsFredholm := by
  choose w K S hK hKz hS hSn hSA using exists_isTube_loop hX hB
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun z => interior (K z)) fun z _ =>
    interior_mem_nhds.2 (hKz z)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ
    (fun z : t => interior (K z)) (fun z => isOpen_interior) fun z hz => by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht.2 hz)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  choose χ hχ hχs hχ1 using fun z : t => exists_cutoff_eq_one (isClosed_tsupport (f z)) (hf z)
  have hfs : ∀ (i : t), ∀ z ∉ K i, f i z = 0 := fun i z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (interior_subset (hf i h))
  have h1 (i : t) (z : v.Domain) (y : ℂ) : (χ i z : ℂ) * (f i z * y) = f i z * y := by
    by_cases h : f i z = 0
    · rw [h, ofReal_zero, zero_mul, mul_zero]
    · rw [(hχ1 i).self_of_nhdsSet z (subset_tsupport _ h), ofReal_one, one_mul]
  have h2 (i : t) {g : v.Domain → ℂ} (hg : g ∈ surfaceTests v) (z : v.Domain) :=
    (hK i).glue_cut_apply hX (f i).contMDiff (hfs i) (hχ i) (hχs i) hg z
  have h3 : ∀ z, ∑ i, (f i z : ℂ) = 1 := fun z => by
    have h4 := f.sum_eq_one (mem_univ z)
    rw [finsum_eq_sum_of_fintype] at h4
    rw [← ofReal_sum, h4, ofReal_one]
  choose T hTS hT using fun i : t => exists_potential (hS i) (hSn i)
  have h4 (i : t) : ∀ p ∈ K i, p ∈ v.punctures → Tendsto (fun z => tubeFactor X i (w i) z • A.1 z -
      (T i).1 (tubeCoordinate i (w i) z)) (𝓝[≠] p) (𝓝 0) := by
    simpa only [hTS] using hSA i
  refine TestSpace.isFredholm_of_pieces (𝒴 := fun _ : t => cylinderSpace) (B := T)
    (isRellich_testSpace hX) (fun _ => isRellich_cylinderSpace)
    (fun i => (hK i).cut hX (f i).contMDiff (hfs i)) (fun i => (hK i).glue hX (hχ i) (hχs i))
    (fun g hg z => ?_) (fun g hg z => ?_) (fun i => ?_) (fun i ε hε => ?_) fun i ε hε => ?_
  · rw [Finset.sum_congr rfl fun i _ => (h2 i hg z).1.trans (h1 i z _), ← Finset.sum_mul, h3,
      one_mul]
  · rw [Finset.sum_congr rfl fun i _ => (h2 i hg z).2.trans (h1 i z _), ← Finset.sum_mul, h3,
      one_mul]
  · exact hT i
  · refine (hK i).eventually_defect_cut_le hX (f i).contMDiff (hfs i) (fun s t n => ?_) (h4 i) hε
    rw [hTS, hTS]
    simpa using ((hS i).periodic.int_mul n) t
  · exact (hK i).eventually_defect_glue_le hX (hχ i) (hχs i) (h4 i) hε

end FarFloer.Taubes
