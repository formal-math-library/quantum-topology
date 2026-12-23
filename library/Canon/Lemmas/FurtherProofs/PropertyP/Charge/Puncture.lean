/-
The charges of two connections which a gauge transformation with singularities brings together.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.EndValue
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge

/-!
# The charge and gauge transformations with singularities

Let `u` be a function with values in the unit quaternions on an open set whose complement is
compact, and let the transform of the connection `A` by `u` be near the connection `B` at infinity.
Then the charges of `A` and `B` differ by the degree of `u` on a hypersurface around the
singularities, written as an integral with a cut-off function.

## Main results

* `FurtherProofs.PropertyP.integral_chargeDensity_sub_eq_zero`: changes in compact sets.
* `FurtherProofs.PropertyP.integral_chargeDensity_sub_eq`: the difference of the charges for
  connections which the gauge transformation makes equal at infinity.
* `FurtherProofs.PropertyP.charge_sub_charge_eq`: the same for connections of finite energy which
  it brings together.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {A B : Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ} {u : M → ℍ[ℝ]} {O : Set M} {χ : M → ℝ}

variable (I) in
omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] in
/-- A cut-off function which is one near a compact set. -/
private theorem exists_cutoff {S : Set M} (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ (ρ : M → ℝ) (K : Set M), ContMDiff I 𝓘(ℝ) ∞ ρ ∧ IsCompact K ∧ K ⊆ O ∧
      (∀ x ∈ S, ρ =ᶠ[𝓝 x] 1) ∧ (∀ x ∉ K, ρ x = 0) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, hSK, hKO⟩ := exists_compact_between hS hO hSO
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    hS.isClosed hSK
  exact ⟨ρ, K, ρ.contMDiff, hK, hKO, fun x hx => hρ1.filter_mono (nhds_le_nhdsSet hx), hρ0⟩

/-- **A change of the connection in a compact set** does not change the charge. -/
theorem integral_chargeDensity_sub_eq_zero
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0)
    (hc : ∀ i, HasCompactSupport fun x => B i x - A i x) :
    Integrable (fun x => chargeDensity he B x - chargeDensity he A x) (frameVolume e) ∧
      ∫ x, (chargeDensity he B x - chargeDensity he A x) ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  set S : Set M := ⋃ i, tsupport fun x => B i x - A i x
  have hS : IsCompact S := isCompact_iUnion fun i => (hc i).isCompact
  have hq : ∀ x ∉ S, chargeDensity he B x - chargeDensity he A x = 0 := fun x hx => by
    rw [sub_eq_zero]
    refine (density_congr he fun i => ?_).2
    have hi := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (mem_iUnion.2 ⟨i, h⟩)
    filter_upwards [hi] with y hy using sub_eq_zero.1 hy
  refine ⟨((continuous_chargeDensity he hB).sub
    (continuous_chargeDensity he hA)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hS hq), ?_⟩
  obtain ⟨ψ, K, hψ, hK, -, hψ1, hψ0⟩ := exists_cutoff I hS isOpen_univ (subset_univ S)
  have h := (integral_sum_frameDeriv_mul_eq_neg he (c := fun x l => transgression he A B l x)
    (fun l => (contMDiff_transgression he hA hB l).of_le (by simp)) hψ
    (HasCompactSupport.intro hK hψ0)).2
  have h0 : ∀ x, ∑ l, frameDeriv e l ψ x * transgression he A B l x = 0 := fun x =>
    Finset.sum_eq_zero fun l _ => by
      by_cases hx : x ∈ S
      · rw [frameDeriv, (hψ1 x hx).mfderiv_eq]
        exact mul_eq_zero_of_left (frameDeriv_fun_const e l (1 : ℝ) x) _
      · have hz : (fun i => B i x - A i x) = 0 := funext fun i =>
          image_eq_zero_of_notMem_tsupport (f := fun x => B i x - A i x) fun h =>
            hx (mem_iUnion.2 ⟨i, h⟩)
        rw [transgression, hz, wedgeField_zero_left, mul_zero]
  have h1 : ∀ x, ψ x * ∑ l, (frameDeriv e l (transgression he A B l) x +
      frameDivergence he l x * transgression he A B l x) =
        chargeDensity he B x - chargeDensity he A x := fun x => by
    rw [← chargeDensity_sub he hA hA0 hB hB0]
    by_cases hx : x ∈ S
    · rw [(hψ1 x hx).eq_of_nhds, Pi.one_apply, one_mul]
    · rw [hq x hx, mul_zero]
  rw [integral_congr_ae (ae_of_all _ h0), integral_zero, integral_congr_ae (ae_of_all _ h1)] at h
  exact neg_eq_zero.1 h.symm

variable (e A B u χ) in
/-- The form which is the transform of `A` where `χ` is one and `B` where `χ` is zero. -/
private def joined (i : Fin 4) (x : M) : ℍ[ℝ] :=
  B i x + χ x • (gaugeTransform e u A i x - B i x)

section Joined

variable (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i))
  (hO : IsOpen O) (hu : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u O) (hu1 : ∀ x ∈ O, ‖u x‖ = 1)
  (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχO : tsupport χ ⊆ O)

include he hA hB hO hu hu1 hχ hχO

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] in
private theorem contMDiff_joined (i : Fin 4) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (joined e A B u χ i) :=
  (hB i).add (((contMDiff_smul_gaugeTransform he hO hu hu1 hχ hχO hA i).sub
    (hχ.smul (hB i))).congr fun x => smul_sub (χ x) _ _)

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] he hA hB hχ in
private theorem re_joined (hA0 : ∀ i x, (A i x).re = 0) (hB0 : ∀ i x, (B i x).re = 0)
    (i : Fin 4) (x : M) : (joined e A B u χ i x).re = 0 := by
  by_cases hx : x ∈ tsupport χ
  · simp [joined, hB0, re_gaugeTransform_of_contMDiffOn hO hu hu1 (hχO hx) i (hA0 i x)]
  · simp [joined, hB0, image_eq_zero_of_notMem_tsupport hx]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  hB hχ in
/-- The densities of the joined form where the cut-off function is one. -/
private theorem density_joined {x : M} (hx : x ∉ tsupport fun x => 1 - χ x) :
    energyDensity he (joined e A B u χ) x = energyDensity he A x ∧
      chargeDensity he (joined e A B u χ) x = chargeDensity he A x := by
  have h := notMem_tsupport_iff_eventuallyEq.1 hx
  have hxO : x ∈ O := hχO (subset_tsupport _ (by simp [← sub_eq_zero.1 h.eq_of_nhds]))
  have hd := density_congr he (A := joined e A B u χ) (B := gaugeTransform e u A) (x := x)
    fun i => by
      filter_upwards [h] with y hy
      simp [joined, ← sub_eq_zero.1 hy]
  have hg := density_gaugeTransform_of_contMDiffOn he hO hu hu1 hxO hA
  exact ⟨hd.1.trans hg.1, hd.2.trans hg.2⟩

/-- The charge density of the joined form, for connections which are flat near the support of the
derivatives of the cut-off function. -/
private theorem integral_sub_joined_of_flat (hA0 : ∀ i x, (A i x).re = 0)
    (hB0 : ∀ i x, (B i x).re = 0) (hχ1 : HasCompactSupport fun x => 1 - χ x)
    (hAS : ∀ x ∈ tsupport χ ∩ tsupport fun x => 1 - χ x, ∀ᶠ y in 𝓝 x, ∀ i, A i y = 0)
    (hBS : ∀ x ∈ tsupport χ ∩ tsupport fun x => 1 - χ x,
      ∀ᶠ y in 𝓝 x, ∀ i, B i y = gaugeTransform e u 0 i y) :
    ∫ x, (chargeDensity he A x - chargeDensity he (joined e A B u χ) x) ∂frameVolume e =
      6⁻¹ * ∫ x, ∑ l, frameDeriv e l χ x * wedgeField (fun i => gaugeTransform e u 0 i x)
        (fun i j => ⁅gaugeTransform e u 0 i x, gaugeTransform e u 0 j x⁆) l ∂frameVolume e := by
  have hz : ∀ i : Fin 4, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ((0 : Fin 4 → M → ℍ[ℝ]) i) := fun i =>
    contMDiff_const
  have hq0 : ∀ x, chargeDensity he (0 : Fin 4 → M → ℍ[ℝ]) x = 0 := fun x => by
    simp [chargeDensity, curvature_zero he]
  have hden : ∀ x, chargeDensity he A x - chargeDensity he (joined e A B u χ) x =
      (1 - χ x) * chargeDensity he A x - (1 - χ x) * chargeDensity he B x := fun x => by
    by_cases h1 : x ∈ tsupport fun x => 1 - χ x
    · by_cases h0 : x ∈ tsupport χ
      · have hqC := (density_congr he (A := joined e A B u χ) (B := B) (x := x) fun i => by
          filter_upwards [hAS x ⟨h0, h1⟩, hBS x ⟨h0, h1⟩] with y hy hy'
          simp [joined, gaugeTransform, hy i, hy' i]).2
        have hqA : chargeDensity he A x = 0 := (density_congr he fun i => by
          filter_upwards [hAS x ⟨h0, h1⟩] with y hy using hy i).2.trans (hq0 x)
        have hqB : chargeDensity he B x = 0 := (density_congr he fun i => by
          filter_upwards [hBS x ⟨h0, h1⟩] with y hy using hy i).2.trans
            ((density_gaugeTransform_of_contMDiffOn he hO hu hu1 (hχO h0) hz).2.trans (hq0 x))
        rw [hqC, hqA, hqB, mul_zero]
      · rw [(density_congr he (A := joined e A B u χ) (B := B) (x := x) fun i => by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h0] with y hy
          simp [joined, hy]).2, image_eq_zero_of_notMem_tsupport h0, sub_zero, one_mul, one_mul]
    · rw [(density_joined he hA hO hu hu1 hχO h1).2,
        image_eq_zero_of_notMem_tsupport (f := fun x => 1 - χ x) h1, sub_self, zero_mul, zero_mul,
        sub_zero]
  have h1χ : ContMDiff I 𝓘(ℝ) ∞ fun x => 1 - χ x := contMDiff_const.sub hχ
  have hdχ : ∀ l x, frameDeriv e l (fun x => 1 - χ x) x = -frameDeriv e l χ x := fun l x => by
    have h := frameDeriv_fun_add e l (h1χ.mdifferentiableAt (x := x) (by simp))
      (hχ.mdifferentiableAt (x := x) (by simp))
    simp only [sub_add_cancel, frameDeriv_fun_const] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hdS : ∀ x ∉ tsupport χ ∩ tsupport fun x => 1 - χ x, ∀ l, frameDeriv e l χ x = 0 :=
    fun x hx l => by
    by_cases h0 : x ∈ tsupport χ
    · have h := notMem_tsupport_iff_eventuallyEq.1 fun h1 => hx ⟨h0, h1⟩
      rw [← neg_eq_zero, ← hdχ, frameDeriv, h.mfderiv_eq]
      exact frameDeriv_fun_const e l (0 : ℝ) x
    · rw [frameDeriv, (notMem_tsupport_iff_eventuallyEq.1 h0).mfderiv_eq]
      exact frameDeriv_fun_const e l (0 : ℝ) x
  have hinA := (integral_mul_chargeDensity he h1χ hχ1 hA hA0).2
  have hinB := (integral_mul_chargeDensity he h1χ hχ1 hB hB0).2
  have hWA : ∀ x, ∑ l, frameDeriv e l (fun x => 1 - χ x) x * wedgeField (fun i => A i x)
      (fun i j => (2⁻¹ : ℝ) • curvature he A i j x - (6⁻¹ : ℝ) • ⁅A i x, A j x⁆) l = 0 := fun x =>
    Finset.sum_eq_zero fun l _ => by
      by_cases hx : x ∈ tsupport χ ∩ tsupport fun x => 1 - χ x
      · have h : (fun i => A i x) = 0 := funext (hAS x hx).self_of_nhds
        rw [h, wedgeField_zero_left, mul_zero]
      · rw [hdχ, hdS x hx, neg_zero, zero_mul]
  have hWB : ∀ x, ∑ l, frameDeriv e l (fun x => 1 - χ x) x * wedgeField (fun i => B i x)
      (fun i j => (2⁻¹ : ℝ) • curvature he B i j x - (6⁻¹ : ℝ) • ⁅B i x, B j x⁆) l =
      6⁻¹ * ∑ l, frameDeriv e l χ x * wedgeField (fun i => gaugeTransform e u 0 i x)
        (fun i j => ⁅gaugeTransform e u 0 i x, gaugeTransform e u 0 j x⁆) l := fun x => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hx : x ∈ tsupport χ ∩ tsupport fun x => 1 - χ x
    · have h : ∀ i, B i x = gaugeTransform e u 0 i x := (hBS x hx).self_of_nhds
      have hF : ∀ i j, curvature he B i j x = 0 := fun i j => by
        rw [curvature_congr he (B := gaugeTransform e u 0) (fun i => by
            filter_upwards [hBS x hx] with y hy using hy i),
          curvature_gaugeTransform_of_contMDiffOn he hO hu hu1 (hχO hx.1) hz, curvature_zero he,
          mul_zero, zero_mul]
      have h6 := wedgeField_add_smul (fun i => gaugeTransform e u 0 i x)
        (fun i j => ⁅gaugeTransform e u 0 i x, gaugeTransform e u 0 j x⁆) 0 (-6⁻¹) 0 l
      simp only [Pi.zero_apply, smul_zero, add_zero, zero_mul, neg_smul] at h6
      simp only [hF, h, hdχ, smul_zero, zero_sub, h6]
      ring
    · simp [hdχ, hdS x hx]
  rw [integral_congr_ae (ae_of_all _ hWA), integral_zero, neg_zero] at hinA
  rw [integral_congr_ae (ae_of_all _ hWB), integral_const_mul] at hinB
  have := isLocallyFiniteMeasure_frameVolume he
  have hm : ∀ {C : Fin 4 → M → ℍ[ℝ]}, (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (C i)) →
      Integrable (fun x => (1 - χ x) * chargeDensity he C x) (frameVolume e) := fun hC =>
    (h1χ.continuous.mul (continuous_chargeDensity he hC)).integrable_of_hasCompactSupport
      hχ1.mul_right
  rw [integral_congr_ae (ae_of_all _ hden), integral_sub (hm hA) (hm hB), hinA, hinB, zero_sub,
    neg_neg]

/-- The charge density of the joined form. -/
private theorem integral_sub_joined (hA0 : ∀ i x, (A i x).re = 0) (hB0 : ∀ i x, (B i x).re = 0)
    (hχ1 : HasCompactSupport fun x => 1 - χ x) :
    Integrable (fun x => chargeDensity he A x - chargeDensity he (joined e A B u χ) x)
      (frameVolume e) ∧
    ∫ x, (chargeDensity he A x - chargeDensity he (joined e A B u χ) x) ∂frameVolume e =
      6⁻¹ * ∫ x, ∑ l, frameDeriv e l χ x * wedgeField (fun i => gaugeTransform e u 0 i x)
        (fun i j => ⁅gaugeTransform e u 0 i x, gaugeTransform e u 0 j x⁆) l ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hJ : ∀ {A B : Fin 4 → M → ℍ[ℝ]}, (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) →
      (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) → Integrable (fun x => chargeDensity he A x -
        chargeDensity he (joined e A B u χ) x) (frameVolume e) := fun hA hB =>
    ((continuous_chargeDensity he hA).sub (continuous_chargeDensity he
      (contMDiff_joined he hA hB hO hu hu1 hχ hχO))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hχ1 fun x hx => sub_eq_zero.2
          (density_joined he hA hO hu hu1 hχO hx).2.symm)
  refine ⟨hJ hA hB, ?_⟩
  -- both connections are made flat near the support of the derivatives of `χ`
  have hS : IsCompact (tsupport χ ∩ tsupport fun x => 1 - χ x) :=
    hχ1.isCompact.inter_left (isClosed_tsupport χ)
  obtain ⟨ρ, K, hρ, hK, hKO, hρ1, hρ0⟩ := exists_cutoff I hS hO (inter_subset_left.trans hχO)
  have hρK : tsupport ρ ⊆ K := closure_minimal (fun x hx => by_contra fun h => hx (hρ0 x h))
    hK.isClosed
  have h1ρ : ContMDiff I 𝓘(ℝ) ∞ fun x => 1 - ρ x := contMDiff_const.sub hρ
  set A' : Fin 4 → M → ℍ[ℝ] := fun i x => (1 - ρ x) • A i x
  set B' : Fin 4 → M → ℍ[ℝ] := fun i x => (1 - ρ x) • B i x + ρ x • gaugeTransform e u 0 i x
  have hA' : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A' i) := fun i => h1ρ.smul (hA i)
  have hA'0 : ∀ i x, (A' i x).re = 0 := fun i x => by simp [A', hA0]
  have hB' : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B' i) := fun i => (h1ρ.smul (hB i)).add
    (contMDiff_smul_gaugeTransform he hO hu hu1 hρ (hρK.trans hKO) (fun _ => contMDiff_const) i)
  have hB'0 : ∀ i x, (B' i x).re = 0 := fun i x => by
    by_cases hx : x ∈ K
    · simp [B', hB0, re_gaugeTransform_of_contMDiffOn (A := 0) hO hu hu1 (hKO hx) i rfl]
    · simp [B', hB0, hρ0 x hx]
  have hcA := integral_chargeDensity_sub_eq_zero he hA' hA'0 hA hA0 fun i =>
    HasCompactSupport.intro hK fun x hx => by simp [A', hρ0 x hx]
  have hcJ := integral_chargeDensity_sub_eq_zero he
    (contMDiff_joined he hA hB hO hu hu1 hχ hχO) (re_joined hO hu hu1 hχO hA0 hB0)
    (contMDiff_joined he hA' hB' hO hu hu1 hχ hχO) (re_joined hO hu hu1 hχO hA'0 hB'0) fun i =>
    HasCompactSupport.intro hK fun x hx => by simp [joined, A', B', gaugeTransform, hρ0 x hx]
  have hnear : ∀ x ∈ tsupport χ ∩ tsupport fun x => 1 - χ x, ∀ᶠ y in 𝓝 x, ρ y = 1 := hρ1
  have hflat := integral_sub_joined_of_flat he hA' hB' hO hu hu1 hχ hχO hA'0 hB'0 hχ1
    (fun x hx => by
      filter_upwards [hnear x hx] with y hy i
      simp [A', hy]) fun x hx => by
      filter_upwards [hnear x hx] with y hy i
      simp [B', hy]
  have hsum : ∀ x, chargeDensity he A x - chargeDensity he (joined e A B u χ) x =
      (chargeDensity he A x - chargeDensity he A' x) +
        (chargeDensity he A' x - chargeDensity he (joined e A' B' u χ) x) +
          (chargeDensity he (joined e A' B' u χ) x - chargeDensity he (joined e A B u χ) x) :=
    fun x => by ring
  have hi : Integrable (fun x => (chargeDensity he A x - chargeDensity he A' x) +
      (chargeDensity he A' x - chargeDensity he (joined e A' B' u χ) x)) (frameVolume e) :=
    hcA.1.add (hJ hA' hB')
  rw [integral_congr_ae (ae_of_all _ hsum), integral_add hi hcJ.1, integral_add hcA.1 (hJ hA' hB'),
    hcA.2, hcJ.2, zero_add, add_zero, hflat]

/-- **The charges of two connections which a gauge transformation with singularities makes equal at
infinity** differ by the degree of the gauge transformation on the hypersurfaces around the
singularities. -/
theorem integral_chargeDensity_sub_eq (hA0 : ∀ i x, (A i x).re = 0) (hB0 : ∀ i x, (B i x).re = 0)
    (hχ1 : HasCompactSupport fun x => 1 - χ x)
    (hAB : ∀ i, HasCompactSupport fun x => χ x • (gaugeTransform e u A i x - B i x)) :
    Integrable (fun x => chargeDensity he A x - chargeDensity he B x) (frameVolume e) ∧
    ∫ x, (chargeDensity he A x - chargeDensity he B x) ∂frameVolume e =
      6⁻¹ * ∫ x, ∑ l, frameDeriv e l χ x * wedgeField (fun i => gaugeTransform e u 0 i x)
        (fun i j => ⁅gaugeTransform e u 0 i x, gaugeTransform e u 0 j x⁆) l ∂frameVolume e := by
  obtain ⟨hi, h⟩ := integral_sub_joined he hA hB hO hu hu1 hχ hχO hA0 hB0 hχ1
  obtain ⟨hi', h'⟩ := integral_chargeDensity_sub_eq_zero he hB hB0
    (contMDiff_joined he hA hB hO hu hu1 hχ hχO) (re_joined hO hu hu1 hχO hA0 hB0) fun i => by
      simpa only [joined, add_sub_cancel_left] using hAB i
  have hsum : ∀ x, chargeDensity he A x - chargeDensity he B x =
      (chargeDensity he A x - chargeDensity he (joined e A B u χ) x) +
        (chargeDensity he (joined e A B u χ) x - chargeDensity he B x) := fun x => by ring
  refine ⟨(hi.add hi').congr (ae_of_all _ fun x => (hsum x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hsum), integral_add hi hi', h', add_zero, h]

/-- **The charges of two connections of finite energy which a gauge transformation with
singularities brings together** differ by the degree of the gauge transformation on the
hypersurfaces around the singularities. -/
theorem charge_sub_charge_eq (hτ : IsExhaustion e τ) (hA0 : ∀ i x, (A i x).re = 0)
    (hB0 : ∀ i x, (B i x).re = 0) (hEA : Integrable (energyDensity he A) (frameVolume e))
    (hEB : Integrable (energyDensity he B) (frameVolume e))
    (hχ1 : HasCompactSupport fun x => 1 - χ x)
    (h2 : ∀ i, MemLp (fun x => χ x • (gaugeTransform e u A i x - B i x)) 2 (frameVolume e))
    (h4 : ∀ i, MemLp (fun x => χ x • (gaugeTransform e u A i x - B i x)) 4 (frameVolume e)) :
    charge he A - charge he B = (12 * Real.pi ^ 2)⁻¹ * ∫ x, ∑ l, frameDeriv e l χ x *
      wedgeField (fun i => gaugeTransform e u 0 i x)
        (fun i j => ⁅gaugeTransform e u 0 i x, gaugeTransform e u 0 j x⁆) l ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hJ := contMDiff_joined he hA hB hO hu hu1 hχ hχO
  have hE : Integrable (energyDensity he (joined e A B u χ)) (frameVolume e) := by
    have h : Integrable (fun x => energyDensity he (joined e A B u χ) x - energyDensity he A x)
        (frameVolume e) := ((continuous_energyDensity he hJ).sub
      (continuous_energyDensity he hA)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hχ1 fun x hx => sub_eq_zero.2
          (density_joined he hA hO hu hu1 hχO hx).1)
    exact (h.add hEA).congr (ae_of_all _ fun x => sub_add_cancel _ _)
  have hi : ∀ {C : Fin 4 → M → ℍ[ℝ]}, (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (C i)) →
      Integrable (energyDensity he C) (frameVolume e) →
      Integrable (chargeDensity he C) (frameVolume e) := fun hC hE => hE.mono'
        (continuous_chargeDensity he hC).aestronglyMeasurable
        (ae_of_all _ fun x => abs_chargeDensity_le he _ x)
  have h := (integral_sub_joined he hA hB hO hu hu1 hχ hχO hA0 hB0 hχ1).2
  rw [integral_sub (hi hA hEA) (hi hJ hE)] at h
  rw [charge_eq_of_memLp he hτ hB hB0 hJ (re_joined hO hu hu1 hχO hA0 hB0) hEB hE
    (by simpa only [joined, add_sub_cancel_left] using h2)
    (by simpa only [joined, add_sub_cancel_left] using h4), charge, charge, ← mul_sub, h, mul_inv,
    mul_inv]
  ring

end Joined

end FurtherProofs.PropertyP
