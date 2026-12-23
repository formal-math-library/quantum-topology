/-
Inclusions between the weighted edge spaces.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Conjugation

/-!
# Inclusions between weighted spaces

For `s' ≤ s` the spaces `y^s H¹₀` and `y^s L²` lie in `y^{s'} H¹₀` and `y^{s'} L²`, as the normal
coordinates are bounded on the cores of an atlas.  The linearisations on the two pairs of spaces
agree.

## Main results

* `KapustinWitten.EdgeLebesgue.exists_inclusion`, `KapustinWitten.EdgeSobolev.exists_inclusion`:
  the inclusions.
* `KapustinWitten.IsLinearisationOn.exists_inclusion`: they commute with the linearisations.
-/

open Set MeasureTheory Filter
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {s s' : ℝ}

/-- Multiplication by a nonnegative power of the normal coordinate is bounded on square integrable
functions over a core. -/
theorem exists_clm_rpow_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : Fin 𝒰.size)
    (D : V →L[ℝ] V) {p : ℝ} (hp : 0 ≤ p) :
    ∃ Λ : Lp V 2 (volume.restrict (𝒰.region c)) →L[ℝ] Lp V 2 (volume.restrict (𝒰.region c)),
      ∀ u, Λ u =ᵐ[volume.restrict (𝒰.region c)] fun z => z 3 ^ p • D (u z) := by
  obtain ⟨R, hR⟩ := ((𝒰.isCompact_closure_core c).image_of_continuousOn
    ((continuous_apply 3).comp_continuousOn ((contMDiffOn_coords
      (𝒰.isOrientedChart c).1).continuousOn.mono (𝒰.closure_core_subset c)))).bddAbove
  have hz : ∀ z ∈ 𝒰.region c, z 3 ≤ R := fun z hz =>
    hR ⟨_, subset_closure hz.1.2, congrFun (coords_param hz.1.1) 3⟩
  refine exists_clm_Lp_of_bound (Λ := fun z : Coord => z 3 ^ p • D) (C := R ^ p * ‖D‖)
    (((measurable_pi_apply 3).pow_const p).aestronglyMeasurable.smul_const D) ?_
  filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z h
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt h.2) p)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (le_of_lt h.2) (hz z h) hp) (norm_nonneg D)

/-- **Inclusions of the spaces of values.** -/
theorem EdgeLebesgue.exists_inclusion (h : s' ≤ s) :
    ∃ κ : EdgeLebesgue 𝒰 s →L[ℝ] EdgeLebesgue 𝒰 s', ∀ f c,
      (κ f).rep c =ᵐ[volume.restrict (𝒰.region c)] fun z => z 3 ^ (s - s') • f.rep c z := by
  choose Λ hΛ using fun c => exists_clm_rpow_smul (𝒰 := 𝒰) c
    (ContinuousLinearMap.id ℝ (Target 𝔸)) (sub_nonneg.2 h)
  let Λ' : (edgeLebesgueSubmodule 𝒰 s) →L[ℝ]
      ((c : Fin 𝒰.size) → Lp (Target 𝔸) 2 (volume.restrict (𝒰.region c))) :=
    (ContinuousLinearMap.pi fun c => Λ c ∘L ContinuousLinearMap.proj c) ∘L
      (edgeLebesgueSubmodule 𝒰 s).subtypeL
  have hy : ∀ {y : ℝ}, 0 < y → y ^ s' * y ^ (s - s') = y ^ s := fun hy => by
    rw [← Real.rpow_add hy, add_sub_cancel]
  refine ⟨Λ'.codRestrict (edgeLebesgueSubmodule 𝒰 s') fun f => ?_, fun f c => hΛ c (f.1 c)⟩
  obtain ⟨v, e, hv⟩ := f.2
  refine ⟨fun c z => z 3 ^ (s - s') • v c z, fun c => (hΛ c (f.1 c)).trans
    ((e c).mono fun z hz => congrArg (z 3 ^ (s - s') • ·) hz), fun c => ?_, fun c d => ?_⟩
  · filter_upwards [hv.1 c] with z hz
    exact ⟨fun μ ν => ⟨by simp [(hz.1 μ ν).1], Submodule.smul_mem _ _ (hz.1 μ ν).2⟩,
      Submodule.smul_mem _ _ hz.2.1, Submodule.smul_mem _ _ hz.2.2⟩
  · filter_upwards [hv.2 c d, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr hd
    have h1 : 0 < z 3 := hzr.2
    have h2 : 0 < 𝒰.change c d z 3 := (𝒰.change_mem_region ⟨hzr, hd⟩).2
    obtain ⟨a, b, b'⟩ := hz hd
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_smul, hy h1, hy h2]
    exact ⟨a, b, b'⟩

/-- The jet of a section in the weight `s`, as a jet in the weight `s'`. -/
theorem unweight_rpow_smul_shiftJet {y : ℝ} (hy : 0 < y) (j : OneJet 𝔸) :
    unweight s' y (y ^ (s - s') • shiftJet (Pi.single 3 (s - s')) j) = unweight s y j := by
  have h : ∀ r, y ^ (s' + r) * y ^ (s - s') = y ^ (s + r) := fun r => by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  refine Prod.ext (funext fun ν => ?_) (funext₂ fun μ ν => ?_)
  · have := h 0
    simp only [add_zero] at this
    simp [unweight, shiftJet, smul_smul, this]
  · have := h (-1)
    simp only [← sub_eq_add_neg] at this
    simp only [unweight, shiftJet, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.single_apply]
    rw [← this]
    split_ifs <;> module

/-- Shifted jets obey the conditions in the other weight. -/
theorem Atlas.IsWeightedForm.shift {j : Fin 𝒰.size → Coord → OneJet 𝔸} (h : 𝒰.IsWeightedForm s j) :
    𝒰.IsWeightedForm s' fun c z => z 3 ^ (s - s') • shiftJet (Pi.single 3 (s - s')) (j c z) := by
  have hu : ∀ c, ∀ z ∈ 𝒰.region c,
      unweight s' (z 3) (z 3 ^ (s - s') • shiftJet (Pi.single 3 (s - s')) (j c z)) =
        unweight s (z 3) (j c z) := fun c z hz => unweight_rpow_smul_shiftJet hz.2 _
  refine ⟨fun c => ?_, fun c χ h1 h2 h3 μ ν => ?_, fun c d => ?_⟩
  · filter_upwards [h.1 c] with z hz
    exact ⟨fun ν => Submodule.smul_mem _ _ (hz.1 ν), fun μ ν => Submodule.smul_mem _ _
      (add_mem (hz.2 μ ν) (Submodule.smul_mem _ _ (hz.1 ν)))⟩
  · have hm := (𝒰.isOpen_region c).measurableSet
    refine (setIntegral_congr_fun hm fun z hz => ?_).trans ((h.2.1 c χ h1 h2 h3 μ ν).trans
      (congrArg Neg.neg (setIntegral_congr_fun hm fun z hz => ?_)))
    · exact congrArg (fun i : OneJet 𝔸 => fderiv ℝ χ z (Pi.single μ 1) • i.1 ν) (hu c z hz)
    · exact (congrArg (fun i : OneJet 𝔸 => χ z • i.2 μ ν) (hu c z hz)).symm
  · filter_upwards [h.2.2 c d, ae_restrict_mem (𝒰.isOpen_region c).measurableSet]
      with z hz hzr hd μ
    have e1 := congrFun (congrArg Prod.fst (hu c z hzr)) μ
    have e2 := fun ν => congrFun (congrArg Prod.fst
      (hu d _ (𝒰.change_mem_region ⟨hzr, hd⟩))) ν
    simp only [unweight, Pi.smul_apply] at e1 e2
    simp only [e1, e2, hz hd μ]

/-- **Inclusions of the spaces of pairs of one-forms.** -/
theorem EdgeSobolev.exists_inclusion [CompleteSpace 𝔸] (h : s' ≤ s) :
    ∃ ι : EdgeSobolev 𝒰 s →L[ℝ] EdgeSobolev 𝒰 s', ∀ f c, ∀ᵐ z ∂volume.restrict (𝒰.region c),
      unweight s' (z 3) ((ι f).rep c z).1 = unweight s (z 3) (f.rep c z).1 ∧
        unweight s' (z 3) ((ι f).rep c z).2 = unweight s (z 3) (f.rep c z).2 := by
  choose Λ hΛ using fun c => exists_clm_rpow_smul (𝒰 := 𝒰) (V := OneJet 𝔸 × OneJet 𝔸) c
    (shiftPair (Pi.single 3 (s - s'))) (sub_nonneg.2 h)
  simp only [shiftPair_apply] at hΛ
  let Λ' : (edgeSobolevSubmodule 𝒰 s) →L[ℝ]
      ((c : Fin 𝒰.size) → Lp (OneJet 𝔸 × OneJet 𝔸) 2 (volume.restrict (𝒰.region c))) :=
    (ContinuousLinearMap.pi fun c => Λ c ∘L ContinuousLinearMap.proj c) ∘L
      (edgeSobolevSubmodule 𝒰 s).subtypeL
  refine ⟨Λ'.codRestrict (edgeSobolevSubmodule 𝒰 s') fun f => ?_, fun f c => ?_⟩
  · obtain ⟨v, e, h1, h2⟩ := f.2
    exact ⟨fun c z => z 3 ^ (s - s') • (shiftJet (Pi.single 3 (s - s')) (v c z).1,
      shiftJet (Pi.single 3 (s - s')) (v c z).2), fun c => (hΛ c (f.1 c)).trans
        ((e c).mono fun z hz => by simp only [hz]), h1.shift, h2.shift⟩
  · filter_upwards [hΛ c (f.1 c), ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
    exact ⟨(congrArg (fun i : OneJet 𝔸 × OneJet 𝔸 => unweight s' (z 3) i.1) hz).trans
        (unweight_rpow_smul_shiftJet hzr.2 _),
      (congrArg (fun i : OneJet 𝔸 × OneJet 𝔸 => unweight s' (z 3) i.2) hz).trans
        (unweight_rpow_smul_shiftJet hzr.2 _)⟩

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)} {F : Fields P}

/-- **The linearisations on two weights agree.** -/
theorem IsLinearisationOn.exists_inclusion [CompleteSpace 𝔸] (h : s' ≤ s)
    {T : EdgeSobolev 𝒰 s →L[ℝ] EdgeLebesgue 𝒰 (s - 1)} (hT : IsLinearisationOn g F T)
    {T' : EdgeSobolev 𝒰 s' →L[ℝ] EdgeLebesgue 𝒰 (s' - 1)} (hT' : IsLinearisationOn g F T') :
    ∃ (ι : EdgeSobolev 𝒰 s →L[ℝ] EdgeSobolev 𝒰 s')
      (κ : EdgeLebesgue 𝒰 (s - 1) →L[ℝ] EdgeLebesgue 𝒰 (s' - 1)),
      (∀ u, T' (ι u) = κ (T u)) ∧
      (∀ u c, ∀ᵐ z ∂volume.restrict (𝒰.region c),
        unweight s' (z 3) ((ι u).rep c z).1 = unweight s (z 3) (u.rep c z).1 ∧
          unweight s' (z 3) ((ι u).rep c z).2 = unweight s (z 3) (u.rep c z).2) ∧
      ∀ f c, (κ f).rep c =ᵐ[volume.restrict (𝒰.region c)] fun z => z 3 ^ (s - s') • f.rep c z := by
  obtain ⟨ι, hι⟩ := EdgeSobolev.exists_inclusion (𝒰 := 𝒰) h
  obtain ⟨κ, hκ⟩ := EdgeLebesgue.exists_inclusion (𝒰 := 𝒰) (sub_le_sub_right h 1)
  simp only [sub_sub_sub_cancel_right] at hκ
  refine ⟨ι, κ, fun u => Subtype.ext (funext fun c => Lp.ext ?_), hι, hκ⟩
  filter_upwards [hT' (ι u) c, hT u c, hι u c, hκ (T u) c,
    ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z h1 h2 h3 h4 hz
  refine h1.trans (Eq.trans ?_ h4.symm)
  rw [h3.1, h3.2, h2, smul_smul, ← Real.rpow_add hz.2]
  congr 2
  ring

end KapustinWitten

end
