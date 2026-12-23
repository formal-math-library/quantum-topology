/-
The pairing of the map across a band with a map to the circle.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.SideLift
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Pairing
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Degree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The pairing with the map across a band

The map to the circle that winds once across an annular band of a closed oriented surface pairs
with a map `b` to the degree of `b` along the core of the band, up to sign: in the coordinates of
the band the product of the angular forms is the derivative of the angle of `b` along the band times
that of the step across it.

## Main results

* `FurtherProofs.PropertyP.exists_circlePairing_dualMap_eq`
-/

noncomputable section

open Set Function Filter Topology Complex Manifold MeasureTheory Module
open scoped ContDiff

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)
open Canon.Band (step contDiff_step)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

section Frame

variable [IsManifold (𝓡 2) ∞ S]

/-- A map of the plane to an oriented surface with bijective differentials keeps the orientation or
reverses it everywhere. -/
theorem exists_frameSign_eq (o : Manifold.Orientation (𝓡 2) S) {G : EuclideanSpace ℝ (Fin 2) → S}
    (hG : ContMDiff (𝓡 2) (𝓡 2) ∞ G) (hbij : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) G z))
    (B : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ σ : ℝ, |σ| = 1 ∧
      ∀ z, frameSign (o.toFun (G z)) (fun i => mfderiv (𝓡 2) (𝓡 2) G z (B i)) = σ := by
  let P : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)) := .ofModel (𝓡 2) B.orientation
  have hG1 : ContMDiffOn (𝓡 2) (𝓡 2) 1 G univ := (hG.of_le (by simp)).contMDiffOn
  have key : ∀ o' : Manifold.Orientation (𝓡 2) S, CarriesOrientation
      (E := EuclideanSpace ℝ (Fin 2)) (E' := EuclideanSpace ℝ (Fin 2)) B.orientation
      (o'.toFun (G 0)) (mfderiv (𝓡 2) (𝓡 2) G 0) → ∀ z,
      ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) (G z)),
        (fun i => mfderiv (𝓡 2) (𝓡 2) G z (B i)) = b ∧ b.orientation = o'.toFun (G z) := by
    intro o' h z
    obtain ⟨A, hA, hAo⟩ := Orientation.carriesOrientation_mfderiv_of_isPreconnected (o := P)
      (o' := o') isOpen_univ isPreconnected_univ hG1 (fun x _ => hbij x) (mem_univ 0) h (mem_univ z)
    let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) (G z) := A
    exact ⟨B.map A', funext fun i => (hA (B i)).symm,
      (B.orientation_map A').trans ((Orientation.reindex_finCongr_self _ _).symm.trans hAo)⟩
  rcases carriesOrientation_or_neg (E := EuclideanSpace ℝ (Fin 2)) (E' := EuclideanSpace ℝ (Fin 2))
    B.orientation (o.toFun (G 0)) (hbij 0) with h | h
  · refine ⟨1, abs_one, fun z => ?_⟩
    obtain ⟨b, hb, hbo⟩ := key o h z
    rw [hb, frameSign_basis_of_eq hbo]
  · refine ⟨-1, by simp, fun z => ?_⟩
    obtain ⟨b, hb, hbo⟩ := key (-o) h z
    rw [hb, frameSign_basis_of_ne (hbo.trans_ne (Ray.ne_neg_self _).symm)]

end Frame

section Angle

variable {e : ℝ × ℝ → S} {f b : S → ℂ}

/-- A map of degree `n` along the core of a band has a smooth angle on the strip over the band. -/
theorem exists_band_angle (he : IsAnnularBand (𝓡 2) e) (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b)
    (hb1 : ∀ s, ‖b s‖ = 1) {n : ℤ} (hn : HasDegree b (fun t => e (t, 0)) n) :
    ∃ β : ℝ × ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ q, b (e q) = exp (2 * Real.pi * β q * I)) ∧
      ∀ x s, β (x + 1, s) = β (x, s) + n := by
  obtain ⟨θ, hθ, hθ1, hθb⟩ := hn
  let F : C(ℝ × ℝ, Circle) := ⟨fun q => ⟨b (e q), mem_sphere_zero_iff_norm.2 (hb1 _)⟩,
    (hb.continuous.comp he.contMDiff.continuous).subtype_mk _⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (F 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 a ha
  set β : ℝ × ℝ → ℝ := fun q => (2 * Real.pi)⁻¹ * L q
  have hβ : Continuous β := by fun_prop
  have hβb : ∀ q, b (e q) = exp (2 * Real.pi * β q * I) := fun q => by
    have h : ((Circle.exp (L q) : Circle) : ℂ) = b (e q) :=
      congrArg ((↑) : Circle → ℂ) (congrFun hL q)
    rw [← h, Circle.coe_exp]
    push_cast [β]
    field_simp
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ fun q => exp (2 * Real.pi * β q * I) :=
    (hb.comp he.contMDiff).congr fun q => (hβb q).symm
  obtain ⟨k, hk⟩ := exists_int_eq_add (α := fun q : ℝ × ℝ => β (q.1 + 1, q.2)) (by fun_prop) hβ
    fun q => by rw [← hβb, ← hβb, he.periodic]
  obtain ⟨m, hm⟩ := exists_int_eq_add (α := fun t : ℝ => β (t, 0)) (by fun_prop) hθ
    fun t => (hβb _).symm.trans (hθb t)
  have hkn : (k : ℝ) = n := by
    have h := hk (0, 0)
    simp only [hm, hθ1] at h
    linarith
  exact ⟨β, contMDiff_iff_contDiff.1 (contMDiff_of_contMDiff_exp _ hβ hs), hβb,
    fun x s => (hk (x, s)).trans (by rw [hkn])⟩

/-- The angular form of a map with an angle along a map of the plane. -/
theorem angularForm_mfderiv_apply {G : EuclideanSpace ℝ (Fin 2) → S} {z : EuclideanSpace ℝ (Fin 2)}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f (G z)) (hG : MDifferentiableAt (𝓡 2) (𝓡 2) G z)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : DifferentiableAt ℝ h z)
    (hfh : ∀ y, f (G y) = exp (2 * Real.pi * h y * I)) (v : EuclideanSpace ℝ (Fin 2)) :
    angularForm (𝓡 2) f (G z) ![mfderiv (𝓡 2) (𝓡 2) G z v] = fderiv ℝ h z v := by
  have h1 := angularForm_exp_apply (𝓡 2) hh.mdifferentiableAt ![v]
  rw [mfderiv_eq_fderiv] at h1
  refine Eq.trans ?_ h1
  have h2 : (fun y => exp (2 * Real.pi * h y * I)) = f ∘ G := funext fun y => (hfh y).symm
  rw [h2]
  unfold angularForm
  rw [mfderiv_comp z hf hG]
  rfl

end Angle

section Integral

/-- The integral over one period of the derivative of an angle of degree `n` along the band, times
the derivative of the step across it. -/
theorem integral_deriv_step_mul {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {n : ℤ}
    (hn : ∀ x s, β (x + 1, s) = β (x, s) + n) :
    ∫ q in Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) 1,
      deriv step q.1 * fderiv ℝ β (q.2, q.1) (1, 0) = n := by
  have h1 : Continuous (deriv step) := contDiff_step.continuous_deriv (by simp)
  have h2 : Continuous fun q : ℝ × ℝ => fderiv ℝ β (q.2, q.1) (1, 0) :=
    ((hβ.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have hc : Continuous fun q : ℝ × ℝ => deriv step q.1 * fderiv ℝ β (q.2, q.1) (1, 0) :=
    (h1.comp continuous_fst).mul h2
  have hint : IntegrableOn (fun q : ℝ × ℝ => deriv step q.1 * fderiv ℝ β (q.2, q.1) (1, 0))
      (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) 1) (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono_right Ico_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  have h3 : ∀ s, ∫ x in Ico (0 : ℝ) 1, deriv step s * fderiv ℝ β (x, s) (1, 0) =
      deriv step s * n := fun s => by
    have h4 : ∀ x, HasDerivAt (fun x => β (x, s)) (fderiv ℝ β (x, s) (1, 0)) x := fun x =>
      (hβ.differentiable (by simp) (x, s)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x s))
    have h5 := hn 0 s
    rw [zero_add] at h5
    rw [integral_const_mul, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h4 x)
        ((h2.comp (f := fun x : ℝ => (s, x)) (by fun_prop)).intervalIntegrable _ _), h5,
      add_sub_cancel_left]
  have h6 : step (1 / 2) - step (-(1 / 2)) = 1 := by norm_num [step]
  simp only [h3]
  rw [integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num), intervalIntegral.integral_eq_sub_of_hasDerivAt (f := step) (fun x _ =>
      (contDiff_step.differentiable (by simp) x).hasDerivAt) (h1.intervalIntegrable _ _), h6,
    one_mul]

end Integral

variable [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {e : ℝ × ℝ → S} {b : S → ℂ}

/-- **The map across a band pairs with the maps to the circle to their degrees along the core of the
band, up to a common sign.** -/
theorem exists_circlePairing_dualMap_eq (o : Manifold.Orientation (𝓡 2) S)
    (he : IsAnnularBand (𝓡 2) e) : ∃ σ : ℝ, |σ| = 1 ∧ ∀ {b : S → ℂ} {n : ℤ},
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b → (∀ s, ‖b s‖ = 1) → HasDegree b (fun t => e (t, 0)) n →
      circlePairing o (fun x => (dualMap e x : ℂ)) b = σ * n := by
  set f : S → ℂ := fun x => (dualMap e x : ℂ)
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f := he.contMDiff_dualMap
  have hf1 : ∀ s, ‖f s‖ = 1 := fun s => Circle.norm_coe _
  -- the coordinates of the band, the height first
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  have hL : ∀ z, L z = (z 1, z 0) := fun z => rfl
  let G : EuclideanSpace ℝ (Fin 2) → S := fun z => e (L z)
  have hG : ContMDiff (𝓡 2) (𝓡 2) ∞ G := he.contMDiff.comp L.contDiff.contMDiff
  have hGd : ∀ z, MDifferentiableAt (𝓡 2) (𝓡 2) G z := fun z => hG.mdifferentiableAt (by simp)
  have hbij : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) G z) := fun z => by
    have h := mfderiv_comp z (he.contMDiff.mdifferentiableAt (x := L z) (by simp))
      (L.contDiff.contMDiff.mdifferentiableAt (n := ∞) (x := z) (by simp))
    rw [mfderiv_eq_fderiv, L.fderiv] at h
    exact h ▸ (he.bijective_mfderiv (L z)).comp L.bijective
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (finCongr hk)
  obtain ⟨σ, hσ, hσG⟩ := exists_frameSign_eq o hG hbij B.toBasis
  refine ⟨σ, hσ, fun {b n} hb hb1 hn => ?_⟩
  obtain ⟨β, hβ, hβb, hβn⟩ := exists_band_angle he hb hb1 hn
  set W : Set (ℝ × ℝ) := Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) 1
  let m : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hm : MeasurePreserving m :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have hinj : InjOn G (m ⁻¹' W) := fun x hx y hy hxy => by
    obtain ⟨h0, k, h1⟩ := he.injective_mod _ _ hxy
    refine L.injective (Prod.ext ?_ h0)
    rw [← Int.fract_eq_self.2 (show (L x).1 ∈ Ico (0 : ℝ) 1 from hx.2),
      ← Int.fract_add_intCast _ k]
    exact (congrArg Int.fract h1.symm).trans (Int.fract_eq_self.2 hy.2)
  have hzero : ∀ x, x ∉ G '' (m ⁻¹' W) → angularWedge f b x = 0 := fun x hx => by
    have h1 : x ∈ (e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ := by
      rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      rcases hu.2.lt_or_eq with h | h
      · exact hx ⟨L.symm (u, s), ⟨hs, hu.1, h⟩, congrArg e (L.apply_symm_apply _)⟩
      · refine hx ⟨L.symm (0, s), ⟨hs, le_rfl, one_pos⟩, ?_⟩
        obtain rfl : u = 0 + 1 := h.trans (zero_add 1).symm
        rw [he.periodic]
        exact congrArg e (L.apply_symm_apply _)
    have h2 : f =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [((isCompact_Icc.prod isCompact_Icc).image
        he.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds h1] with y hy
      exact congrArg ((↑) : Circle → ℂ) (he.dualMap_eq_one hy)
    have h3 : angularForm (𝓡 2) f x = 0 := by
      have h4 := congrFun (CircleLattice.angularForm_const (I := 𝓡 2) (M := S) 1) x
      unfold angularForm at h4 ⊢
      rwa [h2.eq_of_nhds, h2.mfderiv_eq]
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    refine (wedgeOne_apply_one _ _ _ _ _ _).trans ?_
    rw [h3]
    simp
  have h1 := integral_eq_setIntegral_of_null (𝓡 2) o
    ((isSmoothForm_angularWedge hf hf1 hb hb1).continuousInCharts _) hk B.toBasis
    (m.measurable (measurableSet_Icc.prod measurableSet_Ico))
    (fun z _ => hGd z) hinj fun x => measure_mono_null (t := ∅)
      (fun y hy => (hy.2.1 (hzero _ hy.2.2)).elim) measure_empty
  have h2 : ∀ z, angularWedge f b (G z)
      (fun i => mfderiv (𝓡 2) (𝓡 2) G z (B.toBasis (Fin.cast hk i))) =
        deriv step (m z).1 * fderiv ℝ β ((m z).2, (m z).1) (1, 0) := fun z => by
    have hv : (fun i => mfderiv (𝓡 2) (𝓡 2) G z (B.toBasis (Fin.cast hk i))) =
        ![mfderiv (𝓡 2) (𝓡 2) G z (EuclideanSpace.single 0 1),
          mfderiv (𝓡 2) (𝓡 2) G z (EuclideanSpace.single 1 1)] := by
      funext i
      fin_cases i <;> simp [B]
    have hfd : HasFDerivAt (fun z => step (L z).2)
        (deriv step (L z).2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L : _ →L[ℝ] ℝ × ℝ)) z :=
      (contDiff_step.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
        (hasFDerivAt_snd.comp z L.hasFDerivAt)
    have hbd : HasFDerivAt (fun z => β (L z))
        ((fderiv ℝ β (L z)).comp (L : _ →L[ℝ] ℝ × ℝ)) z :=
      (hβ.differentiable (by simp) _).hasFDerivAt.comp z L.hasFDerivAt
    have hfa := angularForm_mfderiv_apply (f := f) (hf.mdifferentiableAt (by simp)) (hGd z)
      hfd.differentiableAt fun y => by
        refine (congrArg ((↑) : Circle → ℂ) (he.dualMap_apply (L y))).trans ?_
        rw [Canon.Band.phase, Circle.coe_exp]
        push_cast
        rfl
    have hba := angularForm_mfderiv_apply (hb.mdifferentiableAt (by simp)) (hGd z)
      hbd.differentiableAt fun y => hβb (L y)
    rw [hv]
    refine (wedgeOne_apply_one _ _ _ _ _ _).trans ?_
    rw [hfa, hfa, hba, hba, hfd.fderiv, hbd.fderiv]
    have hL0 : L (EuclideanSpace.single 0 1) = (0, 1) := by simp [hL]
    have hL1 : L (EuclideanSpace.single 1 1) = (1, 0) := by simp [hL]
    change _ = deriv step (L z).2 * fderiv ℝ β (L z) (1, 0)
    simp [hL0, hL1]
  rw [circlePairing, h1, ← integral_deriv_step_mul hβ hβn, B.addHaar_eq_volume]
  simp only [hσG, h2, smul_eq_mul, integral_const_mul]
  rw [← hm.setIntegral_preimage_emb m.measurableEmbedding]

/-- The absolute value of the pairing with the map across a band. -/
theorem abs_circlePairing_dualMap (o : Manifold.Orientation (𝓡 2) S) (he : IsAnnularBand (𝓡 2) e)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) {n : ℤ}
    (hn : HasDegree b (fun t => e (t, 0)) n) :
    |circlePairing o (fun x => (dualMap e x : ℂ)) b| = |(n : ℝ)| := by
  obtain ⟨σ, hσ, h⟩ := exists_circlePairing_dualMap_eq o he
  rw [h hb hb1 hn, abs_mul, hσ, one_mul]

end FurtherProofs.PropertyP
