/-
Immersed holomorphic discs of surfaces have families of variations.
-/
import Canon.Lemmas.FloerAnalysis.NICE.RegularModelEnds
import Canon.Lemmas.FloerAnalysis.TR.NearbySections

/-!
# Variations of an immersed disc of a surface

A holomorphic disc of a surface whose derivative vanishes nowhere in the open disc has a family of
variations: its translates along the time of the strip, the time being a complex number.

## Main results

* `FurtherProofs.NeckTriangles.isVariationFamily_translates`: the family.
-/

open Set Metric Filter Complex
open HeegaardFloer FloerAnalysis FloerAnalysis.NICE
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- **The translates of an immersed disc** of a surface are a family of variations. -/
theorem isVariationFamily_translates (hw : IsWhitneyDisk Tα Tβ x y u)
    (hol : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω (fun ζ => diskExtension u (stripMap ζ)) ζ)
    (himm : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 → Function.Injective
      (GLUB.flatDeriv (fun ζ => diskExtension u (stripMap ζ)) ζ : ℂ →L[ℝ] (Fin 1 → ℂ)))
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin 1 → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin 1 → ℂ) u x y) :
    IsVariationFamily Tα Tβ x y u
      fun ζ (z : Fin 1 → ℂ) => diskExtension u (stripMap (ζ + z 0 * I)) := by
  set U : ℂ → X := fun ζ => diskExtension u (stripMap ζ)
  have hu := TR.contMDiffOn_stripForm_of_smooth hsm
  -- the time as a linear map
  set Λ : (Fin 1 → ℂ) →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).smulRight I
  have hΛv : ∀ z : Fin 1 → ℂ, Λ z = z 0 * I := fun z => rfl
  have hplane : ∀ ζ : ℂ, planePoint (ζ.re, ζ.im) = ζ := fun ζ => Complex.re_add_im ζ
  have hstrip : ∀ q ∈ openStrip, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℂ) (stripForm u) q :=
    fun q hq => (hu.contMDiffAt (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
      fun q hq => ⟨Ioo_subset_Icc_self hq.1, trivial⟩)).mdifferentiableAt (by simp)
  have hreal : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) U ζ :=
    fun ζ hζ => ((hstrip (Complex.equivRealProdCLM ζ) ⟨hζ, trivial⟩).comp ζ
      Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq
        (Eventually.of_forall fun η => congrArg U (hplane η).symm)
  have hW : ∀ ζ : ℂ, ζ.re ∈ Ioo (0 : ℝ) 1 → ∀ v : Fin 1 → ℂ,
      (GLUB.flatDeriv (fun z : Fin 1 → ℂ => U (ζ + z 0 * I)) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) v =
        GLUB.flatDeriv U ζ (v 0 * I) := fun ζ hζ v => by
    have hin : HasFDerivAt (fun z : Fin 1 → ℂ => ζ + z 0 * I) (Λ.restrictScalars ℝ) 0 :=
      (Λ.restrictScalars ℝ).hasFDerivAt.const_add ζ
    have h0 : ζ + (0 : Fin 1 → ℂ) 0 * I = ζ := by simp
    have hd := HasMFDerivAt.comp (I' := 𝓘(ℝ, ℂ)) (0 : Fin 1 → ℂ) (g := U)
      (f := fun z : Fin 1 → ℂ => ζ + z 0 * I) (by rw [h0]; exact (hreal ζ hζ).hasMFDerivAt)
      hin.hasMFDerivAt
    exact ContinuousLinearMap.ext_iff.1 hd.mfderiv v
  -- the velocity near an end
  set M : (Fin 1 → ℂ) →L[ℝ] ℝ × ℝ :=
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp (Λ.restrictScalars ℝ) with hM
  have hend : ∀ {y : X} {l : Filter (ℝ × ℝ)} {B : ℝ}, l ≤ 𝓟 openStrip →
      Tendsto (stripForm u) l (𝓝 y) →
      (∀ᶠ q in l, ‖fderiv ℝ (fun p => extChartAt 𝓘(ℝ, Fin 1 → ℂ) y (stripForm u p)) q‖ ≤ B) →
      ∀ᶠ q in l, ‖fderiv ℝ (fun z : Fin 1 → ℂ => extChartAt 𝓘(ℝ, Fin 1 → ℂ) y
        (U (planePoint q + z 0 * I))) 0‖ ≤ |B| * ‖M‖ * (1 + Real.exp (-(π * q.2))) := by
    intro y l B hl ht hB
    filter_upwards [hl (mem_principal_self _), hB,
      ht (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Fin 1 → ℂ)) y)] with q hq hqB hqs
    have hfd : DifferentiableAt ℝ
        (fun p => extChartAt 𝓘(ℝ, Fin 1 → ℂ) y (stripForm u p)) q :=
      mdifferentiableAt_iff_differentiableAt.1 ((contMDiffAt_extChartAt' (n := ∞) (by
        simpa using hqs)).mdifferentiableAt (by simp) |>.comp q (hstrip q hq))
    have hin : HasFDerivAt (fun z : Fin 1 → ℂ => q + M z) M 0 := M.hasFDerivAt.const_add q
    have heq : (fun z : Fin 1 → ℂ => extChartAt 𝓘(ℝ, Fin 1 → ℂ) y (U (planePoint q + z 0 * I))) =
        (fun p => extChartAt 𝓘(ℝ, Fin 1 → ℂ) y (stripForm u p)) ∘ fun z => q + M z :=
      funext fun z => congrArg (fun ζ => extChartAt 𝓘(ℝ, Fin 1 → ℂ) y (U ζ)) (by
        refine Complex.ext ?_ ?_ <;> simp [planePoint, hM, hΛv])
    have hd := HasFDerivAt.comp (0 : Fin 1 → ℂ)
      (g := fun p => extChartAt 𝓘(ℝ, Fin 1 → ℂ) y (stripForm u p)) (f := fun z => q + M z)
      (by rw [map_zero, add_zero]; exact hfd.hasFDerivAt) hin
    rw [heq, hd.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := hqB.trans (le_abs_self B)
    nlinarith [norm_nonneg M, Real.exp_pos (-(π * q.2)), abs_nonneg B,
      mul_le_mul_of_nonneg_right h1 (norm_nonneg M),
      mul_nonneg (mul_nonneg (abs_nonneg B) (norm_nonneg M)) (Real.exp_pos (-(π * q.2))).le]
  refine
    { holomorphic := fun ζ hζ => ?_
      value := fun ζ hζ => ?_
      injective := fun ζ hζ => ?_
      edge := fun q hq hq' => ?_
      end_top := ?_
      end_bottom := ?_ }
  · refine ContMDiffAt.comp (g := U) (f := fun a : ℂ × (Fin 1 → ℂ) => a.1 + a.2 0 * I) (ζ, 0) ?_
      (contMDiffAt_iff_contDiffAt.2 (by fun_prop))
    simpa using hol ζ hζ
  · show U (ζ + 0 * I) = U (planePoint (ζ.re, ζ.im))
    rw [zero_mul, add_zero, hplane]
  · intro v w h
    have h' : v 0 * I = w 0 * I := himm ζ hζ ((hW ζ hζ v).symm.trans (h.trans (hW ζ hζ w)))
    exact funext fun k => by
      rw [Subsingleton.elim k 0]
      exact mul_right_cancel₀ I_ne_zero h'
  · -- the disc in the chart at the point of the edge
    set p := stripForm u q
    set φ := extChartAt 𝓘(ℝ, Fin 1 → ℂ) p with hφ
    obtain ⟨O, hO, hqO, hOs⟩ := mem_nhdsWithin.1
      ((hu.continuousOn q hq).preimage_mem_nhdsWithin
        (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Fin 1 → ℂ)) p))
    set S := strip ∩ O
    have hqS : q ∈ S := ⟨hq, hqO⟩
    have hsrc : ∀ q' ∈ S, stripForm u q' ∈ φ.source := fun q' h => hOs ⟨h.2, h.1⟩
    set f : ℝ × ℝ → Fin 1 → ℂ := fun q' => φ (stripForm u q')
    have hfs : ContDiffOn ℝ ∞ f S := contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_extChartAt (x := p)).comp (hu.mono inter_subset_left) fun q' h => by
        simpa [hφ] using hsrc q' h)
    have hSu : UniqueDiffOn ℝ S := ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter hO
    set D : ℝ × ℝ → Fin 1 → ℂ := fun q' => fderivWithin ℝ f S q' (0, 1)
    have hDs : ContDiffOn ℝ ∞ D S :=
      (hfs.fderivWithin hSu (by simp)).clm_apply contDiffOn_const
    set G : (ℝ × ℝ) × (Fin 1 → ℂ) → Fin 1 → ℂ := fun a => f a.1 + a.2 0 • D a.1 with hG
    have hGs : ContDiffOn ℝ ∞ G (S ×ˢ univ) :=
      (hfs.comp contDiffOn_fst fun a ha => ha.1).add (ContDiffOn.smul
        (f := fun a : (ℝ × ℝ) × (Fin 1 → ℂ) => a.2 0) (by fun_prop)
        (hDs.comp contDiffOn_fst fun a ha => ha.1))
    have hG0 : ∀ q', G (q', 0) = f q' := fun q' => by simp [hG]
    obtain ⟨N, hN, B, hB, hNB⟩ : ∃ N ∈ 𝓝[S] q, ∃ B ∈ 𝓝 (0 : Fin 1 → ℂ),
        N ×ˢ B ⊆ G ⁻¹' φ.target := by
      have h := (hGs.continuousOn (q, 0) ⟨hqS, trivial⟩).preimage_mem_nhdsWithin
        (t := φ.target) (by rw [hG0]; exact extChartAt_target_mem_nhds p)
      rw [nhdsWithin_prod_eq, nhdsWithin_univ, mem_prod_iff] at h
      exact h
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
    have hsymm : ∀ e ∈ φ.target, MDifferentiableAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) φ.symm e :=
      fun e he => ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds he)).mdifferentiableAt (by simp)
    have hQ : ∀ q' ∈ S, ∀ v : Fin 1 → ℂ,
        (GLUB.flatDeriv (fun z => φ.symm (G (q', z))) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) v =
          GLUB.flatDeriv φ.symm (f q') (v 0 • D q') := fun q' h v => by
      have hin : HasFDerivAt (fun z : Fin 1 → ℂ => G (q', z)) (((ContinuousLinearMap.proj 0 :
          (Fin 1 → ℂ) →L[ℂ] ℂ).smulRight (D q')).restrictScalars ℝ) 0 :=
        (((ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ).smulRight (D q')
          ).restrictScalars ℝ).hasFDerivAt.const_add (f q')
      have hd := HasMFDerivAt.comp (I' := 𝓘(ℝ, Fin 1 → ℂ)) (0 : Fin 1 → ℂ) (g := φ.symm)
        (f := fun z : Fin 1 → ℂ => G (q', z)) (by
          rw [hG0]; exact (hsymm _ (φ.map_source (hsrc q' h))).hasMFDerivAt) hin.hasMFDerivAt
      exact ContinuousLinearMap.ext_iff.1 hd.mfderiv v
    refine ⟨N ∩ S, ?_, r, hr, fun q' z => φ.symm (G (q', z)), ?_, fun q' h => ?_, fun q' h => ?_,
      fun v hv => ?_⟩
    · rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hO.mem_nhds hqO))]
      exact inter_mem hN self_mem_nhdsWithin
    · exact (contMDiffOn_extChartAt_symm p).comp (hGs.mono (prod_mono inter_subset_right
        (subset_univ _))).contMDiffOn fun a ha => hNB ⟨ha.1.1, hrB ha.2⟩
    · show φ.symm (G (q', 0)) = _
      rw [hG0]
      exact φ.left_inv (hsrc q' h.2)
    · set ζ := planePoint q' with hζ'
      have hζ : ζ.re ∈ Ioo (0 : ℝ) 1 := by
        simpa [hζ', planePoint] using h.2.1
      have hUs : U ζ ∈ φ.source := hsrc q' h.1.2
      have hc : DifferentiableAt ℂ (fun η => φ (U η)) ζ := by
        have h1 := (contMDiffAt_iff_target_of_mem_source (I' := 𝓘(ℂ, Fin 1 → ℂ)) (y := p)
          (by simpa [hφ] using hUs)).1 (hol ζ hζ)
        exact h1.2.contDiffAt.differentiableAt (by simp)
      have hcr := hc.hasFDerivAt.restrictScalars ℝ
      have hDq : D q' = fderiv ℂ (fun η => φ (U η)) ζ I := by
        have h1 : HasFDerivAt planePoint
            (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) q' := by
          refine Complex.equivRealProdCLM.symm.hasFDerivAt.congr_of_eventuallyEq
            (Eventually.of_forall fun a => (Complex.equivRealProdCLM_symm_apply a).symm)
        have h2 : S ∈ 𝓝 q' := inter_mem (mem_of_superset
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds h.2)
          fun a ha => ⟨Ioo_subset_Icc_self ha.1, trivial⟩) (hO.mem_nhds h.1.2.2)
        have h3 : HasFDerivAt f _ q' :=
          HasFDerivAt.comp (g := fun η => φ (U η)) (f := planePoint) q' hcr h1
        show fderivWithin ℝ f S q' (0, 1) = _
        rw [fderivWithin_of_mem_nhds h2, h3.fderiv]
        exact congrArg (fderiv ℂ (fun η => φ (U η)) ζ)
          ((Complex.equivRealProdCLM_symm_apply _).trans (by simp))
      have hUd : ∀ w : ℂ, (GLUB.flatDeriv U ζ : ℂ →L[ℝ] (Fin 1 → ℂ)) w =
          GLUB.flatDeriv φ.symm (f q') (fderiv ℂ (fun η => φ (U η)) ζ w) := fun w => by
        have h1 : U =ᶠ[𝓝 ζ] fun η => φ.symm (φ (U η)) := by
          filter_upwards [(hreal ζ hζ).continuousAt.preimage_mem_nhds
            ((isOpen_extChartAt_source p).mem_nhds hUs)] with η hη using (φ.left_inv hη).symm
        have h2 := HasMFDerivAt.comp (I' := 𝓘(ℝ, Fin 1 → ℂ)) ζ (g := φ.symm)
          (f := fun η => φ (U η)) (hsymm _ (φ.map_source hUs)).hasMFDerivAt hcr.hasMFDerivAt
        exact (ContinuousLinearMap.ext_iff.1 h1.mfderiv_eq w).trans
          (ContinuousLinearMap.ext_iff.1 h2.mfderiv w)
      ext1 v
      rw [hQ q' h.1.2 v]
      refine Eq.trans ?_ (hW ζ hζ v).symm
      rw [hUd, hDq, ← map_smul, smul_eq_mul]
    · -- the disc moves along the edge
      set c : ℝ → ℝ × ℝ := fun ε => (q.1, q.2 + ε * (v 0).re) with hc
      have hc0 : c 0 = q := by simp [hc]
      have hcd : HasDerivAt c (0, (v 0).re) 0 := (hasDerivAt_const _ _).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0).re).const_add q.2)
      have hcS : c ⁻¹' S ∈ 𝓝 (0 : ℝ) := by
        filter_upwards [hcd.continuousAt.preimage_mem_nhds (hO.mem_nhds (hc0 ▸ hqO))] with ε hε
        exact ⟨⟨hq.1, trivial⟩, hε⟩
      have hfd : HasDerivAt (fun ε => f (c ε)) ((v 0).re • D q) 0 := by
        have h1 := (hfs.differentiableOn (by simp) q hqS).hasFDerivWithinAt
        rw [← hc0] at h1
        have h2 := (h1.comp_hasDerivWithinAt (0 : ℝ) (hcd.hasDerivWithinAt (s := c ⁻¹' S))
          fun _ h => h).hasDerivAt hcS
        rw [show (v 0).re • D q = fderivWithin ℝ f S (c 0) (0, (v 0).re) by
          rw [hc0, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]]
        exact h2
      have hγ : (fun ε => stripForm u (c ε)) =ᶠ[𝓝 0] fun ε => φ.symm (f (c ε)) := by
        filter_upwards [hcS] with ε hε using (φ.left_inv (hsrc _ hε)).symm
      have hγd := HasMFDerivAt.comp (I' := 𝓘(ℝ, Fin 1 → ℂ)) (0 : ℝ) (g := φ.symm)
        (f := fun ε => f (c ε)) (hsymm _ (φ.map_source (hsrc _ (hc0.symm ▸ hqS)))).hasMFDerivAt
        hfd.hasFDerivAt.hasMFDerivAt
      refine ⟨fun ε => stripForm u (c ε), hγd.mdifferentiableAt.congr_of_eventuallyEq hγ,
        congrArg _ hc0, Eventually.of_forall fun ε => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
      · have := StripDisc.stripForm_mem_of_zero hw (c ε).2
        rwa [← h] at this
      · have := StripDisc.stripForm_mem_of_one hw (c ε).2
        rwa [← h] at this
      · refine (ContinuousLinearMap.ext_iff.1 (hγ.mfderiv_eq.trans hγd.mfderiv) (1 : ℝ)).trans ?_
        refine Eq.trans ?_ (hQ q hqS v).symm
        have hv0 : v 0 = ((v 0).re : ℂ) := Complex.ext rfl (by simpa using hv 0)
        have e : (1 : ℝ) • ((v 0).re • D q) = v 0 • D q := by
          rw [one_smul]
          conv_rhs => rw [hv0]
          exact (Complex.coe_smul _ _).symm
        exact congrArg₂ (fun (a : ℝ × ℝ) (b : Fin 1 → ℂ) =>
          (GLUB.flatDeriv φ.symm (f a) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) b) hc0 e
  · obtain ⟨ht, B, hB⟩ := exists_bound_top hends
    have h := hend inf_le_right ht hB
    rw [eventually_inf_principal, eventually_comap, eventually_atTop] at h
    obtain ⟨R, hR⟩ := h
    exact ⟨R, _, fun q hq hqR => hR q.2 hqR q rfl hq⟩
  · obtain ⟨ht, B, hB⟩ := exists_bound_bottom hends
    have h := hend inf_le_right ht hB
    rw [eventually_inf_principal, eventually_comap, eventually_atBot] at h
    obtain ⟨R, hR⟩ := h
    exact ⟨R, _, fun q hq hqR => hR q.2 hqR q rfl hq⟩

end FurtherProofs.NeckTriangles

end
