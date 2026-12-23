/-
The variations of a regular solution over an orbifold and gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.ExistsVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Divergence
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.GaugeFixing
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.SmoothTransform
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation

/-!
# Variations of a regular solution over an orbifold

A variation of class `L²_1` of a solution satisfies the linearised equation of anti-self-duality,
but perhaps not the gauge fixing condition.  Then it is the sum of a tangent vector, which satisfies
both, and of the covariant derivative of a section.  The tangent vector is the orthogonal projection
of the variation to the tangent space in `L²`.

## Main result

* `FurtherProofs.Orbifold.Perturbation.IsRegularPoint.exists_eq_add_covForm`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.Orbifold.Perturbation

open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart toForm toForm_imaginaryPart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {A : M → FormSpace} {f : M → ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
/-- A section agrees with a test section near a compact set. -/
private theorem exists_isTest_eventuallyEq (hf : F.IsSmooth f) (h0 : ∀ x, (f x).re = 0) {K : Set M}
    (hK : IsCompact K) : ∃ φ, F.IsTest φ ∧ ∀ x ∈ K, φ =ᶠ[𝓝 x] f := by
  have := OrbifoldSpace.locallyCompactSpace_quotient I M
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨χ, hχ, hχ1, hχ0, -⟩ := exists_isSmoothFunction_one_nhds I hK.isClosed hKL
  refine ⟨fun x => χ x • f x, ⟨hf.smul hχ, .intro hL fun x hx => by simp [hχ0 x hx], fun x => by
    simp [h0]⟩, fun x hx => ?_⟩
  filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
  rw [hy, one_smul]

omit [SigmaCompactSpace M] in
/-- **The linearised equation vanishes on gauge directions**, also for sections without compact
support. -/
private theorem deformation_covForm_add (hA : F.IsSolution P.toFun A) (hf : F.IsSmooth f)
    (h0 : ∀ x, (f x).re = 0) (i : Fin 3) (x : M) :
    F.deformation A (F.covForm A f) x i.succ + P.deriv A (F.covForm A f) x i.succ = 0 := by
  have hA' := hA.isConnection
  obtain ⟨L, hL, hLx⟩ := P.exists_isCompact (isCompact_singleton (x := x))
  obtain ⟨φ, hφ, h1⟩ := exists_isTest_eventuallyEq hf h0 (hL.insert x)
  have h2 := hA'.covForm hf h0
  have h3 := hA'.covForm hφ.isSmooth hφ.re_eq_zero
  have h4 : F.IsConnection (F.covForm A f - F.covForm A φ) := h2.sub h3
  have h5 {y : M} (hy : φ =ᶠ[𝓝 y] f) : F.covForm A φ y = F.covForm A f y := PiLp.ext fun i => by
    rw [QuaternionBundle.covForm_apply, QuaternionBundle.covForm_apply,
      MetricBundle.deriv_congr_of_eventuallyEq hy, hy.eq_of_nhds]
  have h6 := P.enorm_deriv_le x hA' h4
  rw [hLx _ 0 (fun y hy => by simp [h5 (h1 y (mem_insert_of_mem x hy))]) (mem_singleton x),
    P.majorant.toFun_zero, Pi.zero_apply, nonpos_iff_eq_zero, enorm_eq_zero] at h6
  have h7 : P.deriv A (F.covForm A f) x = P.deriv A (F.covForm A φ) x := by
    rw [← sub_add_cancel (F.covForm A f) (F.covForm A φ), P.deriv_add hA' h4 h3, Pi.add_apply, h6,
      zero_add]
  rw [h7, ← QuaternionBundle.deformation_congr (A := A) rfl
    ((h1 x (mem_insert x L)).eventuallyEq_nhds.mono fun y hy => h5 hy)]
  exact hA.deformation_covForm_add hφ i x

variable {k : ℕ} {C c : ℝ≥0} {J : F.imaginaryForms.jets} {v : M → ImaginaryForm 4}

omit [SigmaCompactSpace M] in
/-- **The variations of a regular solution** are sums of tangent vectors and of covariant
derivatives. -/
theorem IsRegularPoint.exists_eq_add_covForm (h : P.IsRegularPoint k A)
    (hA : F.IsSolution P.toFun A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (hc : F.HasGap A c) {τ : M → ℝ} (hτ : T.IsExhaustion τ) {R : ℝ≥0}
    (hR : F.imaginaryForms.IsCurvatureBound R) (hJ : F.imaginaryForms.IsJet J.1 v)
    (h0 : ∀ᵐ x ∂T.volume, ∀ i : Fin 3,
      toForm (P.sliceDeriv hA.isConnection hb hC 0 J x) i.succ = 0) :
    ∃ ξ, F.IsSmooth ξ ∧ (∀ x, (ξ x).re = 0) ∧ ∀ x, toForm (v x) =
      ∑ i, ⟪P.frameValue k A i, F.imaginaryForms.jetValue J⟫ •
        toForm ((P.problem.frameAt ((), A) k i).2.1 x) + F.covForm A ξ x := by
  have hA' := hA.isConnection
  set β : M → FormSpace := fun x => toForm (v x)
  have hβ : F.IsConnection β := QuaternionBundle.isConnection_toForm hJ.isSmooth
  have hβJ : (fun x => toForm (F.imaginaryForms.jetValue J x)) =ᵐ[T.volume] β :=
    hJ.fst_ae_eq.mono fun x hx => congrArg toForm hx
  have hL2 (f : Lp (ImaginaryForm 4) 2 T.volume) : MemLp (fun x => toForm (f x)) 2 T.volume :=
    (toForm (n := 4)).toContinuousLinearMap.comp_memLp' (Lp.memLp f)
  have hβ2 : MemLp β 2 T.volume := (hL2 _).ae_eq hβJ
  obtain ⟨ξ, hξ, hjet, hdiv⟩ := QuaternionBundle.exists_covDivergence_eq_zero hA' hc hβ hβ2
  have hξ' := hA'.covForm hξ hjet.re_eq_zero
  set b : M → FormSpace := β - F.covForm A ξ
  have hb' : F.IsConnection b := hβ.sub hξ'
  have hb2 : MemLp b 2 T.volume := hβ2.sub hjet.memLp_deriv
  -- the linearised equation
  have h1 : ∀ᵐ x ∂T.volume, F.deformation A b x + P.deriv A b x = 0 := by
    filter_upwards [h0, P.toForm_sliceDeriv hA' hb hC hJ,
      ae_majorant_ne_top (P := P) hb'.1 hb2.2.ne] with x h1 h2 h3
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (congrArg₂ (· + ·) (hdiv x) (apply_deriv_eq_zero hA' hb' x
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0) (fun B hB => P.apply_zero x hB) h3)).trans
          (add_zero 0)
    · have h4 := h1 i
      have h5 := deformation_covForm_add hA hξ hjet.re_eq_zero i x
      have h6 : (fun y => toForm (v y)) = b + F.covForm A ξ := (sub_add_cancel β _).symm
      rw [h2, h6, QuaternionBundle.deformation_add A (hb'.1.isDiffAt x) (hξ'.1.isDiffAt x),
        P.deriv_add hA' hb' hξ'] at h4
      simp only [PiLp.add_apply, Pi.add_apply] at h4 ⊢
      rw [add_add_add_comm, h5, add_zero] at h4
      exact h4
  -- the sum is of class `L²_1`
  obtain ⟨B, hB⟩ := id hb
  have hg : MemLp (-P.deriv A b) 2 T.volume := by
    refine (MemLp.neg ⟨(P.isSmooth_deriv hA' hb').stronglyMeasurable.aestronglyMeasurable, ?_⟩)
    exact ((eLpNorm_mono_enorm fun x => P.enorm_deriv_le x hA' hb').trans
      (eLpNorm_majorant_le hb'.1 one_le_two)).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hb2.2)
  obtain ⟨K, hK, -⟩ := QuaternionBundle.exists_jet_of_isWeakSolution hτ hR hA' (R := B.toNNReal)
    (fun x => (hB x).trans (le_max_left _ _)) hb2 hb'.2 hg
    ((F.isParallelSymbol_valueSymbol.isWeakSolution hb'.1).congr .rfl (by
      filter_upwards [h1] with x hx
      rw [QuaternionBundle.deformation_eq] at hx
      rw [Pi.neg_apply, eq_sub_iff_add_eq, ← add_eq_zero_iff_eq_neg]
      exact hx))
  have hK' := QuaternionBundle.isJet_imaginaryPart hb' hK
  have hbK (x : M) : toForm (imaginaryPart (b x)) = b x := toForm_imaginaryPart (hb'.2 x)
  have h2 : P.sliceDeriv hA' hb hC 0 K = 0 := by
    refine Lp.ext ?_
    filter_upwards [P.toForm_sliceDeriv hA' hb hC hK', h1,
      Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h2 h3 h4
    simp only [hbK] at h2
    rw [h4]
    exact toForm.injective (h2.trans (h3.trans (map_zero _).symm))
  -- so it is a tangent vector
  obtain ⟨L, hL, -⟩ := id h
  have hfr := h.isFrameAt ⟨hA', hb⟩ hC
  set e := P.problem.frameAt ((), A) k
  let y : Unit × F.imaginaryForms.smoothSections := ((), ⟨fun x => imaginaryPart (b x), K, hK'⟩)
  have hyK : F.imaginaryForms.smoothJet y.2 = K :=
    Subtype.ext ((MetricBundle.isJet_smoothJet y.2).eq hK')
  have hy : y ∈ Submodule.span ℝ (range e) := by
    rw [hfr.span_eq]
    exact (mem_tangentSpace_iff hL hA' hb hC).2 ((congrArg _ hyK).trans h2)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  have ha1 (x : M) : b x = ∑ i, a i • toForm ((e i).2.1 x) := by
    rw [← hbK, show imaginaryPart (b x) = y.2.1 x from rfl, ← ha]
    simp [Prod.snd_sum, Finset.sum_apply]
  have ha2 (i : Fin k) : ⟪P.frameValue k A i, F.imaginaryForms.jetValue K⟫ = a i := by
    have h3 := congrArg (F.imaginaryForms.jetValue.toLinearMap ∘ₗ
      F.imaginaryForms.smoothJet ∘ₗ .snd ℝ Unit _) ha
    rw [map_sum] at h3
    simp only [map_smul] at h3
    rw [← hyK]
    refine (congrArg _ h3.symm).trans ?_
    exact (h.orthonormal ⟨hA', hb⟩ hC).inner_right_fintype a i
  -- the covariant derivative is orthogonal to tangent vectors
  have ha3 (i : Fin k) : ⟪P.frameValue k A i, F.imaginaryForms.jetValue J⟫ = a i := by
    have hi := MetricBundle.isJet_smoothJet (e i).2
    have hf := QuaternionBundle.isConnection_toForm hi.isSmooth
    have hi0 : P.sliceDeriv hA' hb hC 0 (F.imaginaryForms.smoothJet (e i).2) = 0 :=
      (mem_tangentSpace_iff hL hA' hb hC).1
        (hfr.span_eq.le (Submodule.subset_span (mem_range_self i)))
    have h3 (φ : M → ℍ[ℝ]) (hφ : F.IsTest φ) :
        ∫ x, ⟪toForm (P.frameValue k A i x), F.covForm A φ x⟫ ∂T.volume = 0 := by
      have hif : (fun x => toForm (P.frameValue k A i x)) =ᵐ[T.volume]
          fun x => toForm ((e i).2.1 x) := hi.fst_ae_eq.mono fun x hx => congrArg toForm hx
      rw [integral_congr_ae (hif.mono fun x hx => congrArg (⟪·, F.covForm A φ x⟫) hx),
        QuaternionBundle.integral_inner_covForm hA' hf.1 hφ.isSmooth hφ.hasCompactSupport,
        neg_eq_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [P.toForm_sliceDeriv hA' hb hC hi, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume,
        ae_majorant_ne_top (P := P) hf.1 ((hL2 _).ae_eq hif).2.ne] with x h4 h5 h6
      rw [hi0, h5, Pi.zero_apply, map_zero] at h4
      have h7 := congrArg (fun a : FormSpace => a 0) h4
      rw [PiLp.add_apply, show P.deriv A (fun y => toForm ((e i).2.1 y)) x 0 = 0 from
        apply_deriv_eq_zero hA' hf x (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0)
          (fun B hB => P.apply_zero x hB) h6, add_zero] at h7
      rw [← h7]
      exact inner_zero_left _
    have h4 : ∫ x, ⟪toForm (P.frameValue k A i x), F.covForm A ξ x⟫ ∂T.volume = 0 := by
      obtain ⟨φ, hφ, -, hφξ⟩ := hjet.exists_seq
      refine tendsto_nhds_unique
        ((ConvergesInMean.const (hL2 (P.frameValue k A i))).tendsto_integral_inner hφξ).2.2 ?_
      simp only [h3 _ (hφ _)]
      exact tendsto_const_nhds
    rw [← ha2 i, ← sub_eq_zero, ← inner_sub_right, L2.inner_def, ← h4]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (F.imaginaryForms.jetValue J) (F.imaginaryForms.jetValue K), hβJ,
      hK] with x h5 h6 h7
    rw [h5, Pi.sub_apply, ← toForm.inner_map_map, map_sub, h6, h7]
    exact congrArg _ (sub_sub_cancel (β x) _)
  refine ⟨ξ, hξ, hjet.re_eq_zero, fun x => ?_⟩
  simp only [ha3]
  rw [← ha1]
  exact (sub_add_cancel (β x) _).symm

end FurtherProofs.Orbifold.Perturbation
