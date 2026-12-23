/-
Smooth perturbations of the equation of anti-self-duality, carried from one orbifold to another.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedPerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.SmoothTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.EndSlice

/-!
# Carried perturbations are smooth over orbifolds

Open sets of two four-manifolds with bundles are identified, and a perturbation on one of them is
carried to the other one.  If its derivatives of all orders are bounded, then so are those of the
carried perturbation.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.hasSmoothBounds`: carried perturbations
  have bounded derivatives.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N] [I'.Boundaryless]
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}

/-- **Smooth families are cut off to smooth families.** -/
theorem MetricFrame.IsSharedCutoff.isSmoothFamily_smul_comp {n : ℕ} {T : MetricFrame I M n}
    {T' : MetricFrame I' N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    (h : T'.IsSharedCutoff T j δ χ χ') (hF : F'.IsIdentification F j) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {w : P → M → V}
    (hw : F.IsSmoothFamily U w) : F'.IsSmoothFamily U fun p x => χ x • w p (j x) := by
  rintro l ⟨p, y⟩ ⟨hp, hl⟩
  have hc : Continuous fun z : P × Cover I' N => proj z.2 := continuous_proj.comp continuous_snd
  by_cases hy : proj y ∈ j.source
  · have h1 := (hF.contMDiffOn_read hw l (p, y) ⟨hp, hy, hl⟩).mono_of_mem_nhdsWithin
      (t := U ×ˢ T'.cover.source l) (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((j.open_source.preimage hc).mem_nhds hy)] with z hz hz'
        exact ⟨hz.1, hz', hz.2⟩)
    exact (((ContMDiff.contMDiffAt h.contMDiff).comp (p, y)
      contMDiffAt_snd).contMDiffWithinAt.smul h1).congr (fun _ _ => map_smul _ _ _) (map_smul _ _ _)
  · refine ((contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage hc).mem_nhds
      fun h' => hy (h.tsupport_subset h')] with z hz
    simp [InstantonKnot.MetricBundle.read, image_eq_zero_of_notMem_tsupport hz]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

omit [I.Boundaryless] in
/-- **The derivatives of a smooth perturbation** along a line are smooth. -/
theorem Perturbation.HasSmoothBounds.isSmooth_iteratedDeriv {P : Perturbation F}
    (hP : P.HasSmoothBounds) {A a : M → FormSpace} (hA : F.IsConnection A) (ha : F.IsConnection a)
    (m : ℕ) :
    F.values.IsSmooth fun x => iteratedDeriv m (fun s : ℝ => P.toFun (A + s • a) x) 0 := by
  have h1 : F.forms.IsSmoothFamily univ fun c : Fin 1 → ℝ => A + c 0 • a :=
    hA.1.isSmoothFamily.add (ha.1.isSmoothFamily_smul (contDiff_apply ℝ ℝ 0))
  have h2 : F.values.IsSmoothFamily univ fun z : ℝ × ℝ => P.toFun (A + z.2 • a) :=
    (hP.isSmoothFamily h1 fun c => hA.add (ha.smul contMDiff_const)).comp_param
      (φ := fun (z : ℝ × ℝ) (_ : Fin 1) => z.2) (W := univ)
        (contDiff_pi.2 fun _ => contDiff_snd).contDiffOn (mapsTo_univ _ _)
  have h3 : F.values.IsSmoothFamily univ fun (z : ℝ × ℝ) x =>
      iteratedDeriv m (fun s : ℝ => P.toFun (A + s • a) x) z.2 := h2.iteratedDeriv_snd m
  exact h3.isSmooth (p := (0, 0)) (mem_univ _)

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'} {C : Set N}

/-- **Carried perturbations have bounded derivatives** of all orders, if the second derivatives of
the cut-off are bounded. -/
theorem MetricFrame.IsSharedCutoff.hasSmoothBounds (h : T'.IsSharedCutoff T j δ χ χ')
    (hχ : ∀ x ∈ C, χ =ᶠ[𝓝 x] 1)
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) {Q : Perturbation F'}
    (hQ : ∀ f g, EqOn f g C → EqOn (Q.majorant.toFun f) (Q.majorant.toFun g) C)
    (hC : IsClosed C) (hQs : Q.HasSmoothBounds) {B : ℝ≥0}
    (hB : ∀ a, F.IsConnection a → ∀ x, F'.forms.orderSize 2 (fun x => χ x • a (j x)) x ≤
      B * j.source.indicator (F.forms.orderSize 2 a ∘ j) x)
    {P : Perturbation F} (hP : P.support = j '' C)
    (hPJ : ∀ f, P.majorant.toFun f =
      (j '' C).indicator fun y => Q.majorant.toFun (C.indicator (f ∘ j)) (j.symm y))
    (hPA : ∀ A, P.toFun A =
      j.target.indicator fun y => Q.toFun (fun x => χ x • A (j x)) (j.symm y)) :
    P.HasSmoothBounds := by
  set t : (M → FormSpace) → N → FormSpace := fun A x => χ x • A (j x)
  have ht {A} (hA : F.IsConnection A) : F'.IsConnection (t A) :=
    ⟨h.isSmooth_smul_comp hj.forms hA.1, fun x i => by
      show (χ x • A (j x) i).re = 0
      rw [Quaternion.re_smul, hA.2, smul_zero]⟩
  have hCj : C ⊆ j.source := fun x hx => h.mem_source hχ hx
  have hjC : IsClosed (j '' C) := h.isClosed_image hχ hC
  -- the averages
  have hJ {f : M → ℝ≥0∞} {g : N → ℝ≥0∞} (hfg : ∀ z ∈ C, g z = f (j z)) {x : N} (hx : x ∈ C) :
      P.majorant.toFun f (j x) = Q.majorant.toFun g x := by
    rw [hPJ, indicator_of_mem (mem_image_of_mem j hx), j.left_inv (hCj hx)]
    exact hQ _ _ (fun z hz => (indicator_of_mem hz _).trans (hfg z hz).symm) hx
  have hJ0 {f : M → ℝ≥0∞} {y : M} (hy : y ∉ j '' C) : P.majorant.toFun f y = 0 := by
    rw [hPJ, indicator_of_notMem hy]
  have hJo {a} (ha : F.IsConnection a) (m : ℕ) {x : N} (hx : x ∈ C) :
      P.majorant.toFun (F.forms.orderSize m a) (j x) =
        Q.majorant.toFun (F'.forms.orderSize m (t a)) x := hJ (fun z hz => by
    have h1 : t a =ᶠ[𝓝 z] a ∘ j := by
      filter_upwards [hχ z hz] with w hw
      show χ w • a (j w) = a (j w)
      rw [hw, Pi.one_apply, one_smul]
    rw [MetricBundle.orderSize_congr_of_eventuallyEq m h1,
      hj.forms.orderSize_comp m (hCj hz) (ha.1.isSmoothAt _)]) hx
  have hJa {a} (ha : F.IsConnection a) {x : N} (hx : x ∈ C) :
      P.majorant.toFun (fun y => ‖a y‖ₑ) (j x) = Q.majorant.toFun (fun x => ‖t a x‖ₑ) x :=
    hJo ha 0 hx
  -- the values
  have hP0 {A} {y : M} (hy : y ∉ j '' C) : P.toFun A y = 0 := P.eq_zero fun h' => hy (hP ▸ h')
  have hPt {A} {y : M} (hy : y ∈ j.target) : P.toFun A y = Q.toFun (t A) (j.symm y) := by
    rw [hPA, indicator_of_mem hy]
  have hline (A a : M → FormSpace) (s : ℝ) : t (A + s • a) = t A + s • t a := funext fun x => by
    show χ x • (A (j x) + s • a (j x)) = χ x • A (j x) + s • χ x • a (j x)
    rw [smul_add, smul_comm]
  have hd (m : ℕ) (A a : M → FormSpace) {y : M} (hy : y ∈ j.target) :
      iteratedDeriv m (fun s : ℝ => P.toFun (A + s • a) y) 0 =
        iteratedDeriv m (fun s : ℝ => Q.toFun (t A + s • t a) (j.symm y)) 0 := by
    simp only [hPt hy, hline]
  have hd0 (m : ℕ) (A a : M → FormSpace) {y : M} (hy : y ∉ j '' C) :
      iteratedDeriv m (fun s : ℝ => P.toFun (A + s • a) y) 0 = 0 := by
    simp only [hP0 hy]
    simp
  exact
    { isSmoothFamily := fun {d A} hA hA' k => by
        have h1 := hQs.isSmoothFamily (h.isSmoothFamily_smul_comp hj.forms hA) fun c => ht (hA' c)
        rintro ⟨c, y⟩ ⟨hc, hy⟩
        have hp : Continuous fun z : (Fin d → ℝ) × Cover I M => proj z.2 :=
          continuous_proj.comp continuous_snd
        by_cases hyj : proj y ∈ j.target
        · have h2 := hj.values.symm.contMDiffOn_read h1 k (c, y) ⟨hc, hyj, hy⟩
          refine (h2.mono_of_mem_nhdsWithin (t := univ ×ˢ T.cover.source k)
            ?_).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
              ((j.open_target.preimage hp).mem_nhds hyj)] with z hz hz'
            exact ⟨hz.1, hz', hz.2⟩
          · filter_upwards [nhdsWithin_le_nhds ((j.open_target.preimage hp).mem_nhds hyj)] with z hz
            exact congrArg (F.values.cover.turn k z.2) (hPt hz)
          · exact congrArg (F.values.cover.turn k y) (hPt hyj)
        · refine ((contMDiffAt_const (c := (0 : FormSpace))).congr_of_eventuallyEq
            ?_).contMDiffWithinAt
          filter_upwards [(hjC.isOpen_compl.preimage hp).mem_nhds
            fun h' => hyj ((image_subset_iff.2 fun x hx => j.map_source (hCj hx)) h')] with z hz
          exact (congrArg (F.values.cover.turn k z.2) (hP0 hz)).trans (map_zero _)
      exists_isCompact := fun {K} hK => by
        obtain ⟨L, hL, hL'⟩ := hQs.exists_isCompact ((hK.inter_right hjC).image_of_continuousOn
          (j.continuousOn_symm.mono fun y hy =>
            (image_subset_iff.2 fun x hx => j.map_source (hCj hx)) hy.2))
        refine ⟨j '' (L ∩ C), (hL.inter_right hC).image_of_continuousOn
          (j.continuousOn.mono fun x hx => hCj hx.2), fun f hf y hy => ?_⟩
        by_cases hy' : y ∈ j '' C
        · obtain ⟨x, hx, rfl⟩ := hy'
          rw [hJ (g := C.indicator (f ∘ j)) (fun z hz => indicator_of_mem hz _) hx]
          refine hL' (C.indicator (f ∘ j)) (fun z hz => indicator_apply_eq_zero.2 fun hzC =>
            hf _ fun hzK => hz ?_) x fun hxL => hy ⟨x, ⟨hxL, hx⟩, rfl⟩
          exact ⟨j z, ⟨hzK, mem_image_of_mem j hzC⟩, j.left_inv (hCj hzC)⟩
        · exact hJ0 hy'
      exists_iteratedDeriv_le := fun m => by
        obtain ⟨K, hK⟩ := hQs.exists_iteratedDeriv_le m
        refine ⟨K, fun A a y hA ha => ?_⟩
        by_cases hy : y ∈ j '' C
        · obtain ⟨x, hx, rfl⟩ := hy
          rw [hd _ _ _ (j.map_source (hCj hx)), j.left_inv (hCj hx), hJa ha hx]
          exact hK _ _ x (ht hA) (ht ha)
        · rw [hd0 _ _ _ hy, enorm_zero]
          exact zero_le
      exists_gradient_iteratedDeriv_le := fun m => by
        obtain ⟨K, hK⟩ := hQs.exists_gradient_iteratedDeriv_le m
        refine ⟨K, fun A a y hA ha => ?_⟩
        by_cases hy : y ∈ j '' C
        · obtain ⟨x, hx, rfl⟩ := hy
          have hy' := j.map_source (hCj hx)
          rw [hJa ha hx, hJo ha 1 hx, hJo hA 1 hx]
          refine Eq.trans_le (congrArg enorm ?_) (hK _ _ x (ht hA) (ht ha))
          have h1 := hj.values.symm.gradient_comp hy'
            ((hQs.isSmooth_iteratedDeriv (ht hA) (ht ha) (m + 1)).isDiffAt _)
          rw [j.left_inv (hCj hx)] at h1
          have h2 : (fun y => iteratedDeriv (m + 1) (fun s : ℝ => P.toFun (A + s • a) y) 0)
              =ᶠ[𝓝 (j x)] (fun x => iteratedDeriv (m + 1)
                (fun s : ℝ => Q.toFun (t A + s • t a) x) 0) ∘ j.symm := by
            filter_upwards [j.open_target.mem_nhds hy'] with z hz using hd _ _ _ hz
          rw [← h1]
          exact PiLp.ext fun i => MetricBundle.deriv_congr_of_eventuallyEq h2 i
        · rw [F.values.gradient_eq_zero_of_notMem_tsupport, enorm_zero]
          · exact zero_le
          · refine notMem_tsupport_iff_eventuallyEq.2 ?_
            filter_upwards [hjC.isOpen_compl.mem_nhds hy] with z hz using hd0 _ _ _ hz
      exists_majorant_le := by
        obtain ⟨K, hK⟩ := hQs.exists_majorant_le
        refine ⟨K * B, fun a y ha => ?_⟩
        by_cases hy : y ∈ j '' C
        · obtain ⟨x, hx, rfl⟩ := hy
          rw [hJa ha hx, ENNReal.coe_mul, mul_assoc]
          refine (hK _ x (ht ha)).trans (mul_le_mul_right ?_ _)
          refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
            (g := j.source.indicator (F.forms.orderSize 2 a ∘ j)) (ae_of_all _ fun x =>
              hB a ha x) 2).trans ?_
          rw [ENNReal.smul_def, smul_eq_mul]
          exact mul_le_mul_right (h.toIsIdentification.eLpNorm_indicator_comp_le subset_rfl
            (MetricBundle.measurable_orderSize 2 ha.1) 2) _
        · rw [hJ0 hy]
          exact zero_le }

end FurtherProofs.Orbifold
