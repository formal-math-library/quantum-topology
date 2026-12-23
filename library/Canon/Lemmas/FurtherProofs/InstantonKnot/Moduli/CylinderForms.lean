/-
Functions and forms of the slices of a cylinder which can be integrated.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FunctionIntegrand
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LevelSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.EndSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.TimeAverage

/-!
# Forms on the slices of a cylinder

A form on the connections over a closed three-manifold gives forms on the connections over the
cylinder, which see one slice or are means over the time.  They can be integrated over solutions.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsIntegrand.comp`: the chain rule.
* `FurtherProofs.InstantonKnot.SliceDatum.isIntegrand_comap_slice`: forms which see one slice.
* `FurtherProofs.InstantonKnot.SliceDatum.isIntegrand_slice`: those on irreducible connections.
* `FurtherProofs.InstantonKnot.SliceDatum.isIntegrand_mean`: means over the time.
-/

open scoped ContDiff Quaternion
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n k : ℕ} {T : MetricFrame I M n}

/-- The exterior derivative only depends on the values of the form on `𝒟`. -/
theorem MetricBundle.IsExtDeriv.congr {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : MetricBundle T V} {𝒟 : Set (M → V)} {Ω Ω₁ : SectionForm M V k}
    {Ω' : SectionForm M V (k + 1)} (h : F.IsExtDeriv 𝒟 Ω Ω') (h1 : ∀ A ∈ 𝒟, Ω₁ A = Ω A) :
    F.IsExtDeriv 𝒟 Ω₁ Ω' := by
  have h2 {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
      {B : P → M → V} (hB : MapsTo B U 𝒟) : EqOn (Ω₁.pullback B) (Ω.pullback B) U := fun p hp =>
    ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun (h1 _ (hB hp)) _
  exact ⟨fun hU hB hB' => (h.contDiffOn hU hB hB').congr (h2 hB'), fun hU hB hB' p hp =>
    ((h2 hB').eventuallyEq_of_mem (hU.mem_nhds hp)).extDeriv_eq.trans
      (h.extDeriv_eq hU hB hB' p hp)⟩

/-- **The chain rule** for smooth functions of functions which can be integrated. -/
theorem QuaternionBundle.IsIntegrand.comp [FiniteDimensional ℝ E] {F : QuaternionBundle T}
    {S : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {f : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → ℝ}
    {f' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 1} (hf : F.IsIntegrand S (.ofFunction f) f')
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    F.IsIntegrand S (.ofFunction fun A => φ (f A)) ((fun A => deriv φ (f A)) • f') := by
  obtain ⟨𝒟, h1, h2, h3, h4⟩ := hf.exists_isExtDeriv
  obtain ⟨K, hK, hK1, hK2⟩ := hf.exists_isCompact
  have h5 {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} (hA : A ∈ 𝒟)
      (hA' : F.IsConnection A) (hu : u ∈ F.gaugeGroup) : f (F.gaugeTransform u A) = f A :=
    h2.apply_gaugeTransform (a := 0) hA hA' hu fun i => i.elim0
  have h6 (g : ℝ → ℝ) : (SectionForm.ofFunction fun A => g (f A)).SeesOnly K :=
    fun A A' a a' hA _ => congrArg g (hK1 (a := 0) (a' := 0) hA fun i => i.elim0)
  refine ⟨⟨𝒟, MetricBundle.isExtDeriv_ofFunction fun {P _ _ _ B} hB hB' => ?_,
    ⟨fun hA hA' hu ha => congrArg φ (h5 hA hA' hu), fun {_ _ _ i} => i.elim0⟩,
    ⟨fun hA hA' hu ha => congrArg₂ (· * ·) (congrArg (deriv φ) (h5 hA hA' hu))
      (h3.apply_gaugeTransform hA hA' hu ha), fun hA hA' hξ hξ' ha =>
        (congrArg (_ * ·) (h3.apply_eq_zero hA hA' hξ hξ' ha)).trans (mul_zero _)⟩, h4⟩,
    K, hK, h6 φ, (h6 (deriv φ)).smul hK2⟩
  obtain ⟨h7, h8⟩ := h1.fderiv_ofFunction isOpen_univ hB fun p _ => hB' p
  rw [contDiffOn_univ] at h7
  refine ⟨fun p => deriv φ (f (B p)) • fderiv ℝ (fun q => f (B q)) p,
    ((contDiff_infty_iff_deriv.1 hφ).2.comp h7).smul (contDiff_infty_iff_fderiv.1 h7).2,
      fun p => ⟨?_, fun v => congrArg (_ * ·) (h8 p (mem_univ p) v)⟩⟩
  exact ((hφ.differentiable (by simp)).differentiableAt.hasDerivAt (x := f (B p))).comp_hasFDerivAt
    p (h7.differentiable (by simp)).differentiableAt.hasFDerivAt

end Function

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} {k : ℕ}

/-- The slices of a connection on the cylinder are connections. -/
private theorem isConnection_sliceForm {A : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.IsConnection A) (t : ℝ) :
    N.bundle.IsConnection (QuaternionBundle.sliceForm id t A) :=
  QuaternionBundle.isConnection_slice N.bundle.cylinder.toMetricBundle.isIdentification_refl
    (fun y => mem_univ (t, y)) hA

/-- Basic forms on the slices are basic on the cylinder. -/
private theorem isBasic_comap_slice {Ψ : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    (h : N.bundle.IsBasic {A | N.bundle.IsConnection A} Ψ) (t : ℝ) :
    N.bundle.cylinder.IsBasic {A | N.bundle.cylinder.IsConnection A}
      (Ψ.comap (QuaternionBundle.sliceForm id t)) :=
  (h.comap_slice N.bundle.cylinder.toMetricBundle.isIdentification_refl
    fun y => mem_univ (t, y)).mono fun _ hA => isConnection_sliceForm hA t

variable (K : Set (ℝ × N.Slice → FormSpace))

/-- **Forms which see one slice** can be integrated. -/
theorem isIntegrand_comap_slice {Ψ : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    {Ψ' : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (k + 1)}
    (h : N.bundle.forms.IsExtDeriv {A | N.bundle.IsConnection A} Ψ Ψ')
    (hb : N.bundle.IsBasic {A | N.bundle.IsConnection A} Ψ)
    (hb' : N.bundle.IsBasic {A | N.bundle.IsConnection A} Ψ') (t : ℝ) :
    N.bundle.cylinder.IsIntegrand K (Ψ.comap (QuaternionBundle.sliceForm id t))
      (Ψ'.comap (QuaternionBundle.sliceForm id t)) := by
  have hj := N.bundle.cylinder.toMetricBundle.isIdentification_refl
  exact ⟨⟨{A | N.bundle.cylinder.IsConnection A}, (h.comap_slice (hj.isSliced isOpen_univ
    convex_univ (subset_univ _) {A | N.bundle.IsConnection A}) (mem_univ t)).mono
      fun A hA t _ => isConnection_sliceForm hA t, isBasic_comap_slice hb t,
      isBasic_comap_slice hb' t, fun A hA => ⟨∅, isCompact_empty, 0, 1, one_pos, fun _ h _ => h⟩⟩,
    range fun y => (t, y), isCompact_range (by fun_prop), SectionForm.SeesOnly.comap_slice Ψ _,
      SectionForm.SeesOnly.comap_slice Ψ' _⟩

/-- **Means over the time** of the function of a slice term can be integrated. -/
theorem isIntegrand_mean {S : SliceTerm N.bundle} (hS : S.IsSmoothTerm) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw' : HasCompactSupport w) : N.bundle.cylinder.IsIntegrand K
      (.ofFunction fun A => ∫ t, w t * S.function (QuaternionBundle.sliceForm id t A))
        (S.differential.average id (tailForm 3 ℍ[ℝ]) w) := by
  have h1 := (SliceTerm.isExtDeriv_function hS).average
    (N.bundle.cylinder.toMetricBundle.isIdentification_refl.isSliced isOpen_univ convex_univ
      (subset_univ _) {A | N.bundle.IsConnection A}) hw hw' (subset_univ _)
  have h2 {A : ℝ × N.Slice → FormSpace} (hA : N.bundle.cylinder.IsConnection A) :
      SectionForm.ofFunction (fun A => ∫ t, w t * S.function (QuaternionBundle.sliceForm id t A))
        A = (SectionForm.ofFunction S.function).average id (tailForm 3 ℍ[ℝ]) w A := by
    refine AlternatingMap.ext fun a => (linearIntegral_apply
      (Continuous.integrable_of_hasCompactSupport (f := fun t => w t * S.function (timeSlice A t))
        (hw.continuous.mul (continuous_iff_continuousAt.2 fun t =>
          (S.hasDerivAt_function_timeSlice hA t).continuousAt)) hw'.mul_right)).symm
  have h3 {k : ℕ} {Ψ : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
      (h : N.bundle.IsBasic {A | N.bundle.IsConnection A} Ψ) :
      N.bundle.cylinder.IsBasic {A | N.bundle.cylinder.IsConnection A}
        (Ψ.average id (tailForm 3 ℍ[ℝ]) w) :=
    QuaternionBundle.IsBasic.integral volume fun t => (isBasic_comap_slice h t).const_smul (w t)
  refine ⟨⟨{A | N.bundle.cylinder.IsConnection A}, ?_, ?_, h3 SliceTerm.isBasic_differential,
    fun A hA => ⟨∅, isCompact_empty, 0, 1, one_pos, fun _ h _ => h⟩⟩, ?_⟩
  · exact (h1.mono fun A hA t _ => isConnection_sliceForm hA t).congr fun A hA => h2 hA
  · refine ⟨fun {A u a} hA hA' hu ha => ?_, fun {_ _ _ i} => i.elim0⟩
    rw [h2 hA, h2 (hA.gaugeTransform hu)]
    exact (h3 (SliceTerm.isBasic_function (S := S))).apply_gaugeTransform hA hA' hu ha
  · have h4 {k : ℕ} (Ω : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k) (t : ℝ) :
        (w t • Ω.comap (QuaternionBundle.sliceForm id t)).SeesOnly (tsupport w ×ˢ univ) := by
      by_cases ht : t ∈ tsupport w
      · exact ((SectionForm.SeesOnly.comap_slice Ω _).const_smul (w t)).mono
          (range_subset_iff.2 fun y => ⟨ht, mem_univ y⟩)
      · rw [image_eq_zero_of_notMem_tsupport ht, zero_smul]
        exact fun _ _ _ _ _ _ => rfl
    exact ⟨tsupport w ×ˢ univ, hw'.isCompact.prod isCompact_univ,
      fun _ _ _ _ hA ha => congrArg (fun f : ℝ → ℝ => ∫ t, f t)
        (funext fun t => h4 (.ofFunction S.function) t hA ha),
      SectionForm.SeesOnly.integral volume (h4 S.differential)⟩

/-- **Forms on the irreducible connections** over a slice can be integrated over the solutions. -/
theorem isIntegrand_slice {d : ℤ} (hN : N.cylinder.IsRegularUpTo N.perturbation d)
    {Ψ : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    {Ψ' : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (k + 1)}
    (h : N.bundle.forms.IsExtDeriv N.bundle.irreducibles Ψ Ψ')
    (hb : N.bundle.IsBasic N.bundle.irreducibles Ψ)
    (hb' : N.bundle.IsBasic N.bundle.irreducibles Ψ') (t : ℝ) :
    N.bundle.cylinder.IsIntegrand (N.cylinder.solutions N.perturbation)
      (Ψ.comap (QuaternionBundle.sliceForm id t)) (Ψ'.comap (QuaternionBundle.sliceForm id t)) := by
  have hj := N.bundle.cylinder.toMetricBundle.isIdentification_refl
  have h2 : N.bundle.cylinder.forms.IsExtDeriv
      {A | QuaternionBundle.sliceForm id t A ∈ N.bundle.irreducibles}
        (Ψ.comap (QuaternionBundle.sliceForm id t)) (Ψ'.comap (QuaternionBundle.sliceForm id t)) :=
    h.comap fun hU hB hB' =>
      ⟨(QuaternionBundle.isSmoothFamily_sliceForm hj (fun _ => mem_univ _) hU hB).1,
        fun _ hp => hB' hp,
        (QuaternionBundle.isSmoothFamily_sliceForm hj (fun _ => mem_univ _) hU hB).2⟩
  have h3 := hb.comap_slice hj (t := t) fun _ => mem_univ _
  have h4 := hb'.comap_slice hj (t := t) fun _ => mem_univ _
  refine ⟨⟨_, h2, h3, h4, fun A hA => ?_⟩, range fun y => (t, y), isCompact_range (by fun_prop),
    SectionForm.SeesOnly.comap_slice Ψ _, SectionForm.SeesOnly.comap_slice Ψ' _⟩
  have h1 := isNeighbourhood_slice hN (isCompact_singleton (x := t)) hA
  simpa only [mem_singleton_iff, forall_eq] using h1

end SliceDatum

end FurtherProofs.InstantonKnot
