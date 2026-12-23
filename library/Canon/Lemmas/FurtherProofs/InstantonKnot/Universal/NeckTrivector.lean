/-
Surfaces in closed four-manifolds which are homologous to surfaces in the slices of a neck.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.FrameForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.BivectorDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.TripleForm

/-!
# Surfaces in the slices of a neck

Let a surface in a closed four-manifold be dual to the product of a one-form `α` and the one-form of
a map `Θ` to the circle.  On a neck `Θ` does not depend on the time.  If `α` is homologous to a form
`ρ dt` on the neck, then the surface is homologous to the fibres of `Θ` in the slices of the neck.

## Main result

* `FurtherProofs.InstantonKnot.exists_isTrivector_neck`: the homology.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {K : SliceDatum J} {j : OpenPartialHomeomorph (ℝ × K.Slice) M}

omit [FiniteDimensional ℝ E] in
/-- The components of the form of a map to the circle on a neck. -/
private theorem tailForm_components (hj : K.frame.cylinder.IsIdentification T j) {Θ : M → ℂ}
    (hΘ : ContMDiff I 𝓘(ℝ, ℂ) ∞ Θ) {θ : K.Slice → ℂ} (h : ∀ p ∈ j.source, Θ (j p) = θ p.2)
    {p : ℝ × K.Slice} (hp : p ∈ j.source) : tailForm 3 ℝ (T.components (angularForm I Θ) (j p)) =
      K.frame.formComponents (angularForm J θ) p.2 := by
  have h0 : Θ ∘ j =ᶠ[𝓝 p] fun q => θ q.2 :=
    Filter.eventually_of_mem (j.open_source.mem_nhds hp) h
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℂ) (fun q : ℝ × K.Slice => θ q.2) p :=
    MDifferentiableAt.congr_of_eventuallyEq ((hΘ.mdifferentiableAt (by simp)).comp p
      ((hj.contMDiffAt hp).mdifferentiableAt (by simp))) h0.symm
  ext i
  have h2 : frameDeriv T.frame i.succ Θ (j p) = frameDeriv K.frame.frame i θ p.2 := by
    rw [← hj.frameDeriv_comp hp i.succ (hΘ.mdifferentiableAt (by simp)),
      ← frameDeriv_cylinderFrame_succ h1, frameDeriv, h0.mfderiv_eq]
    rfl
  show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (Θ (j p)) * frameDeriv T.frame i.succ Θ (j p)).im =
    (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ p.2) * frameDeriv K.frame.frame i θ p.2).im
  rw [h2, h p hp]

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [J.Boundaryless]

/-- **Surfaces in the slices of a neck.**  The field `β` is dual to the product of the form `α` and
the form of `Θ`, and `α` and `dχ` add up to `ρ dt` on the neck `j` and to zero off the neck. -/
theorem exists_isTrivector_neck (hj : K.frame.cylinder.IsIdentification T j) {ρ : ℝ → ℝ}
    (hρ : tsupport ρ ×ˢ univ ⊆ j.source) {Θ : M → ℂ} (hΘ : ContMDiff I 𝓘(ℝ, ℂ) ∞ Θ)
    (hΘ' : ∀ x, ‖Θ x‖ = 1) {θ : K.Slice → ℂ} (hθ : ∀ p ∈ j.source, Θ (j p) = θ p.2)
    {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} (hβ : IsBivector T β)
    {α : M → Fin 4 → ℝ} (hβα : ∀ x i k, β x i k =
      ∑ l, α x l * tripleForm (T.components (angularForm I Θ) x) l i k)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (h0 : ∀ x ∉ j.target, ∀ l, α x l + frameDeriv T.frame l χ x = 0)
    (h1 : ∀ p ∈ j.source, ∀ l, α (j p) l + frameDeriv T.frame l χ (j p) =
      ρ p.1 * (Pi.single 0 1 : Fin 4 → ℝ) l) :
    ∃ ζ, IsTrivector T ζ ∧ ∀ c, (MetricBundle.trivial T ℝ).forms.forms.IsSmooth c →
      ∫ t, ρ t * ∫ y, ∑ i, ∑ m, dualForm (K.frame.formComponents (angularForm J θ) y) i m *
          c (j (t, y)) i.succ m.succ ∂K.frame.volume =
        ∫ x, ∑ i, ∑ m, β x i m * c x i m ∂T.volume + ∫ x, ∑ i, ∑ m,
          (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i m * c x i m ∂T.volume := by
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' K.Slice
  obtain ⟨hs, hd⟩ := CircleLattice.smooth_closed_angularForm hΘ hΘ'
  have hη := T.isSmooth_components hs
  have hζ := isTrivector_smul_tripleForm hχ hη (.of_compactSpace _)
  have h2 := divergence_smul_tripleForm hχ hη fun i k x => by
    rw [T.extDeriv_components hs, hd]
    rfl
  refine ⟨_, hζ, fun c hc => ?_⟩
  set η := T.components (angularForm I Θ)
  let g (x : M) : ℝ := ∑ i, ∑ m, (∑ l, (α x l + frameDeriv T.frame l χ x) *
    tripleForm (η x) l i m) * c x i m
  have h3 : Integrable (fun x => ∑ i, ∑ m, β x i m * c x i m) T.volume :=
    (hβ.isSmooth.integrable_inner hβ.hasCompactSupport hc).congr
      (.of_forall fun x => inner_eq_sum_mul _ _)
  have h4 : Integrable (fun x => ∑ i, ∑ m, (MetricBundle.trivial T ℝ).forms.forms.divergence
      (fun x => χ x • tripleForm (η x)) x i m * c x i m) T.volume := by
    have h5 (x : M) : traceForm ((MetricBundle.trivial T ℝ).forms.forms.forms.gradient
        (fun x => χ x • tripleForm (η x)) x) = (MetricBundle.trivial T ℝ).forms.forms.divergence
          (fun x => χ x • tripleForm (η x)) x := rfl
    exact (((MetricBundle.trivial T ℝ).forms.forms.isParallel_traceForm.isSmooth
      (MetricBundle.isSmooth_gradient hζ.isSmooth)).integrable_inner (.of_compactSpace _) hc).congr
        (.of_forall fun x => (congrArg (inner ℝ · (c x)) (h5 x)).trans (inner_eq_sum_mul _ _))
  have h5 (x : M) : ∑ i, ∑ m, β x i m * c x i m + ∑ i, ∑ m,
      (MetricBundle.trivial T ℝ).forms.forms.divergence (fun x => χ x • tripleForm (η x)) x i m *
        c x i m = g x := by
    simp only [g, ← Finset.sum_add_distrib, ← add_mul, h2, hβα]
  have hg : Integrable g T.volume := (h3.add h4).congr (.of_forall h5)
  rw [← integral_add h3 h4]
  simp only [h5]
  -- the function on the neck
  let f (p : ℝ × K.Slice) : ℝ := ρ p.1 * ∑ i, ∑ m,
    dualForm (K.frame.formComponents (angularForm J θ) p.2) i m * c (j p) i.succ m.succ
  have h6 (p) (hp : p ∈ j.source) : g (j p) = f p := by
    simp only [g, f, h1 p hp, mul_assoc, ← Finset.mul_sum]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, sum_tripleForm_zero_mul]
    rw [tailForm_components hj hΘ hθ hp]
  have h7 (p) (hp : p ∉ j.source) : f p = 0 :=
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h => hp (hρ ⟨h, mem_univ _⟩)) _
  have h8 : Integrable f ((volume : Measure ℝ).prod K.frame.volume) := by
    rw [← K.frame.volume_cylinder]
    exact (integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 h7)).1
      ((hj.integrableOn_comp hg).congr_fun h6 j.open_source.measurableSet)
  calc _ = ∫ t, ∫ y, f (t, y) ∂K.frame.volume :=
        integral_congr_ae (.of_forall fun t => (integral_const_mul _ _).symm)
    _ = ∫ p, f p ∂K.frame.cylinder.volume := by rw [K.frame.volume_cylinder, integral_prod _ h8]
    _ = ∫ p in j.source, f p ∂K.frame.cylinder.volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero h7).symm
    _ = ∫ p in j.source, g (j p) ∂K.frame.cylinder.volume :=
        setIntegral_congr_fun j.open_source.measurableSet fun p hp => (h6 p hp).symm
    _ = ∫ x in j '' j.source, g x ∂T.volume := (hj.setIntegral_image subset_rfl _).symm
    _ = ∫ x, g x ∂T.volume := by
        rw [j.image_source_eq_target]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        simp only [g, h0 x hx, zero_mul, Finset.sum_const_zero]

end FurtherProofs.InstantonKnot
