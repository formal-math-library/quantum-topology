/-
Surfaces in the slices of a part of a cylinder as closed fields on the whole manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SymmetricTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bivector

/-!
# Surfaces in the slices of a cylinder

A closed antisymmetric field `β` on a manifold is dual to a surface.  On the slices of a cylinder,
with a weight on the times, it is a closed field on the cylinder, and it is extended by zero to each
manifold which contains this part of the cylinder.

## Main definition

* `FurtherProofs.InstantonKnot.slabBivector ρ β`: the field `β` on the slices, with the weight
  `ρ`.

## Main results

* `FurtherProofs.InstantonKnot.IsClosedBivector.indicator`: closed fields are extended by zero.
* `FurtherProofs.InstantonKnot.IsClosedBivector.exists_slab`: the mean of the integrals over the
  slices is the integral of the product with a closed field.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

section

variable {N : Type*} {n : ℕ} (ρ : ℝ → ℝ)
  (β : N → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ)

/-- The field `β` on the slices of a cylinder, with the weight `ρ`. -/
def slabBivector (p : ℝ × N) : PiLp 2 fun _ : Fin (n + 1) => PiLp 2 fun _ : Fin (n + 1) => ℝ :=
  mapForm (n + 1) (headForm n ℝ) (headForm n _ (ρ p.1 • β p.2))

/-- The products with the field on the cylinder. -/
theorem sum_slabBivector (p : ℝ × N) (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ i, ∑ k, slabBivector ρ β p i k * c i k = ρ p.1 * ∑ i, ∑ k, β p.2 i k * c i.succ k.succ := by
  simp [slabBivector, headForm_apply, Fin.sum_univ_succ, Finset.mul_sum, mul_assoc]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {n : ℕ}

private theorem divergence_congr {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {a b : M → PiLp 2 fun _ : Fin n => V} {x : M} (h : a =ᶠ[𝓝 x] b) :
    F.divergence a x = F.divergence b x :=
  Finset.sum_congr rfl fun i _ =>
    congrArg (fun v => v i) (MetricBundle.deriv_congr_of_eventuallyEq h i)

/-- **Closed fields with compact support** in the source of an identification are extended by
zero. -/
theorem IsClosedBivector.indicator [T2Space M] {T : MetricFrame I M n} {T' : MetricFrame J N n}
    {j : OpenPartialHomeomorph N M} (h : T'.IsIdentification T j)
    {β : N → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ} (hβ : IsClosedBivector T' β)
    (hβj : tsupport β ⊆ j.source) :
    IsClosedBivector T (j.target.indicator (β ∘ j.symm)) ∧
      tsupport (j.target.indicator (β ∘ j.symm)) ⊆ j '' tsupport β := by
  have h1 := (h.trivial (V := ℝ)).forms
  obtain ⟨h2, h3⟩ := h1.forms.isSmooth_indicator hβ.isSmooth hβ.hasCompactSupport.isCompact hβj
    fun x hx => image_eq_zero_of_notMem_tsupport hx
  have h4 : IsCompact (j '' tsupport β) :=
    hβ.hasCompactSupport.isCompact.image_of_continuousOn (j.continuousOn.mono hβj)
  have h5 : tsupport (j.target.indicator (β ∘ j.symm)) ⊆ j '' tsupport β :=
    closure_minimal (fun x hx => by_contra fun h => hx (h3 x h)) h4.isClosed
  refine ⟨⟨h2, h4.of_isClosed_subset (isClosed_tsupport _) h5, fun x i k => ?_, fun x => ?_⟩, h5⟩
  · by_cases hx : x ∈ j.target
    · simp only [indicator_of_mem hx]
      exact hβ.swap _ i k
    · simp [indicator_of_notMem hx]
  · by_cases hx : x ∈ j.target
    · have h6 := h1.divergence_comp (j.map_target hx) (h2.isDiffAt _)
      rw [j.right_inv hx] at h6
      refine h6.symm.trans ((divergence_congr ?_).trans (hβ.divergence_eq_zero (j.symm x)))
      filter_upwards [j.open_source.mem_nhds (j.map_target hx)] with y hy
      rw [Function.comp_apply, indicator_of_mem (j.map_source hy), Function.comp_apply,
        j.left_inv hy]
    · have h6 := MetricBundle.gradient_eq_zero_of_notMem_tsupport
        (F := (MetricBundle.trivial T ℝ).forms.forms) fun h => hx ((image_subset_iff.2 fun y hy =>
          j.map_source (hβj hy)) (h5 h))
      exact Finset.sum_eq_zero fun i _ => congrArg (fun v => v i i) h6

variable [J.Boundaryless]

/-- **A closed field on the slices** is one on the cylinder. -/
theorem IsClosedBivector.slab {T' : MetricFrame J N n} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ' : HasCompactSupport ρ) {β : N → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
    (hβ : IsClosedBivector T' β) : IsClosedBivector T'.cylinder (slabBivector ρ β) ∧
      tsupport (slabBivector ρ β) ⊆ tsupport ρ ×ˢ univ := by
  have h1 := (MetricBundle.trivial T' ℝ).forms.isParallel_headForm.isSmooth
    (hβ.isSmooth.comp_snd.smul (hρ.contMDiff.comp contMDiff_fst))
  have h2 := (MetricBundle.trivial T' ℝ).isParallel_headForm.forms.isSmooth h1
  have h3 : tsupport (slabBivector ρ β) ⊆ tsupport ρ ×ˢ tsupport β := by
    refine closure_minimal (fun p hp => ?_) ((isClosed_tsupport ρ).prod (isClosed_tsupport β))
    exact ⟨subset_tsupport ρ fun h => hp (by simp [slabBivector, h]),
      subset_tsupport β fun h => hp (by simp [slabBivector, h])⟩
  refine ⟨⟨?_, (hρ'.isCompact.prod hβ.hasCompactSupport.isCompact).of_isClosed_subset
    (isClosed_tsupport _) h3, fun p i k => ?_, fun p => ?_⟩,
      h3.trans (prod_mono_right (subset_univ _))⟩
  · rwa [MetricBundle.cylinder_trivial] at h2
  · cases i using Fin.cases <;> cases k using Fin.cases
    case succ.succ i k => simp [slabBivector, headForm_apply, hβ.swap p.2 i k]
    all_goals simp [slabBivector, headForm_apply]
  · have h4 := (MetricBundle.trivial T' ℝ).isParallel_headForm.divergence (h1.isDiffAt p)
    rw [MetricBundle.divergence_cylinder (h1.isDiffAt p), MetricBundle.cylinder_trivial] at h4
    have h5 : (MetricBundle.trivial T' ℝ).forms.divergence (fun y => ρ p.1 • β y) p.2 = 0 := by
      have h6 := hβ.divergence_eq_zero p.2
      simp only [MetricBundle.divergence] at h6 ⊢
      simp only [MetricBundle.deriv_const_smul (hβ.isSmooth.isDiffAt p.2), PiLp.smul_apply,
        ← Finset.smul_sum, h6, smul_zero]
    have h6 := (congrArg₂ (· + ·) (deriv_const p.1 (0 : PiLp 2 fun _ : Fin n => ℝ)) h5).trans
      (add_zero _)
    exact h4.trans ((congrArg _ h6).trans (map_zero _))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [BoundarylessManifold I M] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [SigmaCompactSpace N]

/-- **The surfaces in the slices** of a part of a cylinder, in the mean over the times, as a closed
field. -/
theorem IsClosedBivector.exists_slab {T : MetricFrame I M (n + 1)} {T' : MetricFrame J N n}
    {j : OpenPartialHomeomorph (ℝ × N) M} (h : T'.cylinder.IsIdentification T j) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ' : HasCompactSupport ρ) (hρj : tsupport ρ ×ˢ univ ⊆ j.source)
    {β : N → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ} (hβ : IsClosedBivector T' β) :
    ∃ β', IsClosedBivector T β' ∧ tsupport β' ⊆ j '' tsupport ρ ×ˢ univ ∧
      ∀ c, (MetricBundle.trivial T ℝ).forms.forms.IsSmooth c →
        ∫ x, ∑ i, ∑ k, β' x i k * c x i k ∂T.volume =
          ∫ t, ρ t * ∫ y, ∑ i, ∑ k, β y i k * c (j (t, y)) i.succ k.succ ∂T'.volume := by
  obtain ⟨h1, h2⟩ := hβ.slab hρ hρ'
  obtain ⟨h3, h4⟩ := h1.indicator h (h2.trans hρj)
  refine ⟨_, h3, h4.trans (image_mono h2), fun c hc => ?_⟩
  refine (h.integral_eq (h3.integrable hc) fun x hx => ?_).trans ?_
  · simp [indicator_of_notMem hx]
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    beta_reduce
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [← sum_slabBivector ρ β (t, y) fun i k => c (j (t, y)) i k]
    by_cases hp : (t, y) ∈ j.source
    · rw [indicator_of_mem hp, Function.comp_apply, indicator_of_mem (j.map_source hp),
        Function.comp_apply, j.left_inv hp]
    · have h5 : slabBivector ρ β (t, y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hp (hρj (h2 h))
      simp [indicator_of_notMem hp, h5]

end FurtherProofs.InstantonKnot
