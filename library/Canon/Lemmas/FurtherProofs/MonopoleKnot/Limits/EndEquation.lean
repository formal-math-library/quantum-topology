/-
Solutions of the perturbed Seiberg-Witten equations far out on the ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.LocalLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.NeckTerm

/-!
# Families of equations far out on the ends

Far out on the ends the metrics of a family do not change and the perturbations are those of the
slices.  There the solutions are trajectories, whose energy does not change under gauge
transformations.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsAdapted.exists_equation_eq`: the equations far
  out on the ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.fieldInner_gradient_slice_gauge`: the energy of the
  slices of a gauge transform.
* `FurtherProofs.MonopoleKnot.SpincBundle.TendstoGauge.comp`: subsequences.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- Subsequences converge as well. -/
theorem TendstoGauge.comp {v : ℕ → M → PairSpace} {g : ℕ → M → ℂ} {v₀ : M → PairSpace}
    (h : S.TendstoGauge v g v₀) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    S.TendstoGauge (v ∘ ψ) (g ∘ ψ) v₀ where
  contMDiff n := h.contMDiff (ψ n)
  norm_eq_one n := h.norm_eq_one (ψ n)
  isSmooth := h.isSmooth
  convergesSmoothly m K hKs hK ε hε :=
    hψ.tendsto_atTop.eventually (h.convergesSmoothly m K hKs hK ε hε)

/-- **The energy of the slices is invariant**: the gradient at a slice and at its gauge transform
have the same norm. -/
theorem Neck.fieldInner_gradient_slice_gauge (N : S.Neck) {g : M → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1) {v : M → PairSpace}
    (hv : S.pairs.IsSmooth v) {t : ℝ} (ht : t ∈ N.times) :
    let q (v : M → PairSpace) := gradient N.datum.isLocalFrameOn N.datum.field
      N.datum.perturbation (N.slice v t)
    fieldInner N.datum.frame (q (gauge T g v)) (q (gauge T g v)) =
      fieldInner N.datum.frame (q v) (q v) := by
  have hk := N.mem_gaugeGroup hg h1 ht
  intro q
  simp only [q]
  rw [slice_gauge hg ht, gradient_gaugeField N.datum.isTame N.datum.field_ne_zero
    (SeibergWitten.contMDiff_direction N.datum.isLocalFrameOn N.datum.field
      N.datum.contMDiff_field N.datum.field_ne_zero) hk (isSmoothField_slice hv ht),
    fieldInner_turnField N.datum.field_ne_zero hk]

variable [BoundarylessManifold I M] [T2Space M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {κ : Type*} {Φ : κ → S.End} {τ : M → ℝ}

/-- **Far out on the ends** the equations of a family are those of the slices. -/
theorem Family.IsAdapted.exists_equation_eq {P : S.Family Λ} (hP : P.IsAdapted Φ)
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) : ∃ R > 0, ∀ k l v s y, S.pairs.IsSmooth v →
      R < s → let x := (Φ k).map ((Φ k).sign * s, y)
      S.theory.equation (P.metric l) v x + P.term l v x =
        S.equation v x + (Φ k).term 1 v x := by
  obtain ⟨R, hR⟩ := hP
  obtain ⟨R', hR'⟩ := P.isCompact_core.bddAbove_image h.contMDiff.continuous.continuousOn
  refine ⟨max (max R R') 1, lt_max_of_lt_right one_pos, fun k l v s y hv hs => ?_⟩
  have h1 : (Φ k).sign * ((Φ k).sign * s) = s := by rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
  have hs' : 0 < s := (lt_max_of_lt_right one_pos).trans hs
  have hp : ((Φ k).sign * s, y) ∈ (Φ k).map.source :=
    (Φ k).source_map ▸ ⟨((Φ k).mem_times _).2 (h1.symm ▸ hs'), trivial⟩
  have h2 : τ ((Φ k).map ((Φ k).sign * s, y)) = s := (h.apply_map k _ hp).trans h1
  have h3 : (Φ k).map ((Φ k).sign * s, y) ∉ P.core := fun hx =>
    ((hR' (mem_image_of_mem τ hx)).trans_lt
      ((le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hs))).ne h2
  have h4 : R < (Φ k).sign * ((Φ k).sign * s) :=
    h1.symm ▸ (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hs)
  intro x
  rw [hR k l v _ y h4, S.theory_equation_eq hv]
  filter_upwards [P.isCompact_core.isClosed.isOpen_compl.mem_nhds h3] with y hy
    using P.metric_eq_one l hy

end FurtherProofs.MonopoleKnot.SpincBundle
