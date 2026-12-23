/-
Isolated instantons over a cylinder without a perturbation are constant in time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Limits
import Canon.Lemmas.FurtherProofs.SingularSigns.Closure

/-!
# Isolated solutions over a cylinder

An instanton over the cylinder over an orbifold can be moved in time.  Without a perturbation it is
isolated only if it is a constant path of flat connections, up to a gauge transformation.

## Main results

* `SingularInstanton.SobolevData.IsClosure.bijective`: operators which are bijective on sections.
* `FurtherProofs.Orbifold.SliceTerm.IsInstanton.exists_critical`: **isolated instantons**.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

/-- An operator between Banach spaces which is a bijection of the sections is bijective. -/
theorem SingularInstanton.SobolevData.IsClosure.bijective {S : SingularInstanton.SobolevData}
    {ε : ℝ} {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace E]
    {A : S.SquareSpace S.norm ε Y} {B : S.SquareSpace S.valueNorm ε Z} {i : E →L[ℝ] Y}
    {D : SingularInstanton.PairPath → SingularInstanton.PairPath} {L : E →L[ℝ] Z}
    (h : SingularInstanton.SobolevData.IsClosure A B i D L)
    (hD : BijOn (S.extend D ε) (S.domain D ε) (S.values ε)) : Function.Bijective L := by
  have h0 (x : E) : (A.equiv.symm (i x) : SingularInstanton.SectionClass) ∈ S.domain D ε :=
    h.domain_eq ▸ SingularInstanton.SobolevData.mem_unknowns_iff.2 ⟨x, A.is_symm _⟩
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · have h1 := h.extend_eq (A.is_symm (i x))
    have h2 := h.extend_eq (A.is_symm (i y))
    rw [hxy] at h1
    have h3 := hD.injOn (h0 x) (h0 y) (h1.symm.trans h2)
    exact h.injective (A.equiv.symm.injective (Subtype.ext h3))
  · obtain ⟨u, hu, h1⟩ := hD.surjOn (B.mem_space_iff.1 (B.is_symm z).mem)
    rw [h.domain_eq] at hu
    obtain ⟨x, hx⟩ := SingularInstanton.SobolevData.mem_unknowns_iff.1 hu
    have h2 := h.extend_eq hx
    rw [h1] at h2
    exact ⟨x, h2.eq (B.is_symm z)⟩

namespace FurtherProofs.Orbifold

open InstantonKnot (isInvertible_of_fst_comp_inr pathForm toForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {A : ℝ × N.Slice → FormSpace}

/-- **Isolated instantons** without a perturbation are constant paths, up to a gauge
transformation. -/
theorem SliceTerm.IsInstanton.exists_critical [ConnectedSpace N.Slice] (h0 : N.term = 0)
    (hN : N.term.IsRegular) (hA : N.term.IsInstanton A) (hb : ∃ K, ∀ p, ‖A p‖ ≤ K)
    (hD : Function.Bijective (N.bundle.cylinder.deformationOperator hA.isConnection hb)) :
    ∃ b, N.term.IsCritical b ∧ N.bundle.cylinder.IsGaugeEquivalent A (pathForm fun _ => b) := by
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  have hf : N.bundle.cylinder.theory.IsField A := ⟨hA.isConnection, hb⟩
  obtain ⟨s, s', hx⟩ := hA.exists_mem_withLimits hN
  obtain ⟨L, hL⟩ := Family.exists_isLinearization (P := N.family Unit) (z := ((), A))
    (N.bundle.cylinder.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const) hf
    hC
  have h1 (K) : N.perturbation.sliceDeriv hA.isConnection hb hC 0 K =
      N.bundle.cylinder.deformationOperator hA.isConnection hb K := by
    refine MetricBundle.jets_induction (P := fun K => N.perturbation.sliceDeriv hA.isConnection hb
      hC 0 K = N.bundle.cylinder.deformationOperator hA.isConnection hb K)
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun K v _ hK => ?_) K
    have h2 : N.perturbation.valueDeriv hA.isConnection hC
        (N.bundle.cylinder.imaginaryForms.jetValue K) = 0 := by
      refine Lp.ext ?_
      filter_upwards [Perturbation.toForm_valueDeriv (P := N.perturbation) hA.isConnection hC hK,
        Lp.coeFn_zero (InstantonKnot.ImaginaryForm 4) 2 N.frame.cylinder.volume] with p h3 h4
      rw [h4]
      refine toForm.injective (h3.trans ?_)
      have h5 : N.perturbation.deriv A (fun y => toForm (v y)) p = InstantonKnot.headForm 3 ℍ[ℝ]
        (N.term.deriv (InstantonKnot.timeSlice A p.1)
          (InstantonKnot.timeSlice (fun y => toForm (v y)) p.1) p.2) := one_smul ℝ _
      rw [h5, h0]
      exact (map_zero (InstantonKnot.headForm 3 ℍ[ℝ])).trans (map_zero toForm).symm
    rw [Perturbation.valueDeriv_jetValue] at h2
    simp [Perturbation.sliceDeriv, h2]
  have h2 : (N.bundle.cylinder.deformationOperator hA.isConnection hb).IsInvertible :=
    ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 hD.1) (LinearMap.range_eq_top.2 hD.2), rfl⟩
  obtain ⟨b, -, h3⟩ := SliceDatum.exists_constant (N := N) (l := ()) (C := fun _ _ => ())
    ⟨hf, funext fun p => (SliceDatum.equation_family_eq_zero_iff hA.isConnection () p).2 fun i =>
      hA.selfDualCurvature_add p.1 (mem_univ _) p.2 i, rfl⟩ hx
    ⟨L, hL, isInvertible_of_fst_comp_inr h2 fun K => (Family.linearization_apply_zero (fun _ => rfl)
      (N.perturbation.family_term ()).symm hA.isConnection hL hb hC K).trans (h1 K)⟩
  exact ⟨b.1, b.2, h3⟩

end FurtherProofs.Orbifold
