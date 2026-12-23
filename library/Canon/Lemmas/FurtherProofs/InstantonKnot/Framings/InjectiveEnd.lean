/-
The gap of an end without kernel.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGapExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.BoundedTerm

/-!
# The gap of an end without kernel

If `T - Q` has no kernel, then the operator `d/dt - T + Q` of an end has a gap around zero.

* `FurtherProofs.InstantonKnot.exists_isEndGap_of_injective`: the gap.
-/

open Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- A symmetric term of order zero keeps the operator solvable. -/
theorem IsBoundedTerm.solvableOperator_sub {Q : End ℝ S} (hc : HasSmoothCore hT)
    (hQ : IsBoundedTerm hT Q) (hs : Q.IsSymmetric) : SolvableOperator (T - Q) := by
  rw [sub_eq_add_neg]
  exact hQ.neg.solvableOperator_add hc fun u v => by
    simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hs u v]

/-- **The gap around zero** of the end `d/dt - T + Q` where `T - Q` has no kernel. -/
theorem exists_isEndGap_of_injective {Q : End ℝ S} (hc : HasSmoothCore hT) (hQ : IsBoundedTerm hT Q)
    (hs : Q.IsSymmetric) (hinj : Function.Injective (T - Q)) :
    ∃ μ > 0, IsEndGap toCompletion (-(toCompletion ∘ₗ T)) hQ.extension μ := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin⟩ :=
    exists_eigenBasis (hQ.solvableOperator_sub hc hs).toRegularOperator
  obtain ⟨μ, hμ, hgap⟩ := exists_gap (lam := lam) (fun k h0 => b.orthonormal.ne_zero k (by
    rw [← hb, show ev k = 0 from hinj (by rw [heig, h0, zero_smul, map_zero]),
      Completion.coe_zero])) hfin
  refine ⟨μ, hμ, ?_⟩
  have h := isEndGap_of_eigenbasis (i := toCompletion) (A := -(toCompletion ∘ₗ T)) (b := b)
    (e := ev) (lam := fun k => -lam k) (B₁ := hQ.extension) hb
    (fun k => by
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, ← hb,
        IsBoundedTerm.extension_coe]
      rw [neg_smul, ← Completion.coe_smul, ← heig, LinearMap.sub_apply, Completion.coe_sub]
      abel)
    (fun u w => by
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
        inner_neg_right, Completion.inner_coe, hT.isSymmetric u w])
    (hQ.inner_extension hs)
    (fun N => by
      obtain ⟨F, hF⟩ := hfin N
      exact ⟨F, fun k hk => by simpa using hF k hk⟩)
    hμ 0 fun k => by simpa using hgap k
  simpa using h

end FurtherProofs.InstantonKnot
