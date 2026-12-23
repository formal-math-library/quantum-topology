/-
The parity of closed curves in three-manifolds that are glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CrossGluingCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.CurveParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.SingleCrossing

/-!
# The parity of crossed curves

Two closed three-manifolds are cut along a surface each and glued crosswise, and so are closed
curves that cross the surfaces in the same straight lines.  A map to the circle on one of the two
manifolds, constant on the surface, gives one on the new manifold, with the same parity.

## Main results

* `FurtherProofs.InstantonKnot.IsCrossGluing.isOdd`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

variable {S N N' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) ∞ N'] [T2Space N'] [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]
  {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'}
  {oZ : Manifold.Orientation (𝓡 3) Z} {u : S × ℝ → N} {u' : S × ℝ → N'} {v v' : S × ℝ → Z}
  {Ψ : N ⊕ N' ≃ Z} {w : Set N} {w' : Set N'} {P : Set S} {n : ℕ}
  {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} {η : N' → ℂ} {z : ℂ}

/-- **The parity of a crossed curve** on a map to the circle that is constant on one side. -/
theorem IsCrossGluing.isOdd [Nonempty S] (X : IsCrossGluing o o' oZ u u' v v' Ψ)
    (hc : IsCircles w c) (hw : u ⁻¹' w = P ×ˢ univ) (hw' : u' ⁻¹' w' = P ×ˢ univ)
    (hη : IsCircleMap η) (hz : ∀ s, ∀ᶠ x in 𝓝 (s, (0 : ℝ)), η (u' x) = z) (h : IsOdd w' η) :
    IsOdd (Ψ '' (Sum.inl '' w ∪ Sum.inr '' w')) (Sum.elim (fun _ => z) η ∘ Ψ.symm) := by
  have hz1 : ‖z‖ = 1 := by
    rw [← (hz (Classical.arbitrary S)).self_of_nhds]
    exact hη.norm_eq_one _
  -- a value that is regular and not taken next to the surface
  obtain ⟨a, ha, haz, ht⟩ : ∃ a : ℂ, ‖a‖ = 1 ∧ a * z ≠ 1 ∧
      IsTransverseCurve (𝓡 3) (fun y => a * η y) w' := by
    obtain ⟨_, c', _, hc', -⟩ := h
    obtain ⟨α, hα, h1⟩ := hc'.exists_isTransverseCurve
      ((IsCircleMap.exp (f := fun _ => Real.pi - arg z) contMDiff_const).mul hη) one_pos
    refine ⟨exp ((-α : ℝ) * I) * exp ((Real.pi - arg z : ℝ) * I), by
      rw [norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, one_mul], fun h => ?_, by
      simpa only [mul_assoc, ofReal_neg] using h1⟩
    have h2 : exp (arg z * I) = z := by simpa [hz1] using norm_mul_exp_arg_mul_I z
    have h3 : exp ((Real.pi - α : ℝ) * I) =
        exp ((-α : ℝ) * I) * exp ((Real.pi - arg z : ℝ) * I) * exp (arg z * I) := by
      rw [← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    rw [h2, h] at h3
    have h4 := congrArg re h3
    rw [exp_ofReal_mul_I_re, Real.cos_pi_sub, one_re] at h4
    linarith [Real.cos_pos_of_mem_Ioo (x := α)
      ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.two_le_pi]⟩]
  obtain ⟨n', c', m, hc', hm, ho⟩ := h.of_sameClassOn (.const_mul ha univ η)
  have h1 : IsCircleMap fun y => a * η y :=
    IsCircleMap.mul (E := fun _ => a) ⟨contMDiff_const, fun _ => ha⟩ hη
  have h2 : IsTransverseCurve (𝓡 3) (fun _ => a * z) w :=
    ⟨n, c, hc.isEmbedding, hc.pairwise_disjoint, hc.eq_iUnion, fun k t =>
      ⟨hc.mfderiv_ne_zero k t, fun h => absurd h haz⟩⟩
  have h3 (s) : ∀ᶠ x in 𝓝 (s, (0 : ℝ)), a * z = a * η (u' x) := (hz s).mono fun x hx => by rw [hx]
  have h4 : IsCircleMap (Sum.elim (fun _ => a * z) (fun y => a * η y) ∘ Ψ.symm) :=
    (X.isCircleMap ⟨contMDiff_const, fun _ => by rw [norm_mul, ha, hz1, one_mul]⟩ h1 h3).1
  refine (isOdd_of_isTransverseCurve h4 (X.isTransverseCurve h3 h2 ht hw hw') ?_).of_sameClassOn
    ((SameClassOn.const_mul ha univ _).symm.congr (fun x _ => ?_) fun _ _ => rfl)
  · have h5 : Ψ '' (Sum.inl '' w ∪ Sum.inr '' w') ∩
        {x | (Sum.elim (fun _ => a * z) (fun y => a * η y) ∘ Ψ.symm) x = 1} =
        Ψ '' (Sum.inr '' (w' ∩ {y | a * η y = 1})) := by
      ext x
      obtain ⟨y | y, rfl⟩ := Ψ.surjective x <;> simp [haz]
    rw [h5, ncard_image_of_injective _ Ψ.injective, ncard_image_of_injective _ Sum.inr_injective]
    exact (hc'.odd_ncard_iff h1 ht hm).2 ho
  · change a * Sum.elim (fun _ => z) η (Ψ.symm x) = Sum.elim (fun _ => a * z) _ (Ψ.symm x)
    rcases Ψ.symm x <;> rfl

end FurtherProofs.InstantonKnot

end
