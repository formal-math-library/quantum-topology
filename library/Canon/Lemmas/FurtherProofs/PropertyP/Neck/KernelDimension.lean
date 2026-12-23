/-
The dimension of the kernel of the operator on the slices for the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.MovedCrossing
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Profile

/-!
# The dimension of the kernel on the neck of genus two

On the neck of genus two the second derivatives of the functions of the two families of loops have
rank at most one on the kernel of the operator on the slices, and both vanish only at zero.  So this
kernel has dimension two, in every frame.

## Main result

* `FurtherProofs.PropertyP.IsFramedNeck.finrank_ker_sliceOperator`
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold MeasureTheory Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)

/-- A linear map has rank at most one if some combination of any two vectors is in its kernel. -/
private theorem finrank_range_le_one {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] {φ : V →ₗ[ℝ] W}
    (h : ∀ a b, ∃ r s : ℝ, (r ≠ 0 ∨ s ≠ 0) ∧ φ (r • a + s • b) = 0) :
    finrank ℝ φ.range ≤ 1 := by
  by_contra! h1
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h1
  obtain ⟨a, ha⟩ := (v 0).2
  obtain ⟨b, hb⟩ := (v 1).2
  obtain ⟨r, s, hrs, h2⟩ := h a b
  have h3 := Fintype.linearIndependent_iff.1 hv ![r, s]
    (Subtype.ext (by simpa [← ha, ← hb] using h2))
  exact hrs.elim (· (h3 0)) (· (h3 1))

/-- The kernel of an operator has dimension two if two perturbations of rank one make it
injective. -/
private theorem finrank_ker_eq_two {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗} {K : Fin 2 → 𝓗 →L[ℝ] 𝓗}
    (hT : 2 ≤ finrank ℝ T.ker) (h0 : Function.Injective (perturbed j T (∑ k, (1 : ℝ) • K k)))
    (h : ∀ k a b, T a = 0 → T b = 0 → ∃ r s : ℝ, (r ≠ 0 ∨ s ≠ 0) ∧ K k (j (r • a + s • b)) = 0) :
    finrank ℝ T.ker = 2 := by
  have := finite_of_finrank_pos (two_pos.trans_le hT)
  let φ : Fin 2 → T.ker →ₗ[ℝ] 𝓗 := fun k => (K k ∘L j).toLinearMap ∘ₗ T.ker.subtype
  have h1 : Function.Injective ((φ 0).rangeRestrict.prod (φ 1).rangeRestrict) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
      have h3 : T v = 0 := v.2
      have h4 : K 0 (j v) = 0 := congrArg Subtype.val h1
      have h5 : K 1 (j v) = 0 := congrArg Subtype.val h2
      exact Subtype.ext (h0 (by simp [perturbed_apply, h3, h4, h5]))
  refine le_antisymm ((LinearMap.finrank_le_finrank_of_injective h1).trans ?_) hT
  rw [finrank_prod]
  have h2 : ∀ k, finrank ℝ (φ k).range ≤ 1 := fun k =>
    finrank_range_le_one fun a b => h k a b a.2 b.2
  linarith [h2 0, h2 1]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}

/-- **The dimension of the kernel** of the operator on the slices for the neck of genus two. -/
theorem IsFramedNeck.finrank_ker_sliceOperator
    (hN : IsFramedNeck (𝓡 3) e.toFun pairTwist d d' up low) (ht : IsTwist f.toFun pairTwist) :
    finrank ℝ (sliceOperator ht f.isFrame).ker = 2 := by
  obtain ⟨κ, hκ, hκ', -⟩ := exists_isLoopProfile
  exact finrank_ker_eq_two (hN.two_le_finrank_ker_sliceOperator_of_isTwist ht)
    (hN.injective_movedOperator (hκ := hκ) hκ' (fun _ => one_ne_zero) fun _ => by simp)
    fun k _ _ => hN.exists_movedOperator_eq_zero k

end FurtherProofs.PropertyP
