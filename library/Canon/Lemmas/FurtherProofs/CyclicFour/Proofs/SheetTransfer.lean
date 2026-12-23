/-
Counts in a piece of a four-manifold, sorted by sheets, read in a covering of an open set.
-/
import Canon.Lemmas.DiscEmbedding.Dual.SheetLift
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Transfer

/-!
# Sheet counts of a piece

Let `j : K → M` be a positive injective immersion of four-manifolds, and let a covering `E'` of
`K` lie, compatibly with the group, in a manifold `E` with a local diffeomorphism `P` to `M`.
Then the sheet numbers of surfaces in `K` are intersection numbers in `E`.

## Main results

* `FurtherProofs.CyclicFour.sheetNumber_piece`: the numbers.
* `FurtherProofs.CyclicFour.transverse_piece`: transversality.
-/

open Set Function Filter Topology Metric DiscEmbedding
open Manifold (intersectionSign intersectionNumber sumDeriv Transverse)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.CyclicFour

variable {M K : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] {j : K → M}
  {E E' G : Type*} [TopologicalSpace E] [ChartedSpace (EuclideanHalfSpace 4) E]
  [IsManifold (𝓡∂ 4) ∞ E] [Group G] [MulAction G E] [MulAction G E'] {P : E → M} {i : E' → E}
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {oK : Manifold.Orientation (𝓡∂ 4) K} {oM : Manifold.Orientation (𝓡∂ 4) M}
  {f : A → K} {g : B → K} {fl : A → E'} {gl : B → E'}

/-- Signs in the piece are signs in the covering. -/
theorem intersectionSign_piece_lift (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 j)
    (hjb : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j x)) (hji : Injective j)
    (hP : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 P) (hPb : ∀ e, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) P e))
    {f' : A → E} {g' : B → E} {a : A} {b : B}
    (hf : MDifferentiableAt IA (𝓡∂ 4) f a) (hg : MDifferentiableAt IB (𝓡∂ 4) g b)
    (hf' : MDifferentiableAt IA (𝓡∂ 4) f' a) (hg' : MDifferentiableAt IB (𝓡∂ 4) g' b)
    (hPf : P ∘ f' = j ∘ f) (hPg : P ∘ g' = j ∘ g) (he : f' a = g' b) :
    intersectionSign oA oB (oM.comap j hj hjb) f g a b =
      intersectionSign oA oB (oM.comap P hP hPb) f' g' a b := by
  rw [Manifold.intersectionSign_comap oM hj hjb hji hf hg,
    Manifold.intersectionSign_comap_of_eq oM hP hPb he hf' hg', hPf, hPg]

/-- **Sheet numbers in the piece** are intersection numbers with translates in the covering. -/
theorem sheetNumber_piece (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 j)
    (hjb : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j x)) (hji : Injective j)
    (hP : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 P) (hPb : ∀ e, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) P e))
    (hi : Injective i) (hiG : ∀ (x : G) e, i (x • e) = x • i e)
    (hf : ∀ a, MDifferentiableAt IA (𝓡∂ 4) f a) (hg : ∀ b, MDifferentiableAt IB (𝓡∂ 4) g b) {x : G}
    (hfl : ∀ a, MDifferentiableAt IA (𝓡∂ 4) (fun a => x⁻¹ • i (fl a)) a)
    (hgl : ∀ b, MDifferentiableAt IB (𝓡∂ 4) (fun b => i (gl b)) b)
    (hPf : ∀ a, P (x⁻¹ • i (fl a)) = j (f a)) (hPg : ∀ b, P (i (gl b)) = j (g b)) :
    sheetNumber oA oB (oM.comap j hj hjb) f g fl gl x =
      intersectionNumber oA oB (oM.comap P hP hPb) (fun a => x⁻¹ • i (fl a)) fun b => i (gl b) := by
  classical
  refine finsum_congr fun q => ?_
  have hiff : fl q.1 = x • gl q.2 ↔ x⁻¹ • i (fl q.1) = i (gl q.2) := by
    rw [← hi.eq_iff, hiG, inv_smul_eq_iff]
  by_cases h : fl q.1 = x • gl q.2
  · rw [if_pos h]
    exact intersectionSign_piece_lift hj hjb hji hP hPb (hf _) (hg _) (hfl _) (hgl _) (funext hPf)
      (funext hPg) (hiff.1 h)
  · rw [if_neg h]
    exact (Manifold.intersectionSign_of_ne (f := fun a => x⁻¹ • i (fl a)) (g := fun b => i (gl b))
      (mt hiff.2 h)).symm

omit [IsManifold (𝓡∂ 4) ∞ M] [IsManifold (𝓡∂ 4) ∞ K] [IsManifold (𝓡∂ 4) ∞ E]
  [FiniteDimensional ℝ EA] [IsManifold IA 1 A] [FiniteDimensional ℝ EB] [IsManifold IB 1 B] in
/-- **Transversality in the piece** is that of the translates in the covering. -/
theorem transverse_piece {σ : Type*} (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 j)
    (hjb : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j x))
    (hP : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 P) (hPb : ∀ e, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) P e))
    (hf : ∀ a, MDifferentiableAt IA (𝓡∂ 4) f a) (hg : ∀ b, MDifferentiableAt IB (𝓡∂ 4) g b)
    {f' : σ → A → E} {g' : B → E} (hfl : ∀ x a, MDifferentiableAt IA (𝓡∂ 4) (f' x) a)
    (hgl : ∀ b, MDifferentiableAt IB (𝓡∂ 4) g' b)
    (hPf : ∀ x a, P (f' x a) = j (f a)) (hPg : ∀ b, P (g' b) = j (g b))
    (hmeet : ∀ a b, f a = g b → ∃ x, f' x a = g' b)
    (h : ∀ x, Transverse IA IB (𝓡∂ 4) (f' x) g') : Transverse IA IB (𝓡∂ 4) f g := fun a b he => by
  obtain ⟨x, hx⟩ := hmeet a b he
  refine (surjective_sumDeriv_lift_iff hj hjb he (hf a) (hg b)).1 ?_
  rw [← show P ∘ f' x = j ∘ f from funext (hPf x), ← show P ∘ g' = j ∘ g from funext hPg]
  exact (surjective_sumDeriv_lift_iff hP hPb hx (hfl x a) (hgl b)).2 (h x a b hx)

end FurtherProofs.CyclicFour
