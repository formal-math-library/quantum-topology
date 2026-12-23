/-
The orientations that positive tubes induce on the open solid torus.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftedKnot
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.OrientationToManifold
import Canon.Lemmas.Duality.Oriented.ReverseOrientation
import Canon.Lemmas.Knot.EuclideanTube
import Canon.Lemmas.Knot.PositiveTube
import Canon.Lemmas.Manifold.LocalCyclePush

/-!
# Positive tubes induce one orientation of the solid torus

Pull the orientation of `ℝ³` on chains back along two tubes of knots with positive frames, read
on `S¹ × ℂ`: the results are equal.

## Main results

* `Knot.HalfSolvable.pullbackOrientation_circleTubeMap_eq`.
-/

open AlgebraicTopology Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.HalfSolvable

/-- The orientation of `ℝ³` on chains. -/
def spaceOrientation : singularChain (EuclideanSpace ℝ (Fin 3)) 3 →
    EuclideanSpace ℝ (Fin 3) → Prop :=
  fun z x => Manifold.IsLocalCycleAt (Manifold.Orientation.euclidean 3) z x

/-- It is an orientation. -/
theorem isOrientation_spaceOrientation : IsOrientation spaceOrientation :=
  Manifold.isOrientation_isLocalCycleAt _ finrank_euclideanSpace_fin three_ne_zero fun _ =>
    BoundarylessManifold.isInteriorPoint

/-- **One orientation for all positive tubes.** -/
theorem pullbackOrientation_circleTubeMap_eq {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (A : Tube K) (B : Tube K') (hA : 0 < A.coreFrameDet 0) (hB : 0 < B.coreFrameDet 0) :
    pullbackOrientation A.circleTubeMap spaceOrientation =
      pullbackOrientation B.circleTubeMap spaceOrientation := by
  let V : TopologicalSpace.Opens (ℝ × ℂ) :=
    ⟨Ioo (-1 : ℝ) 1 ×ˢ univ, isOpen_Ioo.prod isOpen_univ⟩
  let q : C(V, Circle × ℂ) := ⟨fun x => (Circle.exp x.1.1, x.1.2), by fun_prop⟩
  have hq : Function.Injective q := by
    intro x y hxy
    have h1 : Circle.exp x.1.1 = Circle.exp y.1.1 := (congrArg Prod.fst hxy :)
    have h2 : x.1.2 = y.1.2 := (congrArg Prod.snd hxy :)
    have hx : x.1.1 ∈ Ioo (-1 : ℝ) 1 := x.2.1
    have hy : y.1.1 ∈ Ioo (-1 : ℝ) 1 := y.2.1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have h0 : m = 0 := by
      by_contra hm0
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have hab : |(m : ℝ) * (2 * Real.pi)| < 2 := by
        rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at hab
      nlinarith [Real.two_le_pi]
    subst h0
    exact Subtype.ext (Prod.ext (by simpa using hm) h2)
  let oN := (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex).restrictOpens V
  have hN : IsOrientation fun (z : singularChain V 3) x => Manifold.IsLocalCycleAt oN z x :=
    Manifold.isOrientation_isLocalCycleAt oN Manifold3.finrank_real_prod_complex three_ne_zero
      fun _ => BoundarylessManifold.isInteriorPoint
  let x₀ : V := ⟨(0, 0), by norm_num, mem_univ _⟩
  obtain ⟨N, hN0, z, -, hz⟩ := hN.exists_nhds x₀
  have hz₀ := hz x₀ (mem_of_mem_nhds hN0)
  -- every positive tube sees the same chain
  have key : ∀ {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube L), 0 < T.coreFrameDet 0 →
      pullbackOrientation T.circleTubeMap spaceOrientation (singularChainPush 3 q z) (q x₀) := by
    intro L T hT
    refine pullbackOrientation_of_push T.isOpenEmbedding_circleTubeMap.injective ?_
    rw [← singularChainPush_comp]
    let f : C(V, EuclideanSpace ℝ (Fin 3)) := T.circleTubeMap.comp q
    have hf : ∀ x, f x = T 0 x.1 := fun x => T.circleTubeMap_exp x.1.1 x.1.2
    have hsub : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (Subtype.val : V → ℝ × ℂ) x₀ :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have hT' : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) ((x₀ : V) : ℝ × ℂ) :=
      (T.contMDiff_self 0).mdifferentiableAt (by simp)
    refine hz₀.push Manifold3.finrank_real_prod_complex f BoundarylessManifold.isInteriorPoint
      BoundarylessManifold.isInteriorPoint ?_ ?_ fun y hy => hq (T.isOpenEmbedding_circleTubeMap.injective hy)
    · rw [show (f : V → EuclideanSpace ℝ (Fin 3)) = T 0 ∘ Subtype.val from funext hf]
      exact hT'.comp x₀ hsub
    · rw [show (f : V → EuclideanSpace ℝ (Fin 3)) = T 0 ∘ Subtype.val from funext hf]
      exact Manifold.Orientation.PreservesAt.comp
        (T.preservesOrientation_euclidean hT 0 _)
        (Manifold.Orientation.restrictOpens_preserves _ V x₀) hT' hsub
  have hOA := isOrientation_spaceOrientation.pullback
    A.isOpenEmbedding_circleTubeMap.isLocalHomeomorph
  have hOB := isOrientation_spaceOrientation.pullback
    B.isOpenEmbedding_circleTubeMap.isLocalHomeomorph
  have h1 := key A hA
  have h2 := key B hB
  rcases IsOrientation.eq_or_eq_reverse three_ne_zero hOA hOB with h | h
  · funext z x
    exact propext (h z x)
  · exact absurd ((h _ _).1 h1) (hOB.not_neg three_ne_zero h2)

end Knot.HalfSolvable
