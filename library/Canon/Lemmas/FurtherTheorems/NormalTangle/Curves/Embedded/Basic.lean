/-
Framed curves in the closed cube and their isotopies.
-/
import Canon.FurtherTheorems.NormalTangle.Curves
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Framed curves in the closed cube

A `1`-tangle of Baez and Dolan is a compact curve with boundary that is embedded in the closed cube
`[0, 1]^(k + 2)`, with its boundary in the bottom and the top, and it is framed by a trivialisation
of its normal bundle.

## Main definitions

* `FurtherTheorems.FramedCurves.IsCubeTangle f e`: `f` embeds a compact curve in this way, and `e` is
  the trivialisation.
* `FurtherTheorems.FramedCurves.IsCubeIsotopy F G`: a smooth family of these.
* `FurtherTheorems.FramedCurves.AreCubeIsotopic f e f' e'`: such a family leads from `(f, e)` to
  `(f', e')`.

## Main results

* `FurtherTheorems.FramedCurves.AreCubeIsotopic.trans`
-/

open Set Function
open scoped ContDiff Manifold RealInnerProductSpace

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
  {f f' f'' : W → EuclideanSpace ℝ (Fin (k + 2))}
  {e e' e'' : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- The map `f` embeds the compact curve `W` in the closed cube, with the boundary in the bottom and
the top, and the vectors `e` trivialise the normal bundle. -/
structure IsCubeTangle (f : W → EuclideanSpace ℝ (Fin (k + 2)))
    (e : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  contMDiff : ContMDiff (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) ∞ f
  injective : Injective f
  injective_mfderiv (w : W) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f w)
  mem_Icc (w : W) (i : Fin (k + 2)) : f w i ∈ Icc (0 : ℝ) 1
  height_eq (w : W) (hw : (𝓡∂ 1).IsBoundaryPoint w) : f w height = 0 ∨ f w height = 1
  continuous : Continuous e
  linearIndependent (w : W) : LinearIndependent ℝ (e w)
  inner_eq_zero (w : W) (v : TangentSpace (𝓡∂ 1) w) (j : Fin (k + 1)) :
    ⟪e w j, mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f w v⟫ = 0

/-- A smooth family of framed curves in the closed cube. -/
structure IsCubeIsotopy (F : ℝ × W → EuclideanSpace ℝ (Fin (k + 2)))
    (G : ℝ × W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) ∞ F
  continuous : Continuous G
  isCubeTangle (t : ℝ) : IsCubeTangle (fun w => F (t, w)) fun w => G (t, w)

/-- A smooth family of framed curves in the closed cube leads from `(f, e)` to `(f', e')`. -/
def AreCubeIsotopic (f : W → EuclideanSpace ℝ (Fin (k + 2)))
    (e : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)))
    (f' : W → EuclideanSpace ℝ (Fin (k + 2)))
    (e' : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) : Prop :=
  ∃ F G, IsCubeIsotopy F G ∧
    ∀ w, (F (0, w) = f w ∧ G (0, w) = e w) ∧ F (1, w) = f' w ∧ G (1, w) = e' w

theorem IsCubeTangle.areCubeIsotopic (h : IsCubeTangle f e) : AreCubeIsotopic f e f e :=
  ⟨fun p => f p.2, fun p => e p.2, ⟨h.contMDiff.comp contMDiff_snd,
    h.continuous.comp continuous_snd, fun _ => h⟩, fun _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩

theorem AreCubeIsotopic.isCubeTangle (h : AreCubeIsotopic f e f' e') : IsCubeTangle f' e' := by
  obtain ⟨F, G, hF, h⟩ := h
  simpa only [h] using hF.isCubeTangle 1

theorem AreCubeIsotopic.trans (h : AreCubeIsotopic f e f' e') (h' : AreCubeIsotopic f' e' f'' e'') :
    AreCubeIsotopic f e f'' e'' := by
  have hf := h.isCubeTangle
  obtain ⟨F, G, hF, h⟩ := h
  obtain ⟨F', G', hF', h'⟩ := h'
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (2 * t) := by fun_prop
  have hs' : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (2 * t - 1) := by fun_prop
  have key : ∀ t : ℝ, (∀ w, F' (Real.smoothTransition (2 * t - 1), w) = f' w ∧
      G' (Real.smoothTransition (2 * t - 1), w) = e' w) ∨
      ∀ w, F (Real.smoothTransition (2 * t), w) = f' w ∧
        G (Real.smoothTransition (2 * t), w) = e' w := fun t => by
    rcases le_total (2 * t - 1) 0 with ht | ht
    · exact .inl fun w => by rw [Real.smoothTransition.zero_of_nonpos ht]; exact (h' w).1
    · exact .inr fun w => by rw [Real.smoothTransition.one_of_one_le (by linarith)]; exact (h w).2
  refine ⟨fun p => F (Real.smoothTransition (2 * p.1), p.2) +
      (F' (Real.smoothTransition (2 * p.1 - 1), p.2) - f' p.2),
    fun p => G (Real.smoothTransition (2 * p.1), p.2) +
      (G' (Real.smoothTransition (2 * p.1 - 1), p.2) - e' p.2), ⟨?_, ?_, fun t => ?_⟩, fun w => ?_⟩
  · exact (hF.contMDiff.comp ((hs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).add
      ((hF'.contMDiff.comp ((hs'.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).sub
        (hf.contMDiff.comp contMDiff_snd))
  · exact (hF.continuous.comp ((hs.continuous.comp continuous_fst).prodMk continuous_snd)).add
      ((hF'.continuous.comp ((hs'.continuous.comp continuous_fst).prodMk continuous_snd)).sub
        (hf.continuous.comp continuous_snd))
  · rcases key t with ht | ht
    · simpa only [ht, sub_self, add_zero] using hF.isCubeTangle (Real.smoothTransition (2 * t))
    · simpa only [ht, add_sub_cancel] using hF'.isCubeTangle (Real.smoothTransition (2 * t - 1))
  · have h1 := Real.smoothTransition.zero_of_nonpos (x := 0 - 1) (by norm_num)
    have h2 := Real.smoothTransition.one_of_one_le (x := 2 * 1) (by norm_num)
    have h3 : (2 * 1 - 1 : ℝ) = 1 := by norm_num
    simp only [mul_zero, h1, h2, h3, Real.smoothTransition.zero, Real.smoothTransition.one, h, h',
      sub_self, add_zero, add_sub_cancel, and_self]

end FurtherTheorems.FramedCurves
