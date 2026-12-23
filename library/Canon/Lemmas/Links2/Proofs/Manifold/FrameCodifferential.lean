/-
The codifferential of a one-form in an orthonormal frame.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.SmoothStar
import Canon.Lemmas.Links2.Analysis.ExtDerivVectorFields
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.Manifold.FrameHodge.Basic
import Canon.Lemmas.Manifold.HodgeStarFrame
import Canon.Published3.Manifold.Codifferential

/-!
# The codifferential in a frame

In a three-manifold with a frame the proofs write a one-form by its three components and use for its
codifferential the divergence of the components, with the opposite sign. For the metric and the
orientation in which the frame is orthonormal and positive this is the official codifferential
`Published3.codifferential`, which is `-⋆ d ⋆` here.

## Main result

* `Published2.Links.Manifold.codifferential_ofFrame`
-/

open Module Set
open _root_.Manifold hiding extDeriv hodgeStar
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : _root_.Manifold.Orientation (𝓡 3) M)

/-- **The codifferential in a frame.** If the frame is orthonormal and positive, then the
codifferential of the one-form with smooth components `b` is the function that the proofs use. -/
theorem codifferential_ofFrame (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {b : Fin 3 → M → ℝ} (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (b i)) (x : M) :
    Published3.codifferential g o (ofFrame he b) x ![] = FrameHodge.codifferential he b x := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  set a := ofFrame he b
  have h : ∀ n, n = 3 → (-1 : ℝ) ^ (n * 0 + 1) • _root_.Manifold.hodgeStar g o 0
      (_root_.Manifold.extDeriv (𝓡 3) (_root_.Manifold.hodgeStar g o (n - (0 + 1)) a)) =
      -_root_.Manifold.hodgeStar g o 0
        (_root_.Manifold.extDeriv (𝓡 3) (_root_.Manifold.hodgeStar g o 2 a)) := by
    rintro n rfl
    norm_num
  have hB : ∀ i, he.toBasisAt (mem_univ x) i = e i x := he.toBasisAt_coe (mem_univ x)
  have hs := hodgeStar_three_form_apply_orthonormal_basis g o h3 (he.toBasisAt (mem_univ x))
    (fun i j => by rw [hB, hB, hg]) (ho x)
    (_root_.Manifold.extDeriv (𝓡 3) (_root_.Manifold.hodgeStar g o 2 a))
  rw [hB, hB, hB, extDeriv_two_form_apply_frame he
    (Gauge.hasSmoothStar g o ℝ 1 2 a (isSmoothForm_ofFrame he hb))] at hs
  simp only [hodgeStar_one_form_apply_frame g o h3 he hg ho, a, ofFrame_apply_frame] at hs
  rw [Published3.codifferential, h _ h3]
  exact congrArg Neg.neg hs

end Published2.Links.Manifold
