/-
Two-forms in identified frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarriedMatrix
import Canon.Lemmas.FurtherProofs.SingularCobordism.FormOver

/-!
# Two-forms in identified frames

The pull-back of a two-form along a map to a manifold is the same in identified frames.  If this
manifold is a cylinder, then the time may be moved by a constant.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsFormOver.of_isIdentification`
* `FurtherProofs.Orbifold.MetricFrame.IsFormOver.translate`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M] {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4}
  {w : X → PiLp 2 fun _ : Fin 3 => ℝ} {O : Set X}

/-- **Two-forms in identified frames.** -/
theorem IsFormOver.of_isIdentification {S : InstantonKnot.MetricFrame J M 4}
    {B : M → Matrix (Fin 4) (Fin 4) ℝ} {r : X → M} {r' : X' → M} {j : OpenPartialHomeomorph X' X}
    (h : T.IsFormOver S B r w O)
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I J (r ∘ proj) y)
    (hj : T'.IsIdentification T j) (hjr : ∀ x ∈ j.source, r (j x) = r' x) :
    T'.IsFormOver S B r' (w ∘ j) (j.source ∩ j ⁻¹' O) := fun y hy hO => by
  obtain ⟨z, hz, hzy, h1⟩ := hj.exists_derivMatrix_eq S hr hjr hy hO.1
  have h2 := h z hz (hzy ▸ hO.2)
  rw [hzy, hjr _ hO.1, ← h1] at h2
  exact h2

/-- **Translations of the time** on a cylinder. -/
theorem IsFormOver.translate {S : InstantonKnot.MetricFrame J M 3}
    {B B' : ℝ × M → Matrix (Fin 4) (Fin 4) ℝ} {r : X → ℝ × M}
    (h : T.IsFormOver S.cylinder B r w O)
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I (𝓘(ℝ, ℝ).prod J) (r ∘ proj) y)
    {c : ℝ} (hB : ∀ x ∈ O, B' ((r x).1 + c, (r x).2) = B (r x)) :
    T.IsFormOver S.cylinder B' (fun x => ((r x).1 + c, (r x).2)) w O := fun y hy hO => by
  have h1 := S.isIdentification_translate c
  have h2 : S.cylinder.derivMatrix S.cylinder (InstantonKnot.translate M c) (r (proj y)) = 1 :=
    S.cylinder.eq_of_sum_smul_frame_eq (x := InstantonKnot.translate M c (r (proj y))) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ _ _ i).symm.trans
        ((h1.mfderiv_frame i _ trivial).trans (by simp [Matrix.one_apply]))
  have h3 := (h1.contMDiffOn.contMDiffAt (x := r (proj y)) Filter.univ_mem).mdifferentiableAt
    (by simp)
  have h4 := InstantonKnot.MetricFrame.derivMatrix_comp (T := S.cylinder) (T' := S.cylinder)
    (T'' := T.cover) (f := r ∘ proj) (x := y) h3 (hr y hy)
  have h5 := h y hy hO
  rw [← hB _ hO] at h5
  have h6 : T.cover.derivMatrix S.cylinder ((fun x => ((r x).1 + c, (r x).2)) ∘ proj) y =
      T.cover.derivMatrix S.cylinder (r ∘ proj) y := h4.trans ((congrArg _ h2).trans (mul_one _))
  rw [h6]
  exact h5

end FurtherProofs.Orbifold.MetricFrame
