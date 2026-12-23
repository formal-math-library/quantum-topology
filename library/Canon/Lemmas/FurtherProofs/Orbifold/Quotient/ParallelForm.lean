/-
Parallel one-forms over quotients by an involution.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Involution

/-!
# Parallel one-forms over quotients

An orbifold is the quotient of a manifold with a parallel frame by an involution.  If the involution
keeps one of the fields of the frame, then this field is a parallel one-form over the orbifold.

## Main result

* `FurtherProofs.Orbifold.OrbifoldSpace.IsInvolution.exists_parallelForm`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **Parallel one-forms** over the quotient by an involution which keeps a parallel field. -/
theorem OrbifoldSpace.IsInvolution.exists_parallelForm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {s : Finset (Move I X)} {m : Move I X} (hs : IsInvolution s m) {n : ℕ}
    {T : MetricFrame I X n} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    {T' : InstantonKnot.MetricFrame I' M n} {j : OpenPartialHomeomorph M (Cover I X)}
    (hj : T'.IsIsometry T.cover j) (hjs : j.source = univ) (hjt : j.target = univ)
    (hT' : T'.IsParallel) {ι : M → M} (hι : MDifferentiable I' I' ι)
    (hm : ∀ x, move m (j x) = j (ι x)) {a : Fin n}
    (ha : ∀ x, mfderiv I' I' ι x (T'.frame a x) = T'.frame a (ι x)) :
    ∃ w : X → PiLp 2 fun _ : Fin n => ℝ, (MetricBundle.trivial T ℝ).forms.IsSmooth w ∧
      (MetricBundle.trivial T ℝ).forms.gradient w = 0 ∧ ∀ x, ‖w x‖ = 1 := by
  obtain ⟨w, hw, h0, h1, h2⟩ := hj.exists_parallelForm hjt hT' a
  obtain ⟨v, hv, rfl⟩ := MetricBundle.exists_isSmooth_of_dense
    (F := (MetricBundle.trivial T ℝ).forms) dense_regular hw fun y hy z hyz => by
    obtain rfl | rfl := hs.eq_or_eq_move hyz
    · rfl
    obtain ⟨x, rfl⟩ : ∃ x, j x = y := ⟨j.symm y, j.right_inv (hjt ▸ mem_univ y)⟩
    have hy' : j x ∈ (move m).source := hs.source_eq ▸ mem_univ _
    have h3 (x : M) : MDifferentiableAt I' I j x :=
      (hj.contMDiffOn.contMDiffAt (j.open_source.mem_nhds (hjs ▸ mem_univ x))).mdifferentiableAt
        (by simp)
    have h4 : MDifferentiableAt I I (move m) (j x) :=
      ((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hy')).mdifferentiableAt
        (by simp)
    have h5 : move m ∘ j = j ∘ ι := funext hm
    -- both sides are the image of the field
    have h6 : ∑ i, w (j x) i • T.cover.frame i (move m (j x)) =
        ∑ i, w (move m (j x)) i • T.cover.frame i (move m (j x)) := by
      have h7 : mfderiv I I (move m) (j x) (mfderiv I' I j x (T'.frame a x)) =
          ∑ i, w (j x) i • T.cover.frame i (move m (j x)) := by
        rw [h2 x (hjs ▸ mem_univ x), map_sum]
        refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans ?_
        exact congrArg (w (j x) i • ·) (T.mfderiv_frame i ⟨hy', .inl hy⟩)
      rw [← h7, ← mfderiv_comp_apply x h4 (h3 x), h5, mfderiv_comp_apply x (h3 (ι x)) (hι x), ha,
        h2 _ (hjs ▸ mem_univ _), hm]
    exact PiLp.ext fun i => congrFun (congrFun (T.cover.eq_of_sum_smul_frame_eq
      (A := fun _ i => w (j x) i) (B := fun _ i => w (move m (j x)) i) fun _ => h6) a) i
  refine ⟨v, hv, funext fun x => congrFun h0 (lift x), fun x => ?_⟩
  rw [← proj_lift (I := I) x]
  exact h1 (lift x)

end FurtherProofs.Orbifold
