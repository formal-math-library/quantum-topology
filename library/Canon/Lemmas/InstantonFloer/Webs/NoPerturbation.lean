/-
The perturbation with no terms on a marked bifold.
-/
import Canon.InstantonFloer.Webs.HolonomyPerturbation
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# The perturbation with no terms

Its gradient vanishes, so that the perturbed equations are the flatness and anti-self-duality
equations.
-/

noncomputable section

namespace InstantonWeb

open scoped Manifold ContDiff
open Set

namespace FlatModel

/-- A perturbation with no terms has gradient zero, on every marked bundle. -/
theorem gradient_nil_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} (g : BifoldMetric A)
    {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A) :
    Perturbation.gradient ([] : Perturbation A U w) g L B = 0 := by
  have h0 : Perturbation.IsGradient ([] : Perturbation A U w) g L B 0 := by
    refine ⟨⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => ?_, ?_⟩, ?_⟩
    · show star (0 : End3) = -0
      rw [star_zero_end, neg_zero]
    · intro i j V ψ _ r _ _ μ
      simp [smul_zero_end]
    · intro i K _ _ _ b _ _
      have e : ∀ x, Perturbation.innerDensity g i (0 : FrameOneForm A) b x = 0 :=
        fun x => by simp [Perturbation.innerDensity, innerEnd]
      simpa [e, Perturbation.eval] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  unfold Perturbation.gradient
  split_ifs with h
  · exact (h.choose_spec.2 0 h0).symm
  · rfl

end FlatModel

end InstantonWeb

end
