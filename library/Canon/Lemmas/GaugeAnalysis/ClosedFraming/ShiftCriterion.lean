import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDistance
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Shift

/-!
# Which numbers are shifts

A shift of a perturbation lies below the eigenvalues of the extended Hessians at all critical
points, save the eigenvalue zero at the reducible ones. If there are finitely many classes of
irreducible critical points, there is one exactly when these are non-degenerate.

## Main statements

* `FarTopology.InstantonClosed.isShift_iff_forall_mem_criticalSet`.
* `FarTopology.InstantonClosed.exists_isShift_iff`.
-/

open InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- Gauge equivalent connections have the same eigenvalues of the extended Hessian. -/
theorem exists_eigenvector_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : Form M}
    (hA : IsConnection A) {μ : ℝ}
    (h : ∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π A u = μ • u) :
    ∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π (gaugeTransform e g A) u = μ • u := by
  obtain ⟨u, hu, hne, heq⟩ := h
  refine ⟨_, hu.gaugeConj hg, fun h0 => hne ?_, ?_⟩
  · have hg' : ∀ (x : M) (q : ℍ[ℝ]), star (g x) * q * g x = 0 → q = 0 := fun x q h => by
      have h' := congrArg (fun q => g x * q * star (g x)) h
      simpa [← mul_assoc, mul_star_of_mem_gaugeGroup hg, mul_assoc _ (g x) (star (g x))] using h'
    exact Prod.ext (funext fun x => hg' x _ (congrFun (congrArg Prod.fst h0) x))
      (funext fun a => funext fun x => hg' x _ (congrFun (congrFun (congrArg Prod.snd h0) a) x))
  · rw [hessian_gaugeTransform P π hg hA hu, heq]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;> simp

/-- **A shift is below the eigenvalues at all critical points.** If the reducible critical points
are the gauge images of the trivial connection, a positive number is a shift exactly when it is less
than `|μ|` for all eigenvalues `μ` of the extended Hessian at every critical point, except for the
eigenvalue zero at the reducible ones. -/
theorem isShift_iff_forall_mem_criticalSet (hred : HasOnlyTrivialReducible P π) {δ : ℝ} :
    IsShift P π δ ↔ 0 < δ ∧ ∀ A ∈ criticalSet P π, ∀ μ : ℝ, IsIrreducible e A ∨ μ ≠ 0 →
      (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π A u = μ • u) → δ < |μ| := by
  refine and_congr_right fun _ => ⟨fun h A hA μ hμ hu => ?_, fun h A μ hA hu => ?_⟩
  · by_cases hirr : IsIrreducible e A
    · exact h A μ (.inr ⟨hA, hirr⟩) hu
    · obtain ⟨g, hg, rfl⟩ := hred.2.2 A hA hirr
      have hu' := exists_eigenvector_gaugeTransform (star_mem_gaugeGroup hg) hA.1 hu
      rw [gaugeTransform_star_gaugeTransform hg] at hu'
      exact h 0 μ (.inl ⟨rfl, hμ.resolve_left hirr⟩) hu'
  · obtain ⟨rfl, hμ⟩ | ⟨hA, hirr⟩ := hA
    · exact h 0 hred.1 μ (.inr hμ) hu
    · exact h A hA μ (.inl hirr) hu

/-- There is a shift exactly when the irreducible critical points are non-degenerate, if there are
finitely many of them up to gauge. -/
theorem exists_isShift_iff [T2Space M] [PreconnectedSpace M]
    [Finite (IrreducibleCriticalClass P π)] :
    (∃ δ, IsShift P π δ) ↔ ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A := by
  refine ⟨fun ⟨δ, hδ⟩ A hA hirr u hu h0 => ?_, exists_isShift P π⟩
  by_cases hne : u = 0
  · subst hne
    refine ⟨rfl, funext fun a => funext fun x => ?_⟩
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact add_zero _
  · have h := hδ.2 A 0 (.inr ⟨hA, hirr⟩) ⟨u, hu, hne, h0.trans (zero_smul ℝ u).symm⟩
    rw [abs_zero] at h
    exact absurd h hδ.1.not_gt

end FarTopology.InstantonClosed
