/-
The knot's diagram of a winding frame without periodic domains at the points beside its basepoints.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingPeriodic

/-!
# Admissibility beside the basepoints

When the diagram of the lower circles and the cores has no periodic domain at `w`, as on a
rational homology sphere, it has none at the far points beside either basepoint and is admissible
there, and the diagrams of a winding family are those of either basepoint.

## Main results

* `FloerTheory.InfinityLarge.isAdmissibleDiagram_far`: the far points.
* `FloerTheory.InfinityLarge.periodic_null_wPoint`: from `z` to `w` on the winding diagram.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame

noncomputable section

namespace FloerTheory.InfinityLarge

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A periodic domain less a constant is a periodic domain where it takes that constant. -/
theorem isPeriodicDomain_sub_const {a b : Set S} {Z : Set S} {f : S → ℤ}
    (hf : IsPeriodicDomain univ a b Z f) {p : S} :
    IsPeriodicDomain univ a b {p} fun q => f q - f p := by
  refine ⟨fun x hx y hy => by simp only [hf.1 x hx y hy], ?_, fun x hx e he q hq => ?_⟩
  · rintro _ rfl
    exact sub_self _
  · simp only [mul_sub, Finset.sum_sub_distrib, hf.2.2 x hx e he q hq, zero_sub, neg_eq_zero,
      ← Finset.sum_mul]
    rw [show (∑ j : ZMod 4, (-1 : ℤ) ^ j.val) = 0 by decide, zero_mul]

omit [RiemannSurface S] [Nonempty S] in
/-- **The knot's diagram is admissible at both far points** when it has no periodic domain. -/
theorem isAdmissibleDiagram_far
    (hnullK : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core)
      (range fun _ : Fin 1 => F.wPoint) f →
        ∀ q ∉ circleSet F.lower ∪ circleSet F.core, f q = 0) :
    IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, -(3 / 4))} ∧
      IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 / 4)} := by
  have key : ∀ {s : ℝ}, |s| < 1 → s ≠ 0 → ∀ φ : S → ℤ,
      IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core) {F.band F.μ (F.s₀, s)} φ →
      ∀ y ∉ circleSet F.lower ∪ circleSet F.core, φ y = 0 := by
    intro s hs hs0 φ hφ y hy
    have h := hnullK _ ((range_const (ι := Fin 1)) ▸ isPeriodicDomain_sub_const hφ (p := F.wPoint))
    have h₁ := h _ (fun e => e.elim (F.notMem_lower hs) (F.notMem_core hs hs0))
    have h₂ := h y hy
    simp only [hφ.2.1 _ rfl] at h₁
    omega
  exact ⟨fun φ hφ _ y hy => key (by norm_num) (by norm_num) φ hφ y hy.2,
    fun φ hφ _ y hy => key (by norm_num) (by norm_num) φ hφ y hy.2⟩

/-- A winding diagram without periodic domains at `z` has none at `w`. -/
theorem periodic_null_wPoint {a b : ℕ}
    (hnull : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.winding a b))
      (range (F.tripleZ a b).w) f →
        ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0)
    {f : S → ℤ} (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.winding a b))
      (range (F.tripleW a b).w) f) :
    ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0 := fun q hq => by
  have h := hnull _ ((range_const (ι := Fin 1)) ▸ isPeriodicDomain_sub_const hf (p := F.zPoint))
  have hw : F.wPoint ∉ circleSet F.lower ∪ circleSet (F.winding a b) := fun e =>
    e.elim (F.notMem_lower (by norm_num)) (F.notMem_winding a b (by norm_num))
  have h₁ := h _ hw
  have h₂ := h q hq
  have h₃ : f F.wPoint = 0 := hf.2.1 _ ⟨(⟨0, one_pos⟩ : Fin 1), rfl⟩
  simp only [h₃] at h₁
  omega

end FloerTheory.InfinityLarge

end
