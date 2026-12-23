/-
The counts of discs and their regularity do not depend on the order of the circles.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Reorder
import Canon.Lemmas.FloerAnalysis.CONT.StructureFamily

/-!
# Circles in another order

The torus of a family of circles does not depend on their order, and neither do the classes of
discs, their indices and multiplicities.  Hence the counts of discs are the same.

## Main result

* `FurtherProofs.FloerNaturality.levelCount_of_perm`: the counts.
-/

open scoped Manifold ContDiff ENNReal
open Set Function Metric HeegaardFloer FloerAnalysis FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Sums over the classes of discs depend on the tori alone. -/
theorem finsum_whitneyClass_congr {X R : Type*} [TopologicalSpace X] [AddCommMonoid R]
    {T T' U U' : Set X} (hT : T' = T) (hU : U' = U) {x y : X} {f : WhitneyClass T U x y → R}
    {f' : WhitneyClass T' U' x y → R}
    (h : ∀ u hu hu', f' (Quot.mk _ ⟨u, hu'⟩) = f (Quot.mk _ ⟨u, hu⟩)) :
    ∑ᶠ φ, f' φ = ∑ᶠ φ, f φ := by
  subst hT hU
  refine finsum_congr fun φ => ?_
  induction φ using Quot.ind with
  | mk u => exact h u.1 u.2 u.2

/-- So do the discs of the class of a disc. -/
theorem unparametrizedModuli_congr {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (J : EndomorphismPath 𝓘(ℝ, E) X)
    {T T' U U' : Set X} (hT : T' = T) (hU : U' = U) {x y : X}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk T U x y u)
    (hu' : IsWhitneyDisk T' U' x y u) :
    unparametrizedModuli 𝓘(ℝ, E) J T' U' x y (Quot.mk _ ⟨u, hu'⟩) =
      unparametrizedModuli 𝓘(ℝ, E) J T U x y (Quot.mk _ ⟨u, hu⟩) := by
  subst hT hU
  rfl

/-- Regularity of a disc depends on the tori alone. -/
theorem isRegularDisc_congr {X : Type*} [TopologicalSpace X] {d : ℕ} [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T T' U U' : Set X} {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hT : T' = T) (hU : U' = U)
    (h : TR.IsRegularDisc p J T' U' x y u) : TR.IsRegularDisc p J T U x y u := by
  subst hT hU
  exact h

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b a' b' : Fin d → Set S} {π ρ : Equiv.Perm (Fin d)}
  (ha : ∀ k, a' k = a (π k)) (hb : ∀ k, b' k = b (ρ k))

include ha hb

/-- **The counts do not depend on the order of the circles.** -/
theorem levelCount_of_perm (z : S)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x y : SymmetricProductSpace S d) (n : ℤ) :
    levelCount SymmetricProductSpace.mk a' b' z J x y n =
      levelCount SymmetricProductSpace.mk a b z J x y n := by
  have ha' : ∀ k, a k = a' (π.symm k) := fun k => by rw [ha, π.apply_symm_apply]
  have hb' : ∀ k, b k = b' (ρ.symm k) := fun k => by rw [hb, ρ.apply_symm_apply]
  have hT : torus a' = torus a := torus_eq_of_perm ha
  have hU : torus b' = torus b := torus_eq_of_perm hb
  unfold levelCount
  split_ifs with hn
  · rfl
  refine finsum_whitneyClass_congr hT hU fun u hu hu' => ?_
  have hμ : ∀ μ, IsMaslovIndex a' b' (Quot.mk _ ⟨u, hu'⟩) μ ↔
      IsMaslovIndex a b (Quot.mk _ ⟨u, hu⟩) μ := fun μ =>
    ⟨isMaslovIndex_of_perm ha' hb' hu' hu, isMaslovIndex_of_perm ha hb hu hu'⟩
  have hm : ∀ k, IsClassMultiplicity a' b' z (Quot.mk _ ⟨u, hu'⟩) k ↔
      IsClassMultiplicity a b z (Quot.mk _ ⟨u, hu⟩) k := fun k =>
    ⟨isClassMultiplicity_of_perm ha' hb' hu' hu, isClassMultiplicity_of_perm ha hb hu hu'⟩
  have hc := unparametrizedModuli_congr J hT hU hu hu'
  have hiff := and_congr (hμ 1) (and_congr
    (forall_congr' fun μ => imp_congr (hμ μ) (Iff.rfl (a := μ = 1)))
    (forall_congr' fun k => iff_congr (hm k) (Iff.rfl (a := k = n))))
  split_ifs with h1 h2 h2
  · exact congrArg (fun O : Set (Set _) => (O.ncard : ZMod 2)) hc
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

end FurtherProofs.FloerNaturality
