/-
The hat complex at a tip as numbers of discs of multiplicity zero.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.EdgeQuasi
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Twisted

/-!
# Hat vanishing in the form the edges take

The edges are made quasi-isomorphisms by exactness of the matrix of the numbers of discs of
multiplicity zero at a tip.  These are the coefficients of the hat differential there.

## Main results

* `FloerTheory.TorsionNonvanishing.isExact_natCard_of_count`: the matrix as numbers of discs.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open Matrix
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {T : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **The hat matrix at a tip counts the discs of multiplicity zero there.** -/
theorem isExact_natCard_of_count (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    (hT : T ∈ offCurves (range ∘ α) (range ∘ β)) {G : Set (Gen α β)} [Fintype G]
    (hfin : ∀ x y : G, Finite (Disc α β J x.1 y.1)) (mT : ∀ x y : G, Disc α β J x.1 y.1 → ℤ)
    (hmT : ∀ x y t, IsClassMultiplicity (range ∘ α) (range ∘ β) T t.1.1 (mT x y t))
    (h : IsExact (Matrix.of fun y x : G => DiscLevels.count α β T J x.1 y.1 0)) :
    IsExact (Matrix.of fun y x : G => (Nat.card {t // mT x y t = 0} : ZMod 2)) := by
  have e : ∀ x y : G, DiscLevels.count α β T J x.1 y.1 0 =
      (Nat.card {t // mT x y t = 0} : ZMod 2) := fun x y => by
    have := hfin x y
    rw [DiscLevels.levelCount_eq_natCard hα hβ hαβ hT le_rfl Subtype.finite]
    refine congrArg (Nat.cast (R := ZMod 2)) (Nat.card_congr (Equiv.subtypeEquivRight fun t =>
      ⟨fun h' => (existsUnique_mult t.1.1 hT).unique (hmT x y t) h', fun h' => h' ▸ hmT x y t⟩))
  simpa only [e] using h

end FloerTheory.TorsionNonvanishing
