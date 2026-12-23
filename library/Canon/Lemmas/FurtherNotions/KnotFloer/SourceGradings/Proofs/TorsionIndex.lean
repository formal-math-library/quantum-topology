/-
Periodic domains at a generator with torsion.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfDegrees
import Canon.Lemmas.FloerAnalysis.SURG.DiagTriangle

/-!
# Periodic domains at a generator with torsion

If the index of every class of discs from a generator to itself is twice its multiplicity at the
basepoint, then the Euler measure of every periodic domain plus twice its point measure at the
generator is zero.  So the first Chern class of the structure of the generator vanishes on it.

## Main results

* `FurtherNotions.KnotFloer.eulerMeasure_add_pointMeasure_eq_zero`: the measures.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis Manifold3

noncomputable section

namespace FurtherNotions.KnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a c : Fin d → Circle → S} {w : S}

/-- **Periodic domains at a generator with torsion.** -/
theorem eulerMeasure_add_pointMeasure_eq_zero (hd : 0 < d) (hS : Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a w) (hc : IsAttachingFamily c w) (hac : IsTransversePair a c)
    {y : SymmetricProductSpace S d} (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (h : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) γ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ c) w γ n → μ = 2 * n) {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet a) (circleSet c) {w} P) :
    eulerMeasure (range ∘ a) (range ∘ c) P + 2 * pointMeasure (range ∘ a) (range ∘ c) P y = 0 := by
  let B : PointedDiagram :=
    { genus := d
      k := 1
      d := d
      d_add_one := rfl
      d_pos := hd
      Surface := S
      isOfType := hS
      lower := a
      upper := c
      w := fun _ => w
      lower_isSmoothEmbedding := ha.1
      upper_isSmoothEmbedding := hc.1
      lower_disjoint := ha.2.1
      upper_disjoint := hc.2.1
      transverse := fun i j s t e h0 => hac i j s t e (by simp [crossingSign, h0])
      w_injective := injective_of_subsingleton _
      w_notMem := fun _ h => h.elim ha.2.2.2 hc.2.2.2
      lower_component := fun _ hq => ⟨0, ha.2.2.1.subset_connectedComponentIn hq subset_rfl
        ha.2.2.2, fun _ _ => Subsingleton.elim _ _⟩
      upper_component := fun _ hq => ⟨0, hc.2.2.1.subset_connectedComponentIn hq subset_rfl
        hc.2.2.2, fun _ _ => Subsingleton.elim _ _⟩ }
  refine (FloerTheory.TorsionNonvanishing.isTorsionAt_iff (D := B) rfl ⟨y, hy⟩).1 ?_ P
    (by rwa [show range B.w = {w} from range_const])
  rintro _ ⟨γ, μ, n, hμ, hn, rfl⟩
  have := h γ μ (n 0) hμ (hn 0)
  simp [maslovDifference, this, B]

end FurtherNotions.KnotFloer

end
