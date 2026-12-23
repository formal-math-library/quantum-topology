/-
The surgery formulas from the cones with consecutive labels in one diagram.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeLabels
import Canon.Lemmas.KnotFloer.SurgeryFormula.SpinSplit
import Mathlib.Data.ZMod.Basic

/-!
# Assembly of the total and the classwise groups

Once the generators of each `Spin^c` class of one admissible diagram of the surgery give the cone
with consecutive labels of that class, the whole cone gives the total group.

## Main results

* `KnotFloer.SurgeryFormula.integerSurgery_of_pieces`: for a step `n ≠ 0`.
* `KnotFloer.SurgeryFormula.rationalSurgery_of_pieces`: for the labels `⌊(i + p k) / q⌋`.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum Polynomial

namespace KnotFloer.SurgeryFormula

open HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {G : Type} (C : KnotComplex G) (hC : HasFlipEquivalence C)

/-- The pieces of one diagram give both halves of the integer formula. -/
theorem integerSurgery_of_pieces {n : ℤ} (hn : n ≠ 0) (D : AnalyticDiagram o) (hD : D.IsAdmissible)
    (t : ZMod n.natAbs → Manifold.VectorFieldClass (𝓡 3) Y)
    (ht : ∀ x, ∃! i, x ∈ D.spinGenerators (t i))
    (h : D.HoldsForGenericPath fun J =>
      (∀ i x y m, x ∈ D.spinGenerators (t i) → y ∉ D.spinGenerators (t i) →
        levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint
          J (x : D.SymProduct) (y : D.SymProduct) m = 0) ∧
      ∀ i : Fin n.natAbs,
        ∃ M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators (t (i : ℕ))) M},
          HasRelativelyGradedEquiv (R := ZMod 2)
            (coneHomologyDegree C hC (fun k => (i : ℤ) + n * k) 1)
            (D.homologyDegree J .plus (D.spinGenerators (t (i : ℕ))) M)) :
    IsTotalPlusHomology o (coneHomology C hC id n) ∧
      ∀ i : ℤ, IsSpinPlusHomology o (t (i : ZMod n.natAbs))
        (coneHomologyDegree C hC (fun k => i + n * k) 1) := by
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
  have hcast : Function.Bijective fun i : Fin n.natAbs => ((i : ℕ) : ZMod n.natAbs) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b hab => Fin.ext ?_, by simp⟩
    have := congrArg ZMod.val hab
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt] using this
  obtain ⟨htot, hpieces⟩ := isTotalPlusHomology_and_isSpinPlusHomology D hD
    (fun i : Fin n.natAbs => t (i : ℕ))
    (fun x => by
      obtain ⟨j, hj, huniq⟩ := ht x
      obtain ⟨i, rfl⟩ := hcast.2 j
      exact ⟨i, hj, fun a ha => hcast.1 (huniq _ ha)⟩)
    (fun i => coneHomology C hC (fun k => (i : ℤ) + n * k) 1)
    (fun i => coneHomologyDegree C hC (fun k => (i : ℤ) + n * k) 1)
    (holdsForGenericPath_mono h fun J hJ => ⟨fun i => hJ.1 _, hJ.2⟩)
  refine ⟨?_, fun i => ?_⟩
  · obtain ⟨Φ⟩ := nonempty_coneHomology_classes C hC id hn
    exact isTotalPlusHomology_congr htot Φ.symm
  · obtain ⟨a, ha⟩ := hcast.2 (i : ZMod n.natAbs)
    have hdvd : n ∣ i - (a : ℤ) := by
      rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast]
      simpa using sub_eq_zero.2 ha.symm
    rw [← ha]
    exact isSpinPlusHomology_congr (hpieces a) (hasRelativelyGradedEquiv_congruent C hC id hdvd)

/-- The pieces of one diagram give both halves of the rational formula. -/
theorem rationalSurgery_of_pieces (p q : ℤ) (D : AnalyticDiagram o) (hD : D.IsAdmissible)
    (t : Fin p.natAbs → Manifold.VectorFieldClass (𝓡 3) Y)
    (ht : ∀ x, ∃! i, x ∈ D.spinGenerators (t i))
    (h : D.HoldsForGenericPath fun J =>
      (∀ i x y m, x ∈ D.spinGenerators (t i) → y ∉ D.spinGenerators (t i) →
        levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint
          J (x : D.SymProduct) (y : D.SymProduct) m = 0) ∧
      ∀ i, ∃ M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators (t i)) M},
        HasRelativelyGradedEquiv (R := ZMod 2)
          (coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1)
          (D.homologyDegree J .plus (D.spinGenerators (t i)) M)) :
    IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X]
        (⨁ i : Fin p.natAbs, coneHomology C hC (fun k => ((i : ℤ) + p * k) / q) 1)) ∧
      ∀ i : Fin p.natAbs,
        IsSpinPlusHomology o (t i) (coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1) :=
  isTotalPlusHomology_and_isSpinPlusHomology D hD t ht
    (fun i => coneHomology C hC (fun k => ((i : ℤ) + p * k) / q) 1)
    (fun i => coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1) h

/-- For the denominator one the labels of the rational cone are those of the integer cone. -/
theorem rationalLabel_one (i p : ℤ) : (fun k => (i + p * k) / 1) = fun k => i + p * k :=
  funext fun _ => Int.ediv_one _

end KnotFloer.SurgeryFormula
