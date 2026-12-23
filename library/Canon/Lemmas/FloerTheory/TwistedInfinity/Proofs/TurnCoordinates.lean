/-
The turn points of a winding give coordinates on its periodic domains.
-/
import Canon.Lemmas.FloerTheory.InfinityLarge.Proofs.FarAdmissible
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic
import Canon.Lemmas.FloerTheory.TwistedInfinity.Coordinates
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne

/-!
# Coordinates on the periodic domains of a winding

A periodic domain of a winding is determined by its exponents in the wound directions, the
differences of its values at the turn points, and these may be prescribed.  On a pointed diagram
the periodic domains are, up to constants, the domains of the classes from a generator to itself.

## Main results

* `FloerTheory.TwistedInfinity.arePeriodicCoordinates_turn`: the turn points of a winding.
* `FloerTheory.TwistedInfinity.ArePeriodicCoordinates.image`: homeomorphisms carry coordinates along.
* `FloerTheory.TwistedInfinity.ArePeriodicCoordinates.areCoordinatesAt`: coordinates on the classes.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.TorsionNonvanishing

noncomputable section

namespace FloerTheory.TwistedInfinity

/-- The exponents in the wound directions are coordinates on the periodic domains of a winding. -/
theorem arePeriodicCoordinates_turn {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {d k : ℕ} (F : WindFrame X d k) {n : ℤ} {h : Fin d → ℝ → ℝ}
    (hw : F.IsWinding n h) {s : ℕ} (e : Fin s ↪ Fin k) :
    ArePeriodicCoordinates (circleSet F.lower) (circleSet (F.family (Finset.univ.map e) n h))
      (F.turnLeft ∘ e) (F.turnRight ∘ e) := by
  obtain ⟨P, -, -, hP, hPe, hspan, -⟩ := hw.exists_periodicBasis (Finset.univ.map e)
  simp only [Finset.sum_map, Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, e.injective.eq_iff] at hP hPe hspan
  refine ⟨fun f hf he => ⟨f F.z, fun r hr => ?_⟩, fun g => ⟨fun r => ∑ b, -g b * P (e b) r,
    ⟨fun u hu v hv => ?_, fun _ h => h.elim, fun u hu c hc q hq => ?_⟩, fun i => ?_⟩⟩
  · have h0 := hspan _ (InfinityLarge.isPeriodicDomain_sub_const hf (p := F.z)) r hr
    rw [Finset.sum_eq_zero fun b _ => ?_] at h0
    · exact sub_eq_zero.1 h0
    · simp [WindFrame.exponent, show f (F.turnRight (e b)) = f (F.turnLeft (e b)) from he b]
  · exact Finset.sum_congr rfl fun b _ => by rw [(hP b).1 u hu v hv]
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun b _ => by
      simp only [mul_left_comm _ (-g b)]
      rw [← Finset.mul_sum, (hP b).2.2 u hu c hc q hq, mul_zero]
  · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · have := hPe i i
      rw [WindFrame.exponent, if_pos rfl] at this
      simp only [comp_apply]
      linear_combination g i * this
    · intro b _ hbi
      have := hPe i b
      rw [WindFrame.exponent, if_neg hbi.symm] at this
      simp only [comp_apply]
      linear_combination g b * this
    · exact fun h => absurd (Finset.mem_univ i) h

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {b : ℕ}

/-- Homeomorphisms carry coordinates on periodic domains along. -/
theorem ArePeriodicCoordinates.image {A B : Set S} {p q : Fin b → S}
    (h : ArePeriodicCoordinates A B p q) (e : S ≃ₜ S') :
    ArePeriodicCoordinates (e '' A) (e '' B) (e ∘ p) (e ∘ q) := by
  have hoff : ∀ r, e r ∉ e '' A ∪ e '' B ↔ r ∉ A ∪ B := fun r => by
    rw [← image_union, e.injective.mem_set_image]
  refine ⟨fun f hf he => ?_, fun g => ?_⟩
  · obtain ⟨c, hc⟩ := h.1 (f ∘ e) (IsPeriodicDomain.comp e.isEmbedding (by
      rwa [image_univ, e.surjective.range_eq, image_empty])) he
    refine ⟨c, fun r hr => ?_⟩
    obtain ⟨r, rfl⟩ := e.surjective r
    exact hc r ((hoff r).1 hr)
  · obtain ⟨f, hf, hfg⟩ := h.2 g
    refine ⟨f ∘ e.symm, IsPeriodicDomain.comp e.symm.isEmbedding ?_, fun i => by simp [hfg i]⟩
    rwa [image_univ, e.symm.surjective.range_eq, image_empty, ← image_comp, ← image_comp,
      e.symm_comp_self, image_id, image_id]

/-- On a pointed diagram coordinates on the periodic domains are coordinates on the classes from
every generator to itself. -/
theorem ArePeriodicCoordinates.areCoordinatesAt {D : PointedDiagram} {p q : Fin b → D.Surface}
    (h : ArePeriodicCoordinates (circleSet D.lower) (circleSet D.upper) p q)
    (hp : ∀ i, p i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (x : D.Generator) :
    AreCoordinatesAt (S := D.Surface) p q x := by
  have hcl : ∀ k, IsClosed (range (D.lower k)) := fun k =>
    (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed
  have hcu : ∀ k, IsClosed (range (D.upper k)) := fun k =>
    (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed
  refine ⟨fun φ ψ hφψ => ?_, fun g => ?_⟩
  · obtain ⟨c, hc⟩ := h.1 (classMultiplicity φ - classMultiplicity ψ)
      (IsDomain.isPeriodicDomain_sub hcl hcu (isDomain_classMultiplicity ψ)
        (isDomain_classMultiplicity φ) fun _ h => h.elim) fun i => by
          simp only [Pi.sub_apply]
          linarith [hφψ i]
    exact ⟨c, fun r hr => eq_add_of_sub_eq' (hc r hr)⟩
  · obtain ⟨f, hf, hfg⟩ := h.2 g
    obtain ⟨φ, c, hφ⟩ : ∃ (φ : Cls D.lower D.upper x x) (c : ℤ),
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun r => f r + c := by
      rcases Nat.lt_or_ge D.d 2 with h2 | h2
      · exact PointedDiagram.exists_isDomain_add_of_isPeriodicDomain
          (le_antisymm (Nat.le_of_lt_succ h2) D.d_pos) x.2 hf
      · obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain h2 x hf
        exact ⟨φ, 0, by simpa using hφ⟩
    exact ⟨φ, fun i => by rw [classMultiplicity_eq hφ (hq i), classMultiplicity_eq hφ (hp i),
      add_sub_add_right_eq_sub, hfg i]⟩

end FloerTheory.TwistedInfinity

end
