/-
Characters of the classical limit that change the sign of the arcs at a puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.Assembly
import Canon.Lemmas.Skein.RogerYang.Classical.PointValues
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit
import Canon.Lemmas.Skein.RogerYang.Quantum.Parity

/-!
# Signs at a puncture

The number of ends of arcs at a puncture, modulo two, is a grading of the algebra of arcs and links.
So the values of links at a point of decorated Teichmüller space, with a factor `-1` for every end
at the puncture, are again the values of a character of the classical limit.  It agrees with the one
without signs on punctures and closed curves, but not on arcs.

## Main result

* `FurtherTheory.RogerYang.exists_signedCharacter`
-/

open scoped Manifold ContDiff
open Set Skein.RogerYang Teichmuller

noncomputable section

namespace FurtherTheory.RogerYang

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {ι : S → Sbar} {g n : ℕ}

/-- At a point of decorated Teichmüller space there is a character of the classical limit with the
generalized traces as values of crossingless links, up to a factor `-1` for each end at `v`. -/
theorem exists_signedCharacter (o : Manifold.Orientation (𝓡 2) Sbar)
    (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n) (x : DecoratedSpace ι) {R : Type*}
    [CommRing R] (u : ↥(range ι)ᶜ → Rˣ) (ev : R →+* ℂ)
    (hev : ∀ v, ev (u v) = (x.horocycleLength ⟨v.1, v.2⟩ : ℝ)) (v : ↥(range ι)ᶜ) :
    ∃ φ : ClassicalLimit o R u →+* ℂ, (∀ r, φ (algebraMap R _ r) = ev r) ∧
      ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
          φ (ClassicalLimit.mk o R u L) = (-1) ^ Quantum.endsIn L {v.1} * classicalValue x c a := by
  obtain ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ := Classical.exists_linkValue o hS hn x
  have hv : {v.1} ⊆ (range ι)ᶜ := singleton_subset_iff.2 v.2
  have hs {L L' : Link (range ι)ᶜ} (h : Quantum.parity L = Quantum.parity L') :
      (-1 : ℂ) ^ Quantum.endsIn L {v.1} = (-1) ^ Quantum.endsIn L' {v.1} := by
    have h' : (Quantum.endsIn L {v.1} : ZMod 2) = Quantum.endsIn L' {v.1} := congrFun h v
    refine neg_one_pow_congr ?_
    rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even, h']
  let _ := ev.toAlgebra
  obtain ⟨Φ, hΦ, hW⟩ := exists_addMonoidHom_of_linkValue o (u := u) (s := 1) ev (map_one ev)
    (fun L => (-1) ^ Quantum.endsIn L {v.1} * W L)
    (fun L L' h => by
      rw [h₁ L L' h, hs (Quantum.parity_eq_of_mk_eq hS.2.2.1 (Quot.sound h))])
    (fun Lp LA LB h => by
      have h' := Quantum.parity_eq_of_isCrossingTriple h
      rw [h₂ Lp LA LB h, hs h'.1.2, hs h'.2.2, mul_add])
    (fun w Lp Ll Lr h => by
      have h' := Quantum.resolution_counts_of_isPunctureTriple h
      rw [hs h'.1.2, hs h'.2.2, ← mul_add, ← h₃ w Lp Ll Lr h, hev]
      ring)
    (fun L L' h => by
      rw [h₄ L L' h, hs (Quantum.parity_eq_of_isTrivialLoopUnion h).2]
      ring)
    (fun w L L' h => by
      rw [h₅ w L L' h, hs (Quantum.parity_eq_of_isPunctureLoopUnion h).2]
      ring)
  obtain ⟨φ, hφ⟩ := ClassicalLimit.exists_algHom o R u { Φ with map_smul' := hΦ }
    (fun α β => by
      show Φ _ = Φ _ * Φ _
      rw [hW, hW, hW, h₆, Quantum.endsIn_stack hv, pow_add]
      ring)
    (by
      show Φ _ = 1
      rw [hW, h₇, Quantum.endsIn_eq isLinkParam_empty
        (by simp [Link.empty, Skein.bandSystemSet, Skein.bandSet, Skein.arcBandSet]) hv]
      simp)
  exact ⟨φ, φ.commutes, fun L p q c a h =>
    ((hφ L).trans (hW L)).trans (congrArg _ (h₈ L p q c a h))⟩

end FurtherTheory.RogerYang
