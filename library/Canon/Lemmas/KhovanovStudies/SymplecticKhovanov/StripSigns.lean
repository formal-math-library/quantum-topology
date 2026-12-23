/-
The signs of the rigid strips, counted modulo two.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance

/-!
# The signs of the rigid strips

An orbit of strips that is not rigid has the sign zero.  If the orientations give every rigid strip
a sign, the signed number of strips is modulo two the number of rigid strips.

## Main results

* `KhovanovStudies.SymplecticKhovanov.diskSign_eq_zero`: the sign of an orbit that is not rigid.
* `KhovanovStudies.SymplecticKhovanov.intCast_signedCount_eq_ncard`: the counts agree modulo two.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer EmbeddedKahler

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}

/-- The orientations give every rigid strip between common points a sign. -/
def SignsEveryStrip (o : CoherentOrientation {J} Tα Tβ) : Prop :=
  ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ x.1 y.1),
    ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x.1 y.1 φ, O ∈ rigidStrips J Tα Tβ x.1 y.1 →
      o.diskSign J φ O = 1 ∨ o.diskSign J φ O = -1

/-- A strip without a place among the rigid ones has the sign zero. -/
theorem diskSign_eq_zero {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ x.1 y.1}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} (h : O ∉ rigidStrips J Tα Tβ x.1 y.1) :
    o.diskSign J φ O = 0 := by
  have hno : ∀ ε, ¬ o.HasDiskSign (x := x) (y := y) J φ O ε := by
    rintro ε ⟨-, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, -, -⟩
    exact h ⟨φ, hO, u, hu, r, b, hr.1, hmap, hlin, hm, hn, hb⟩
  simp [CoherentOrientation.diskSign, hno]

/-- Modulo two the signed number of strips is the number of rigid strips. -/
theorem intCast_signedCount_eq_ncard {o : CoherentOrientation {J} Tα Tβ} (hs : SignsEveryStrip o)
    {x y : ↥(Tα ∩ Tβ)} (hfin : (rigidStrips J Tα Tβ x.1 y.1).Finite) :
    ((o.signedCount J x y fun _ => True : ℤ) : ZMod 2) =
      ((rigidStrips J Tα Tβ x.1 y.1).ncard : ZMod 2) := by
  classical
  set S := rigidStrips J Tα Tβ x.1 y.1 with hS_def
  set M := fun φ : WhitneyClass Tα Tβ x.1 y.1 =>
    unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x.1 y.1 φ with hM
  have huniq : ∀ {φ ψ O}, O ∈ M φ → O ∈ M ψ → φ = ψ := fun h h' =>
    FloerAnalysis.Stab.eq_of_mem_unparametrizedModuli h h'
  set I := {φ | (S ∩ M φ).Nonempty} with hI_def
  have hI : I.Finite := by
    refine (hfin.biUnion fun O _ => Set.Subsingleton.finite
      (s := {φ | O ∈ M φ}) fun φ hφ ψ hψ => huniq hφ hψ).subset ?_
    rintro φ ⟨O, hO, hφ⟩
    exact mem_biUnion hO hφ
  have hU : S = ⋃ φ ∈ I, S ∩ M φ := by
    refine Subset.antisymm (fun O hO => ?_) (iUnion₂_subset fun φ _ => inter_subset_left)
    obtain ⟨φ, hφ, -⟩ := id hO
    exact mem_biUnion (show φ ∈ I from ⟨O, hO, hφ⟩) ⟨hO, hφ⟩
  have hinner : ∀ φ, ((∑ᶠ O ∈ M φ, o.diskSign J φ O : ℤ) : ZMod 2) =
      ∑ᶠ O ∈ S ∩ M φ, (1 : ZMod 2) := by
    intro φ
    have h0 : ∑ᶠ O ∈ M φ, o.diskSign J φ O = ∑ᶠ O ∈ S ∩ M φ, o.diskSign J φ O :=
      finsum_mem_inter_support_eq _ _ _ (by
        ext O
        simp only [mem_inter_iff, Function.mem_support]
        exact ⟨fun h => ⟨⟨not_not.1 fun hO => h.2 (diskSign_eq_zero o hO), h.1⟩, h.2⟩,
          fun h => ⟨h.1.2, h.2⟩⟩)
    rw [h0, finsum_mem_eq_finite_toFinset_sum _ (hfin.inter_of_left _),
      finsum_mem_eq_finite_toFinset_sum _ (hfin.inter_of_left _), Int.cast_sum]
    refine Finset.sum_congr rfl fun O hO => ?_
    have hO' := (hfin.inter_of_left _).mem_toFinset.1 hO
    rcases hs x y φ O hO'.2 hO'.1 with e | e <;> rw [e]
    · exact Int.cast_one
    · decide
  have hout : ∀ φ ∉ I, ∑ᶠ O ∈ M φ, o.diskSign J φ O = 0 := fun φ hφ =>
    finsum_mem_eq_zero_of_forall_eq_zero fun O hO =>
      diskSign_eq_zero o fun h => hφ ⟨O, h, hO⟩
  have hsum : o.signedCount J x y (fun _ => True) =
      ∑ᶠ φ ∈ I, ∑ᶠ O ∈ M φ, o.diskSign J φ O := by
    refine finsum_congr fun φ => ?_
    rw [if_pos trivial]
    by_cases hφ : φ ∈ I
    · rw [finsum_eq_if, if_pos hφ]
    · rw [finsum_eq_if, if_neg hφ]
      exact hout φ hφ
  rw [hsum, finsum_mem_eq_finite_toFinset_sum _ hI, Int.cast_sum,
    Finset.sum_congr rfl fun φ _ => hinner φ, ← finsum_mem_eq_finite_toFinset_sum _ hI,
    ← finsum_mem_biUnion (fun φ _ ψ _ hne => Set.disjoint_left.2 fun O h h' =>
      hne (huniq h.2 h'.2)) hI (fun φ _ => hfin.inter_of_left _), ← hU,
    finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_one,
    Set.ncard_eq_toFinset_card _ hfin]


end KhovanovStudies.SymplecticKhovanov

end
