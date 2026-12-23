import Canon.Lemmas.Braid.SphereClosure
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Proofs.Monodromy
import Canon.Lemmas.FurtherProofs.SeidelSmith.Proofs.DiagramComparison
import Canon.Lemmas.FurtherProofs.SeidelSmith.SmoothFibre
import Canon.SymplecticKhovanov.Invariant.SpherePower

/-!
# The comparison with Khovanov homology, from one word for each braid

Data for symplectic Khovanov cohomology exist, have coherent orientations, and over any field their
cohomology depends on the oriented link alone.  So it is Khovanov homology for every link as soon as
it is for one closed word that gives the link.

## Main results

* `SymplecticKhovanov.abouzaidSmith_of_words`
-/

open scoped Manifold DirectSum ContDiff
open Set Metric EmbeddedKahler Braid SeidelSmith FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov
open HeegaardFloer (CoherentOrientation)

namespace SymplecticKhovanov

/-- The theorem of Abouzaid and Smith, if every braid is related by Markov moves to the braid of a
word for which some data have Khovanov homology as their cohomology. -/
theorem abouzaidSmith_of_words
    (hword : ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (β : BraidGroup n), 1 ≤ n →
      ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)), 1 ≤ m ∧
        MarkovEquiv ⟨n, β⟩ ⟨m, BraidGroup.mk m (FreeGroup.mk w)⟩ ∧
        ∃ (D : InvariantData m (BraidGroup.mk m (FreeGroup.mk w)))
          (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet),
          ∀ k : ℤ, Nonempty (D.cohomologyOver F o k ≃ₗ[F]
            ⨁ i : ℤ, KhovanovB.homology F (closureDiagram w) (closureOrientation w) i (i - k)))
    {c : ℕ} (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c) :
    (1 ≤ c → ∃ (n : ℕ) (β : BraidGroup n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
      1 ≤ n ∧ IsClosure β L ∧ K.IsotopicB L.toSphere) ∧
    (∃ (P : Diagram.PD) (oP : P.Orientation), P.IsDiagramOfSphere oP K) ∧
    ∀ (n : ℕ) (β : BraidGroup n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
      1 ≤ n → IsClosure β L → K.IsotopicB L.toSphere →
      (∀ t : Fin (2 * n) → ℝ, StrictMono t → ∑ k, t k = 0 →
        ∃ D : InvariantData n β, D.points = t) ∧
      (∀ D : InvariantData n β,
        HigherBord.IsSubmanifold (4 * n) (fibre n fun k => (D.points k : ℂ)) ∧
        IsCompactExactLagrangian (fibre n fun k => (D.points k : ℂ)) D.lagrangian ∧
        IsSpherePower n D.lagrangian ∧
        (∀ x, ∃! k, D.floer.HasDegree x k) ∧
        ∃ Φ, IsMonodromy (fun s => fibre n (D.loop s)) Φ ∧
          AreHamiltonianIsotopic (fibre n fun k => (D.points k : ℂ))
            ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian)
            (Φ '' D.lagrangian)) ∧
      ∀ (F : Type) [Field F],
        (∀ D : InvariantData n β, Nonempty
            (CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) ∧
          ∀ o, D.floer.differentialOver F o ∘ₗ D.floer.differentialOver F o = 0) ∧
        (∀ (n' : ℕ) (β' : BraidGroup n')
          (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
          1 ≤ n' → IsClosure β' L' → K.IsotopicB L'.toSphere →
          ∀ (D : InvariantData n β) (D' : InvariantData n' β') o o' (k : ℤ),
            Nonempty (D.cohomologyOver F o k ≃ₗ[F] D'.cohomologyOver F o' k)) ∧
        (CharZero F → ∀ (P : Diagram.PD) (oP : P.Orientation), P.IsDiagramOfSphere oP K →
          ∀ (D : InvariantData n β) o (k : ℤ),
            Nonempty (D.cohomologyOver F o k ≃ₗ[F]
              ⨁ i : ℤ, KhovanovB.homology F P oP i (i - k))) := by
  refine ⟨fun hc => ?_, ?_, fun n β L hn hL hKL => ⟨fun t ht h0 => exists_invariantData hn ht h0 β,
    fun D => ?_, fun F _ => ⟨fun D => ⟨nonempty_orientations hn D,
      differentialOver_comp_differentialOver hn D F⟩, fun n' β' L' hn' hL' hKL' D D' o o' k => ?_,
      fun _ P oP hP D o k => ?_⟩⟩⟩
  · obtain ⟨L, hL⟩ := K.exists_isotopic_toSphere
    obtain ⟨L', hL', hb⟩ := L.exists_isotopic_braided
    obtain ⟨n, β, hβ⟩ := IsBraided.exists_isClosure (K := L') hb
    refine ⟨n, β, L, ?_, hβ.of_isotopic hL'.symm, hL⟩
    obtain ⟨q⟩ : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid (BraidGroup.toPerm n β))) := by
      rw [← not_isEmpty_iff]
      intro h
      have := hβ.card_eq
      rw [Nat.card_of_isEmpty] at this
      omega
    induction q using Quotient.inductionOn with
    | h i => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  · exact Diagram.PD.exists_isDiagramOfSphere_link K
  · obtain ⟨Φ, hΦ⟩ := exists_isMonodromy hn D.isBraidLoop.1
    have hμ : Function.Injective fun k => (D.points k : ℂ) :=
      Complex.ofReal_injective.comp D.strictMono.injective
    exact ⟨isSubmanifold_fibre hn (by exact_mod_cast congrArg Complex.ofReal D.sum_eq_zero) hμ,
      isCompactExactLagrangian_of_isNested hn D.isNestedMatchingLagrangian,
      isSpherePower_of_isNested D.isNestedMatchingLagrangian,
      FurtherNotions.KahlerFloer.existsUnique_hasDegree D.floer, Φ, hΦ,
      areHamiltonianIsotopic_image hn D hΦ⟩
  · exact nonempty_cohomologyOver_equiv hn hn' hL hL'
      (Knot.Link.isotopic_of_isotopic_toSphere_both hKL hKL').equivalent F D D' o o' k
  · obtain ⟨L', hKL', hP⟩ := hP
    obtain ⟨m, w, hm, hw, D₀, o₀, h⟩ := hword F n β hn
    exact nonempty_cohomologyOver_equiv_homology hn hm hL
      (hP.of_isotopic (Knot.Link.isotopic_of_isotopic_toSphere_both hKL' hKL)) F hw h D o k

end SymplecticKhovanov
