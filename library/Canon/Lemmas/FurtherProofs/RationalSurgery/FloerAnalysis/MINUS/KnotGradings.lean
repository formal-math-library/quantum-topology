/-
The normalised gradings of the minus complex of a doubly pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass

/-!
# Gradings of the minus complex of a doubly pointed diagram

Let any two generators of a doubly pointed diagram be joined by a class of Whitney discs, and let
`μ - 2 n_w` and `n_z - n_w` depend only on the ends of a class.  By juxtaposition these are
differences of functions of the generators, so the minus complex is filtered for any such pair
of gradings.  If moreover the complex at `U = 0` has the homology of the sphere up to a shift and
the bigraded totals of the hat complex are symmetric about some centre, the two shifts give
gradings in the normalised sense.

## Main results

* `FloerAnalysis.MinusLaws.exists_potentials`: the relative gradings.
-/

open scoped Manifold ContDiff
open HeegaardFloer Set

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusLaws

open _root_.FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Circle → S} {w z : S}

/-- **The relative gradings.**  When any two generators are joined by a class and
`μ - 2 n_w`, `n_z - n_w` depend only on the ends of a class, they are the differences of two
functions of the generators. -/
theorem exists_potentials (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) (hw : w ∈ offCurves (range ∘ a) (range ∘ b))
    (hz : z ∈ offCurves (range ∘ a) (range ∘ b))
    (hjoin : ∀ x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)),
      Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1))
    (hrigid : ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (μ μ' n n' m m' : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) φ μ → IsMaslovIndex (range ∘ a) (range ∘ b) φ' μ' →
      IsClassMultiplicity (range ∘ a) (range ∘ b) w φ n →
      IsClassMultiplicity (range ∘ a) (range ∘ b) w φ' n' →
      IsClassMultiplicity (range ∘ a) (range ∘ b) z φ m →
      IsClassMultiplicity (range ∘ a) (range ∘ b) z φ' m' →
        μ - 2 * n = μ' - 2 * n' ∧ m - n = m' - n') :
    ∃ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
      (A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Fin 1 → ℚ),
      (∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (μ : ℤ)
        (nw : Fin 1 → ℤ), HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) φ μ →
        (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) w φ (nw i)) →
        M x - M y = maslovDifference μ nw) ∧
      ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (j : Fin 1)
        (nw nz : Fin 1 → ℤ),
        (∀ i, id i = j →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) w φ (nw i)) →
        (∀ i, id i = j →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z φ (nz i)) →
        A x j - A y j = alexanderDifference id nw nz j := by
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves hw
  obtain ⟨hza, hzb⟩ := notMem_of_mem_offCurves hz
  rcases isEmpty_or_nonempty ↥(torus (range ∘ a) ∩ torus (range ∘ b)) with h | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, fun _ _ => 0, fun x => h.elim x, fun x => h.elim x⟩
  have ψ := fun x => (hjoin x x₀).some
  choose μ₀ hμ₀ using fun x =>
    (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab (ψ x)).exists
  choose n₀ hn₀ using fun x => CLS.exists_hasClassMultiplicity hwa hwb (ψ x)
  choose m₀ hm₀ using fun x => CLS.exists_hasClassMultiplicity hza hzb (ψ x)
  have key : ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (μ n m : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) φ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ b) w φ n →
      IsClassMultiplicity (range ∘ a) (range ∘ b) z φ m →
      μ₀ x - 2 * n₀ x - (μ₀ y - 2 * n₀ y) = μ - 2 * n ∧
        m₀ x - n₀ x - (m₀ y - n₀ y) = m - n := by
    intro x y φ μ n m hμ hn hm
    obtain ⟨h1, h2⟩ := hrigid x x₀ (ψ x) (juxtapose φ (ψ y)) _ _ _ _ _ _ (hμ₀ x)
      ((isMaslovIndex_juxtapose ha hb hab x.2 y.2 x₀.2 hμ (hμ₀ y) _).2 rfl) (hn₀ x)
      (isClassMultiplicity_juxtapose hw x.2 y.2 x₀.2 hn (hn₀ y)) (hm₀ x)
      (isClassMultiplicity_juxtapose hz x.2 y.2 x₀.2 hm (hm₀ y))
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun x => μ₀ x - 2 * n₀ x, fun x _ => ((m₀ x - n₀ x : ℤ) : ℚ),
    fun x y φ μ nw hμ hnw => ?_, fun x y φ j nw nz hnw hnz => ?_⟩
  · obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
    simpa [maslovDifference] using (key x y φ μ (nw 0) m hμ (hnw 0) hm).1
  · obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).exists
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h := (key x y φ μ (nw 0) (nz 0) hμ (hnw 0 rfl) (hnz 0 rfl)).2
    simp only [alexanderDifference, id_eq, Finset.sum_filter, Fin.sum_univ_one, if_true]
    exact_mod_cast h

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusLaws
