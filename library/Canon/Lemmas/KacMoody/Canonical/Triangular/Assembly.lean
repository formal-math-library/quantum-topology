/-
The canonical basis of the integral idempotented quantum group and indecomposable 1-morphisms.
-/
import Canon.Lemmas.KacMoody.Canonical.Form.AlmostOrthonormal
import Canon.Lemmas.KacMoody.Canonical.Triangular.CanonicalFamily
import Canon.Lemmas.KacMoody.Canonical.Triangular.Classes

/-!
# The canonical basis and the indecomposable 1-morphisms

Let `γ'` send the integral form bijectively to the classes of `U`, linearly, products to
composites and products of divided powers to their classes, let the graded dimensions of the
2-morphisms between words in the `F_i` be those of Lusztig's form, and let evaluations in
positive algebras control the 2-morphisms between two weights, with the reflection as symmetry.
Then between these weights the preimages of the self-dual indecomposable classes are the
canonical basis, in finite type and when products of divided powers of `f` are positive
combinations of its canonical basis.

* `KacMoody.U.canonicalBasis_eq_selfDual_classes`: the statement for a pair of weights.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Idempotents GradedPieces
open QuantumGroup
open scoped RatFunc

namespace KacMoody

variable {I : Type u} [Fintype I] {X : Type v} [AddCommGroup X] {k : Type w} [Field k]
  [CharZero k] {α : I → X} {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  (C : CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
  (hfin : C.IsFiniteType)
  (hmon : ∀ w : List (I × ℕ), LusztigAlgebraB.mk C (LusztigFree.divMonomial C w) ∈
    LusztigAlgebraB.positiveSpan (LusztigAlgebraB.canonicalBasis C))
  (γ' : ∀ lam mu : X,
    letI := U.grading k α h Q c C hα hQ0 hQ
    AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
      ((SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)) :
          SplitGrothendieck (Shifted (U k α h Q c))) ⟶
        SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c mu))))
  (hcomp : letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ (lam mu nu : X) (x : AUdot.Hom C α h mu nu) (y : AUdot.Hom C α h lam mu),
      γ' lam nu (AUdot.comp C α h lam mu nu x y) = γ' lam mu y ≫ γ' mu nu x)
  (hdiv : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu),
    γ' lam mu (AUdot.divWord C α h w lam mu hw) =
      U.divClass k α h Q c C hα hQ0 hQ w lam mu hw)
  (hhalf : letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ (lam mu : X) (w w' : List I)
      (hw : lam + Udot.wtDiv α (w.map fun i => ((-1 : ℤˣ), i, 1)) = mu)
      (hw' : lam + Udot.wtDiv α (w'.map fun i => ((-1 : ℤˣ), i, 1)) = mu) (n : ℤ),
      (Module.finrank k (Grading.HBar (k := k) (U.smul_mem_grading_deg C hα hQ0 hQ)
          (U.word k α h Q c (w.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw)
          (U.word k α h Q c (w'.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw') n) : ℚ) =
        (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (LusztigFree.form C
          (LusztigFree.word w) (LusztigFree.word w'))).coeff n)
  {lam mu : X} {κ : Type*} {l : Filter κ} [l.NeBot] {A : κ → Type*} [∀ m, Ring (A m)]
  [∀ m, Algebra k (A m)] {𝒜 : ∀ m, ℤ → Submodule k (A m)}
  (E : GradedPieces.Evaluations k (C := U.obj k α h Q c lam ⟶ U.obj k α h Q c mu)
    (fun f g => U.degreeSubmodule C hα hQ0 hQ f g) κ l A 𝒜)

include hQsymm ht hfin hmon hcomp hdiv hhalf E in
/-- The canonical basis between two weights is carried to the classes of indecomposable
1-morphisms, one for each of them up to shifts. -/
theorem U.canonicalBasis_eq_selfDual_classes (hbij : Function.Bijective (γ' lam mu))
    (hdual : ∀ {f g : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu} (x : f ⟶ g),
      E.dual x = U.reflect x) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (∀ P : U.completedHom k α h Q c C hα hQ0 hQ lam mu, Indecomposable P →
        ∃! s : ℤ, ∃ b ∈ AUdot.canonicalBasis C α h lam mu,
          γ' lam mu ((LaurentPolynomial.T s : LaurentPolynomial ℤ) • b) = KTheory.SplitK0.of P) ∧
      ∀ b ∈ AUdot.canonicalBasis C α h lam mu,
        ∃ P : U.completedHom k α h Q c C hα hQ0 hQ lam mu,
          Indecomposable P ∧ γ' lam mu b = KTheory.SplitK0.of P ∧
          ∀ P' : U.completedHom k α h Q c C hα hQ0 hQ lam mu, Indecomposable P' →
            γ' lam mu b = KTheory.SplitK0.of P' → Nonempty (P ≅ P') := by
  let := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨B, hbar, hspan, hpos, hidem, hcls, hall⟩ := U.exists_selfDual_family C hα hQ0 hQ hQsymm
    ht lam mu (γ' lam mu) hbij fun w hw => hdiv w lam mu hw
  have hB : AUdot.canonicalBasis C α h lam mu = Set.range (Subtype.val : B → _) := by
    refine AUdot.canonicalBasis_eq_range_of_positive hα (v := (Subtype.val : B → _)) ?_ hfin
      (fun a => hbar a a.2) ?_ ?_ ?_ hmon
    · rwa [Subtype.range_val]
    · intro a
      obtain ⟨f, e, he, hd, s, hl, hsd, hb⟩ := hidem a a.2
      exact U.exists_powerSeries_form_self C hα hQ0 hQ hQsymm ht γ' hcomp hdiv hhalf E
        (hbar a a.2) hl (by simpa only [IsSelfDual, hdual] using hsd) hb
    · intro a a' hne
      obtain ⟨f, e, he, hd, s, hl, hsd, hb⟩ := hidem a a.2
      obtain ⟨g, e', he', hd', t, hl', hsd', hb'⟩ := hidem a' a'.2
      exact U.exists_powerSeries_form_of_ne C hα hQ0 hQ hQsymm ht γ' hcomp hdiv hhalf E
        (hbar a a.2) hl (by simpa only [IsSelfDual, hdual] using hsd) hl'
        (by simpa only [IsSelfDual, hdual] using hsd') hb hb'
        fun heq => hne (Subtype.ext (hbij.1 heq))
    · intro w w' hw
      refine AddSubmonoid.closure_mono ?_ (hpos _ hw)
      rintro x ⟨b, hb, n, rfl⟩
      exact ⟨n, ⟨b, hb⟩, rfl⟩
  rw [hB, Subtype.range_val]
  exact U.existsUnique_shift_of_bar_fixed C hα hQ0 hQ hQsymm ht lam mu (γ' lam mu) hbij.1 B hbar
    hcls hall

end KacMoody
