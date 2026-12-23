/-
Webster's theorem from resolutions, crossings, moves and classes.
-/
import Canon.Lemmas.FloerLinks.Webster.Colouring
import Canon.Lemmas.FloerLinks.Webster.DerivedTensorExact
import Canon.Lemmas.FloerLinks.Webster.InverseExact
import Canon.Lemmas.FloerLinks.Webster.Isotopy.MoveReduction

/-!
# Webster's theorem from resolutions, crossings, moves and classes

Resolutions of the modules of every block give exact graded derived tensor products. With positive
crossings equivalences these give the functors of all diagrams, and the moves then give invariance
under isotopy. What is left of the theorem is about classes.

## Main results

* `FloerLinks.Webster.hasExactDerivedTensors_of_upperResolutions`
* `FloerLinks.Webster.webster_categorification_of_moves`
-/

universe u v

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ)

/-- Resolutions of the modules of every block give exact graded derived tensor products. -/
theorem hasExactDerivedTensors_of_upperResolutions
    (hres : ∀ {n : ℕ} (ls : Fin n → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν) :
    HasExactDerivedTensors C Q D := fun ls _ ν _ P hP => by
  have := hP
  obtain ⟨K, hK⟩ := exists_isDerivedTensor C Q D (hres ls ν) P
  exact ⟨K, hK, isBlockExactGraded_of_isDerivedTensor C Q D (hres ls ν) P hK⟩

variable [Fintype I] [DecidableEq I] [NeZero D]

/-- **Webster's theorem from resolutions, crossings, moves and classes.** The hypotheses are
resolutions of every block, positive crossings being equivalences, the moves, the properties of
classes, the values of positive crossings, cups and caps on classes, and boundedness for
minuscule colours. -/
theorem webster_categorification_of_moves (hS : C.IsSimple) (hN : C.IsNormalized) (w : List I)
    (hw : C.IsLongestWord w) (hD : (D : ℤ) = C.index)
    (hres : ∀ {n : ℕ} (ls : Fin n → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (hequiv : HasCrossingEquivalences C k Q w D) (hmoves : HasDiagramMoves C Q w D)
    (hclass : ∀ (S : STData C hS.1 hN w) (col : Colouring C hS.1 hN S.q w),
      HasClasses k Q D col ∧ HasSliceClasses k Q D col ∧ HasMinusculeBound k Q D col) :
    ((∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s),
        (∃ Φ, IsDiagramFunctor C D Q w T Φ) ∧
          ∀ Φ, IsDiagramFunctor C D Q w T Φ → IsExactGraded C Q D Φ) ∧
      ∀ (V : Type u) [Category.{u} V] [MonoidalCategory V] [RightRigidCategory V]
        (obj : (I → ℕ) → V), Function.Bijective obj →
        (∀ {n m : ℕ} (r : Fin n → (I → ℕ) × Bool) (s : Fin m → (I → ℕ) × Bool)
            (f : Tangle obj r s), ∃ T : Diagram r s, T.Draws obj f) ∧
        (∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
            (T T' : Diagram r s) Φ Φ', IsDiagramFunctor C D Q w T Φ →
            IsDiagramFunctor C D Q w T' Φ' → T.Isotopic obj T' → Nonempty (Φ ≅ Φ')) ∧
        ∀ {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
          {t : Fin p → (I → ℕ) × Bool} (T : Diagram r s) (T' : Diagram s t) (U : Diagram r t)
          Φ Φ' Ψ, IsDiagramFunctor C D Q w T Φ → IsDiagramFunctor C D Q w T' Φ' →
          IsDiagramFunctor C D Q w U Ψ → U.Isotopic obj (T.append T') →
          Nonempty (Ψ ≅ Φ ⋙ Φ')) ∧
    (∃ S : STData C hS.1 hN w, Nonempty (Colouring C hS.1 hN S.q w)) ∧
    ∀ (S : STData C hS.1 hN w) (col : Colouring C hS.1 hN S.q w),
      ((∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool),
          (∀ X : Cat C Q D (labels C w r), ∃! x, IsClass Q D col X x) ∧
          (∀ x : Completion col r, ∃ X, IsClass Q D col X x) ∧
          ∀ (X Y Z : Cat C Q D (labels C w r)) (a : X ⟶ Y) (b : Y ⟶ Z)
            (c : Z ⟶ (shiftAll C Q D (labels C w r) 0 1).obj X) x y z,
            IsExactTriangle C Q D a b c → IsClass Q D col X x → IsClass Q D col Y y →
            IsClass Q D col Z z → y = x + z) ∧
        ∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s)
          Φ, IsDiagramFunctor C D Q w T Φ → ∀ X x, IsClass Q D col X x →
          IsClass Q D col (Φ.obj X) (rtMap col T x)) ∧
      ∀ {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s) Φ (hΦ : IsDiagramFunctor C D Q w L Φ),
        let H (i j : ℤ) := linkHomology C w Q D L hΦ i j
        (∀ i j, Module.Finite k (H i j)) ∧
        (∀ i, {j | ¬Subsingleton (H i j)}.Finite) ∧ (∀ j, {i | ¬Subsingleton (H i j)}.Finite) ∧
        (∀ j, ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (H i j) : ℤ) =
          QSeries.coeff (linkInvariant col L) j) ∧
        (L.IsColouredBy {μ | col.IsMinuscule μ} →
          {p : ℤ × ℤ | ¬Subsingleton (H p.1 p.2)}.Finite) :=
  have hfun : HasDiagramFunctors C k Q w D := hasDiagramFunctors_of_equivalences
    (hasExactDerivedTensors_of_upperResolutions C Q D hres) hres hequiv
  webster_categorification_of_inputs k Q D hS hN hD @hfun
    (hasIsotopyInvariance_of_moves @hfun hequiv hmoves) (hasStacking C Q w D) hequiv
    (exists_stData_colouring C hS.1 hN hw) hclass

end FloerLinks.Webster
