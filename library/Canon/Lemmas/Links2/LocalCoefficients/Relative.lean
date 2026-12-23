import Canon.Published2.LocalCoefficients.Relative
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Vanishing of relative homology with local coefficients

The relative homology of a pair `(X, A)` vanishes in a degree exactly when every relative cycle of
that degree is the sum of a boundary and a chain of `A`.
-/

universe u v w

open CategoryTheory

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {L : LocalSystem.{u, v, w} R X}

/-- The differential carries the class of a chain to the class of its boundary. -/
theorem relativeChainComplex_d_mk {A : Set X} {n : ℕ} (c : Chain L (n + 1)) :
    (relativeChainComplex L A).d (n + 1) n (Submodule.Quotient.mk (p := chainsIn L A (n + 1)) c) =
      Submodule.Quotient.mk (p := chainsIn L A n) (boundary L n c) :=
  ConcreteCategory.congr_hom (relativeChainComplex_d L A n) _

/-- The relative homology in positive degree is zero exactly when every chain with boundary in `A`
is a boundary up to a chain of `A`. -/
theorem isZero_relativeHomology_succ_iff {A : Set X} {n : ℕ} :
    Limits.IsZero (relativeHomology L A (n + 1)) ↔ ∀ c : Chain L (n + 1),
      boundary L n c ∈ chainsIn L A n →
        ∃ d : Chain L (n + 2), boundary L (n + 1) d - c ∈ chainsIn L A (n + 1) := by
  rw [relativeHomology, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  refine (Submodule.Quotient.mk_surjective (chainsIn L A (n + 1))).forall.trans
    (forall_congr' fun c => ?_)
  refine imp_congr ((Eq.congr_left (relativeChainComplex_d_mk c)).trans
    (Submodule.Quotient.mk_eq_zero _)) ?_
  refine (Submodule.Quotient.mk_surjective (chainsIn L A (n + 2))).exists.trans
    (exists_congr fun d => ?_)
  exact (Eq.congr_left (relativeChainComplex_d_mk d)).trans (Submodule.Quotient.eq _)

/-- The relative homology in degree `0` is zero exactly when every `0`-chain is a boundary up to a
chain of `A`. -/
theorem isZero_relativeHomology_zero_iff {A : Set X} :
    Limits.IsZero (relativeHomology L A 0) ↔ ∀ c : Chain L 0,
      ∃ d : Chain L 1, boundary L 0 d - c ∈ chainsIn L A 0 := by
  rw [relativeHomology, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  refine (Submodule.Quotient.mk_surjective (chainsIn L A 0)).forall.trans
    (forall_congr' fun c => ?_)
  have h : (relativeChainComplex L A).d 0 0 = 0 := HomologicalComplex.shape _ _ _ (by simp)
  refine (imp_iff_right (ConcreteCategory.congr_hom h _)).trans ?_
  refine (Submodule.Quotient.mk_surjective (chainsIn L A 1)).exists.trans
    (exists_congr fun d => ?_)
  exact (Eq.congr_left (relativeChainComplex_d_mk d)).trans (Submodule.Quotient.eq _)

end Published2.LocalCoefficients
