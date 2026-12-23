import Canon.Lemmas.KLR.Extremal.PairKernel

/-!
# The module of a cap is the only simple quotient of the box

Let `w` be a longest word and `λ` a dominant weight, and let the second red strand have at least the
weight dual to `λ`. Then the box has one simple quotient, Webster's module `L_λ`. This is the only
simple module of its block on which the triples with a black strand on the right of both red strands
act by zero.

## Main results

* `KLR.Extremal.isCoatom_iff_eq_span_killed`: the only simple quotient.
* `KLR.Extremal.isSimpleModule_pairModule`: the module is simple.
* `KLR.Extremal.nonempty_equiv_pairModule_iff`: the only simple module.
-/

universe u v

namespace KLR.Extremal

open QuantumGroup KLR.CupCap FurtherTheory.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [hQ : Fact (IsParameterPolynomials C Q)]
  {w : List I} (hw : C.IsLongestWord w) {lam mu : I → ℕ} (hmu : ∀ i, dualWeight C w lam i ≤ mu i)
include hw hmu

/-- **The box has one simple quotient** (Webster, Lemma 7.3): what is killed in `L_λ` is the only
maximal left ideal that contains the complement of the box. -/
theorem isCoatom_iff_eq_span_killed {M : Submodule (Block C Q w lam mu) (Block C Q w lam mu)}
    (hM : (1 - boxIdem C Q w lam mu : Block C Q w lam mu) ∈ M) :
    IsCoatom M ↔ M = Submodule.span (Block C Q w lam mu)
      (killed C Q D w lam mu : Set (Block C Q w lam mu)) := by
  have h1 : boxIdem C Q w lam mu * boxIdem C Q w lam mu = boxIdem C Q w lam mu :=
    boxIdem_mul_self (lamPlus := ![lam, mu]) (j := 0) w
  have h2 : ∀ a, ∃ r : k, boxIdem C Q w lam mu * a * boxIdem C Q w lam mu =
      r • boxIdem C Q w lam mu :=
    exists_boxIdem_mul_mul_eq_smul (lamPlus := ![lam, mu]) (j := 0) hw
  have h3 : boxIdem C Q w lam mu ≠ 0 := boxIdem_ne_zero (lamPlus := ![lam, mu]) (j := 0) hw hmu
  have h4 : Submodule.span (Block C Q w lam mu)
      (killed C Q D w lam mu : Set (Block C Q w lam mu)) = kernelBetween (boxIdem C Q w lam mu) :=
    boxKernel_eq_kernelBetween (lamPlus := ![lam, mu]) (j := 0) D hw hmu
  rw [h4]
  exact isCoatom_iff_eq_kernelBetween h2 (by rw [h1, h1]) h3 (by rwa [h1])

/-- **The module `L_λ` is simple.** -/
theorem isSimpleModule_pairModule :
    IsSimpleModule (Block C Q w lam mu) (pairModule C Q D w lam mu) :=
  isSimpleModule_iff_isCoatom.2 ((isCoatom_iff_eq_span_killed C Q D hw hmu
    (Submodule.subset_span (Or.inl rfl))).2 rfl)

/-- **`L_λ` is the only invariant simple module** (Webster, Lemma 7.3): a simple module of the block
is isomorphic to `L_λ` exactly when the triples with a black strand on the right of both red strands
act on it by zero. -/
theorem nonempty_equiv_pairModule_iff {N : Type*} [AddCommGroup N]
    [Module (Block C Q w lam mu) N] [IsSimpleModule (Block C Q w lam mu) N] :
    Nonempty (N ≃ₗ[Block C Q w lam mu] pairModule C Q D w lam mu) ↔
      ∀ s : StendhalTriple ![lam, mu] (content C w lam),
        (s.kappa 1 : ℕ) < Multiset.card (content C w lam) →
          ∀ x : N, TensorProductAlgebra.idem Q _ s • x = 0 := by
  constructor
  · rintro ⟨f⟩ s hs x
    obtain ⟨y, hy⟩ := pairProj_surjective C Q D w lam mu (f x)
    refine f.injective ((map_smul f _ x).trans (Eq.trans ?_ (map_zero f).symm))
    rw [← hy]
    exact (pairProj_mul C Q D w lam mu _ y).symm.trans (pairProj_idem_mul C Q D w lam mu hs y)
  · intro hN
    have := IsSimpleModule.nontrivial (Block C Q w lam mu) N
    let _ : Module (Block C Q w (![lam, mu] (Fin.castSucc 0)) (![lam, mu] (Fin.succ 0))) N :=
      ‹Module (Block C Q w lam mu) N›
    obtain ⟨x, hx⟩ := exists_boxIdem_smul_ne_zero (lamPlus := ![lam, mu]) (j := 0) hw hN
    exact nonempty_equiv_quotient (boxIdem_mul_self (lamPlus := ![lam, mu]) (j := 0) w)
      (fun M hM => (isCoatom_iff_eq_span_killed C Q D hw hmu hM).1) hx

end KLR.Extremal
