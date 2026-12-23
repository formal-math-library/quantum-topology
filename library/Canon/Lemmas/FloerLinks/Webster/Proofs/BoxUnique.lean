/-
The modules killed off the box.
-/
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxModule

/-!
# A module killed off the box

In the block of the box of a cap the box idempotent and the idempotents of the triples with a
black strand on the right of both red strands generate the unit ideal. So a module that all these
kill is zero, and a map of modules killed by the latter is bijective as soon as it is bijective
on the parts of the box. This is how Webster identifies the value of a crossing on the module of
the box in the proof of Proposition 7.11.

## Main results

* `FloerLinks.Webster.eq_zero_of_boxElt_smul`: a module killed off the box and at it is zero.
* `FloerLinks.Webster.bijective_of_boxElt`: bijective at the box is bijective.
-/

noncomputable section

universe u v x

open QuantumGroup KLR KLR.CupCap

namespace FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I)
  (lam : I → ℕ) (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
  {M N : Type x} [AddCommGroup M] [AddCommGroup N]
  [Module (TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam)) M]
  [Module (TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam)) N]
  (hM : ∀ (s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)),
    (s.kappa 1 : ℕ) < Multiset.card (content C w lam) →
      ∀ m : M, TensorProductAlgebra.idem Q _ s • m = 0)

include hC hw hM

/-- A module killed by the triples with a black strand on the right and by the box is zero. -/
theorem eq_zero_of_boxElt_smul
    (hbox : ∀ m : M, boxIdem C Q w lam (dualWeight C w lam) • m = 0) (m : M) : m = 0 := by
  classical
  obtain ⟨t, t0, t1, tl, hsplit⟩ := exists_boxTriple C Q w lam
  let R := TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam)
  have hmul : ∀ (a b : R) (m : M), (a * b) • m = a • b • m :=
    (Module.toDistribMulAction (R := R) (M := M)).toMulAction.mul_smul
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' {a | ∀ m : M, a • m = 0}
    (fun m => zero_smul _ m) (fun ha hb m => by rw [add_smul, ha m, hb m, add_zero])
    (fun ha m => by rw [neg_smul, ha m, neg_zero])
    (fun {a b} hb m => by rw [hmul, hb m, smul_zero]) (fun {a b} ha m => by rw [hmul, ha])
  have hone : (1 : R) ∈ J := by
    rw [← TensorProductAlgebra.sum_idem Q]
    refine Finset.sum_induction _ (· ∈ J) (fun _ _ => J.add_mem) J.zero_mem fun u _ => ?_
    rcases (Nat.lt_succ_iff.1 (u.kappa 1).isLt).lt_or_eq with hu | hu
    · exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 (hM u hu)
    · exact idem_mem_of_boxTriple C Q w lam hC hw t0 t1 tl hsplit J
        ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 hbox) u hu
  rw [← one_smul R m]
  exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 hone m

/-- A map between modules killed by the triples with a black strand on the right is bijective if
it is bijective between their parts at the box. -/
theorem bijective_of_boxElt
    (hN : ∀ (s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)),
      (s.kappa 1 : ℕ) < Multiset.card (content C w lam) →
        ∀ n : N, TensorProductAlgebra.idem Q _ s • n = 0)
    (f : M →ₗ[TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam)] N)
    (hinj : ∀ m : M, f (boxIdem C Q w lam (dualWeight C w lam) • m) = 0 →
      boxIdem C Q w lam (dualWeight C w lam) • m = 0)
    (hsurj : ∀ n : N, boxIdem C Q w lam (dualWeight C w lam) • n ∈ LinearMap.range f) :
    Function.Bijective f := by
  refine ⟨LinearMap.ker_eq_bot.1 (eq_bot_iff.2 fun m hm => ?_), LinearMap.range_eq_top.1 ?_⟩
  · have h := eq_zero_of_boxElt_smul C Q w lam hC hw (M := LinearMap.ker f)
      (fun s hs x => Subtype.ext (hM s hs x.1))
      (fun x => Subtype.ext (hinj x.1 (by rw [map_smul, LinearMap.mem_ker.1 x.2, smul_zero])))
      ⟨m, hm⟩
    exact (Submodule.mem_bot _).2 (congrArg Subtype.val h)
  · refine eq_top_iff.2 fun n _ => ?_
    have h := eq_zero_of_boxElt_smul C Q w lam hC hw (M := N ⧸ LinearMap.range f)
      (fun s hs y => by
        induction y using Submodule.Quotient.induction_on with
        | H y => rw [← Submodule.Quotient.mk_smul, hN s hs y, Submodule.Quotient.mk_zero])
      (fun y => by
        induction y using Submodule.Quotient.induction_on with
        | H y => rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hsurj y)
      (Submodule.Quotient.mk n)
    exact (Submodule.Quotient.mk_eq_zero _).1 h

end FloerLinks.Webster
