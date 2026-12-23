/-
The cap product with a cochain of degree one: the version of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Other.Proofs.Manifold.Torsion.CanonicalOrientation
import Canon.Published2.CapProduct

/-!
# The cap product with a cochain of degree one

`Canon.capOne` is the cap product of an integral cochain of degree one with the chains of Mathlib's
singular complex, `Published2.CapProduct.cap` that of a cochain of any degree with the finite linear
combinations of singular simplices.  The isomorphism of the two groups of chains matches them.

## Main results

* `Published2.Links.SingularHomology.otherChainEquiv_cap`
-/

open AlgebraicTopology CategoryTheory Simplicial

namespace Published2.Links.SingularHomology

variable {X : Type} [TopologicalSpace X]

/-- **Cap products agree.**  The official cap product with an integral cochain of degree one is that
of the proofs. -/
theorem otherChainEquiv_cap (f : Canon.SingularSimplex X 1 → ℤ) (n : ℕ)
    (c : singularChain X (1 + n)) :
    otherChainEquiv X n (CapProduct.cap 1 n (fun s => f (SingularSimplex.toMap s)) c) =
      Canon.capOne f n (otherChainEquiv X (n + 1) (Nat.add_comm 1 n ▸ c)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  have key : ∀ m (h : m = n + 1) (c : singularChain X m), otherChainEquiv X n
      (Finsupp.linearCombination ℤ (fun s : S _⦋m⦌ => Finsupp.single (S.map (backFace n m).op s)
        (f (SingularSimplex.toMap (S.map (frontFace 1 m).op s)))) c) =
      Canon.capOne f n (otherChainEquiv X (n + 1) (h ▸ c)) := by
    rintro _ rfl c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single s r =>
      have hf : SingularSimplex.toMap (S.map (frontFace 1 (n + 1)).op s) =
          (SingularSimplex.toMap s).comp ⟨stdSimplex.map (Fin.castLE (by omega)),
            stdSimplex.continuous_map _⟩ := by
        ext t
        rw [Manifold.IntersectionForm.toMap_map]
        refine congrArg (fun g => SingularSimplex.toMap s (stdSimplex.map g t))
          (funext fun i => Fin.ext (min_eq_left ?_))
        omega
      have hb : SingularSimplex.toMap (S.map (backFace n (n + 1)).op s) =
          Canon.SingularSimplex.face (SingularSimplex.toMap s) 0 := by
        ext t
        rw [Manifold.IntersectionForm.toMap_map]
        refine congrArg (fun g => SingularSimplex.toMap s (stdSimplex.map g t))
          (funext fun i => Fin.ext ?_)
        have hi : i.val ≤ n := Nat.lt_succ_iff.1 i.2
        show n + 1 - (n - i.val) = i.val + 1
        omega
      rw [Finsupp.linearCombination_single, Finsupp.smul_single, otherChainEquiv_apply,
        otherChainEquiv_apply, chainToOther_single, chainToOther_single, map_zsmul, Canon.capOne,
        Canon.evalChain_toChain, hf, hb, smul_eq_mul, mul_smul]
  exact key _ (Nat.add_comm 1 n) c

end Published2.Links.SingularHomology
