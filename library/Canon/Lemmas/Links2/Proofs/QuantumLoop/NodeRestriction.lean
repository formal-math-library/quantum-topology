/-
The action at one node in the proofs and the official restriction to a node.
-/
import Canon.Lemmas.QuantumAffine.ModuleMonomial
import Canon.Lemmas.QuantumAffine.Node
import Canon.Published2.QuantumLoop.Node
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# The action at one node in the proofs and the official restriction

The operators at one node `i` of a module over a quantum affine algebra are, in the proofs, an
action by the currents of one node. They are the operators of the official restriction of the module
to the quantum affine algebra of `sl(2)` with the parameter `q_i`.

## Main statements

* `Published2.Links.QuantumLoop.rankOne_apply`: the action at a node.
* `Published2.Links.QuantumLoop.nodeModule_apply`: the same for modules of type 1.
-/

open CategoryTheory Module QuantumAffine QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace Published2.Links.QuantumLoop

open Published2.QuantumLoop

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {i : I}

/-- The official homomorphism at a node on the elements `x^±_r`. -/
theorem nodeHom_apply_x (s : ℤˣ) (r : ℤ) : nodeHom C q i (x _ _ s 0 r) = x C q s i r := by
  rw [nodeHom, x, lift_mk, lift_nodeValue, nodeFree_freeX]
  rfl

/-- The official homomorphism at a node on the elements `φ^±_r`. -/
theorem nodeHom_apply_phi (s : ℤˣ) (r : ℤ) : nodeHom C q i (phi _ _ s 0 r) = phi C q s i r := by
  rw [nodeHom, phi, lift_mk, lift_nodeValue, nodeFree_freePhi]
  rfl

/-- The official homomorphism at a node on the elements `h_r`. -/
theorem nodeHom_apply_h (r : {r : ℤ // r ≠ 0}) : nodeHom C q i (h _ _ 0 r) = h C q i r := by
  rw [nodeHom, h, lift_mk, lift_nodeValue, nodeFree_freeH]
  rfl

variable {V : ModuleCat (QuantumAffine C q)}

/-- A vector of a module as a vector of its restriction to a node. -/
def toNode (i : I) (v : V) : (nodeRestriction C q i).obj V := v

/-- An element acts on the restriction as its image under the official homomorphism. -/
theorem smul_toNode (a : QuantumAffine CartanDatum.slTwo (qPow C q i)) (v : V) :
    a • toNode i v = toNode i (nodeHom C q i a • v) := rfl

/-- **The action at a node.** The operators of the action at the node `i` in the proofs are those of
the official restriction. -/
theorem rankOne_apply (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) (v : V) :
    let A := (loopAction C q V hc hq).rankOne i (C.cartan_diag i) (isFull_loopAction hc hq i)
    let D := CartanDatum.slTwo
    (∀ n, toNode i (A.xPlus () n v) = x D (qPow C q i) 1 0 n • toNode i v) ∧
      (∀ n, toNode i (A.xMinus () n v) = x D (qPow C q i) (-1) 0 n • toNode i v) ∧
      (∀ n : ℕ, toNode i (A.cartan (.inl ((), n)) v) = phi D (qPow C q i) 1 0 n • toNode i v) ∧
      ∀ n : ℕ, toNode i (A.cartan (.inr ((), n)) v) =
        phi D (qPow C q i) (-1) 0 (-n) • toNode i v := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [smul_toNode, nodeHom_apply_x]
    rfl
  · rw [smul_toNode, nodeHom_apply_x]
    rfl
  · rw [smul_toNode, nodeHom_apply_phi, ← one_mul (n : ℤ)]
    rfl
  · rw [smul_toNode, nodeHom_apply_phi, ← neg_one_mul (n : ℤ)]
    rfl

/-- **Modules of type 1 at a node.** The operators at the node `i` of a module of type 1, which the
proofs collect in a module of rank one, are those of the official restriction. -/
theorem nodeModule_apply (h1 : IsTypeOne C q V)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) (v : V) :
    let S := nodeModule C q V h1 hq i
    let D := CartanDatum.slTwo
    (∀ n, toNode i (S.raise n v) = x D (qPow C q i) 1 0 n • toNode i v) ∧
      (∀ n, toNode i (S.lower n v) = x D (qPow C q i) (-1) 0 n • toNode i v) ∧
      (∀ n (hn : n ≠ 0), toNode i (S.imag n v) = h D (qPow C q i) 0 ⟨n, hn⟩ • toNode i v) ∧
      (∀ n : ℕ, toNode i (S.plus n v) = phi D (qPow C q i) 1 0 n • toNode i v) ∧
      ∀ n : ℕ, toNode i (S.minus n v) = phi D (qPow C q i) (-1) 0 (-n) • toNode i v := by
  refine ⟨fun n => ?_, fun n => ?_, fun n hn => ?_, fun n => ?_, fun n => ?_⟩
  · rw [smul_toNode, nodeHom_apply_x]
    rfl
  · rw [smul_toNode, nodeHom_apply_x]
    rfl
  · rw [smul_toNode, nodeHom_apply_h]
    change toNode i (imagMode C q V i n v) = _
    rw [imagMode, dif_neg hn]
    rfl
  · rw [smul_toNode, nodeHom_apply_phi, ← one_mul (n : ℤ)]
    rfl
  · rw [smul_toNode, nodeHom_apply_phi, ← neg_one_mul (n : ℤ)]
    rfl

end Published2.Links.QuantumLoop
