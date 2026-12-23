import Canon.Lemmas.Links2.Proofs.Subfactor.GeneratedFactor
import Canon.Lemmas.Links2.Proofs.Subfactor.TracialGNS
import Canon.Lemmas.VonNeumann.MinimalIndexTransport
import Canon.Other.Proofs.Lemmas.Subfactor.FiniteSystem.Basic
import Canon.Published2.FiniteTower.VonNeumannAlgebra

/-!
# Towers of finite-dimensional algebras with a trace

The proofs on subfactors complete an increasing sequence of finite-dimensional `*`-algebras with a
compatible faithful trace, `Canon.FiniteSystem`, to a finite von Neumann algebra.  Such a sequence
is an official tower, its trace is the official trace on the union, and its completion is the
official von Neumann algebra of the tower.

## Main results

* `Published2.Links.FiniteTower.towerEquiv`: the sequences are the official towers.
* `Published2.Links.FiniteTower.unionTrace_towerEquiv`: the traces on the union are equal.
* `Published2.Links.FiniteTower.carrierEquiv`, `carrierEquiv_of`: the von Neumann algebras, and the
  maps of the algebras of the tower into them.
* `Published2.Links.TracialGNS.carrierEquiv`: the same for any `*`-algebra with a tracial state.
-/

noncomputable section

universe u

namespace Published2.Links

open Canon

namespace TracialGNS

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (φ : BoundedTracialState A)

/-- The isomorphism of the Hilbert spaces carries left multiplications to left multiplications. -/
theorem conj_lmul (a : A) :
    (spaceEquiv φ).conjStarAlgEquiv (φ.lmul a) = (stateEquiv φ).leftMul a :=
  ContinuousLinearMap.ext fun ξ =>
    (spaceEquiv_lmul φ a _).trans (congrArg _ ((spaceEquiv φ).apply_symm_apply ξ))

/-- The isomorphism carries the operators of the completion in the proofs to those of the official
von Neumann algebra. -/
theorem conj_mem_iff (T : φ.Space →L[ℂ] φ.Space) :
    (spaceEquiv φ).conjStarAlgEquiv T ∈ (stateEquiv φ).leftMul.generatedVonNeumannAlgebra ↔
      T ∈ φ.factor := by
  have h : (spaceEquiv φ).conjStarAlgEquiv '' Set.range φ.lmul =
      Set.range (stateEquiv φ).leftMul := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext (conj_lmul φ))
  rw [Subfactor.factor_eq]
  have key := VonNeumannAlgebra.mem_generated_image_conjStarAlgEquiv (spaceEquiv φ)
    (Set.range φ.lmul) T
  rw [h] at key
  exact key

/-- The completion of a `*`-algebra with a tracial state is isomorphic to the official von Neumann
algebra that its left multiplications generate. -/
def carrierEquiv :
    φ.Carrier ≃⋆ₐ[ℂ] (stateEquiv φ).leftMul.generatedVonNeumannAlgebra.toStarSubalgebra :=
  StarAlgEquiv.ofStarAlgHom
    (((spaceEquiv φ).conjStarAlgEquiv.toStarAlgHom.comp φ.toOp).codRestrict _
      fun x => (conj_mem_iff φ _).2 (φ.toOp_mem x))
    (((spaceEquiv φ).conjStarAlgEquiv.symm.toStarAlgHom.comp
      (StarSubalgebra.subtype _)).codRestrict φ.factor.toStarSubalgebra
      fun y => (conj_mem_iff φ _).1 (by
        show (spaceEquiv φ).conjStarAlgEquiv ((spaceEquiv φ).conjStarAlgEquiv.symm _) ∈ _
        rw [StarAlgEquiv.apply_symm_apply]
        exact y.2))
    (StarAlgHom.ext fun x => Subtype.ext ((spaceEquiv φ).conjStarAlgEquiv.symm_apply_apply _))
    (StarAlgHom.ext fun y => Subtype.ext ((spaceEquiv φ).conjStarAlgEquiv.apply_symm_apply _))

/-- The isomorphism carries an element of the `*`-algebra to its left multiplication. -/
theorem carrierEquiv_of (a : A) :
    (carrierEquiv φ (φ.of a) : (stateEquiv φ).L2 →L[ℂ] (stateEquiv φ).L2) =
      (stateEquiv φ).leftMul a :=
  conj_lmul φ a

end TracialGNS

namespace FiniteTower

/-- The increasing sequences of finite-dimensional `*`-algebras with a compatible faithful trace in
the proofs are the official towers, with the same algebras, inclusions and traces. -/
def towerEquiv : Canon.FiniteSystem.{u} ≃ Published2.FiniteTower.{u} where
  toFun S :=
    { Level := S.alg
      incl := S.incl
      tr := S.levelTr
      isFaithfulTracialState := fun n =>
        ⟨S.levelTr_one n, S.levelTr_mul_comm n, (S.levelTrace n).map_star, S.levelTr_pos n⟩
      tr_incl := S.levelTr_incl }
  invFun T :=
    { alg := T.Level
      incl := T.incl
      levelTr := T.tr
      levelTr_one := fun n => (T.isFaithfulTracialState n).1
      levelTr_mul_comm := fun n => (T.isFaithfulTracialState n).2.1
      levelTr_pos := fun n => (T.isFaithfulTracialState n).2.2.2
      levelTr_incl := T.tr_incl }
  left_inv _ := rfl
  right_inv _ := rfl

variable (S : Canon.FiniteSystem.{u})

/-- The trace on the union of the algebras in the proofs is the official trace on the union. -/
theorem unionTrace_towerEquiv (x : S.Union) : (towerEquiv S).unionTrace x = S.unionTr x := rfl

private def completionEquiv :
    S.Carrier ≃⋆ₐ[ℂ] (TracialGNS.stateEquiv.symm (towerEquiv S).unionTrace).Carrier :=
  StarAlgEquiv.refl ℂ S.state.Carrier

/-- The completion of a tower in the proofs is isomorphic to the official von Neumann algebra of the
tower. -/
def carrierEquiv : S.Carrier ≃⋆ₐ[ℂ] (towerEquiv S).vonNeumannAlgebra.toStarSubalgebra :=
  (completionEquiv S).trans
    (TracialGNS.carrierEquiv (TracialGNS.stateEquiv.symm (towerEquiv S).unionTrace))

/-- The isomorphism carries an element of an algebra of the tower to its left multiplication. -/
theorem carrierEquiv_of (n : ℕ) (a : S.alg n) :
    (carrierEquiv S (S.of n a) : (towerEquiv S).unionTrace.L2 →L[ℂ] (towerEquiv S).unionTrace.L2) =
      (towerEquiv S).unionTrace.leftMul ((towerEquiv S).toUnion n a) :=
  TracialGNS.carrierEquiv_of (TracialGNS.stateEquiv.symm (towerEquiv S).unionTrace)
    ((towerEquiv S).toUnion n a)

end FiniteTower

end Published2.Links
