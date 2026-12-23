/-
The tensor product of the ground field with the bimodule of a cup on the right of a red strand.
-/
import Canon.Lemmas.FoamCategories.Webster.FundamentalCupValue
import Canon.Lemmas.KhovanovStudies.WebsterCapBeside.Block
import Canon.Lemmas.KhovanovStudies.WebsterSMove.OneStrand

/-!
# The simple of the middle position

For three red strands of weight one and the cup that joins the second and the third, the tensor
product of the ground field with the bimodule of the cup is a line in degree `0`, fixed by the
idempotent of the position between the ends: the simple module of that position.

## Main results

* `KhovanovStudies.WebsterSMove.exists_cupGenerator`
-/

universe u

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

noncomputable section

namespace KhovanovStudies.WebsterSMove

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open WebsterCapBeside (allOnes)
open TensorProductAlgebra (regularZero)
open RightGradedModuleCat.GradedBimodule (tmulHom balanced_ext)

section Generic

variable {k : Type u} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)

/-- If the bimodule and the module are spanned by one element each over scalars, so is the tensor
product. -/
theorem exists_smul_tensorOf (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ)
    (M : GradedModuleCatB 𝒜) {m : M} (hm : ∀ z : M, ∃ r : k, algebraMap k A r • m = z)
    {p : P.carrier} (hp : ∀ y : P.carrier, ∃ r : k, algebraMap k A r • p = y)
    (x : (bimoduleFunctor φ hφ ψ hψ P).obj M) :
    ∃ r : k, algebraMap k B r • tensorOf φ hφ ψ hψ P M m p = x := by
  let t := tensorOf φ hφ ψ hψ P M m p
  let R : AddSubgroup ((bimoduleFunctor φ hφ ψ hψ P).obj M) :=
    ((smulAddHom B ((bimoduleFunctor φ hφ ψ hψ P).obj M)).flip t |>.comp
      (algebraMap k B).toAddMonoidHom).range
  show x ∈ R
  have key : ∀ (z : M) (y : P.carrier), tensorOf φ hφ ψ hψ P M z y ∈ R := by
    intro z y
    obtain ⟨a, rfl⟩ := hm z
    obtain ⟨c, rfl⟩ := hp y
    refine ⟨a * c, ?_⟩
    show algebraMap k B (a * c) • t = _
    refine (tensorOf_scalar φ hφ ψ hψ P M (a * c) m p).2.trans (Eq.symm ?_)
    refine (tensorOf_scalar φ hφ ψ hψ P M a m _).1.trans (congrArg _ ?_)
    rw [map_mul, mul_smul]
  have h : ∀ w, (QuotientAddGroup.mk' R) w = 0 := fun w => DFunLike.congr_fun
    (balanced_ext (A := A) (M := ((toRight φ hφ).obj M : Type u)) (P := P.carrier)
      (f := QuotientAddGroup.mk' R) (g := 0) fun z y =>
        (QuotientAddGroup.eq_zero_iff _).2 (key z y)) w
  exact (QuotientAddGroup.eq_zero_iff x).1 (h x)

end Generic

variable {I k : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (i : I)

/-- The tensor product of the ground field with the bimodule of the cup. -/
abbrev cupSimple : Mod C Q D (allOnes (I := I) 1)
    ((0 : Multiset I) + capContent C [i] (allOnes 1) (1 : Fin 2)) :=
  haveI := finite_cupBimodule C D Q [i] (allOnes (I := I) 1) (1 : Fin 2) 0
  (tensorWith (cupBimodule C Q D [i] (allOnes 1) (1 : Fin 2) 0)).obj
    (regularZero (form C D) (symmetrizer C D) Q (allOnes (I := I) 1 ∘ gapSkip (1 : Fin 2)))

omit [Fintype I] in
/-- **The tensor product is a line in degree `0` at the middle position.** -/
theorem exists_cupGenerator : ∃ x : (cupSimple C D Q i).obj,
    x ∈ (cupSimple C D Q i).obj.deg 0 ∧
    (show TensorProductAlgebra Q (allOnes (I := I) 1)
      ((0 : Multiset I) + capContent C [i] (allOnes 1) (1 : Fin 2)) from posIdem Q 1 i 2) • x = x ∧
    x ≠ 0 ∧ ∀ y : (cupSimple C D Q i).obj, ∃ r : k, algebraMap k
      (TensorProductAlgebra Q (allOnes (I := I) 1)
        ((0 : Multiset I) + capContent C [i] (allOnes 1) (1 : Fin 2))) r • x = y := by
  have hfin : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q
      (allOnes (I := I) 1 ∘ gapSkip (1 : Fin 2)) (0 : Multiset I))
      (bimoduleOfLeft (TensorProductAlgebra.flipHom Q (allOnes (I := I) 1))
        (unop_flipHom_mem C Q D)
        (coevaluationBimodule C Q D [i] (allOnes 1) (1 : Fin 2) 0)).carrier) :=
    finite_cupBimodule C D Q [i] (allOnes (I := I) 1) (1 : Fin 2) 0
  let T := WebsterCapBeside.CapAlgebra Q i (1 : Fin 2) C
  let A := TensorProductAlgebra Q (allOnes (I := I) 1 ∘ gapSkip (1 : Fin 2)) (0 : Multiset I)
  let N := coevaluationBimodule C Q D [i] (allOnes (I := I) 1) (1 : Fin 2) 0
  let S : Submodule T T :=
    Submodule.span T (capKilled C Q D [i] (allOnes 1) (1 : Fin 2) 0 : Set T)
  let p : N := S.mkQ (1 : T)
  have hclass : ∀ z : T, S.mkQ z = S.mkQ (WebsterCapBeside.value Q i 1 C z • (1 : T)) := fun z =>
    (Submodule.Quotient.eq S).2 (WebsterCapBeside.sub_value_smul_one_mem Q i 1 C D z)
  have hne : p ≠ 0 := fun h => one_ne_zero ((map_one (WebsterCapBeside.value Q i 1 C)).symm.trans
    (WebsterCapBeside.value_eq_zero_of_mem_span Q i 1 C D
      ((Submodule.Quotient.mk_eq_zero S).1 h)))
  have hb : boxShift C [i] (allOnes (I := I) 1 (Fin.castSucc (1 : Fin 2))) = 0 :=
    Nat.mul_zero (C.d i)
  have hp0 : p ∈ N.deg 0 := by
    refine ⟨(1 : T), ?_, rfl⟩
    show (1 : T) ∈ (GradedModuleCatB.regular
      (capGrading C Q D [i] (allOnes 1) (1 : Fin 2) (0 : Multiset I))).deg (0 - -_)
    rw [hb, Nat.cast_zero, mul_zero, neg_zero, sub_zero]
    exact tmul_mem_sumGrading _ _ (TensorProductAlgebra.one_mem_grading Q _ _ _)
      (TensorProductAlgebra.one_mem_grading Q _ _ _)
  have hfix : ((1 : A) ⊗ₜ[k]
      (show TensorProductAlgebra Q (allOnes (I := I) 1)
        ((0 : Multiset I) + capContent C [i] (allOnes 1) (1 : Fin 2)) from posIdem Q 1 i 2)) • p =
      p := by
    refine (S.mkQ.map_smul _ _).symm.trans ((hclass _).trans ?_)
    refine congrArg S.mkQ ?_
    rw [smul_eq_mul, mul_one]
    refine (congrArg (· • (1 : T)) ?_).trans (one_smul k _)
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul]
    exact (WebsterCapBeside.positionCharacter_idem Q _ i _ _ _ _).trans
      (if_pos (StendhalTriple.pos_onePos (by omega)))
  have hA : Function.Surjective (algebraMap k A) :=
    (TensorProductAlgebra.algebraMap_zero_bijective Q _).2
  refine ⟨tensorOf (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q (allOnes (I := I) 1)) (unop_flipHom_mem C Q D)
    (bimoduleOfLeft (TensorProductAlgebra.flipHom Q (allOnes (I := I) 1))
      (unop_flipHom_mem C Q D) N) (GradedModuleCatB.regular _) (1 : A) p, ?_, ?_, ?_, fun y => ?_⟩
  · have h := tensorOf_mem_deg (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q (allOnes (I := I) 1)) (unop_flipHom_mem C Q D)
      (bimoduleOfLeft (TensorProductAlgebra.flipHom Q (allOnes (I := I) 1))
        (unop_flipHom_mem C Q D) N) (GradedModuleCatB.regular _) (m := (1 : A)) (a := 0)
      (TensorProductAlgebra.one_mem_grading Q _ _ _) hp0
    rwa [zero_add (0 : ℤ)] at h
  · refine smul_tensorOf_bimoduleOfLeft _ _ _ _ _ _ _ _ _ ?_
    refine (congrArg (fun b => ((1 : A) ⊗ₜ[k] b) • p) ?_).trans hfix
    exact TensorProductAlgebra.flip_flip Q _ _
  · refine tensorOf_ne_zero _ _ _ _ _ hA _ _ (fun r hr => ?_) _ hne
    refine (TensorProductAlgebra.algebraMap_zero_bijective Q
      (allOnes (I := I) 1 ∘ gapSkip (1 : Fin 2))).1 ?_
    rw [map_zero, ← mul_one (algebraMap k A r)]
    exact hr
  · refine exists_smul_tensorOf _ _ _ _ _ _ (fun z => ?_) (fun q => ?_) y
    · obtain ⟨r, rfl⟩ := hA (show A from z)
      exact ⟨r, mul_one (algebraMap k A r)⟩
    · obtain ⟨z, rfl⟩ := S.mkQ_surjective q
      refine ⟨WebsterCapBeside.value Q i 1 C z, ?_⟩
      refine ((S.mkQ.map_smul _ _).symm.trans (congrArg S.mkQ ?_)).trans (hclass z).symm
      rw [smul_eq_mul, mul_one, ← Algebra.algebraMap_eq_smul_one]
      rfl

end KhovanovStudies.WebsterSMove

end
