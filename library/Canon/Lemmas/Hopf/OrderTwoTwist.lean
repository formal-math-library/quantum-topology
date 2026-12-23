/-
A twist of order two of the group algebra of the symmetric group on three letters.
-/
import Canon.Lemmas.Hopf.TensorLegs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Tactic.Module

/-!
# A quasi-bialgebra that is not commutative and whose associator is not central

The group algebra `H = 𝔽₅[S₃]` of the symmetric group on three letters is a bialgebra.  For the
transpositions `σ = (0 1)` and `τ = (1 2)` the element `J = 3 (1 + σ ⊗ 1 + 1 ⊗ τ - σ ⊗ τ)` of
`H ⊗ H` is a twist of order two (`3 = 1 / 2` in `𝔽₅`), so twisting by it gives a
quasi-bialgebra on `H`, with the comultiplication `Hopf.OrderTwoTwist.comul`, the counit
`Hopf.OrderTwoTwist.counit` and the associator `Hopf.OrderTwoTwist.associator`.  The associator
does not satisfy quasi-coassociativity with the two sides exchanged
(`comul_associator_flipped_ne`), and the pentagon identity fails with the outer factors of the right
side exchanged (`pentagon_flipped_ne`): both are seen in matrices of rank two and four.
-/

open scoped TensorProduct Kronecker

namespace Hopf

namespace OrderTwoTwist

set_option maxSynthPendingDepth 2

/-- The group algebra `𝔽₅[S₃]`. -/
abbrev GroupAlg : Type := MonoidAlgebra (ZMod 5) (Equiv.Perm (Fin 3))

/-- The transposition `σ = (0 1)` in the group algebra. -/
noncomputable def s : GroupAlg := MonoidAlgebra.of (ZMod 5) _ (Equiv.swap 0 1)

/-- The transposition `τ = (1 2)` in the group algebra. -/
noncomputable def t : GroupAlg := MonoidAlgebra.of (ZMod 5) _ (Equiv.swap 1 2)

/-- The square of `σ` is `1`. -/
theorem s_mul_s : s * s = 1 := by
  rw [s, ← map_mul, Equiv.swap_mul_self, map_one]

/-- The square of `τ` is `1`. -/
theorem t_mul_t : t * t = 1 := by
  rw [t, ← map_mul, Equiv.swap_mul_self, map_one]

/-- The element `J = 3 (1 + σ ⊗ 1 + 1 ⊗ τ - σ ⊗ τ)`. -/
noncomputable def elt : GroupAlg ⊗[ZMod 5] GroupAlg :=
  (3 : ZMod 5) • (1 ⊗ₜ[ZMod 5] 1 + s ⊗ₜ[ZMod 5] 1 + 1 ⊗ₜ[ZMod 5] t - s ⊗ₜ[ZMod 5] t)

/-- The element `J` is its own inverse. -/
theorem elt_mul_self : elt * elt = 1 := by
  rw [elt, smul_mul_smul_comm]
  simp only [mul_add, add_mul, mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, s_mul_s, t_mul_t]
  rw [Algebra.TensorProduct.one_def]
  match_scalars <;> decide

/-- The element `J` as a unit. -/
noncomputable def twist : (GroupAlg ⊗[ZMod 5] GroupAlg)ˣ :=
  ⟨elt, elt, elt_mul_self, elt_mul_self⟩

/-- The comultiplication of the group algebra. -/
noncomputable abbrev baseComul : GroupAlg →ₐ[ZMod 5] GroupAlg ⊗[ZMod 5] GroupAlg :=
  Bialgebra.comulAlgHom (ZMod 5) GroupAlg

/-- The counit of the group algebra, which the twist does not change. -/
noncomputable abbrev counit : GroupAlg →ₐ[ZMod 5] ZMod 5 :=
  Bialgebra.counitAlgHom (ZMod 5) GroupAlg

/-- The comultiplication of a permutation. -/
theorem comul_of (x : Equiv.Perm (Fin 3)) :
    baseComul (MonoidAlgebra.of (ZMod 5) _ x) =
      MonoidAlgebra.of (ZMod 5) _ x ⊗ₜ[ZMod 5] MonoidAlgebra.of (ZMod 5) _ x :=
  (MonoidAlgebra.isGroupLikeElem_of (R := ZMod 5) (A := ZMod 5) x).comul_eq_tmul_self

/-- The counit of a permutation. -/
theorem counit_of (x : Equiv.Perm (Fin 3)) : counit (MonoidAlgebra.of (ZMod 5) _ x) = 1 :=
  (MonoidAlgebra.isGroupLikeElem_of (R := ZMod 5) (A := ZMod 5) x).counit_eq_one

/-- The element `J` is normalised on the left: `(ε ⊗ id)(J) = 1`. -/
theorem lid_map_counit_twist : Algebra.TensorProduct.lid (ZMod 5) GroupAlg
    (Algebra.TensorProduct.map counit (AlgHom.id (ZMod 5) GroupAlg) twist.val) = 1 := by
  simp only [twist, elt, map_smul, map_sub, map_add, Algebra.TensorProduct.map_tmul, map_one,
    Algebra.TensorProduct.lid_tmul, s, t, counit_of, AlgHom.id_apply, one_smul]
  match_scalars <;> decide

/-- The element `J` is normalised on the right: `(id ⊗ ε)(J) = 1`. -/
theorem rid_map_counit_twist : Algebra.TensorProduct.rid (ZMod 5) (ZMod 5) GroupAlg
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 5) GroupAlg) counit twist.val) = 1 := by
  simp only [twist, elt, map_smul, map_sub, map_add, Algebra.TensorProduct.map_tmul, map_one,
    Algebra.TensorProduct.rid_tmul, s, t, counit_of, AlgHom.id_apply, one_smul]
  match_scalars <;> decide

/-- The comultiplication of the group algebra is coassociative. -/
theorem baseComul_coassoc (h : GroupAlg) :
    comulLast GroupAlg baseComul (baseComul h) * (1 : ((GroupAlg ⊗[ZMod 5] GroupAlg) ⊗[ZMod 5]
      GroupAlg)ˣ).val = (1 : ((GroupAlg ⊗[ZMod 5] GroupAlg) ⊗[ZMod 5] GroupAlg)ˣ).val *
        Algebra.TensorProduct.map baseComul (AlgHom.id (ZMod 5) GroupAlg) (baseComul h) := by
  rw [Units.val_one, mul_one, one_mul]
  exact Coalgebra.coassoc_symm_apply (R := ZMod 5) h

/-- The left counit law of the group algebra. -/
theorem counit_baseComul (h : GroupAlg) : Algebra.TensorProduct.lid (ZMod 5) GroupAlg
    (Algebra.TensorProduct.map counit (AlgHom.id (ZMod 5) GroupAlg) (baseComul h)) = h := by
  have h1 : Algebra.TensorProduct.map counit (AlgHom.id (ZMod 5) GroupAlg) (baseComul h) =
      1 ⊗ₜ[ZMod 5] h :=
    Coalgebra.rTensor_counit_comul (R := ZMod 5) h
  rw [h1]
  simp

/-- The right counit law of the group algebra. -/
theorem baseComul_counit (h : GroupAlg) : Algebra.TensorProduct.rid (ZMod 5) (ZMod 5) GroupAlg
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 5) GroupAlg) counit (baseComul h)) = h := by
  have h1 : Algebra.TensorProduct.map (AlgHom.id (ZMod 5) GroupAlg) counit (baseComul h) =
      h ⊗ₜ[ZMod 5] 1 :=
    Coalgebra.lTensor_counit_comul (R := ZMod 5) h
  rw [h1]
  simp

/-- The comultiplication `x ↦ J⁻¹ Δ(x) J` of the twist of the group algebra by `J`. -/
noncomputable def comul : GroupAlg →ₐ[ZMod 5] GroupAlg ⊗[ZMod 5] GroupAlg :=
  conjHom baseComul twist

/-- The associator `(1 ⊗ J)⁻¹ (id ⊗ Δ)(J)⁻¹ (Δ ⊗ id)(J) (J ⊗ 1)` of the twist of the group algebra
by `J`. -/
noncomputable def associator : ((GroupAlg ⊗[ZMod 5] GroupAlg) ⊗[ZMod 5] GroupAlg)ˣ :=
  (Units.map (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight :
      GroupAlg →ₐ[ZMod 5] GroupAlg ⊗[ZMod 5] GroupAlg) (AlgHom.id (ZMod 5) GroupAlg)).toMonoidHom
      twist)⁻¹ *
    (Units.map (comulLast GroupAlg baseComul).toMonoidHom twist)⁻¹ * 1 *
    Units.map (Algebra.TensorProduct.map baseComul (AlgHom.id (ZMod 5) GroupAlg)).toMonoidHom
      twist *
    Units.map (Algebra.TensorProduct.includeLeft : GroupAlg ⊗[ZMod 5] GroupAlg →ₐ[ZMod 5]
      (GroupAlg ⊗[ZMod 5] GroupAlg) ⊗[ZMod 5] GroupAlg).toMonoidHom twist

/-- Quasi-coassociativity of the twist. -/
theorem comul_associator (h : GroupAlg) : comulLast GroupAlg comul (comul h) * associator.val =
    associator.val * Algebra.TensorProduct.map comul (AlgHom.id (ZMod 5) GroupAlg) (comul h) :=
  twist_comul_associator baseComul 1 twist baseComul_coassoc rfl h

/-- The pentagon identity of the twist. -/
theorem pentagon : comulLast (GroupAlg ⊗[ZMod 5] GroupAlg) comul associator.val *
      Algebra.TensorProduct.map (Algebra.TensorProduct.map comul (AlgHom.id (ZMod 5) GroupAlg))
        (AlgHom.id (ZMod 5) GroupAlg) associator.val =
    Algebra.TensorProduct.map (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight :
        GroupAlg →ₐ[ZMod 5] GroupAlg ⊗[ZMod 5] GroupAlg) (AlgHom.id (ZMod 5) GroupAlg))
        (AlgHom.id (ZMod 5) GroupAlg) associator.val *
      Algebra.TensorProduct.map (comulLast GroupAlg comul) (AlgHom.id (ZMod 5) GroupAlg)
        associator.val * associator.val ⊗ₜ[ZMod 5] (1 : GroupAlg) :=
  congrArg Units.val (twist_pentagon baseComul 1 twist baseComul_coassoc
    (by simp only [Units.val_one, map_one, mul_one]) (Φ' := associator) rfl)

/-- The left counit law of the twist. -/
theorem counit_comul (h : GroupAlg) : Algebra.TensorProduct.lid (ZMod 5) GroupAlg
    (Algebra.TensorProduct.map counit (AlgHom.id (ZMod 5) GroupAlg) (comul h)) = h :=
  twist_counit_comul baseComul twist counit counit_baseComul lid_map_counit_twist h

/-- The right counit law of the twist. -/
theorem comul_counit (h : GroupAlg) : Algebra.TensorProduct.rid (ZMod 5) (ZMod 5) GroupAlg
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 5) GroupAlg) counit (comul h)) = h :=
  twist_comul_counit baseComul twist counit baseComul_counit rid_map_counit_twist h

/-- Normalisation of the associator of the twist. -/
theorem counit_associator : Algebra.TensorProduct.map
    ((Algebra.TensorProduct.rid (ZMod 5) (ZMod 5) GroupAlg).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id (ZMod 5) GroupAlg) counit))
    (AlgHom.id (ZMod 5) GroupAlg) associator.val = 1 :=
  twist_counit_associator baseComul 1 twist counit counit_baseComul baseComul_counit (by simp)
    lid_map_counit_twist rid_map_counit_twist (Φ' := associator) rfl

/-- The associator as a product of four images of `J`. -/
theorem associator_val :
    associator.val =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight :
          GroupAlg →ₐ[ZMod 5] GroupAlg ⊗[ZMod 5] GroupAlg) (AlgHom.id (ZMod 5) GroupAlg) elt *
        comulLast GroupAlg baseComul elt *
        Algebra.TensorProduct.map baseComul (AlgHom.id (ZMod 5) GroupAlg) elt *
        (Algebra.TensorProduct.includeLeft : GroupAlg ⊗[ZMod 5] GroupAlg →ₐ[ZMod 5]
          (GroupAlg ⊗[ZMod 5] GroupAlg) ⊗[ZMod 5] GroupAlg) elt := by
  show _ * _ * (1 : (GroupAlg ⊗[ZMod 5] GroupAlg) ⊗[ZMod 5] GroupAlg) * _ * _ = _
  rw [mul_one]
  rfl

/-- The values of the two-dimensional representation of `S₃` on permutations. -/
def repFun (x : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun i j => (if x i.castSucc = j.castSucc then 1 else 0) -
    if x i.castSucc = Fin.last 2 then 1 else 0

/-- The two-dimensional representation, as a homomorphism to matrices. -/
def rep : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) (ZMod 5) where
  toFun x := repFun x⁻¹
  map_one' := by decide
  map_mul' := by decide

/-- The sign character, with scalar matrices as values. -/
def signRep (ι : Type) [Fintype ι] [DecidableEq ι] :
    Equiv.Perm (Fin 3) →* Matrix ι ι (ZMod 5) :=
  ((algebraMap (ZMod 5) (Matrix ι ι (ZMod 5)) : ZMod 5 →+* Matrix ι ι (ZMod 5)).comp
      (Int.castRingHom (ZMod 5))).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign)

/-- The sign character on the group algebra, with scalar matrices as values. -/
noncomputable def signScalar (ι : Type) [Fintype ι] [DecidableEq ι] :
    GroupAlg →ₐ[ZMod 5] Matrix ι ι (ZMod 5) :=
  MonoidAlgebra.lift (ZMod 5) (Matrix ι ι (ZMod 5)) (Equiv.Perm (Fin 3)) (signRep ι)

/-- The values of the sign character commute with all matrices. -/
theorem commute_signScalar (ι : Type) [Fintype ι] [DecidableEq ι] (x : GroupAlg)
    (A : Matrix ι ι (ZMod 5)) : Commute A (signScalar ι x) := by
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    rw [signScalar, MonoidAlgebra.lift_of]
    exact (Algebra.commute_algebraMap_left ((Equiv.Perm.sign a : ℤ) : ZMod 5) A).symm
  | add f g hf hg => rw [map_add]; exact hf.add_right hg
  | smul r f hf => rw [map_smul]; exact hf.smul_right r

/-- The two-dimensional representation of the group algebra. -/
noncomputable def repAlg : GroupAlg →ₐ[ZMod 5] Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  MonoidAlgebra.lift (ZMod 5) (Matrix (Fin 2) (Fin 2) (ZMod 5)) (Equiv.Perm (Fin 3)) rep

/-- The representation `sign ⊗ rep ⊗ sign` of the threefold tensor power. -/
noncomputable def repThree :
    (GroupAlg ⊗[ZMod 5] GroupAlg) ⊗[ZMod 5] GroupAlg →ₐ[ZMod 5] Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.lift (signScalar (Fin 2)) repAlg fun x _ =>
      (commute_signScalar _ x _).symm)
    (signScalar (Fin 2)) fun _ y => commute_signScalar _ y _

/-- The representation on the first factor of `rep ⊗ rep`. -/
def repFst : Equiv.Perm (Fin 3) →* Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 5) where
  toFun x := rep x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
  map_one' := by rw [map_one, Matrix.one_kronecker_one]
  map_mul' x y := by rw [map_mul, ← Matrix.mul_kronecker_mul, one_mul]

/-- The representation on the second factor of `rep ⊗ rep`. -/
def repSnd : Equiv.Perm (Fin 3) →* Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 5) where
  toFun x := (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) ⊗ₖ rep x
  map_one' := by rw [map_one, Matrix.one_kronecker_one]
  map_mul' x y := by rw [map_mul, ← Matrix.mul_kronecker_mul, one_mul]

/-- The first factor of `rep ⊗ rep`, on the group algebra. -/
noncomputable def repFstAlg :
    GroupAlg →ₐ[ZMod 5] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 5) :=
  MonoidAlgebra.lift (ZMod 5) (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 5))
    (Equiv.Perm (Fin 3)) repFst

/-- The second factor of `rep ⊗ rep`, on the group algebra. -/
noncomputable def repSndAlg :
    GroupAlg →ₐ[ZMod 5] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 5) :=
  MonoidAlgebra.lift (ZMod 5) (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 5))
    (Equiv.Perm (Fin 3)) repSnd

/-- The two factors commute. -/
theorem commute_repFstAlg_repSndAlg (x y : GroupAlg) : Commute (repFstAlg x) (repSndAlg y) := by
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    induction y using MonoidAlgebra.induction_on with
    | of b =>
      simp only [repFstAlg, repSndAlg, MonoidAlgebra.lift_of, Commute, SemiconjBy]
      show rep a ⊗ₖ 1 * 1 ⊗ₖ rep b = 1 ⊗ₖ rep b * rep a ⊗ₖ 1
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, one_mul,
        mul_one]
    | add f g hf hg => rw [map_add]; exact hf.add_right hg
    | smul r f hf => rw [map_smul]; exact hf.smul_right r
  | add f g hf hg => rw [map_add]; exact hf.add_left hg
  | smul r f hf => rw [map_smul]; exact hf.smul_left r

/-- The representation `sign ⊗ rep ⊗ rep` of the threefold tensor power. -/
noncomputable def repFourInner : (GroupAlg ⊗[ZMod 5] GroupAlg) ⊗[ZMod 5] GroupAlg →ₐ[ZMod 5]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 5) :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.lift (signScalar _) repFstAlg fun x _ =>
      (commute_signScalar _ x _).symm)
    repSndAlg fun x y => by
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact Commute.zero_left _
      | tmul a b =>
        rw [Algebra.TensorProduct.lift_tmul]
        exact (commute_signScalar _ a _).symm.mul_left (commute_repFstAlg_repSndAlg b y)
      | add u v hu hv => rw [map_add]; exact hu.add_left hv

/-- The representation `sign ⊗ rep ⊗ rep ⊗ sign` of the fourfold tensor power. -/
noncomputable def repFour :
    ((GroupAlg ⊗[ZMod 5] GroupAlg) ⊗[ZMod 5] GroupAlg) ⊗[ZMod 5] GroupAlg →ₐ[ZMod 5]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 5) :=
  Algebra.TensorProduct.lift repFourInner (signScalar _) fun _ y => commute_signScalar _ y _

/-- The map `id ⊗ Δ` on a pure tensor, as a product. -/
theorem comulLast_tmul_eq_mul (A : Type) [Ring A] [Algebra (ZMod 5) A]
    (Δ : GroupAlg →ₐ[ZMod 5] GroupAlg ⊗[ZMod 5] GroupAlg) (a : A) (h : GroupAlg) :
    comulLast A Δ (a ⊗ₜ[ZMod 5] h) =
      (a ⊗ₜ[ZMod 5] (1 : GroupAlg)) ⊗ₜ[ZMod 5] (1 : GroupAlg) *
        (Algebra.TensorProduct.assoc (ZMod 5) (ZMod 5) (ZMod 5) A GroupAlg GroupAlg).symm.toAlgHom
          ((Algebra.TensorProduct.includeRight : GroupAlg ⊗[ZMod 5] GroupAlg →ₐ[ZMod 5]
            A ⊗[ZMod 5] (GroupAlg ⊗[ZMod 5] GroupAlg)) (Δ h)) := by
  rw [comulLast_tmul]
  refine (congrArg (Algebra.TensorProduct.assoc (ZMod 5) (ZMod 5) (ZMod 5) A GroupAlg
    GroupAlg).symm ?_).trans (map_mul _ (a ⊗ₜ[ZMod 5] (1 : GroupAlg ⊗[ZMod 5] GroupAlg)) _)
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]

/-- The element `1 ⊗ J` in the representation `sign ⊗ rep ⊗ sign`. -/
theorem repThree_one_tmul_elt :
    repThree (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight :
      GroupAlg →ₐ[ZMod 5] GroupAlg ⊗[ZMod 5] GroupAlg) (AlgHom.id (ZMod 5) GroupAlg) elt) =
      !![0, 1; 1, 0] := by
  simp only [elt, s, t, map_smul, map_sub, map_add, map_one, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply, Algebra.TensorProduct.one_def,
    repThree, Algebra.TensorProduct.lift_tmul, signScalar, repAlg, MonoidAlgebra.lift_of]
  decide

/-- The element `(id ⊗ Δ)(J)` in the representation `sign ⊗ rep ⊗ sign`. -/
theorem repThree_comulLast_elt :
    repThree (comulLast GroupAlg baseComul elt) = !![-1, 0; 1, 1] := by
  simp only [elt, s, t, map_mul, map_smul, map_sub, map_add, map_one, comul_of,
    comulLast_tmul_eq_mul, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_symm_tmul, repThree,
    Algebra.TensorProduct.lift_tmul, signScalar, repAlg, MonoidAlgebra.lift_of]
  decide

/-- The element `(Δ ⊗ id)(J)` in the representation `sign ⊗ rep ⊗ sign`. -/
theorem repThree_map_comul_elt :
    repThree (Algebra.TensorProduct.map baseComul (AlgHom.id (ZMod 5) GroupAlg) elt) =
      !![0, -1; -1, 0] := by
  simp only [elt, s, t, map_smul, map_sub, map_add, map_one, comul_of,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.one_def,
    repThree, Algebra.TensorProduct.lift_tmul, signScalar, repAlg, MonoidAlgebra.lift_of]
  decide

/-- The element `J ⊗ 1` in the representation `sign ⊗ rep ⊗ sign`. -/
theorem repThree_elt_tmul_one :
    repThree ((Algebra.TensorProduct.includeLeft : GroupAlg ⊗[ZMod 5] GroupAlg →ₐ[ZMod 5]
      (GroupAlg ⊗[ZMod 5] GroupAlg) ⊗[ZMod 5] GroupAlg) elt) = !![1, 0; -1, -1] := by
  simp only [elt, s, t, map_smul, map_sub, map_add, map_one,
    Algebra.TensorProduct.includeLeft_apply, repThree, Algebra.TensorProduct.lift_tmul,
    signScalar, repAlg, MonoidAlgebra.lift_of]
  decide

/-- The associator of the twist in the representation `sign ⊗ rep ⊗ sign`. -/
theorem repThree_associator : repThree associator.val = !![0, 1; -1, -1] := by
  rw [associator_val, map_mul, map_mul, map_mul, repThree_one_tmul_elt, repThree_comulLast_elt,
    repThree_map_comul_elt, repThree_elt_tmul_one]
  decide

/-- Quasi-coassociativity of the twist fails with the associator on the other sides:
`Φ (id ⊗ Δ)(Δ σ) ≠ (Δ ⊗ id)(Δ σ) Φ`. -/
theorem comul_associator_flipped_ne :
    associator.val * comulLast GroupAlg comul (comul s) ≠
      Algebra.TensorProduct.map comul (AlgHom.id (ZMod 5) GroupAlg) (comul s) *
        associator.val := by
  intro h
  have h' := congrArg repThree h
  rw [associator_val] at h'
  simp only [comul, twist, elt, s, t, conjHom_apply, Units.inv_mk, map_mul, map_smul, map_sub,
    map_add, comul_of, map_one, comulLast_tmul_eq_mul, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.assoc_symm_tmul, repThree, Algebra.TensorProduct.lift_tmul,
    signScalar, repAlg, MonoidAlgebra.lift_of] at h'
  revert h'
  decide

/-- The pentagon identity of the twist fails with the outer factors of its right side exchanged. -/
theorem pentagon_flipped_ne :
    comulLast (GroupAlg ⊗[ZMod 5] GroupAlg) comul associator.val *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.map comul (AlgHom.id (ZMod 5) GroupAlg))
          (AlgHom.id (ZMod 5) GroupAlg) associator.val ≠
      associator.val ⊗ₜ[ZMod 5] (1 : GroupAlg) *
        Algebra.TensorProduct.map (comulLast GroupAlg comul)
          (AlgHom.id (ZMod 5) GroupAlg) associator.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : GroupAlg →ₐ[ZMod 5] GroupAlg ⊗[ZMod 5] GroupAlg)
          (AlgHom.id (ZMod 5) GroupAlg)) (AlgHom.id (ZMod 5) GroupAlg) associator.val := by
  intro h
  have h' := congrArg repFour h
  rw [associator_val] at h'
  simp only [comul, twist, elt, s, t, conjHom_apply, Units.inv_mk, map_mul, map_smul, map_sub,
    map_add, comul_of, map_one, comulLast_tmul_eq_mul, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    AlgHom.id_apply, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.assoc_symm_tmul, repFour, repFourInner, Algebra.TensorProduct.lift_tmul,
    signScalar, repFstAlg, repSndAlg, MonoidAlgebra.lift_of] at h'
  revert h'
  decide

end OrderTwoTwist

end Hopf
