/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Filling
import Canon.Lemmas.HQFT.StateSum.Marks
import Canon.Lemmas.StateSum.InvariantBridge
import Canon.Lemmas.StateSum.IsoEquivalence
import Canon.Lemmas.StateSum.TracePairing

/-!
# Fillings with other representatives of the simple objects

Dual pairs of morphisms of representatives of the simple objects of a graded category give dual
pairs at isomorphic representatives.  The colourings correspond, and the values of fillings are the
same.

## Main definitions

* `HQFT.StateSum.Reps.carry`: the dual pairs at isomorphic representatives.
* `HQFT.StateSum.Mark.carryCol`: the colourings with isomorphic representatives.

## Main results

* `HQFT.StateSum.Filling.value_carry`: the values of fillings.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open _root_.StateSum (isoVec isoCovec)

universe u w w' v₁ u₁ v'

noncomputable section

/-- A state sum with renamed labels. -/
theorem StateSum.positionalSum_comp_equiv {k J J' I₀ V : Type*} [Field k] [LT V] [DecidableEq V]
    (gp gn : StateSum.TetWeights k J I₀) (Q : Set V) (de : V → V → J → k)
    (wt : V → V → V → I₀ → k) (K : PreAbstractSimplicialComplex V) [K.IsOrdered]
    (P : Set (Fin 4 → V)) (σ : J' ≃ J) :
    StateSum.positionalSum (fun a b c d e f => gp (σ a) (σ b) (σ c) (σ d) (σ e) (σ f))
      (fun a b c d e f => gn (σ a) (σ b) (σ c) (σ d) (σ e) (σ f)) Q (fun u v j => de u v (σ j)) wt
        K P = StateSum.positionalSum gp gn Q de wt K P := by
  classical
  rw [positionalSum, positionalSum, ← finsum_comp_equiv (Equiv.piCongrRight fun _ : K.OrdEdge => σ)]
  refine finsum_congr fun ℓ => congrArg (· * _) (finsum_congr fun s => congrArg (· * _)
    (finprod_congr fun τ => ?_))
  refine if_congr Iff.rfl rfl ?_
  unfold tetScalar
  split_ifs <;> rfl

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) (e : ∀ a, Fin (n a) ≃ Fin (R.n a))
  (f : ∀ a i, S a i ≅ R.S a (e a i))

namespace Reps

omit hS in
include f in
/-- Isomorphic representatives have the same numbers of states. -/
theorem finrank_carry (a b c : Σ g, Fin (n g)) :
    Module.finrank k (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2) =
      R.rank (Equiv.sigmaCongrRight e a) (Equiv.sigmaCongrRight e b) (Equiv.sigmaCongrRight e c) :=
  LinearEquiv.finrank_eq (Linear.homCongr k (f b.1 b.2) (f a.1 a.2 ⊗ᵢ f c.1 c.2))

/-- The dual pairs at isomorphic representatives. -/
def carry : Reps k γ where
  n := n
  S := S
  isRepresentative := hS
  B a b c i := isoVec (f a.1 a.2) (f b.1 b.2) (f c.1 c.2)
    (R.B (Equiv.sigmaCongrRight e a) (Equiv.sigmaCongrRight e b) (Equiv.sigmaCongrRight e c) i)
  B' a b c i := isoCovec (f a.1 a.2) (f b.1 b.2) (f c.1 c.2)
    (R.B' (Equiv.sigmaCongrRight e a) (Equiv.sigmaCongrRight e b) (Equiv.sigmaCongrRight e c) i)
  isDualPair a b c := by
    have h := R.isDualPair (Equiv.sigmaCongrRight e a) (Equiv.sigmaCongrRight e b)
      (Equiv.sigmaCongrRight e c)
    have key : ∀ r (_ : r = R.rank (Equiv.sigmaCongrRight e a) (Equiv.sigmaCongrRight e b)
        (Equiv.sigmaCongrRight e c)), TensorNetwork.IsDualPair
          (_root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) (S b.1 b.2)
            (S a.1 a.2 ⊗ S c.1 c.2))
          (fun i : Fin r => isoVec (f a.1 a.2) (f b.1 b.2) (f c.1 c.2)
            (R.B (Equiv.sigmaCongrRight e a) (Equiv.sigmaCongrRight e b)
              (Equiv.sigmaCongrRight e c) i))
          (fun i => isoCovec (f a.1 a.2) (f b.1 b.2) (f c.1 c.2)
            (R.B' (Equiv.sigmaCongrRight e a) (Equiv.sigmaCongrRight e b)
              (Equiv.sigmaCongrRight e c) i)) := by
      rintro _ rfl
      exact _root_.StateSum.isDualPair_isoVec_isoCovec
        (fun _ _ => _root_.StateSum.sphericalTrace_comp_comm k) _ _ _ _ _ h
    exact key _ (R.finrank_carry e f a b c)
  B_eq_zero a b c i hi := by
    rw [R.B_eq_zero _ _ _ i ((R.finrank_carry e f a b c).symm.trans_le hi)]
    exact (congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero
  B'_eq_zero a b c i hi := by
    rw [R.B'_eq_zero _ _ _ i ((R.finrank_carry e f a b c).symm.trans_le hi)]
    exact (congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero

/-- The positive tetrahedron has the same weights at isomorphic representatives. -/
theorem gp_carry : (R.carry hS e f).gp = fun a b c a' b' c' => R.gp (Equiv.sigmaCongrRight e a)
    (Equiv.sigmaCongrRight e b) (Equiv.sigmaCongrRight e c) (Equiv.sigmaCongrRight e a')
      (Equiv.sigmaCongrRight e b') (Equiv.sigmaCongrRight e c') := by
  funext a b c a' b' c' i0 i1 i2 i3
  exact _root_.StateSum.posWeight_isoVec_isoCovec
    (fun _ _ => _root_.StateSum.sphericalTrace_comp_comm k) _ _ _ _ _ _ _ _ _ _

/-- The negative tetrahedron has the same weights at isomorphic representatives. -/
theorem gn_carry : (R.carry hS e f).gn = fun a b c a' b' c' => R.gn (Equiv.sigmaCongrRight e a)
    (Equiv.sigmaCongrRight e b) (Equiv.sigmaCongrRight e c) (Equiv.sigmaCongrRight e a')
      (Equiv.sigmaCongrRight e b') (Equiv.sigmaCongrRight e c') := by
  funext a b c a' b' c' i0 i1 i2 i3
  exact _root_.StateSum.negWeight_isoVec_isoCovec
    (fun _ _ => _root_.StateSum.sphericalTrace_comp_comm k) _ _ _ _ _ _ _ _ _ _

/-- Isomorphic representatives have the same weights. -/
theorem weight_carry (j : (R.carry hS e f).Label) :
    (R.carry hS e f).weight j = R.weight (Equiv.sigmaCongrRight e j) := by
  have h := _root_.StateSum.tr_conj_iso (fun _ _ => _root_.StateSum.sphericalTrace_comp_comm k)
    (f j.1 j.2) (𝟙 _)
  rw [Category.id_comp, Iso.hom_inv_id] at h
  exact h

end Reps

variable {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)

/-- The colourings with isomorphic representatives. -/
def Mark.carryCol {M : XManifold.{u} X x 2} (m : Mark x M) :
    m.Col φ (R.carry hS e f) ≃ m.Col φ R :=
  Equiv.sigmaCongr (Equiv.piCongrRight fun _ => e _) fun _ => Equiv.piCongrRight fun _ =>
    finCongr (R.finrank_carry e f _ _ _)

/-- The colourings with isomorphic representatives are kept by restriction along an embedding of
marks. -/
theorem Mark.carryCol_restrictCol {M N : XManifold.{u} X x 2} {m : Mark x M} {m' : Mark x N}
    {ι : Fin m.T.numVertices → Fin m'.T.numVertices}
    (hι : IsOrdEmbedding ι m.T.complex.toPreAbstractSimplicialComplex
      m'.T.complex.toPreAbstractSimplicialComplex)
    (hdeg : ∀ e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      m'.deg φ (ι e.1.1) (ι e.1.2) = m.deg φ e.1.1 e.1.2) (c : m'.Col φ (R.carry hS e f)) :
    m.carryCol R hS e f φ (Mark.restrictCol hι hdeg c) =
      Mark.restrictCol hι hdeg (m'.carryCol R hS e f φ c) := by
  have h : ∀ {a b : G} (h : a = b) (i : Fin (n a)),
      (e b (Fin.cast (congrArg n h) i) : ℕ) = e a i := by
    rintro a _ rfl i
    rfl
  exact Mark.col_ext (fun d => h (hdeg d) _) fun t => rfl

namespace Filling

variable {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
  (F : Filling W a b)

/-- The weights of the edges with isomorphic representatives. -/
theorem edgeWeight_carry (c₀ : a.Col φ (R.carry hS e f)) (c₁ : b.Col φ (R.carry hS e f)) :
    F.edgeWeight φ (R.carry hS e f) c₀ c₁ = fun u v j =>
      F.edgeWeight φ R (a.carryCol R hS e f φ c₀) (b.carryCol R hS e f φ c₁) u v
        (Equiv.sigmaCongrRight e j) := by
  classical
  funext u v
  let F' : (R.Label → k) → (R.carry hS e f).Label → k := fun w j => w (Equiv.sigmaCongrRight e j)
  change _ = F' (F.edgeWeight φ R _ _ u v)
  unfold edgeWeight
  refine (congrFun (congrArg₂ (Function.extend _) ?_ (funext fun p => ?_)) (u, v)).trans
    (Function.apply_extend F' _ _ _).symm
  · exact funext fun d => funext fun j => if_congr (Equiv.apply_eq_iff_eq _).symm rfl rfl
  · rw [Function.comp_apply, Function.apply_extend F']
    refine congrFun (congrArg₂ (Function.extend _) ?_ ?_) p
    · exact funext fun d => funext fun j => if_congr (Equiv.apply_eq_iff_eq _).symm
        (R.weight_carry hS e f j) rfl
    · exact funext fun p => funext fun j => if_congr Iff.rfl (R.weight_carry hS e f j) rfl

/-- **The value of a filling with isomorphic representatives** is the same. -/
theorem value_carry : F.value φ (R.carry hS e f) =
    (F.value φ R).submatrix (b.carryCol R hS e f φ) (a.carryCol R hS e f φ) := by
  funext c₁ c₀
  unfold value
  rw [R.gp_carry, R.gn_carry, F.edgeWeight_carry]
  refine congrArg₂ (· * ·) (congrArg (·⁻¹ ^ _) ?_) (_root_.StateSum.positionalSum_comp_equiv _ _ _ _
    _ _ _ (Equiv.sigmaCongrRight e))
  exact (_root_.StateSum.categoryDim_eq_of_equiv k (e 1) fun i => ⟨f 1 i⟩).symm

end Filling

end HQFT.StateSum

end
