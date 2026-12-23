/-
The algebra of quantum differential operators on a quiver as an algebra in Rep_q(GL_d).
-/
import Canon.Lemmas.FurtherNotions.QuantumQuiver.LocalizedWeights
import Canon.Lemmas.FurtherNotions.QuiverTensor.MatrixWeights
import Canon.Lemmas.FurtherNotions.QuiverTensor.QuiverAction

/-!
# `D_q(Mat(Q, d))` as an algebra in `Rep_q(∏ GL_(d v))`

* `FurtherNotions.QuiverTensor.quiverObj q Q d`: the object, with its product.
* `FurtherNotions.QuiverTensor.quiverEquiv q Q d`: the algebra under it is `D_q(Mat(Q, d))`.
* `FurtherNotions.QuiverTensor.act_quiverEquiv`, `quiverEquiv_gen_mem`: the action of the quantum group
  and the weights of the generators.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius
open SourceTargetQuiver FurtherNotions.QuantumQuiver
open FurtherProofs.QuiverAzumaya hiding act_K_weightPiece act_E_mem_weightPiece
  act_F_mem_weightPiece
open scoped Coalgebra

namespace FurtherNotions.QuiverTensor

/-- An algebra is locally finite for an action if its generators lie in stable subspaces of finite
dimension. -/
theorem exists_finite_stable {H A : Type*} [Ring H] [Bialgebra ℂ H] [Ring A] [Algebra ℂ A]
    (M : Bialgebra.ModuleAlgebra ℂ H A) {s : Set A} (hs : Algebra.adjoin ℂ s = ⊤)
    (h : ∀ a ∈ s, ∃ W : Submodule ℂ A, a ∈ W ∧ Module.Finite ℂ W ∧ ∀ u, ∀ b ∈ W, M.act u b ∈ W)
    (a : A) : ∃ W : Submodule ℂ A, a ∈ W ∧ Module.Finite ℂ W ∧ ∀ u, ∀ b ∈ W, M.act u b ∈ W := by
  have ha : a ∈ Algebra.adjoin ℂ s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap z =>
    refine ⟨Submodule.span ℂ {1}, ?_, inferInstance, fun u b hb => ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ z (Submodule.mem_span_singleton_self _)
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [map_smul, M.act_one]
      exact Submodule.smul_mem _ t (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  | add a b _ _ ha hb =>
    obtain ⟨W, haW, _, hW⟩ := ha
    obtain ⟨U, hbU, _, hU⟩ := hb
    refine ⟨W ⊔ U, Submodule.add_mem_sup haW hbU, inferInstance, fun u x hx => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hW u y hy) (hU u z hz)
  | mul a b _ _ ha hb =>
    obtain ⟨W, haW, hf, hW⟩ := ha
    obtain ⟨U, hbU, hf', hU⟩ := hb
    refine ⟨W * U, Submodule.mul_mem_mul haW hbU, Module.Finite.iff_fg.2
      ((Module.Finite.iff_fg.1 hf).mul (Module.Finite.iff_fg.1 hf')), fun u x hx => ?_⟩
    refine (Submodule.mul_le (P := (W * U).comap (M.act u))).2 (fun y hy z hz => ?_) hx
    rw [Submodule.mem_comap, act_mul_of_comul _ (ℛ ℂ u).eq.symm]
    exact sum_mem fun i _ => Submodule.mul_mem_mul (hW _ y hy) (hU _ z hz)

variable (q : ℂˣ) (Q : SourceTargetQuiver.{0, 0}) [Fintype Q.I₀] [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] (d : Q.I₀ → ℕ)

/-- `D_q(Mat(Q, d))` is locally finite. -/
theorem quiverAction_locallyFinite (a : QuantumQuiverAlgebra q Q d) :
    ∃ W : Submodule ℂ (QuantumQuiverAlgebra q Q d), a ∈ W ∧ Module.Finite ℂ W ∧
      ∀ u, ∀ b ∈ W, (quiverAction q Q d).act u b ∈ W := by
  refine exists_finite_stable _ adjoin_range_entry_gen ?_ a
  rintro _ ⟨⟨x, i, j⟩, rfl⟩
  refine ⟨Submodule.span ℂ (Set.range fun y : Fin (d (Q.doubledSource x)) ×
    Fin (d (Q.doubledTarget x)) => QuantumQuiverAlgebra.gen q Q d x y.1 y.2),
    Submodule.subset_span ⟨(i, j), rfl⟩,
    Module.Finite.span_of_finite ℂ (Set.finite_range _), fun u b hb => ?_⟩
  refine (Submodule.span_le (p := (Submodule.span ℂ _).comap ((quiverAction q Q d).act u))).2 ?_ hb
  rintro _ ⟨y, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, quiverAction_gen]
  exact sum_mem fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)

/-- The part of `D_q(Mat(Q, d))` of a given weight. -/
abbrev quiverPiece (x : (Σ v, Fin (d v)) → ℤ) : Submodule ℂ (QuantumQuiverAlgebra q Q d) :=
  weightPiece (letter (QuantumQuiverAlgebra.gen q Q d)) letterWeight x

omit [LinearOrder Q.I₁] in
/-- The weights of the matrix of an arrow. -/
theorem hasMatrixWeights_arrow (x : Q.I₁ ⊕ Q.I₁) :
    HasMatrixWeights (kronRep (rowRep d q (Q.doubledSource x)) (colRep d q (Q.doubledTarget x)))
      fun y => Pi.single (slot d _ y.1) 1 + -Pi.single (slot d _ y.2) 1 :=
  hasMatrixWeights_rowRep.kron hasMatrixWeights_colRep

/-- **`D_q(Mat(Q, d))` is graded by weights.** -/
theorem isWeightGrading_quiverPiece :
    IsWeightGrading (quiverAction q Q d) (quiverPiece q Q d) := by
  have hdiag : ∀ (u : ProductUq d q) (e : Q.Entry d)
      (z : Fin (d (Q.doubledSource e.1)) × Fin (d (Q.doubledTarget e.1)) → ℂ),
      kronRep (rowRep d q _) (colRep d q _) u = diagonal z →
        (quiverAction q Q d).act u (letter (QuantumQuiverAlgebra.gen q Q d) e) =
          z e.2 • letter (QuantumQuiverAlgebra.gen q Q d) e := fun u e z hz => by
    refine (quiverAction_gen q Q d u e.1 e.2.1 e.2.2).trans ?_
    rw [hz, Fintype.sum_eq_single e.2, diagonal_apply_eq]
    · rfl
    · intro y hy
      rw [diagonal_apply_ne _ hy, zero_smul]
  have hshift : ∀ (u : ProductUq d q) (e : Q.Entry d) (r : (Σ v, Fin (d v)) → ℤ),
      (∀ y, kronRep (rowRep d q _) (colRep d q _) u y e.2 ≠ 0 →
        letterWeight (r := Q.doubledSource) (c := Q.doubledTarget) ⟨e.1, y⟩ = letterWeight e + r) →
        (quiverAction q Q d).act u (letter (QuantumQuiverAlgebra.gen q Q d) e) ∈
          quiverPiece q Q d (letterWeight e + r) := fun u e r hr => by
    refine (congrArg (· ∈ quiverPiece q Q d (letterWeight e + r))
      (quiverAction_gen q Q d u e.1 e.2.1 e.2.2)).mpr (sum_mem fun y _ => ?_)
    by_cases hy : kronRep (rowRep d q _) (colRep d q _) u y e.2 = 0
    · rw [hy, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (letter_mem_weightPiece (hr y hy))
  refine isWeightGrading_weightPiece adjoin_range_entry_gen ?_ (fun μ e => ?_) (fun i t e => ?_)
    (fun i r e => ?_) fun i r e => ?_
  · obtain ⟨ρ, hρ⟩ := exists_standardAction Q d q
    have hi := iSupIndep_map_weightPiece (isWeighted_gen hρ) (id : (Σ v, Fin (d v)) → _)
    refine fun x => Submodule.disjoint_def.2 fun a ha ha' => (Submodule.mem_bot _).1
      ((quotientMk_eq_zero _).1 (Submodule.disjoint_def.1 (hi x) (quotientMk ⊥ a) ⟨a, ha, rfl⟩ ?_))
    simp_rw [← Submodule.map_iSup]
    exact ⟨a, ha', rfl⟩
  · refine (hdiag _ e _ ((hasMatrixWeights_arrow q Q d e.1).K μ)).trans ?_
    rw [letterWeight, sub_eq_add_neg]
    rfl
  · refine (hdiag _ e _ ((hasMatrixWeights_arrow q Q d e.1).kBinomial i t)).trans ?_
    rw [letterWeight, sub_eq_add_neg]
    rfl
  · refine hshift _ e _ fun y hy => ?_
    rw [letterWeight, letterWeight, sub_eq_add_neg, sub_eq_add_neg]
    exact (hasMatrixWeights_arrow q Q d e.1).E i r y e.2 hy
  · rw [sub_eq_add_neg]
    refine hshift _ e _ fun y hy => ?_
    rw [letterWeight, letterWeight, sub_eq_add_neg, sub_eq_add_neg, ← sub_eq_add_neg _ (r • _)]
    exact (hasMatrixWeights_arrow q Q d e.1).F i r y e.2 hy

/-- **`D_q(Mat(Q, d))` in `Rep_q(∏ GL_(d v))`.** -/
def quiverObj : LocallyFiniteLusztigRep (vertexDatum d) ℂ q :=
  gradedRep (isWeightGrading_quiverPiece q Q d) (quiverAction_locallyFinite q Q d)

instance : CategoryTheory.MonObj (quiverObj q Q d) := gradedMonObj _ _

/-- The algebra under it is `D_q(Mat(Q, d))`. -/
def quiverEquiv : QuantumQuiverAlgebra q Q d ≃ₐ[ℂ] ModuliAlgebra.Carrier (quiverObj q Q d) where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' z := by
    have h : algebraMap ℂ (QuantumQuiverAlgebra q Q d) z =
        z • algebraMap ℂ (QuantumQuiverAlgebra q Q d) 1 := by
      rw [map_one, Algebra.algebraMap_eq_smul_one]
    exact h

/-- The action of the quantum group on it. -/
theorem act_quiverEquiv (u : ProductUq d q) (a : QuantumQuiverAlgebra q Q d) :
    (moduleAlgebraOfMonObj (quiverObj q Q d)).act u (quiverEquiv q Q d a) =
      quiverEquiv q Q d ((quiverAction q Q d).act u a) := rfl

/-- The weights of the generators. -/
theorem quiverEquiv_gen_mem (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) :
    quiverEquiv q Q d (QuantumQuiverAlgebra.gen q Q d x i j) ∈
      (quiverObj q Q d).obj.weight (Pi.single ⟨_, i⟩ 1 - Pi.single ⟨_, j⟩ 1) := by
  have h : letter (QuantumQuiverAlgebra.gen q Q d) ⟨x, i, j⟩ ∈
    quiverPiece q Q d (letterWeight (r := Q.doubledSource) (c := Q.doubledTarget) ⟨x, i, j⟩) :=
    mem_weightPiece _
  exact h

end FurtherNotions.QuiverTensor

end
