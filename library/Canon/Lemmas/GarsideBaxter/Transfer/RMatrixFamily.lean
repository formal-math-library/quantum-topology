/-
Existence and uniqueness of the components of the universal R-matrix.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.Hexagon
import Canon.Lemmas.GarsideBaxter.Transfer.NodeSystem
import Canon.Lemmas.QuantumGroup.RMatrix.Multiplicative

/-!
# The components of the universal R-matrix

For a node system the components are the canonical elements of the form on words of the affine
datum, evaluated at the `e_o ⊗ 1` and the `1 ⊗ f_o`; the kernel lemma makes them unique.

## Main declarations

* `GarsideBaxter.Transfer.degreeMultiset`.
* `GarsideBaxter.Transfer.IsNodeSystem.existsUnique_isRaisingIntertwiner`.
* `GarsideBaxter.Transfer.IsNodeSystem.detectsLowering`.
-/

open QuantumGroup QuantumGroup.QuantumAffine TensorProduct
open GarsideBaxter.Loop (affineDatum)

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {hC : C.IsFiniteType} {hind : C.IsIndecomposable} {e₀ : borel C q} {f₀ : QuantumLoop C q}

/-- A degree as a multiset of nodes. -/
noncomputable def degreeMultiset (β : Option I → ℕ) : Multiset (Option I) :=
  ∑ o, Multiset.replicate (β o) o

/-- The multiplicity of a node in the multiset of a degree. -/
@[simp]
theorem count_degreeMultiset (β : Option I → ℕ) (o : Option I) :
    (degreeMultiset β).count o = β o := by
  rw [degreeMultiset, Multiset.count_sum', Finset.sum_eq_single o
    (fun p _ hp => by rw [Multiset.count_replicate, if_neg hp]) (by simp),
    Multiset.count_replicate, if_pos rfl]

omit [DecidableEq I] in
/-- The degree zero is the empty multiset. -/
@[simp]
theorem degreeMultiset_zero : degreeMultiset (0 : Option I → ℕ) = 0 := by
  simp [degreeMultiset]

/-- A list has the multiset of a degree exactly when its counts are the degree. -/
theorem coe_eq_degreeMultiset {l : List (Option I)} {β : Option I → ℕ} :
    (l : Multiset (Option I)) = degreeMultiset β ↔ ∀ o, l.count o = β o := by
  simp only [Multiset.ext, Multiset.coe_count, count_degreeMultiset]
  refine forall_congr' fun o => Iff.of_eq (congrArg (· = β o) ?_)
  refine List.countP_congr fun x _ => ?_
  exact (@beq_iff_eq _ instBEqOfDecidableEq inferInstance x o).trans beq_iff_eq.symm

/-- Removing a node from a degree. -/
theorem degreeMultiset_eq_cons {β : Option I → ℕ} {o : Option I} (ho : β o ≠ 0) :
    degreeMultiset β = o ::ₘ degreeMultiset (β - Pi.single o 1) := by
  ext p
  by_cases hp : p = o
  · subst hp
    simp
    omega
  · simp [hp]

namespace IsNodeSystem

/-- **Kernel lemma**, in the degrees of the affine root lattice. -/
theorem detectsLowering (hN : IsNodeSystem hC hind e₀ f₀) (hq : ¬ IsOfFinOrder q) :
    DetectsLowering C q e₀ f₀ := fun β hβ _ hy hcomm =>
  hN.eq_zero_of_commute hq (ν := degreeMultiset β)
    (fun h => hβ (funext fun o => by simpa using congrArg (Multiset.count o) h))
    (by simpa only [loweringSpan, coe_eq_degreeMultiset] using hy) hcomm

/-- The constructed components lie in the tensor product of the two monomial spans. -/
theorem quasiR_mem_span (β : Option I → ℕ) :
    Words.quasiR q (affineDatum hC hind) (fun o => nodeE C q e₀ o ⊗ₜ[ℂ] (1 : QuantumLoop C q))
        (fun o => (1 : borel C q) ⊗ₜ[ℂ] nodeF C q f₀ o) (degreeMultiset β) ∈
      Submodule.span ℂ {t | ∃ l l' : List (Option I), (∀ o, l.count o = β o) ∧
        (∀ o, l'.count o = β o) ∧
        t = (l.map (nodeE C q e₀)).prod ⊗ₜ[ℂ] (l'.map (nodeF C q f₀)).prod} := by
  unfold Words.quasiR Words.canonSum
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ => ?_)
  rw [Words.evalRev_tmul_one, Words.evalRev_one_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]
  have hd := (Words.exists_isDualPair q (affineDatum hC hind) (k := ℂ)
    (degreeMultiset β)).choose_spec.choose_spec.choose_spec
  have h := Submodule.apply_mem_map₂ (TensorProduct.mk ℂ (borel C q) (QuantumLoop C q))
    (evalRev_mem_span (nodeE C q e₀) (hd.mem s)) (evalRev_mem_span (nodeF C q f₀) (hd.mem' s))
  rw [Submodule.map₂_span_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨l', hl', rfl⟩, rfl⟩
  exact ⟨l, l', coe_eq_degreeMultiset.1 hl, coe_eq_degreeMultiset.1 hl', rfl⟩

/-- The constructed components satisfy the defining relations. -/
theorem isRaisingIntertwiner_quasiR (hN : IsNodeSystem hC hind e₀ f₀) (hq : ¬ IsOfFinOrder q)
    (hp : IsNodeZeroPair C q e₀ f₀) :
    IsRaisingIntertwiner C q e₀ f₀ fun β => Words.quasiR q (affineDatum hC hind)
      (fun o => nodeE C q e₀ o ⊗ₜ[ℂ] (1 : QuantumLoop C q))
      (fun o => (1 : borel C q) ⊗ₜ[ℂ] nodeF C q f₀ o) (degreeMultiset β) := by
  refine isRaisingIntertwiner_iff.2 ⟨hp, ?_, quasiR_mem_span, fun β o => ?_⟩
  · simp only [degreeMultiset_zero, Words.quasiR_zero]
  set D := affineDatum hC hind
  let ι : QuantumLoop C q →ₐ[ℂ] borel C q ⊗[ℂ] QuantumLoop C q :=
    Algebra.TensorProduct.includeRight
  have h₂ := Words.isPreRep_map ι hN.isPreRep
  have hcomm : ∀ (u : QuantumLoop C q) (b : borel C q),
      Commute ((1 : borel C q) ⊗ₜ[ℂ] u) (b ⊗ₜ[ℂ] (1 : QuantumLoop C q)) :=
    fun u b => Words.commute_one_tmul_tmul_one b u
  by_cases ho : β o = 0
  · rw [if_pos ho, zero_mul, mul_zero, add_zero, add_zero]
    exact (Words.e_mul_quasiR_of_notMem (R := nodeLattice hC hind) h₂ (fun i j => hcomm _ _)
      (fun h => by simpa [ho] using Multiset.count_pos.2 h)).symm
  have hr₁ : ∀ s ∈ Words.radical q D,
      Words.evalRev (fun o => nodeE C q e₀ o ⊗ₜ[ℂ] (1 : QuantumLoop C q)) s = 0 := fun s hs => by
    have h : Words.evalRev (nodeE C q e₀) s = 0 := Subtype.ext <| by
      rw [ZeroMemClass.coe_zero, ← Subalgebra.coe_val, Words.map_evalRev,
        Words.evalRev_eq_eval_rev]
      exact hN.eval_nodeE _ (Words.rev_mem_radical q D hs)
    rw [Words.evalRev_tmul_one, h, TensorProduct.zero_tmul]
  have hr₂ : ∀ s ∈ Words.radical q D,
      Words.evalRev (fun o => (1 : borel C q) ⊗ₜ[ℂ] nodeF C q f₀ o) s = 0 := fun s hs => by
    rw [Words.evalRev_one_tmul, Words.evalRev_eq_eval_rev,
      hN.eval_nodeF_eq_zero (Words.rev_mem_radical q D hs), TensorProduct.tmul_zero]
  have hcst : Words.cst q D o ≠ 0 := inv_ne_zero (sub_ne_zero.2 fun h => hq <|
    isOfFinOrder_iff_pow_eq_one.2 ⟨D.d o + D.d o, Nat.add_pos_left (D.d_pos o) _, by
      rw [pow_add, mul_eq_one_iff_eq_inv, Units.ext_iff]; exact h⟩)
  have h := Words.e_mul_quasiR_cons (R := nodeLattice hC hind) h₂ (fun i j => hcomm _ _)
    (fun μ j => hcomm _ _) (fun i j => (hcomm _ _).symm) hr₁ hr₂ hcst
    (degreeMultiset (β - Pi.single o 1))
  rw [← degreeMultiset_eq_cons ho] at h
  simp only [ι, Algebra.TensorProduct.includeRight_apply, root_nodeLattice,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h
  rw [if_neg ho, nodeK_eq_torus, nodeK_eq_torus, Units.val_one, one_smul, Units.val_neg,
    Units.val_one, neg_one_zsmul]
  rw [sub_eq_sub_iff_add_eq_add] at h
  exact ((add_comm _ _).trans h.symm)

/-- Two families with the defining relations agree. -/
theorem isRaisingIntertwiner_unique (hN : IsNodeSystem hC hind e₀ f₀) (hq : ¬ IsOfFinOrder q)
    {Θ Θ' : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}
    (h : IsRaisingIntertwiner C q e₀ f₀ Θ) (h' : IsRaisingIntertwiner C q e₀ f₀ Θ') : Θ = Θ' := by
  funext β
  induction hn : ∑ o, β o using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  rcases eq_or_ne β 0 with rfl | hβ
  · rw [rMatrix_zero h, rMatrix_zero h']
  have hlow : ∀ o, (if β o = 0 then 0 else Θ (β - Pi.single o 1)) =
      if β o = 0 then 0 else Θ' (β - Pi.single o 1) := fun o => by
    split_ifs with ho
    · rfl
    refine ih _ ?_ _ rfl
    rw [← hn]
    refine Finset.sum_lt_sum (fun p _ => ?_) ⟨o, Finset.mem_univ o, ?_⟩
    · simp
    · simp
      omega
  refine sub_eq_zero.1 (Words.eq_zero_of_mem_tensorSpan_of_commute
    (S := loweringSpan C q f₀ β) (ε := fun o => (nodeE C q e₀ o : QuantumLoop C q))
    (hN.detectsLowering hq β hβ) ?_ fun o => ?_)
  · have hle : ∀ t ∈ Submodule.span ℂ {t | ∃ l l' : List (Option I),
        (∀ o, l.count o = β o) ∧ (∀ o, l'.count o = β o) ∧
        t = (l.map (nodeE C q e₀)).prod ⊗ₜ[ℂ] (l'.map (nodeF C q f₀)).prod},
        t ∈ Words.tensorSpan (borel C q) (loweringSpan C q f₀ β) := by
      refine fun t ht => (Submodule.span_le.2 ?_) ht
      rintro _ ⟨l, l', -, hl', rfl⟩
      exact Words.tmul_mem_tensorSpan _ (Submodule.subset_span ⟨l', hl', rfl⟩)
    exact sub_mem (hle _ (rMatrix_mem_span h β)) (hle _ (rMatrix_mem_span h' β))
  · have e := rMatrix_exchange h β o
    have e' := rMatrix_exchange h' β o
    rw [hlow] at e
    rw [mul_sub, sub_mul, sub_eq_sub_iff_sub_eq_sub]
    linear_combination (norm := abel) e' - e

/-- **Existence and uniqueness of the components of the universal R-matrix.** -/
theorem existsUnique_isRaisingIntertwiner (hN : IsNodeSystem hC hind e₀ f₀) (hq : ¬ IsOfFinOrder q)
    (hp : IsNodeZeroPair C q e₀ f₀) : ∃! Θ, IsRaisingIntertwiner C q e₀ f₀ Θ :=
  ⟨_, hN.isRaisingIntertwiner_quasiR hq hp,
    fun _ h => hN.isRaisingIntertwiner_unique hq h (hN.isRaisingIntertwiner_quasiR hq hp)⟩

end IsNodeSystem

end GarsideBaxter.Transfer
