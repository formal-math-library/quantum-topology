/-
Equivalences of type A modules from counts when generators are born in pairs.
-/
import Canon.Lemmas.BorderedFloer.CountModule.Triangular
import Canon.Lemmas.FurtherProofs.BorderedBirth.Cone

/-!
# Births of pairs of generators

Under an isotopy of a curve of a diagram two crossings can be born.  The generators of the old
diagram are then generators of the new one, and the others come in pairs joined by a small bigon.
A morphism that is the inclusion up to terms that increase a height is therefore a
quasi-isomorphism: in its mapping cone the old generators cancel with their images and the new
ones in pairs.

## Main results

* `FurtherProofs.exists_contraction_of_block`: differentials with an invertible block.
* `FurtherProofs.isHomotopyEquivalent_of_birth`: morphisms of modules.
* `FurtherProofs.isHomotopyEquivalent_of_birthCount`: families of counts.
-/

namespace FurtherProofs

open BorderedFloer AInfinityModule AnalyticBorderedDiagram FurtherNotions

/-- A differential that carries one half of the generators bijectively to the other half, up to
terms in the first half, has a contraction. -/
theorem exists_contraction_of_block {C S : Type*} {d : C → C →₀ ZMod 2} (hd : rowMul d d = 0)
    (σ : C ≃ S ⊕ S) {b n : S → S →₀ ZMod 2}
    (hb : ∀ s t, d (σ.symm (.inl s)) (σ.symm (.inr t)) = b s t) (h₁ : rowMul b n = rowOne)
    (h₂ : rowMul n b = rowOne) :
    ∃ K : C → C →₀ ZMod 2, rowMul K d + rowMul d K = rowOne := by
  let P : C → S ⊕ S →₀ ZMod 2 := fun x => .single (σ x) 1
  let Q : S ⊕ S → C →₀ ZMod 2 := fun y => .single (σ.symm y) 1
  have hPQ : rowMul P Q = rowOne := funext fun x => by simp [rowMul, P, Q, rowOne]
  have hQP : rowMul Q P = rowOne := funext fun x => by simp [rowMul, P, Q, rowOne]
  have hP : ∀ (v : C →₀ ZMod 2) y, Finsupp.linearCombination (ZMod 2) P v y = v (σ.symm y) := by
    classical
    intro v y
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [hv, hw]
    | single x r => simp [P, Finsupp.single_apply, σ.eq_symm_apply]
  obtain ⟨a, b', c, e, he⟩ := exists_eq_rowBlocks (rowMul (rowMul Q d) P)
  obtain rfl : b' = b := by
    ext s t
    rw [← hb, ← hP]
    refine (DFunLike.congr_fun (congrFun he (.inl s)) (.inr t)).symm.trans ?_
    simp [rowMul, Q]
  have hs : d = rowMul (rowMul P (rowBlocks a b' c e)) Q := by
    rw [← he, ← rowMul_assoc, ← rowMul_assoc, hPQ, rowOne_rowMul, rowMul_assoc, hPQ, rowMul_rowOne]
  have h0 : rowMul a b' + rowMul b' e = 0 := by
    have : rowMul (rowBlocks a b' c e) (rowBlocks a b' c e) = 0 := by
      rw [← he, rowMul_assoc, ← rowMul_assoc P, ← rowMul_assoc P, hPQ, rowOne_rowMul,
        ← rowMul_assoc, rowMul_assoc Q, hd, rowMul_zero, zero_rowMul]
    rw [rowBlocks_rowMul, ← rowBlocks_zero] at this
    exact (rowBlocks_inj.1 this).2.1
  have hn : rowMul n a + rowMul e n = 0 := by
    calc rowMul n a + rowMul e n = rowMul (rowMul n (rowMul a b' + rowMul b' e)) n := by
          rw [rowMul_add, add_rowMul, ← rowMul_assoc n b', h₂, rowOne_rowMul,
            rowMul_assoc n, rowMul_assoc a, h₁, rowMul_rowOne]
      _ = 0 := by rw [h0, rowMul_zero, zero_rowMul]
  have key : rowMul (rowBlocks 0 0 n 0) (rowBlocks a b' c e) +
      rowMul (rowBlocks a b' c e) (rowBlocks 0 0 n 0) = rowOne := by
    simp [rowBlocks_rowMul, rowBlocks_add, h₁, h₂, hn, rowBlocks_one]
  refine ⟨rowMul (rowMul P (rowBlocks 0 0 n 0)) Q, ?_⟩
  have hc : ∀ X Y : S ⊕ S → S ⊕ S →₀ ZMod 2, rowMul (rowMul (rowMul P X) Q)
      (rowMul (rowMul P Y) Q) = rowMul (rowMul P (rowMul X Y)) Q := fun X Y => by
    rw [rowMul_assoc _ Q, ← rowMul_assoc Q, ← rowMul_assoc Q, hQP, rowOne_rowMul, ← rowMul_assoc,
      rowMul_assoc P X]
  rw [hs, hc, hc, ← add_rowMul, ← rowMul_add, key, rowMul_rowOne, hPQ]

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} {M M' : AInfinityModule D}

/-- **A birth.** Let the generators of `M'` be those of `M` and pairs.  A morphism from `M` to `M'`
is a homotopy equivalence if it is the inclusion, and the differential joins each pair, up to
terms that increase a height. -/
theorem isHomotopyEquivalent_of_birth [Fintype M.Gen] {f : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hf : IsMorphism M M' f) {P : Type*} [Fintype P] (σ : M'.Gen ≃ (M.Gen ⊕ P) ⊕ P)
    (r : M.Gen ⊕ P → ℝ) (hd : ∀ x, f [] x (σ.symm (.inl (.inl x))) = 1)
    (hd' : ∀ p, M'.op [] (σ.symm (.inr p)) (σ.symm (.inl (.inr p))) = 1)
    (ht : ∀ x s, f [] x (σ.symm (.inl s)) ≠ 0 → .inl x ≠ s → r (.inl x) < r s)
    (ht' : ∀ p s, M'.op [] (σ.symm (.inr p)) (σ.symm (.inl s)) ≠ 0 → .inr p ≠ s →
      r (.inr p) < r s) : M.IsHomotopyEquivalent M' := by
  classical
  let b : M.Gen ⊕ P → M.Gen ⊕ P →₀ ZMod 2 := matrixRows fun s t => s.elim
    (fun x => f [] x (σ.symm (.inl t))) fun p => M'.op [] (σ.symm (.inr p)) (σ.symm (.inl t))
  obtain ⟨n, h₁, h₂⟩ := exists_inverse_of_triangular b (Equiv.refl _) r
    (by rintro (x | p); exacts [hd x, hd' p])
    (by rintro (x | p) t h hne; exacts [ht x t h hne, ht' p t h hne])
  let τ : M.Gen ⊕ M'.Gen ≃ (M.Gen ⊕ P) ⊕ (M.Gen ⊕ P) :=
    (Equiv.sumCongr (Equiv.refl _) (σ.trans (Equiv.sumComm _ _))).trans
      (Equiv.sumAssoc _ _ _).symm
  have hC := (cone hf).relation []
  rw [splitSum_nil, algebraTerms_nil, add_zero] at hC
  obtain ⟨K, hK⟩ := exists_contraction_of_block (d := rowBlocks (M.op []) (f []) 0 (M'.op [])) hC τ
    (b := b) (by rintro (x | p) t <;> rfl) h₁ h₂
  exact isHomotopyEquivalent_of_cone hf hK

/-- Without inputs the operation is the number of curves without chords. -/
theorem typeAOperation_nil {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
    (J : H.StructureFamily) (x y : H.Generator) :
    H.typeAOperation J x [] y = H.curveCount J x y [] := by
  simp [typeAOperation, inputCoefficient]

/-- **A birth, in terms of counts.** -/
theorem isHomotopyEquivalent_of_birthCount {k : ℕ} {Z : PointedMatchedCircle k}
    {H H' : AnalyticBorderedDiagram Z} {J : H.StructureFamily} {J' : H'.StructureFamily}
    [Fintype H.Generator] [Fintype H'.Generator] {M M' : AInfinityModule (borderedDGA Z)}
    {F : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (hF : RespectsPairs Z H.occupied H'.occupied F) {P : Type*} [Fintype P]
    (σ : H'.Generator ≃ (H.Generator ⊕ P) ⊕ P) (r : H.Generator ⊕ P → ℝ)
    (hd : ∀ x, F x (σ.symm (.inl (.inl x))) [] = 1)
    (hd' : ∀ p, H'.curveCount J' (σ.symm (.inr p)) (σ.symm (.inl (.inr p))) [] = 1)
    (ht : ∀ x s, F x (σ.symm (.inl s)) [] ≠ 0 → .inl x ≠ s → r (.inl x) < r s)
    (ht' : ∀ p s, H'.curveCount J' (σ.symm (.inr p)) (σ.symm (.inl s)) [] ≠ 0 → .inr p ≠ s →
      r (.inr p) < r s)
    (h : ∀ x z ρs, (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H.occupied x) ρs →
      countBoundary J J' F x z ρs = 0)
    (hM : H.IsTypeAModule J M) (hM' : H'.IsTypeAModule J' M') : M.IsHomotopyEquivalent M' := by
  obtain ⟨hadm, e, he, ho⟩ := hM
  obtain ⟨V, hV, hp, hJ⟩ := exists_isOpen_split hadm
  obtain ⟨-, e', he', ho'⟩ := hM'
  have := Fintype.ofEquiv _ e.symm
  have hnil : ∀ a b, moduleFamily e e' F [] a b = F (e a) (e' b) [] := fun a b =>
    weightedSum_nil (Z := Z) _ _
  let τ : M.Gen ⊕ P ≃ H.Generator ⊕ P := Equiv.sumCongr e (Equiv.refl P)
  refine isHomotopyEquivalent_of_birth (isMorphism_moduleFamily (endsOccupied_of_split hV hp hJ)
    e he ho e' he' ho' hF h) ((e'.trans σ).trans (Equiv.sumCongr τ.symm (Equiv.refl P)))
    (fun s => r (τ s)) (fun x => ?_) (fun p => ?_) (fun x s hs hne => ?_) fun p s hs hne => ?_
  · rw [hnil]
    simpa [τ] using hd (e x)
  · rw [ho', typeAOperation_nil]
    simpa [τ] using hd' p
  · rw [hnil] at hs
    exact ht (e x) (τ s) (by simpa [τ] using hs) fun E => hne (τ.injective E)
  · rw [ho', typeAOperation_nil] at hs
    exact ht' p (τ s) (by simpa [τ] using hs) fun E => hne (τ.injective E)

end FurtherProofs
