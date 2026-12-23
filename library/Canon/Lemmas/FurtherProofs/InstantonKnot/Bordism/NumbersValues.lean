/-
The values of bordisms and their laws from the numbers of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.MatrixValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.ProductEvaluation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TensorPairing

/-!
# Values of bordisms from numbers of solutions

The numbers of solutions on bordisms give linear maps of the tensor products of the instanton
homologies of their ends.  The map of a composite is the composite of the maps: at the ends which
meet, the identity of the chains is replaced by the projection to the cycles of a basis of the
homology.

## Main definition

* `FurtherProofs.InstantonKnot.Numbers.values`: the values of bordisms and their laws.

## Main result

* `FurtherProofs.InstantonKnot.Numbers.value_composite`: values of composites.
-/

open Module Function Finset Matrix InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The sum of two finite sets in this order. -/
def sumOrder (ι κ : Type*) [Finite ι] [Finite κ] : ι ⊕ κ → ℕ :=
  Sum.elim (finiteOrder ι) fun k => Nat.card ι + finiteOrder κ k

section

variable {ι κ : Type*} [Finite ι] [Finite κ]

theorem sumOrder_inl_lt (i : ι) (k : κ) : sumOrder ι κ (.inl i) < sumOrder ι κ (.inr k) :=
  (Finite.equivFin ι i).isLt.trans_le (Nat.le_add_right _ _)

theorem sumOrder_inr_lt_iff {k l : κ} :
    sumOrder ι κ (.inr k) < sumOrder ι κ (.inr l) ↔ finiteOrder κ k < finiteOrder κ l :=
  Nat.add_lt_add_iff_left

theorem sumOrder_injective : Injective (sumOrder ι κ) := by
  rintro (i | k) (j | l) h
  · exact congrArg _ (finiteOrder_injective ι h)
  · exact absurd h (sumOrder_inl_lt i l).ne
  · exact absurd h (sumOrder_inl_lt j k).ne'
  · exact congrArg _ (finiteOrder_injective κ (Nat.add_left_cancel h))

end

namespace Numbers

variable (D : Numbers) (ρ : ∀ N : FloerSlice, N.Retraction)

include D in
/-- Pairings of closed chains and cochains of a tensor product, as sums over bases of the
homologies. -/
theorem sum_mul_eq_sum_basis {η : Type*} [Fintype η] [DecidableEq η] {K : η → FloerSlice}
    {r : η → ℕ} (hr : Injective r) {f g : (∀ j, (K j).Generator) → ℂ}
    (hf : ∀ s, signedSum (fun j => (K j).differentialᵀ) f s r (fun j => (K j).parity) = 0)
    (hg : ∀ s, signedSum (fun j => (K j).differential) g s r (fun j => (K j).parity) = 0)
    {β : η → Type*} [∀ j, Fintype (β j)] (b : ∀ j, Basis (β j) ℂ (K j).homology) :
    ∑ s, f s * g s = ∑ i : ∀ j, β j,
      (∑ s, f s * ∏ j, (ρ (K j)).cochain ((b j).coord (i j)) (s j)) *
        ∑ s, g s * ∏ j, (ρ (K j)).chain (b j (i j)) (s j) := by
  rw [← sum_mul_prod_mul fun j => (ρ (K j)).matrix_lift_comp_proj (b j)]
  refine sum_mul_eq_sum_prod_mul hr (fun j => D.differential_mul_self (K j))
    (fun j s t => D.parity_of_differential_ne_zero)
    (fun j s t => (ρ (K j)).parity_of_homotopy_ne_zero) (fun j => (ρ (K j)).one_sub_matrix) hf hg

section Degrees

variable {ι κ : Type} {N : ι → FloerSlice} {K : κ → FloerSlice} {p : ι → ZMod 2} {q : κ → ZMod 2}

theorem hasDegree_sum {x : ∀ i, (N i).homology} {y : ∀ k, (K k).homology}
    (hx : FloerSlice.HasDegree x p) (hy : FloerSlice.HasDegree y q) :
    FloerSlice.HasDegree (N := Sum.elim N K) (Sum.rec x y) (Sum.elim p q)
  | .inl i => hx i
  | .inr k => hy k

theorem hasDualDegree_sum {x : ∀ i, Dual ℂ (N i).homology} {y : ∀ k, Dual ℂ (K k).homology}
    (hx : FloerSlice.HasDualDegree x p) (hy : FloerSlice.HasDualDegree y q) :
    FloerSlice.HasDualDegree (N := Sum.elim N K) (Sum.rec x y) (Sum.elim p q)
  | .inl i => hx i
  | .inr k => hy k

end Degrees

section Composite

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
  [Fintype η] [Fintype η'] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]
  [DecidableEq η] [DecidableEq η'] [IsEmpty η'] {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)} {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}
  {a : Entries (Sum.elim N₁ K') (Sum.elim N₁' K)} {b : Entries (Sum.elim N₂ K) (Sum.elim N₂' K')}

/-- The values of a product of matrices, as sums over bases of the homologies. -/
theorem evaluation_composite {r₁ r₂'} (ha : D.IsMatrix L r₁ (sumOrder κ₁ η) a)
    (hb : D.IsMatrix R (sumOrder ι₂ η) r₂' b) {x : ∀ i, (Sum.elim N₁ N₂ i).homology}
    {ξ : ∀ k, Dual ℂ (Sum.elim N₁' N₂' k).homology} {p q} (hx : FloerSlice.HasDegree x p)
    (hξ : FloerSlice.HasDualDegree ξ q) {β : η → Type*} [∀ j, Fintype (β j)]
    (e : ∀ j, Basis (β j) ℂ (K j).homology) (u : ∀ j, (K' j).homology)
    (v : ∀ j, Dual ℂ (K' j).homology) : evaluation (fun (x : ∀ i, (Sum.elim N₁ N₂ i).Generator)
      (y : ∀ k, (Sum.elim N₁' N₂' k).Generator) => ∑ s : ∀ j, (K j).Generator,
        a (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) s) *
          b (Sum.rec (fun i => x (.inr i)) s) (Sum.rec (fun k => y (.inr k)) isEmptyElim))
      (fun i => (ρ _).chain (x i)) (fun k => (ρ _).cochain (ξ k)) = ∑ i : ∀ j, β j,
        a.value ρ (Sum.rec (fun i => x (.inl i)) u)
          (Sum.rec (fun k => ξ (.inl k)) fun j => (e j).coord (i j)) *
        b.value ρ (Sum.rec (fun i => x (.inr i)) fun j => e j (i j))
          (Sum.rec (fun k => ξ (.inr k)) v) := by
  let f (s : ∀ j, (K j).Generator) : ℂ := evaluation (fun x y => a x (Sum.rec y s))
    (fun i => (ρ (Sum.elim N₁ K' i)).chain
      ((Sum.rec (fun i => x (.inl i)) u : ∀ i, (Sum.elim N₁ K' i).homology) i))
    fun k => (ρ (N₁' k)).cochain (ξ (.inl k))
  let g (s : ∀ j, (K j).Generator) : ℂ := evaluation (fun y x => b (Sum.rec x s) y)
    (fun k => (ρ (Sum.elim N₂' K' k)).cochain
      ((Sum.rec (fun k => ξ (.inr k)) v : ∀ k, Dual ℂ (Sum.elim N₂' K' k).homology) k))
    fun i => (ρ (N₂ i)).chain (x (.inr i))
  have h1 : ∑ s, f s * g s = _ := D.sum_mul_eq_sum_basis ρ (finiteOrder_injective η) (fun s => ?_)
    (fun s => ?_) e
  · refine Eq.trans ?_ (h1.trans (sum_congr rfl fun i _ => ?_))
    · refine (evaluation_sum univ _ _ _).trans (sum_congr rfl fun s _ => ?_)
      have h2 := evaluation_mul_evaluation (Q := fun i => (Sum.elim N₁ N₂ i).Generator)
        (R := fun k => (Sum.elim N₁' N₂' k).Generator)
        (fun x y => a (Sum.rec x isEmptyElim) (Sum.rec y s))
        (fun x y => b (Sum.rec x s) (Sum.rec y isEmptyElim)) (fun i => (ρ _).chain (x i))
        fun k => (ρ _).cochain (ξ k)
      have h3 : f s = _ := evaluation_eq_of_isEmpty (S := fun k => (N₁' k).Generator) _ _ _
      have h4 : g s = _ := evaluation_eq_of_isEmpty (S := fun i => (N₂ i).Generator) _ _ _
      rw [h3, h4]
      refine h2.trans (congrArg₂ (· * ·) ?_ ?_)
      · rw [evaluation_apply, evaluation_apply]
        rfl
      · rw [← evaluation_swap, evaluation_apply, evaluation_apply]
        rfl
    · rw [Entries.value_apply, Entries.value_apply, evaluation_eq_sum_inr, ← evaluation_swap b,
        evaluation_eq_sum_inr]
      rfl
  · rw [signedSum_congr fun i j => (sumOrder_inr_lt_iff (ι := κ₁)).symm]
    exact (D.isChainMap ha).signedSum_inr_eq_zero (p := Sum.rec (fun i => p (.inl i)) isEmptyElim)
      (q := fun k => q (.inl k)) sumOrder_inl_lt
      (by rintro (i | i); exacts [(ρ _).isInDegree_chain (hx (.inl i)), isEmptyElim i])
      (fun k => (ρ _).isInDegree_cochain (hξ (.inl k))) (fun i => (ρ _).chain_vecMul _)
      (fun k => (ρ _).cochain_vecMul _) s
  · rw [signedSum_congr fun i j => (sumOrder_inr_lt_iff (ι := ι₂)).symm]
    exact (D.isChainMap hb).swap.signedSum_inr_eq_zero
      (p := Sum.rec (fun k => q (.inr k)) isEmptyElim)
      (q := fun i => p (.inr i)) sumOrder_inl_lt
      (by rintro (i | i); exacts [(ρ _).isInDegree_cochain (hξ (.inr i)), isEmptyElim i])
      (fun k => (ρ _).isInDegree_chain (hx (.inr k))) (fun i => (ρ _).cochain_vecMul _)
      (fun k => (ρ _).chain_vecMul _) s

private theorem regroup (a b c d u v : ℂ) :
    a * (b * (c * u * (d * v))) = a * b * c * d * u * v := by
  ring

theorem value_composite {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} [hL : Nonempty L.Space]
    [hR : Nonempty R.Space] {left right c c'} (h : X.IsComposite L R left right c c') :
    ∃ σ : (ι₁ ⊕ ι₂ → ZMod 2) → (κ₁ ⊕ κ₂ → ZMod 2) → (η → ZMod 2) → (η' → ZMod 2) → ℂ,
      (∀ p q d d', σ p q d d' ≠ 0) ∧
      ∀ {β : η → Type} {β' : η' → Type} [∀ k, Fintype (β k)] [∀ k, Fintype (β' k)]
        (b : ∀ k, Basis (β k) ℂ (K k).homology) (b' : ∀ k, Basis (β' k) ℂ (K' k).homology)
        (d : ∀ k, β k → ZMod 2) (d' : ∀ k, β' k → ZMod 2),
        (∀ k i, b k i ∈ (K k).part (d k i)) → (∀ k i, b' k i ∈ (K' k).part (d' k i)) →
        ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
          D.value ρ X x ξ = ∑ i : ∀ k, β k, ∑ i' : ∀ k, β' k,
            σ p q (fun k => d k (i k)) (fun k => d' k (i' k)) *
              D.value ρ L (Sum.rec (fun k => x (.inl k)) fun k => b' k (i' k))
                (Sum.rec (fun k => ξ (.inl k)) fun k => (b k).coord (i k)) *
              D.value ρ R (Sum.rec (fun k => x (.inr k)) fun k => b k (i k))
                (Sum.rec (fun k => ξ (.inr k)) fun k => (b' k).coord (i' k)) := by
  obtain ⟨c₀, hc₀, hX⟩ := D.exists_value_eq ρ X
  obtain ⟨a, σ₁, ha, hσ₁, hv⟩ := D.exists_order_value ρ L (finiteOrder_injective _)
    (sumOrder_injective (ι := κ₁) (κ := η))
  obtain ⟨b, σ₂, hb, hσ₂, hv'⟩ := D.exists_order_value ρ R
    (sumOrder_injective (ι := ι₂) (κ := η)) (finiteOrder_injective _)
  obtain ⟨σ, hσ, hc⟩ := D.exists_of_isComposite h hL hR (finiteOrder_injective _)
    (finiteOrder_injective _) (finiteOrder_injective _) sumOrder_injective sumOrder_injective
    (finiteOrder_injective _) sumOrder_inl_lt sumOrder_inl_lt
    (fun i j hij => sumOrder_inr_lt_iff.2 (sumOrder_inr_lt_iff.1 hij)) ha hb
  obtain ⟨z, hz, hzX⟩ := D.exists_value_eq_mul ρ X.isIsomorphism_refl hc hc₀
  refine ⟨fun p q d d' => z * σ p q * σ₁ (Sum.elim (fun i => p (.inl i)) d')
    (Sum.elim (fun k => q (.inl k)) d) * σ₂ (Sum.elim (fun i => p (.inr i)) d)
      (Sum.elim (fun k => q (.inr k)) d'), fun p q d d' => mul_ne_zero (mul_ne_zero
        (mul_ne_zero hz (hσ _ _)) (hσ₁ _ _)) (hσ₂ _ _), ?_⟩
  intro β β' _ _ e e' d d' hd hd' x ξ p q hx hξ
  have h1 := (Entries.value_degree ρ σ _ hx hξ).trans (congrArg (σ p q * ·)
    (D.evaluation_composite ρ ha hb hx hξ e (fun k => e' k (isEmptyElim k))
      fun k => (e' k).coord (isEmptyElim k)))
  refine ((hX x ξ).trans (hzX x ξ)).trans ((congrArg (z * ·) h1).trans ?_)
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_subsingleton _ isEmptyElim]
  have h2 := hv (hasDegree_sum (fun i => hx (.inl i)) fun k => hd' k (isEmptyElim k))
    (hasDualDegree_sum (fun k => hξ (.inl k)) fun k v => (ρ (K k)).coord_eq_zero (e k) (hd k) (i k))
  have h3 := hv' (hasDegree_sum (fun i => hx (.inr i)) fun k => hd k (i k))
    (hasDualDegree_sum (fun k => hξ (.inr k)) fun k v => (ρ (K' k)).coord_eq_zero (e' k) (hd' k)
      (isEmptyElim k))
  exact (congrArg (fun w => z * (σ p q * w)) (congrArg₂ (· * ·) h2 h3)).trans (regroup _ _ _ _ _ _)

end Composite

theorem nonempty_retraction (D : Numbers) (N : FloerSlice) : Nonempty N.Retraction :=
  N.nonempty_retraction (D.differential_mul_self N) fun _ _ => D.parity_of_differential_ne_zero

open Classical in
/-- The values of bordisms and their laws, from the numbers of solutions. -/
def values : Values where
  value := D.value ρ
  value_cylinder := D.value_cylinder ρ
  value_isIsomorphism := D.value_isIsomorphism ρ
  value_reindex := D.value_reindex ρ
  value_composite := D.value_composite ρ
  value_mu := D.value_mu ρ
  value_muPoint := D.value_muPoint ρ
  exists_degree := D.exists_degree_value ρ
  degree_eq := D.degree_value_eq ρ

/-- **The values of bordisms** come from the numbers of solutions. -/
theorem nonempty_values (D : Numbers) : Nonempty Values :=
  ⟨D.values fun N => (D.nonempty_retraction N).some⟩

end Numbers

end FurtherProofs.InstantonKnot
