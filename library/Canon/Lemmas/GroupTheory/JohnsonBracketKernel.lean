import Canon.Lemmas.Algebra.Lie.BracketKernel
import Canon.Lemmas.GroupTheory.LowerCentralFreeLie

/-!
# Automorphisms that fix a product of commutators and the kernel of the bracket map

Let an endomorphism of a free group send each generator `x` to `u x * x` with `u x` in the term
`k ≥ 1` of the lower central series, numbered from `0`, and fix a product of commutators
`⁅a i, b i⁆` of generators modulo the term `k + 2`. Then the tensor of the leading Lie elements
of the `u x`, paired through the `a i` and `b i`, lies in the kernel of the bracket map. For the
boundary word of a surface this is why the Johnson homomorphisms take values in `D_k(H)`.

## Main results

* `Subgroup.prod_commutator_mul_mem_lowerCentralSeries_iff`: the linear term of a product of
  commutators.
* `FreeGroup.johnsonTensor_mem_bracketKernelB`: the tensor lies in the kernel.
* `FreeGroup.exists_johnsonTensor_eq`: every element of the kernel is such a tensor, when the
  generators are the `a i` and the `b i`, each once.
-/

noncomputable section

open scoped commutatorElement TensorProduct

namespace Subgroup

variable {G : Type*} [Group G]

/-- Modulo the term `k + 2` of the lower central series, moving the entries of a commutator by
elements `u`, `v` of the term `k ≥ 1` multiplies it by `⁅a, v⁆ * ⁅u, b⁆`. -/
theorem mk_commutator_mul_eq {k : ℕ} (hk : 0 < k) {u v : G}
    (hu : u ∈ (⊤ : Subgroup G).lowerCentralSeries k)
    (hv : v ∈ (⊤ : Subgroup G).lowerCentralSeries k) (a b : G) :
    ((⁅u * a, v * b⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 2)) =
      ((⁅a, b⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 2)) *
        ((⁅a, v⁆ * ⁅u, b⁆ : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 2)) := by
  let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 2))
  change π _ = π _ * π _
  have hz : ∀ {i j : ℕ} {p q : G}, p ∈ (⊤ : Subgroup G).lowerCentralSeries i →
      q ∈ (⊤ : Subgroup G).lowerCentralSeries j → k + 1 ≤ i + j → π p * π q = π q * π p := by
    intro i j p q hp hq hij
    have h : π ⁅p, q⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr
      (lowerCentralSeries_antitone _ (by omega)
        (top_commutator_lowerCentralSeries_le G i j (commutator_mem_commutator hp hq)))
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
  have hab : ∀ a b : G, ⁅a, b⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 1 := fun a b =>
    commutator_mem_commutator (mem_top a) (mem_top b)
  have hub : ∀ {w : G}, w ∈ (⊤ : Subgroup G).lowerCentralSeries k → ∀ c,
      ⁅w, c⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) := fun hw c =>
    commutator_mem_commutator hw (mem_top c)
  have hav : ⁅a, v⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
    rw [← commutatorElement_inv v a]
    exact inv_mem (hub hv a)
  have hc : ∀ {w : G}, w ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) → ∀ c,
      π w * π c = π c * π w := fun hw c => hz hw (j := 0) (mem_top c) le_rfl
  have e1 : π ⁅u * a, v * b⁆ = π ⁅a, v * b⁆ * π ⁅u, v * b⁆ := by
    have h : ⁅u * a, v * b⁆ = u * ⁅a, v * b⁆ * u⁻¹ * ⁅u, v * b⁆ := by
      simp only [commutatorElement_def]; group
    rw [h, map_mul, map_mul, map_mul, hz hu (hab a (v * b)) le_rfl, map_inv, mul_inv_cancel_right]
  have e2 : π ⁅a, v * b⁆ = π ⁅a, v⁆ * π ⁅a, b⁆ := by
    have h : ⁅a, v * b⁆ = ⁅a, v⁆ * (v * ⁅a, b⁆ * v⁻¹) := by
      simp only [commutatorElement_def]; group
    rw [h, map_mul, map_mul, map_mul, hz hv (hab a b) le_rfl, map_inv, mul_inv_cancel_right]
  have e3 : π ⁅u, v * b⁆ = π ⁅u, b⁆ := by
    have h : ⁅u, v * b⁆ = ⁅u, v⁆ * (v * ⁅u, b⁆ * v⁻¹) := by
      simp only [commutatorElement_def]; group
    have huv : π ⁅u, v⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr
      (lowerCentralSeries_antitone _ (by omega : k + 2 ≤ k + k + 1)
        (top_commutator_lowerCentralSeries_le G k k (commutator_mem_commutator hu hv)))
    rw [h, map_mul, huv, one_mul, map_mul, map_mul, ← hc (hub hu b) v, map_inv,
      mul_inv_cancel_right]
  rw [e1, e2, e3, hc hav, map_mul, mul_assoc]

/-- Moving the generators by elements of the term `k ≥ 1` fixes a product of commutators modulo
the term `k + 2` if and only if the product of the linear terms `⁅a, v⁆ * ⁅u, b⁆` lies in that
term. -/
theorem prod_commutator_mul_mem_lowerCentralSeries_iff {k : ℕ} (hk : 0 < k) {ι : Type*}
    {u v a b : ι → G} (hu : ∀ i, u i ∈ (⊤ : Subgroup G).lowerCentralSeries k)
    (hv : ∀ i, v i ∈ (⊤ : Subgroup G).lowerCentralSeries k) (l : List ι) :
    (l.map fun i => ⁅a i, b i⁆).prod⁻¹ * (l.map fun i => ⁅u i * a i, v i * b i⁆).prod ∈
        (⊤ : Subgroup G).lowerCentralSeries (k + 2) ↔
      (l.map fun i => ⁅a i, v i⁆ * ⁅u i, b i⁆).prod ∈
        (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
  let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 2))
  have hsplit : ∀ l : List ι,
      π (l.map fun i => ⁅u i * a i, v i * b i⁆).prod =
        π (l.map fun i => ⁅a i, b i⁆).prod *
          π (l.map fun i => ⁅a i, v i⁆ * ⁅u i, b i⁆).prod := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil, map_one π, mul_one]
    | cons i l ih =>
      have hcent : π (⁅a i, v i⁆ * ⁅u i, b i⁆) * π (l.map fun i => ⁅a i, b i⁆).prod =
          π (l.map fun i => ⁅a i, b i⁆).prod * π (⁅a i, v i⁆ * ⁅u i, b i⁆) := by
        have hm : ⁅a i, v i⁆ * ⁅u i, b i⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
          refine mul_mem ?_ (commutator_mem_commutator (hu i) (mem_top _))
          rw [← commutatorElement_inv]
          exact inv_mem (commutator_mem_commutator (hv i) (mem_top _))
        have h1 := commutator_mem_commutator hm (mem_top (l.map fun i => ⁅a i, b i⁆).prod)
        have h2 : π ⁅⁅a i, v i⁆ * ⁅u i, b i⁆, (l.map fun i => ⁅a i, b i⁆).prod⁆ = 1 :=
          (QuotientGroup.eq_one_iff _).mpr h1
        rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
      have hhead : π ⁅u i * a i, v i * b i⁆ =
          π ⁅a i, b i⁆ * π (⁅a i, v i⁆ * ⁅u i, b i⁆) := mk_commutator_mul_eq hk (hu i) (hv i) _ _
      simp only [List.map_cons, List.prod_cons, map_mul π] at hcent hhead ⊢
      rw [hhead, ih, mul_assoc (π ⁅a i, b i⁆), ← mul_assoc (π ⁅a i, v i⁆ * π ⁅u i, b i⁆), hcent]
      simp only [mul_assoc]
  rw [← QuotientGroup.eq, ← QuotientGroup.eq_one_iff]
  change π _ = π _ ↔ π _ = 1
  rw [hsplit, left_eq_mul]

end Subgroup

namespace FreeGroup

open FreeLieAlgebra

variable {X : Type*}

/-- The tensor `∑ a i ⊗ ℓ (b i) - b i ⊗ ℓ (a i)` of the leading Lie elements `ℓ x` of elements
`u x` of a term of the lower central series. -/
def johnsonTensor {n : ℕ} (a b : Fin n → X) {k : ℕ}
    (u : X → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    (X →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ X :=
  ∑ i, (Finsupp.single (a i) (1 : ℤ) ⊗ₜ ((leadingLie X k (u (b i))).toAdd : FreeLieAlgebra ℤ X) -
    Finsupp.single (b i) (1 : ℤ) ⊗ₜ ((leadingLie X k (u (a i))).toAdd : FreeLieAlgebra ℤ X))

/-- The product of the linear terms `⁅a i, u (b i)⁆ * ⁅u (a i), b i⁆` leads with the sum of the
brackets of the generators and the leading Lie elements. -/
theorem leadsIn_prod_commutator_mul {n : ℕ} (a b : Fin n → X) {k : ℕ}
    (u : X → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) (l : List (Fin n)) :
    LeadsIn ℤ X (k + 2)
      (l.map fun i => ⁅of (a i), (u (b i)).1⁆ * ⁅(u (a i)).1, of (b i)⁆).prod
      (l.map fun i => ⁅FreeLieAlgebra.of ℤ (a i), (leadingLie X k (u (b i))).toAdd.1⁆ +
        ⁅(leadingLie X k (u (a i))).toAdd.1, FreeLieAlgebra.of ℤ (b i)⁆).sum := by
  induction l with
  | nil => exact leadsIn_one _
  | cons i l ih =>
    have h1 := (leadsIn_of (R := ℤ) (a i)).commutator (leadsIn_leadingLie (u (b i)))
    have h3 := (leadsIn_leadingLie (u (a i))).commutator (leadsIn_of (R := ℤ) (b i))
    rw [show 1 + (k + 1) = k + 2 by omega] at h1
    exact (h1.mul (Nat.succ_pos _) h3).mul (Nat.succ_pos _) ih

/-- The bracket of the tensor is that sum of brackets. -/
theorem tensorBracket_johnsonTensor {n : ℕ} (a b : Fin n → X) {k : ℕ}
    (u : X → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    tensorBracket ℤ X (johnsonTensor a b u) =
      ((List.finRange n).map fun i =>
        ⁅FreeLieAlgebra.of ℤ (a i), (leadingLie X k (u (b i))).toAdd.1⁆ +
          ⁅(leadingLie X k (u (a i))).toAdd.1, FreeLieAlgebra.of ℤ (b i)⁆).sum := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (map_sub _ _ _).trans ?_
  exact (congrArg₂ (· - ·) (tensorBracket_single_tmul (a i) _)
    (tensorBracket_single_tmul (b i) _)).trans (by rw [sub_eq_add_neg, lie_skew])

/-- If the substitution `x ↦ u x * x`, with every `u x` in the term `k ≥ 1` of the lower central
series, fixes the product of the commutators `⁅a i, b i⁆` modulo the term `k + 2`, then the
tensor of the leading Lie elements lies in the kernel of the bracket map. -/
theorem johnsonTensor_mem_bracketKernelB {n : ℕ} (a b : Fin n → X) {k : ℕ} (hk : 0 < k)
    (u : X → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)
    (h : (List.ofFn fun i => ⁅of (a i), of (b i)⁆).prod⁻¹ *
        (List.ofFn fun i => ⁅(u (a i)).1 * of (a i), (u (b i)).1 * of (b i)⁆).prod ∈
      (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2)) :
    johnsonTensor a b u ∈ bracketKernelB ℤ X (k + 1) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map] at h
  have h2 := (Subgroup.prod_commutator_mul_mem_lowerCentralSeries_iff hk (fun i => (u (a i)).2)
    (fun i => (u (b i)).2) (List.finRange n)).mp h
  set ℓ : X → FreeLieAlgebra ℤ X := fun x => ((leadingLie X k (u x)).toAdd : FreeLieAlgebra ℤ X)
  have hsum := (leadsIn_prod_commutator_mul a b u (List.finRange n)).eq_of_charZero
    (leadsIn_zero_of_mem_lowerCentralSeries_succ h2)
  refine mem_bracketKernel_iff_tensorBracket.mpr
    ⟨Submodule.sum_mem _ fun i _ => sub_mem ?_ ?_, ?_⟩
  · exact ⟨Finsupp.single (a i) (1 : ℤ) ⊗ₜ ⟨_, (leadingLie X k (u (b i))).toAdd.2⟩, rfl⟩
  · exact ⟨Finsupp.single (b i) (1 : ℤ) ⊗ₜ ⟨_, (leadingLie X k (u (a i))).toAdd.2⟩, rfl⟩
  · exact (tensorBracket_johnsonTensor a b u).trans hsum

/-- When the `a i` and the `b i` are the generators, each once, every element of the kernel of
the bracket map is the tensor of a substitution `x ↦ u x * x` that fixes the product of
commutators modulo the term `k + 2`. -/
theorem exists_johnsonTensor_eq {n : ℕ} (e : Fin n ⊕ Fin n ≃ X) {k : ℕ} (hk : 0 < k)
    {t : (X →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ X} (ht : t ∈ bracketKernelB ℤ X (k + 1)) :
    ∃ u : X → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
      johnsonTensor (fun i => e (.inl i)) (fun i => e (.inr i)) u = t ∧
      (List.ofFn fun i => ⁅of (e (.inl i)), of (e (.inr i))⁆).prod⁻¹ *
          (List.ofFn fun i => ⁅(u (e (.inl i))).1 * of (e (.inl i)),
            (u (e (.inr i))).1 * of (e (.inr i))⁆).prod ∈
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2) := by
  classical
  let _ : Fintype X := Fintype.ofEquiv _ e
  obtain ⟨⟨s, rfl⟩, ht0⟩ := mem_bracketKernel_iff_tensorBracket.mp ht
  -- the coefficient of each generator
  let c : X → gradedPart ℤ X (k + 1) := fun x => TensorProduct.finsuppScalarLeft ℤ (gradedPart ℤ X (k + 1)) X s x
  let d : X → gradedPart ℤ X (k + 1) := fun x =>
    Sum.elim (fun i => -c (e (.inr i))) (fun i => c (e (.inl i))) (e.symm x)
  choose u hu using fun x => leadingLie_surjective (X := X) k (Multiplicative.ofAdd (d x))
  have hd : ∀ x, ((leadingLie X k (u x)).toAdd : FreeLieAlgebra ℤ X) = d x := fun x => by
    rw [hu]; rfl
  have hs : s = ∑ x, Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] c x := by
    apply (TensorProduct.finsuppScalarLeft ℤ (gradedPart ℤ X (k + 1)) X).injective
    ext x
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single x]
    · simp [c]
    · intro y _ hy
      simp [hy]
    · simp
  have heq : johnsonTensor (fun i => e (.inl i)) (fun i => e (.inr i)) u =
      LinearMap.lTensor (X →₀ ℤ) (gradedPart ℤ X (k + 1)).subtype s := by
    rw [hs, map_sum, ← e.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd, hd]
    simp [d, TensorProduct.tmul_neg, sub_neg_eq_add]
    rfl
  refine ⟨u, heq, ?_⟩
  rw [List.ofFn_eq_map, List.ofFn_eq_map,
    Subgroup.prod_commutator_mul_mem_lowerCentralSeries_iff hk (fun i => (u _).2)
      (fun i => (u _).2)]
  have hlead := leadsIn_prod_commutator_mul (fun i => e (.inl i)) (fun i => e (.inr i)) u
    (List.finRange n)
  rw [← tensorBracket_johnsonTensor, heq, ht0] at hlead
  have hmem : ((List.finRange n).map fun i => ⁅of (e (.inl i)), (u (e (.inr i))).1⁆ *
      ⁅(u (e (.inl i))).1, of (e (.inr i))⁆).prod ∈
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1) := by
    refine list_prod_mem fun p hp => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    refine mul_mem ?_ (Subgroup.commutator_mem_commutator (u _).2 (Subgroup.mem_top _))
    rw [← commutatorElement_inv]
    exact inv_mem (Subgroup.commutator_mem_commutator (u _).2 (Subgroup.mem_top _))
  have hker : (⟨_, hmem⟩ : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)) ∈
      (leadingLie X (k + 1)).ker :=
    Multiplicative.toAdd.injective (Subtype.ext (leadingLie_eq hlead))
  rw [leadingLie_ker] at hker
  exact hker

end FreeGroup

end
