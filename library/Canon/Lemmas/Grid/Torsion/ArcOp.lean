/-
The counts of rectangles weighted by cells, on collapsed homology.
-/
import Canon.Lemmas.Grid.Torsion.CellWeight
import Canon.Lemmas.Grid.Torsion.OneX
import Mathlib.Algebra.Module.ZMod

/-!
# The operators of cell weights on collapsed homology

A function `c` on the cells of a grid diagram gives the operator `Grid.Diagram.cellMap` on
collapsed homology, induced by the count of the rectangles without `X` weighted by the sum of `c`
over their cells.  The corners of a box and the cells of the markings weigh zero, so for a
marking with at most one mark on every component the operator depends only on the parity
`Grid.Diagram.cellParity`: for each component, the sum of `c` over the cells whose column or row,
but not both, lies on it.

## Main results

* `Grid.Diagram.cellMap`, `Grid.Diagram.isInduced_cellMap`: the operators, linear in the weights.
* `Grid.Diagram.cellMap_eq_of_cellParity_eq`: they depend only on the parities.
* `Grid.Diagram.cellMap_comp_oneX_add`: with the operator of a count with one `X` in `D` they
  anticommute up to the common variable times the parity of the components in `D`.
-/

open MonomialGenerators Finset

namespace Grid

namespace Diagram

variable {n l : ℕ} (G : Diagram n)

/-- The weighted counts commute with the variables. -/
theorem cellOp_comp_mulVar (c : Fin n × Fin n → ZMod 2) (j : Fin n) :
    G.cellOp ∅ c ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) j =
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) j ∘ₗ G.cellOp ∅ c := by
  unfold cellOp markOp
  exact (G.mulVar_comp_weightedChainOp (k := ZMod 2) _ _ _ _ j).symm

theorem collapseRel_le_comap_cellOp (m : Fin (l + 1) → Fin n) (c : Fin n × Fin n → ZMod 2) :
    collapseRel m ≤ (collapseRel m).comap (G.cellOp ∅ c) :=
  collapseRel_le_comap _ fun t => G.cellOp_comp_mulVar c (m t)

/-- The weighted count is a chain map of the associated graded complex. -/
theorem cellOp_apply_countOp (c : Fin n × Fin n → ZMod 2) (z : Gens n) :
    G.cellOp ∅ c (G.countOp (ZMod 2) ∅ 0 z) = G.countOp (ZMod 2) ∅ 0 (G.cellOp ∅ c z) := by
  have h := LinearMap.congr_fun (G.blockedBoundary_comp_cellOp ∅ c) z
  rw [blockedBoundary_one_eq_countOp, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.zero_apply, ← ZModModule.sub_eq_add, sub_eq_zero] at h
  exact h.symm

theorem existsUnique_cellMap (m : Fin (l + 1) → Fin n) (c : Fin n × Fin n → ZMod 2) :
    ∃! F, IsInduced G m G m (G.cellOp ∅ c) F :=
  G.existsUnique_isInduced m G m _ (G.collapseRel_le_comap_cellOp m c) fun z => by
    rw [G.cellOp_apply_countOp, sub_self]
    exact zero_mem _

/-- The operator on collapsed homology of a function on the cells, linear in the function. -/
noncomputable def cellMap (m : Fin (l + 1) → Fin n) :
    (Fin n × Fin n → ZMod 2) →ₗ[ZMod 2] Module.End (ZMod 2) (G.collapsedHomology m) :=
  (AddMonoidHom.mk' (fun c => (G.existsUnique_cellMap m c).exists.choose) fun c d => by
    refine IsInduced.unique (φ := G.cellOp ∅ (c + d))
      (G.existsUnique_cellMap m (c + d)).exists.choose_spec ?_
    rw [cellOp_add]
    exact (G.existsUnique_cellMap m c).exists.choose_spec.add
      (G.existsUnique_cellMap m d).exists.choose_spec).toZModLinearMap 2

variable {G} {m : Fin (l + 1) → Fin n}

/-- The operator of the cell weights is induced by the weighted count. -/
theorem isInduced_cellMap (c : Fin n × Fin n → ZMod 2) :
    IsInduced G m G m (G.cellOp ∅ c) (G.cellMap m c) :=
  (G.existsUnique_cellMap m c).exists.choose_spec

/-- The operators of cell weights commute with the common variable. -/
theorem cellMap_comp_collapsedVar (c : Fin n × Fin n → ZMod 2) :
    G.cellMap m c ∘ₗ G.collapsedVar m = G.collapsedVar m ∘ₗ G.cellMap m c := by
  have h := (isInduced_cellMap c).comp (G.isInduced_collapsedVar m)
  rw [G.cellOp_comp_mulVar] at h
  exact h.unique ((G.isInduced_collapsedVar m).comp (isInduced_cellMap c))

/-- Weights whose count is null-homotopic by a map respecting the relations give zero. -/
theorem cellMap_eq_zero_of_homotopy {c : Fin n × Fin n → ZMod 2} (H : Gens n →ₗ[ZMod 2] Gens n)
    (hH : collapseRel m ≤ (collapseRel m).comap H)
    (h : G.cellOp ∅ c = G.countOp (ZMod 2) ∅ 0 ∘ₗ H + H ∘ₗ G.countOp (ZMod 2) ∅ 0) :
    G.cellMap m c = 0 :=
  (isInduced_cellMap c).eq_of_homotopic isInduced_zero hH fun z => by
    rw [LinearMap.zero_apply, sub_zero, h, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, add_comm, sub_self]
    exact zero_mem _

/-- The four corners of a box give zero. -/
theorem cellMap_box (a₁ a₂ b₁ b₂ : Fin n) :
    G.cellMap m (Pi.single (a₁, b₁) 1) + G.cellMap m (Pi.single (a₁, b₂) 1) +
      G.cellMap m (Pi.single (a₂, b₁) 1) + G.cellMap m (Pi.single (a₂, b₂) 1) = 0 := by
  rw [← map_add, ← map_add, ← map_add]
  refine cellMap_eq_zero_of_homotopy (stateScale (boxCount a₁ a₂ b₁ b₂))
    (collapseRel_le_comap _ fun t => lhom_ext_single_one fun x e => ?_) ?_
  · simp only [LinearMap.comp_apply, mulVar_single, stateScale_single, map_smul]
  · rw [cellOp_box, blockedBoundary_one_eq_countOp]

/-- The cell of an `X` gives zero. -/
theorem cellMap_X (i : Fin n) : G.cellMap m (Pi.single (i, G.X i) 1) = 0 :=
  (isInduced_cellMap _).unique (by
    rw [G.cellOp_eq_zero_of_marked ∅ (Or.inl rfl)]
    exact isInduced_zero)

/-- The cell of the `O` of an unmarked column gives zero: its count is the derivative of the
differential in that variable. -/
theorem cellMap_O {i : Fin n} (hi : ∀ t, m t ≠ i) :
    G.cellMap m (Pi.single (i, G.O i) 1) = 0 := by
  let E : Gens n →ₗ[ZMod 2] Gens n :=
    Finsupp.linearCombination (ZMod 2) fun g => (g.2 i : ZMod 2) • Finsupp.single g 1
  have hE : ∀ x e, E (Finsupp.single (x, e) 1) = (e i : ZMod 2) • Finsupp.single (x, e) 1 :=
    fun x e => by simp [E]
  refine cellMap_eq_zero_of_homotopy E
    (collapseRel_le_comap _ fun t => lhom_ext_single_one fun x e => ?_)
    (lhom_ext_single_one fun x e => ?_)
  · simp only [LinearMap.comp_apply, mulVar_single, hE, map_smul]
    simp [Pi.single_eq_of_ne (hi t).symm]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, hE, map_smul, countOp_single, one_smul,
      map_sum, cellOp, markOp_single, markTerm_eq_ite, if_true, chainWeight_single,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [hE, ← add_smul, ← G.coe_chainExponent_chain r.rect i, Int.cast_natCast, Pi.add_apply,
        Nat.cast_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · simp

variable (G)

/-- The parities of a function on the cells: for each component, the sum over the cells whose
column or row, but not both, lies on it. -/
def cellParity : (Fin n × Fin n → ZMod 2) → G.Component → ZMod 2 := fun c u =>
  ∑ p, c p *
    ((if G.comp p.1 = u then 1 else 0) + if G.comp (G.X.symm p.2) = u then 1 else 0)

variable {G}

/-- For a marking with at most one mark on every component, the operator of a cell weight is a
combination of operators of the components, with the parities as coefficients. -/
theorem exists_cellMap_eq_sum (hm : Function.Injective (G.comp ∘ m)) :
    ∃ α : G.Component → Module.End (ZMod 2) (G.collapsedHomology m),
      ∀ c, G.cellMap m c = ∑ u, G.cellParity c u • α u := by
  let i₀ : Fin n := m 0
  let R : Fin n → Fin n → Module.End (ZMod 2) (G.collapsedHomology m) := fun i j =>
    G.cellMap m (Pi.single (i, j) 1)
  let A : Fin n → Module.End (ZMod 2) (G.collapsedHomology m) := fun i => R i i₀
  let B : Fin n → Module.End (ZMod 2) (G.collapsedHomology m) := fun j => R i₀ j + R i₀ i₀
  have hAB : ∀ i j, R i j = A i + B j := fun i j => by
    have h := cellMap_box (G := G) (m := m) i i₀ j i₀
    rw [← sub_eq_zero, ZModModule.sub_eq_add]
    refine Eq.trans ?_ h
    simp only [A, B, R]
    abel
  have hB : ∀ j, B j = A (G.X.symm j) := fun j => by
    have h := hAB (G.X.symm j) (G.X (G.X.symm j))
    rw [show R (G.X.symm j) (G.X (G.X.symm j)) = 0 from cellMap_X _,
      Equiv.apply_symm_apply] at h
    rw [← sub_eq_zero, ZModModule.sub_eq_add, add_comm]
    exact h.symm
  have hR : ∀ i j, R i j = A i + A (G.X.symm j) := fun i j => by rw [hAB, hB]
  have hstep : ∀ i, (∀ t, m t ≠ i) → A (G.next i) = A i := fun i hi => by
    have h := hR i (G.O i)
    rw [show R i (G.O i) = 0 from cellMap_O hi] at h
    rw [← sub_eq_zero, ZModModule.sub_eq_add, next_apply, add_comm]
    exact h.symm
  have hnext : ∀ i, A (G.next i) = A i := by
    intro i
    by_cases hi : ∀ t, m t ≠ i
    · exact hstep i hi
    obtain ⟨t, rfl⟩ := not_forall_not.1 hi
    let s := G.columns (G.comp (m t))
    have hsum : ∑ a ∈ s, (A (G.next a) - A a) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact sum_equiv G.next (fun a => by simp [s, mem_columns, G.comp_next]) fun a _ => rfl
    rw [sum_eq_single (m t) (fun a ha hat => ?_)
      (fun h => absurd (G.mem_columns.2 rfl) h)] at hsum
    · exact sub_eq_zero.1 hsum
    · rw [sub_eq_zero]
      exact hstep a fun t' ht' => hat <| by
        rw [← ht', hm (show G.comp (m t') = G.comp (m t) by rw [ht']; exact G.mem_columns.1 ha)]
  have hconst : ∀ i j, G.comp i = G.comp j → A i = A j := fun i j hij => by
    obtain ⟨q, rfl⟩ := (G.comp_eq_comp_iff.1 hij).exists_nat_pow_eq
    clear hij
    induction q with
    | zero => rfl
    | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, hnext, ← ih]
  refine ⟨fun u => A (Function.surjInv G.comp_surjective u), fun c => ?_⟩
  conv_lhs => rw [pi_eq_sum_univ' c]
  simp only [map_sum, map_smul, cellParity, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_smul, ← smul_sum, add_smul, ite_smul, one_smul, zero_smul, sum_add_distrib,
    sum_ite_eq, mem_univ, if_true]
  rw [hconst _ p.1 (Function.surjInv_eq G.comp_surjective _),
    hconst _ (G.X.symm p.2) (Function.surjInv_eq G.comp_surjective _)]
  exact congrArg _ (hR p.1 p.2)

/-- **The operator of a cell weight depends only on its parities.** -/
theorem cellMap_eq_of_cellParity_eq (hm : Function.Injective (G.comp ∘ m))
    {c d : Fin n × Fin n → ZMod 2} (h : G.cellParity c = G.cellParity d) :
    G.cellMap m c = G.cellMap m d := by
  obtain ⟨α, hα⟩ := exists_cellMap_eq_sum hm
  rw [hα, hα, h]

/-- On the collapsed homology the variable of a column on the component of a mark is the common
variable. -/
theorem isInduced_mulVar_of_comp_eq {i : Fin n} {t : Fin (l + 1)}
    (h : G.comp i = G.comp (m t)) :
    IsInduced G m G m (mulVar (ZMod 2) (Equiv.Perm (Fin n)) i) (G.collapsedVar m) := by
  obtain ⟨F, hF⟩ : ∃ F, IsInduced G m G m (mulVar (ZMod 2) (Equiv.Perm (Fin n)) i) F :=
    (G.existsUnique_isInduced m G m _ (collapseRel_le_comap _ fun t' => by
        ext g : 2
        simp [mulVar, Finsupp.lmapDomain_apply, add_right_comm]) fun z => by
      have hc := LinearMap.congr_fun (G.mulVar_comp_countOp (k := ZMod 2) ∅ 0 i) z
      simp only [LinearMap.comp_apply] at hc
      rw [hc, sub_self]
      exact zero_mem _).exists
  obtain ⟨q, hq⟩ := (G.comp_eq_comp_iff.1 h).exists_nat_pow_eq
  let H := ∑ s ∈ range q, G.countOp (ZMod 2) ∅ (Pi.single ((G.next ^ (s + 1)) i) 1)
  have hH : collapseRel m ≤ (collapseRel m).comap H := by
    refine collapseRel_le_comap _ fun t' => LinearMap.ext fun z => ?_
    simp only [H, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact sum_congr rfl fun a _ => (LinearMap.congr_fun
      (G.mulVar_comp_countOp (k := ZMod 2) ∅ _ (m t')) z).symm
  suffices F = G.collapsedVar m from this ▸ hF
  refine hF.eq_of_homotopic (G.isInduced_collapsedVar m) hH fun z => ?_
  have hz := LinearMap.congr_fun (G.countOp_homotopy_sum (k := ZMod 2) ∅ i q) z
  simp only [blockedMulVar, notMem_empty, if_false, hq, LinearMap.add_apply,
    LinearMap.comp_apply] at hz
  change G.countOp (ZMod 2) ∅ 0 (H z) + H (G.countOp (ZMod 2) ∅ 0 z) = _ at hz
  rw [add_comm (H _), hz]
  refine Submodule.mem_iSup_of_mem t ⟨z, ?_⟩
  simp only [LinearMap.add_apply, ZModModule.sub_eq_add]
  rw [add_comm (mulVar (ZMod 2) (Equiv.Perm (Fin n)) i z), add_assoc,
    ← add_assoc (mulVar (ZMod 2) (Equiv.Perm (Fin n)) i z), ZModModule.add_self, zero_add,
    add_comm]

/-- The count of the rectangles with exactly the `X` of column `e`, the differential and the
weighted count as weighted counts of the rectangles without the `X`s of the other columns. -/
private theorem countOp_eq_weightedChainOp (e : Fin n) :
    G.countOp (ZMod 2) ∅ (Pi.single e 1) = G.weightedChainOp (ZMod 2) (univ.erase e)
        (fun r => (r.rect.chain (e, G.X e) : ZMod 2)) (fun _ => True) RectB.chain ∧
      G.countOp (ZMod 2) ∅ 0 = G.weightedChainOp (ZMod 2) (univ.erase e)
        (fun r => 1 + (r.rect.chain (e, G.X e) : ZMod 2)) (fun _ => True) RectB.chain ∧
      ∀ c, G.cellOp ∅ c = G.weightedChainOp (ZMod 2) (univ.erase e)
        (fun r => chainWeight c r.rect.chain * (1 + (r.rect.chain (e, G.X e) : ZMod 2)))
        (fun _ => True) RectB.chain := by
  have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have hsplit : ∀ r : EmptyRectB n, (G.ChainCond ∅ (Pi.single e 1) r.rect.chain ↔
      (∀ a ∈ univ.erase e, r.rect.chain (a, G.X a) = 0) ∧ r.rect.chain (e, G.X e) = 1) ∧
      (G.ChainCond ∅ 0 r.rect.chain ↔
      (∀ a ∈ univ.erase e, r.rect.chain (a, G.X a) = 0) ∧ r.rect.chain (e, G.X e) = 0) := by
    refine fun r => ⟨?_, ?_⟩ <;>
      simp only [ChainCond, notMem_empty, false_implies, implies_true, and_true, funext_iff,
        Pi.single_apply, Pi.zero_apply, mem_erase, mem_univ] <;>
      exact ⟨fun h => ⟨fun a ha => by simpa [ha] using h a, by simpa using h e⟩,
        fun h a => by
          by_cases ha : a = e
          · simpa [ha] using h.2
          · simpa [ha] using h.1 a ha⟩
  refine ⟨lhom_ext_single_one fun x μ => ?_, lhom_ext_single_one fun x μ => ?_,
    fun c => lhom_ext_single_one fun x μ => ?_⟩
  · rw [countOp_single, one_smul, weightedChainOp_single]
    refine sum_congr rfl fun r _ => ?_
    simp only [(hsplit r).1, chainTermOn, if_true]
    rcases r.rect.chain_eq_zero_or_eq_one (e, G.X e) with h | h <;> simp [h]
  · rw [countOp_single, one_smul, weightedChainOp_single]
    refine sum_congr rfl fun r _ => ?_
    simp only [(hsplit r).2, chainTermOn, if_true]
    rcases r.rect.chain_eq_zero_or_eq_one (e, G.X e) with h | h <;> simp [h, h11]
  · rw [cellOp, markOp_single, weightedChainOp_single]
    refine sum_congr rfl fun r _ => ?_
    simp only [markTerm_eq_ite, (hsplit r).2, chainTermOn, if_true]
    rcases r.rect.chain_eq_zero_or_eq_one (e, G.X e) with h | h <;> simp [h, h11]

/-- **The weighted homotopy of the two variables at an `X`.**  The weighted count and the count
with the `X` of column `e` anticommute, up to the count with both, to the weights of the row and
of the column of that `X` times their variables. -/
theorem exists_cellOp_countOp_single_add (c : Fin n × Fin n → ZMod 2) (e : Fin n) :
    ∃ P : Gens n →ₗ[ZMod 2] Gens n,
      (∀ j, P ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) j =
        mulVar (ZMod 2) (Equiv.Perm (Fin n)) j ∘ₗ P) ∧
      G.cellOp ∅ c ∘ₗ G.countOp (ZMod 2) ∅ (Pi.single e 1) +
          G.countOp (ZMod 2) ∅ (Pi.single e 1) ∘ₗ G.cellOp ∅ c +
          (G.countOp (ZMod 2) ∅ 0 ∘ₗ P + P ∘ₗ G.countOp (ZMod 2) ∅ 0) =
        (∑ i, c (i, G.X e)) • mulVar (ZMod 2) (Equiv.Perm (Fin n)) (G.O.symm (G.X e)) +
          (∑ j, c (e, j)) • mulVar (ZMod 2) (Equiv.Perm (Fin n)) e := by
  refine ⟨G.weightedChainOp (ZMod 2) (univ.erase e)
    (fun r => chainWeight c r.rect.chain * (r.rect.chain (e, G.X e) : ZMod 2)) (fun _ => True)
    RectB.chain, fun j => (G.mulVar_comp_weightedChainOp _ _ _ _ j).symm, ?_⟩
  obtain ⟨h₁, h₀, hc⟩ := G.countOp_eq_weightedChainOp e
  rw [h₁, h₀, hc c]
  refine lhom_ext_single_one fun x μ => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, mulVar_single,
    G.weightedChainOp_weightedChainOp_single _ _ _ _ _ _ _ (fun r _ p => r.chain_nonneg p)
      (fun r _ p => r.chain_nonneg p), and_self, if_true, ← sum_add_distrib, ← add_smul]
  have key := sum_juxt_of_add_self (add_self_eq_zero_of_charTwo (k := ZMod 2))
    (fun C z => (chainWeight c C * (C (e, G.X e) : ZMod 2)) •
      G.chainTermOn (ZMod 2) (univ.erase e) μ C z) x
  refine Eq.trans (sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ _ => ?_) (key.trans ?_)
  · change _ = (chainWeight c (r₁.rect.chain + r₂.rect.chain) *
      (((r₁.rect.chain + r₂.rect.chain) (e, G.X e) : ℤ) : ZMod 2)) •
        G.chainTermOn (ZMod 2) (univ.erase e) μ (r₁.rect.chain + r₂.rect.chain) r₂.tgt
    congr 1
    rw [chainWeight_add, Pi.add_apply, Int.cast_add]
    ring_nf
    simp [CharTwo.two_eq_zero]
  · have hn := G.two_le_of_column e
    rw [sum_add_distrib]
    congr 1
    · rw [Fintype.sum_eq_single (G.X e) fun i hi => by
        rw [hAnnulus_finRotate_apply hn]
        simp [hi.symm]]
      simp only [chainTermOn, hAnnulus_finRotate_apply hn, chainExponent_hAnnulus G hn,
        chainWeight]
      simp [Fintype.sum_prod_type, Finsupp.smul_single]
    · rw [Fintype.sum_eq_single e fun i hi => by
        rw [vAnnulus_finRotate_apply hn]
        simp [hi.symm]]
      simp only [chainTermOn, vAnnulus_finRotate_apply hn, chainExponent_vAnnulus G hn,
        chainWeight]
      simp [Fintype.sum_prod_type, Finsupp.smul_single]
      rw [sum_comm]
      simp

/-- **The operator of a cell weight and the count with one `X` in a union of components.**  Their
anticommutator is the common variable times the parities of the components. -/
theorem cellMap_comp_oneX_add (hm : Function.Surjective (G.comp ∘ m)) {D : Finset (Fin n)}
    (hD : ∀ c, c ∈ D ↔ G.next c ∈ D) {F : Module.End (ZMod 2) (G.collapsedHomology m)}
    (hF : IsInduced G m G m (G.oneXOp D) F) (c : Fin n × Fin n → ZMod 2) :
    G.cellMap m c ∘ₗ F + F ∘ₗ G.cellMap m c =
      (∑ u ∈ D.image G.comp, G.cellParity c u) • G.collapsedVar m := by
  choose P hPU hP using fun e => G.exists_cellOp_countOp_single_add c e
  have hvar : ∀ i, IsInduced G m G m (mulVar (ZMod 2) (Equiv.Perm (Fin n)) i) (G.collapsedVar m) :=
    fun i => by
      obtain ⟨t, ht⟩ := hm (G.comp i)
      exact isInduced_mulVar_of_comp_eq (t := t) ht.symm
  have hT := isInduced_sum (G := G) (m := m) (G' := G) (m' := m) D fun e _ =>
    ((hvar (G.O.symm (G.X e))).smul (∑ i, c (i, G.X e))).add ((hvar e).smul (∑ j, c (e, j)))
  have hH : collapseRel m ≤ (collapseRel m).comap (∑ e ∈ D, P e) := by
    refine collapseRel_le_comap _ fun t => LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact sum_congr rfl fun e _ => LinearMap.congr_fun (hPU e (m t)) z
  rw [(((isInduced_cellMap c).comp hF).add (hF.comp (isInduced_cellMap c))).eq_of_homotopic hT hH
    fun z => ?_]
  · rw [sum_add_distrib, ← sum_smul, ← sum_smul, ← add_smul, ← sum_add_distrib]
    congr 1
    have hmem : ∀ i, G.comp i ∈ D.image G.comp ↔ i ∈ D := fun i => by
      refine ⟨fun hi => ?_, mem_image_of_mem _⟩
      obtain ⟨a, ha, hai⟩ := mem_image.1 hi
      obtain ⟨q, rfl⟩ := (G.comp_eq_comp_iff.1 hai).exists_nat_pow_eq
      clear hai hi
      induction q with
      | zero => exact ha
      | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hD _).1 ih
    simp only [cellParity]
    rw [sum_comm (s := D.image G.comp)]
    simp only [sum_add_distrib, sum_ite_eq, hmem, mul_add, mul_ite, mul_one, mul_zero,
      sum_add_distrib, Fintype.sum_prod_type]
    rw [add_comm]
    congr 1
    · exact (sum_congr rfl fun x hx => by simp [hx]).trans
        (sum_subset (subset_univ D) fun x _ hx => by simp [hx])
    · rw [sum_comm (t := (univ : Finset (Fin n))), sum_comm (f := fun i j => if G.X.symm j ∈ D then
        c (i, j) else 0), ← Equiv.sum_comp G.X fun j => ∑ i, if G.X.symm j ∈ D then c (i, j) else 0]
      simp only [Equiv.symm_apply_apply, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
      exact sum_comm
  · have hz : ∀ e, _ = _ := fun e => LinearMap.congr_fun (hP e) z
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hz
    simp only [oneXOp, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_mem fun e _ => ?_
    simp only [ZModModule.sub_eq_add]
    convert zero_mem (collapseRel m)
    rw [← hz e]
    abel_nf
    simp [two_zsmul, ZModModule.add_self]

end Diagram

end Grid
