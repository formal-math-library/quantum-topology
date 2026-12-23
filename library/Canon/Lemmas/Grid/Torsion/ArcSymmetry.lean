/-
The symmetries of the torus on collapsed homology, with the operators of one `X` and of cells.
-/
import Canon.Lemmas.Grid.RelabelSigned
import Canon.Lemmas.Grid.Torsion.ArcLevel

/-!
# Symmetries of the torus and collapsed homology

A symmetry of the torus carrying the markings of a grid diagram to those of another relabels the
empty rectangles, hence carries all the rectangle counts of the first diagram to those of the
second.  For a cyclic permutation and for the reflection in the diagonal this gives isomorphisms
of collapsed homology that commute with the common variable, with the counts of one `X` at every
label and with the counts weighted by cells of equal parities.

## Main results

* `Grid.Diagram.exists_linearEquiv_of_symmetry`: the general statement.
* `Grid.Diagram.exists_linearEquiv_cyclicPermutation`: cyclic permutations.
* `Grid.Diagram.exists_linearEquiv_transpose`: the reflection in the diagonal.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n l : ℕ} {G G' : Diagram n}

/-- **Symmetries.**  Let the states, the columns of the `O`s, the columns of the `X`s, the cells
and the empty rectangles be permuted compatibly, carrying `G` to `G'`.  The collapsed homologies
of corresponding markings are isomorphic, and the operators correspond. -/
theorem exists_linearEquiv_of_symmetry (m : Fin (l + 1) → Fin n)
    (es : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n)) (σ σX : Equiv.Perm (Fin n))
    (τ : Fin n × Fin n ≃ Fin n × Fin n) (Φ : EmptyRectB n ≃ EmptyRectB n)
    (hsrc : ∀ r, (Φ r).src = es r.src) (htgt : ∀ r, (Φ r).tgt = es r.tgt)
    (hchain : ∀ r p, (Φ r).rect.chain (τ p) = r.rect.chain p)
    (hO : ∀ i, τ (i, G.O i) = (σ i, G'.O (σ i)))
    (hX : ∀ i, τ (i, G.X i) = (σX i, G'.X (σX i))) :
    ∃ e : G.collapsedHomology m ≃ₗ[ZMod 2] G'.collapsedHomology (σ ∘ m),
      (∀ x, e (G.collapsedVar m x) = G'.collapsedVar (σ ∘ m) (e x)) ∧
      (∀ D F F', IsInduced G m G m (G.oneXOp D) F →
        IsInduced G' (σ ∘ m) G' (σ ∘ m) (G'.oneXOp (D.map σX.toEmbedding)) F' →
          ∀ x, e (F x) = F' (e x)) ∧
      ∀ c x, e (G.cellMap m c x) = G'.cellMap (σ ∘ m) (c ∘ τ.symm) (e x) := by
  classical
  let T : Gens n ≃ₗ[ZMod 2] Gens n := relabelGenerators (ZMod 2) es σ
  have hOr : ∀ r i, (Φ r).rect.chain (σ i, G'.O (σ i)) = r.rect.chain (i, G.O i) := fun r i => by
    rw [← hO, hchain]
  have hXr : ∀ r i, (Φ r).rect.chain (σX i, G'.X (σX i)) = r.rect.chain (i, G.X i) := fun r i => by
    rw [← hX, hchain]
  have hexp : ∀ (r : EmptyRectB n) (μ : Fin n → ℕ),
      (μ + G.chainExponent r.rect.chain) ∘ σ.symm =
        μ ∘ σ.symm + G'.chainExponent (Φ r).rect.chain := fun r μ => funext fun j => by
    simp only [Function.comp_apply, Pi.add_apply, chainExponent]
    rw [← hOr r (σ.symm j), Equiv.apply_symm_apply]
  have hcond : ∀ v r, G'.ChainCond ∅ (v ∘ σX.symm) (Φ r).rect.chain ↔
      G.ChainCond ∅ v r.rect.chain := fun v r => by
    simp only [ChainCond, funext_iff, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      and_true, Function.comp_apply]
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · rw [← hXr r i, h, Equiv.symm_apply_apply]
    · rw [← h (σX.symm i), ← hXr r (σX.symm i), Equiv.apply_symm_apply]
  have hcount : ∀ v z, T (G.countOp (ZMod 2) ∅ v z) =
      G'.countOp (ZMod 2) ∅ (v ∘ σX.symm) (T z) := fun v => by
    refine LinearMap.congr_fun (f := T.toLinearMap ∘ₗ G.countOp (ZMod 2) ∅ v)
      (g := G'.countOp (ZMod 2) ∅ (v ∘ σX.symm) ∘ₗ T.toLinearMap)
      (lhom_ext_single_one fun x μ => ?_)
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, countOp_single, one_smul, map_sum,
      relabelGenerators_single]
    refine Finset.sum_equiv Φ (fun r => by simp [hsrc]) fun r _ => ?_
    by_cases h : G.ChainCond ∅ v r.rect.chain
    · rw [if_pos h, if_pos ((hcond v r).2 h), relabelGenerators_single, htgt, hexp]
    · rw [if_neg h, if_neg fun h' => h ((hcond v r).1 h'), map_zero]
  have hd : ∀ z, T (G.countOp (ZMod 2) ∅ 0 z) = G'.countOp (ZMod 2) ∅ 0 (T z) := hcount 0
  have hweight : ∀ c r, chainWeight (c ∘ τ.symm) (Φ r).rect.chain =
      chainWeight c r.rect.chain := fun c r => by
    unfold chainWeight
    rw [← τ.sum_comp]
    simp [hchain]
  have hcell : ∀ c z, T (G.cellOp ∅ c z) = G'.cellOp ∅ (c ∘ τ.symm) (T z) := fun c => by
    refine LinearMap.congr_fun (f := T.toLinearMap ∘ₗ G.cellOp ∅ c)
      (g := G'.cellOp ∅ (c ∘ τ.symm) ∘ₗ T.toLinearMap)
      (lhom_ext_single_one fun x μ => ?_)
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, cellOp, markOp_single,
      markTerm_eq_ite, map_sum, if_true, map_smul, relabelGenerators_single]
    refine Finset.sum_equiv Φ (fun r => by simp [hsrc]) fun r _ => ?_
    rw [hweight]
    by_cases h : G.ChainCond ∅ 0 r.rect.chain
    · rw [if_pos h, if_pos (show G'.ChainCond ∅ 0 (Φ r).rect.chain from (hcond 0 r).2 h),
        relabelGenerators_single, htgt, hexp]
    · rw [if_neg h, if_neg (fun h' => h ((hcond 0 r).1 h') : ¬ G'.ChainCond ∅ 0 (Φ r).rect.chain),
        map_zero]
  have hU : ∀ i z, T (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ (σ i) (T z) := fun i => by
    refine LinearMap.congr_fun (f := T.toLinearMap ∘ₗ mulVar (ZMod 2) _ i)
      (g := mulVar (ZMod 2) _ (σ i) ∘ₗ T.toLinearMap)
      (lhom_ext_single_one fun x μ => ?_)
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, mulVar_single,
      relabelGenerators_single]
    refine congrArg (fun f => Finsupp.single (es x, f) (1 : ZMod 2)) (funext fun j => ?_)
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  have hd' : ∀ z, T.symm (G'.countOp (ZMod 2) ∅ 0 z) = G.countOp (ZMod 2) ∅ 0 (T.symm z) :=
    fun z => T.injective (by simp [hd])
  have hU' : ∀ i z, T.symm (mulVar (ZMod 2) _ (σ i) z) = mulVar (ZMod 2) _ i (T.symm z) :=
    fun i z => T.injective (by simp [hU])
  obtain ⟨A, hA, -⟩ := G.existsUnique_isInduced m G' (σ ∘ m) T.toLinearMap
    (collapseRel_le_comap _ fun t => LinearMap.ext fun z => hU (m t) z)
    fun z => by simp [hd]
  obtain ⟨B, hB, -⟩ := G'.existsUnique_isInduced (σ ∘ m) G m T.symm.toLinearMap
    (collapseRel_le_comap _ fun t => LinearMap.ext fun z => hU' (m t) z)
    fun z => by simp [hd']
  have hAB := hA.comp hB
  have hBA := hB.comp hA
  rw [LinearEquiv.comp_symm] at hAB
  rw [LinearEquiv.symm_comp] at hBA
  refine ⟨LinearEquiv.ofLinearMap A B (hAB.unique isInduced_id) (hBA.unique isInduced_id),
    fun x => ?_, fun D F F' hF hF' x => ?_, fun c x => ?_⟩
  · show (A ∘ₗ G.collapsedVar m) x = (G'.collapsedVar (σ ∘ m) ∘ₗ A) x
    have h1 := hA.comp (G.isInduced_collapsedVar m)
    rw [show T.toLinearMap ∘ₗ mulVar (ZMod 2) _ (m 0) =
      mulVar (ZMod 2) _ ((σ ∘ m) 0) ∘ₗ T.toLinearMap from LinearMap.ext (hU (m 0))] at h1
    exact LinearMap.congr_fun (h1.unique ((G'.isInduced_collapsedVar (σ ∘ m)).comp hA)) x
  · show (A ∘ₗ F) x = (F' ∘ₗ A) x
    have h1 := hA.comp hF
    rw [show T.toLinearMap ∘ₗ G.oneXOp D = G'.oneXOp (D.map σX.toEmbedding) ∘ₗ T.toLinearMap from
      LinearMap.ext fun z => by
        simp only [oneXOp, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sum_apply,
          map_sum, Finset.sum_map, Equiv.coe_toEmbedding, hcount]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (Pi.single i 1 : Fin n → ℤ) ∘ σX.symm = Pi.single (σX i) 1 from
          funext fun j => by simp [Pi.single_apply, Equiv.symm_apply_eq]]] at h1
    exact LinearMap.congr_fun (h1.unique (hF'.comp hA)) x
  · show (A ∘ₗ G.cellMap m c) x = (G'.cellMap (σ ∘ m) (c ∘ τ.symm) ∘ₗ A) x
    have h1 := hA.comp (isInduced_cellMap (G := G) (m := m) c)
    rw [show T.toLinearMap ∘ₗ G.cellOp ∅ c = G'.cellOp ∅ (c ∘ τ.symm) ∘ₗ T.toLinearMap from
      LinearMap.ext (hcell c)] at h1
    exact LinearMap.congr_fun
      (h1.unique ((isInduced_cellMap (G := G') (m := σ ∘ m) (c ∘ τ.symm)).comp hA)) x

/-- A symmetry respecting the labels gives an isomorphism commuting with the operators at every
label. -/
theorem exists_linearEquiv_of_labelled_symmetry {lab lab' : Fin n → Fin (l + 1)}
    {m : Fin (l + 1) → Fin n} (C : G'.Component ≃ Fin (l + 1))
    (hC : ∀ i, C (G'.comp i) = lab' i) (hm : ∀ t, lab (m t) = t)
    (es : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n)) (σ σX : Equiv.Perm (Fin n))
    (τ : Fin n × Fin n ≃ Fin n × Fin n) (Φ : EmptyRectB n ≃ EmptyRectB n)
    (hsrc : ∀ r, (Φ r).src = es r.src) (htgt : ∀ r, (Φ r).tgt = es r.tgt)
    (hchain : ∀ r p, (Φ r).rect.chain (τ p) = r.rect.chain p)
    (hO : ∀ i, τ (i, G.O i) = (σ i, G'.O (σ i)))
    (hX : ∀ i, τ (i, G.X i) = (σX i, G'.X (σX i)))
    (hσ : ∀ i, lab' (σ i) = lab i) (hσX : ∀ i, lab' (σX i) = lab i)
    (hτ : ∀ p t, ((if lab' (τ p).1 = t then 1 else 0) +
        if lab' (G'.X.symm (τ p).2) = t then 1 else 0 : ZMod 2) =
      (if lab p.1 = t then 1 else 0) + if lab (G.X.symm p.2) = t then 1 else 0) :
    ∃ e : G.collapsedHomology m ≃ₗ[ZMod 2] G'.collapsedHomology (σ ∘ m),
      (∀ x, e (G.collapsedVar m x) = G'.collapsedVar (σ ∘ m) (e x)) ∧
      (∀ t F F', IsInduced G m G m (G.oneXOp (Finset.univ.filter fun c => lab c = t)) F →
        IsInduced G' (σ ∘ m) G' (σ ∘ m)
          (G'.oneXOp (Finset.univ.filter fun c => lab' c = t)) F' → ∀ x, e (F x) = F' (e x)) ∧
      ∀ c c', (∀ t, G.labelParity lab c t = G'.labelParity lab' c' t) →
        ∀ x, e (G.cellMap m c x) = G'.cellMap (σ ∘ m) c' (e x) := by
  obtain ⟨e, hv, hf, hc⟩ :=
    exists_linearEquiv_of_symmetry m es σ σX τ Φ hsrc htgt hchain hO hX
  refine ⟨e, hv, fun t F F' hF hF' => hf _ F F' hF ?_, fun c c' hcc x => ?_⟩
  · rw [show (Finset.univ.filter fun c => lab c = t).map σX.toEmbedding =
      Finset.univ.filter fun c => lab' c = t from Finset.ext fun i => by
        obtain ⟨i, rfl⟩ := σX.surjective i
        simp [hσX]]
    exact hF'
  · rw [hc]
    refine LinearMap.congr_fun (cellMap_eq_of_labelParity_eq C hC
      (fun t => (hσ (m t)).trans (hm t)) fun t => ?_) (e x)
    rw [← hcc t]
    unfold labelParity
    rw [← τ.sum_comp]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, hτ]

/-- **Cyclic permutations.**  A labelled cyclic permutation carries the marks along and gives an
isomorphism of collapsed homology commuting with the operators. -/
theorem exists_linearEquiv_cyclicPermutation {lab lab' : Fin n → Fin (l + 1)}
    {m : Fin (l + 1) → Fin n} (h : G.IsLabelledCyclicPermutation lab G' lab')
    (C : G'.Component ≃ Fin (l + 1)) (hC : ∀ i, C (G'.comp i) = lab' i)
    (hm : ∀ t, lab (m t) = t) :
    ∃ m' : Fin (l + 1) → Fin n, (∀ t, lab' (m' t) = t) ∧
    ∃ e : G.collapsedHomology m ≃ₗ[ZMod 2] G'.collapsedHomology m',
      (∀ x, e (G.collapsedVar m x) = G'.collapsedVar m' (e x)) ∧
      (∀ t F F', IsInduced G m G m (G.oneXOp (Finset.univ.filter fun c => lab c = t)) F →
        IsInduced G' m' G' m' (G'.oneXOp (Finset.univ.filter fun c => lab' c = t)) F' →
          ∀ x, e (F x) = F' (e x)) ∧
      ∀ c c', (∀ t, G.labelParity lab c t = G'.labelParity lab' c' t) →
        ∀ x, e (G.cellMap m c x) = G'.cellMap m' c' (e x) := by
  obtain ⟨a, b, hO, hX, hlab⟩ := h
  set α : Equiv.Perm (Fin n) := finCycle a
  set γ : Equiv.Perm (Fin n) := (finCycle b)⁻¹
  have hα : IsArcPreserving α := isArcPreserving_finCycle a
  have hγ : IsArcPreserving γ := (isArcPreserving_finCycle b).inv
  have hb : ∀ i, finCycle b (γ i) = i := Equiv.apply_symm_apply _
  have hl : ∀ i, lab' (γ i) = lab i := fun i => by rw [hlab, hb]
  refine ⟨γ ∘ m, fun t => (hl (m t)).trans (hm t), ?_⟩
  refine exists_linearEquiv_of_labelled_symmetry C hC hm
    ((Equiv.mulLeft α).trans (Equiv.mulRight γ⁻¹)) γ γ (Equiv.prodCongr γ α)
    (EmptyRectB.relabelEquiv hα hγ) (fun r => EmptyRectB.relabel_src hα hγ r)
    (fun r => EmptyRectB.relabel_tgt hα hγ r)
    (fun r p => EmptyRectB.relabel_chain hα hγ r p.1 p.2) (fun i => ?_) (fun i => ?_) hl hl
    fun p t => ?_
  · refine Prod.ext rfl ?_
    show α (G.O i) = G'.O (γ i)
    rw [hO, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb]
  · refine Prod.ext rfl ?_
    show α (G.X i) = G'.X (γ i)
    rw [hX, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb]
  · obtain ⟨i, j⟩ := p
    show (if lab' (γ i) = t then 1 else 0) + (if lab' (G'.X.symm (α j)) = t then 1 else 0) = _
    rw [show G'.X.symm (α j) = γ (G.X.symm j) from by
      rw [Equiv.symm_apply_eq, hX, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb,
        Equiv.apply_symm_apply], hl, hl]

/-- **The reflection in the diagonal.**  The transposed diagram, with the mark of a column moved
to the row of its `O`, has isomorphic collapsed homology, commuting with the operators. -/
theorem exists_linearEquiv_transpose {lab lab' : Fin n → Fin (l + 1)}
    {m : Fin (l + 1) → Fin n} (hO : G'.O = G.O⁻¹) (hX : G'.X = G.X⁻¹)
    (hlab : ∀ c, lab' (G.O c) = lab c) (hnext : ∀ c, lab (G.next c) = lab c)
    (C : G'.Component ≃ Fin (l + 1)) (hC : ∀ i, C (G'.comp i) = lab' i)
    (hm : ∀ t, lab (m t) = t) :
    ∃ e : G.collapsedHomology m ≃ₗ[ZMod 2] G'.collapsedHomology (G.O ∘ m),
      (∀ x, e (G.collapsedVar m x) = G'.collapsedVar (G.O ∘ m) (e x)) ∧
      (∀ t F F', IsInduced G m G m (G.oneXOp (Finset.univ.filter fun c => lab c = t)) F →
        IsInduced G' (G.O ∘ m) G' (G.O ∘ m)
          (G'.oneXOp (Finset.univ.filter fun c => lab' c = t)) F' → ∀ x, e (F x) = F' (e x)) ∧
      ∀ c c', (∀ t, G.labelParity lab c t = G'.labelParity lab' c' t) →
        ∀ x, e (G.cellMap m c x) = G'.cellMap (G.O ∘ m) c' (e x) := by
  have hlX : ∀ c, lab' (G.X c) = lab c := fun c => by
    have h := hnext (G.O.symm (G.X c))
    rw [next_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h
    rw [h, ← hlab, Equiv.apply_symm_apply]
  refine exists_linearEquiv_of_labelled_symmetry C hC hm (Equiv.inv _) G.O G.X
    (Equiv.prodComm _ _)
    ⟨EmptyRectB.transpose, EmptyRectB.transpose, EmptyRectB.transpose_transpose,
      EmptyRectB.transpose_transpose⟩
    (fun r => rfl) (fun r => rfl) (fun r p => EmptyRectB.transpose_chain r p.1 p.2)
    (fun i => ?_) (fun i => ?_) hlab hlX fun p t => ?_
  · exact Prod.ext rfl (by simp [hO])
  · exact Prod.ext rfl (by simp [hX])
  · obtain ⟨i, j⟩ := p
    show (if lab' j = t then 1 else 0) + (if lab' (G'.X.symm i) = t then 1 else 0) = _
    rw [show G'.X.symm i = G.X i from by simp [hX, Equiv.Perm.inv_def], hlX, add_comm]
    conv_lhs => rw [← G.X.apply_symm_apply j, hlX]

end Diagram

end Grid
