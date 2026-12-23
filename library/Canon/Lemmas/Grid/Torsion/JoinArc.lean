/-
A switch of two `O`s followed by the Bockstein and the switch back is a weighted count of
rectangles.
-/
import Canon.Lemmas.Grid.Concordance.Death
import Canon.Lemmas.Grid.Torsion.CellWeight
import Canon.Lemmas.Grid.Torsion.CollapseBasic
import Canon.Lemmas.Grid.Torsion.Join
import Canon.Lemmas.Grid.Torsion.OSwitch

/-!
# The Bockstein between the maps of a switch

Let `G'` arise from `G` by a switch of the `O`s in the columns `j`, `j'`, and let `j'` be no mark
of `m'`.  If a chain `z` is taken to `G'` and its differential is `(U_j + U_j') y` modulo the
relations of `m'`, then the image of `y` back in `G` is, modulo boundaries and the relations with
`j'` marked too, the count of rectangles weighted by their multiplicity at the cell of the column
`j'` in the row of the `O` of `j`.  The proof differentiates in the variable `U_j'`.

* `Grid.Diagram.IsOSwitch.switchMapBack_bockstein_sub_mem`: the identity.
* `Grid.Diagram.IsOSwitch.comp_eq_of_isInduced_cellOp`: on homology, a join followed by the
  reverse split.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n l l' : ℕ} {G G' : Diagram n} {j j' : Fin n}

/-- The derivative in the variable of a column on a generator, as a multiple of a generator. -/
theorem derivVar_single_eq_smul (c : Fin n) (x : Equiv.Perm (Fin n)) (a : Fin n → ℕ) :
    derivVar c (Finsupp.single (x, a) 1) =
      (a c : ZMod 2) • Finsupp.single (x, a - Pi.single c 1) 1 := by
  rw [derivVar_single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The derivative followed by the variable counts the exponent. -/
theorem mulVar_derivVar_single (c : Fin n) (x : Equiv.Perm (Fin n)) (a : Fin n → ℕ) :
    mulVar (ZMod 2) _ c (derivVar c (Finsupp.single (x, a) 1)) =
      (a c : ZMod 2) • Finsupp.single (x, a) 1 := by
  rw [derivVar_single_eq_smul, map_smul, mulVar_single]
  rcases Nat.eq_zero_or_pos (a c) with h | h
  · simp [h]
  · congr 3
    funext i
    by_cases hi : i = c
    · subst hi
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp [hi]

/-- The derivative in an unmarked variable keeps the relations. -/
theorem derivVar_mem_collapseRel {m : Fin (l + 1) → Fin n} {c : Fin n} (hc : ∀ t, m t ≠ c)
    {z : Gens n} (hz : z ∈ collapseRel m) : derivVar c z ∈ collapseRel m :=
  collapseRel_le_comap (derivVar c) (fun t => LinearMap.ext fun z => by
    simp only [LinearMap.comp_apply, derivVar_mulVar, if_neg (hc t), add_zero]) hz

/-- A marked variable is injective modulo the relations. -/
theorem mem_collapseRel_of_mulVar_mem {m : Fin (l + 1) → Fin n} (t : Fin (l + 1)) {z : Gens n}
    (h : mulVar (ZMod 2) _ (m t) z ∈ collapseRel m) : z ∈ collapseRel m := by
  obtain ⟨P, hker, hmark, -⟩ := exists_collapseMerge m
  rw [← hker, LinearMap.mem_ker, hmark] at h
  rw [← hker, LinearMap.mem_ker]
  exact Finsupp.ext fun p => by
    rw [← mulVar_apply_add (m 0) (P z) p, h]
    rfl

/-- The rectangles from a state, weighted by the multiplicity at a cell. -/
theorem cellOp_single_single (G : Diagram n) (p : Fin n × Fin n) (x : Equiv.Perm (Fin n))
    (a : Fin n → ℕ) :
    G.cellOp ∅ (Pi.single p 1) (Finsupp.single (x, a) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        if G.ChainCond ∅ 0 r.rect.chain then
          (r.rect.chain p : ZMod 2) • Finsupp.single (r.tgt, a + G.chainExponent r.rect.chain) 1
        else 0 := by
  simp only [cellOp, markOp_single, if_true, markTerm_eq_ite, chainWeight_single, smul_ite,
    smul_zero]

/-- The variable times the derivative of the differential counts the cell of the `O`. -/
theorem mulVar_derivVar_countOp (G : Diagram n) (c : Fin n) (z : Gens n) :
    mulVar (ZMod 2) _ c (derivVar c (G.countOp (ZMod 2) ∅ 0 z) +
      G.countOp (ZMod 2) ∅ 0 (derivVar c z)) = G.cellOp ∅ (Pi.single (c, G.O c) 1) z := by
  refine LinearMap.congr_fun
    (f := mulVar (ZMod 2) _ c ∘ₗ (derivVar c ∘ₗ G.countOp (ZMod 2) ∅ 0 +
      G.countOp (ZMod 2) ∅ 0 ∘ₗ derivVar c))
    (g := G.cellOp ∅ (Pi.single (c, G.O c) 1)) (lhom_ext_single_one fun x a => ?_) z
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  rw [← LinearMap.comp_apply (f := mulVar (ZMod 2) _ c) (g := G.countOp (ZMod 2) ∅ 0),
    G.mulVar_comp_countOp, LinearMap.comp_apply, mulVar_derivVar_single, map_smul, countOp_single,
    one_smul, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, cellOp_single_single]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · rw [mulVar_derivVar_single, ← add_smul, Pi.add_apply, Nat.cast_add]
    congr 1
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add, chainExponent]
    rcases RectB.chain_eq_zero_or_eq_one r.rect (c, G.O c) with e | e <;> simp [e]
  · simp

/-- **The Bockstein between the maps of a switch is the count weighted by one cell.** -/
theorem IsOSwitch.switchMapBack_bockstein_sub_mem (h : IsOSwitch G G' j j')
    {m : Fin (l + 1) → Fin n} {m' : Fin (l' + 1) → Fin n}
    (hj'm : j' ∈ Set.range m) (hjm : j ∈ Set.range m) (hj'm' : ∀ t, m' t ≠ j')
    (hle : collapseRel m' ≤ collapseRel m) {z y : Gens n}
    (hy : G'.countOp (ZMod 2) ∅ 0 (switchMap G j j' z) -
      (mulVar (ZMod 2) _ j y + mulVar (ZMod 2) _ j' y) ∈ collapseRel m') :
    switchMapBack G j j' y - G.cellOp ∅ (Pi.single (j', G.O j) 1) z ∈
      LinearMap.range (G.countOp (ZMod 2) ∅ 0) ⊔ collapseRel m := by
  set μ := switchMapBack G j j'
  set σ := switchMap G j j'
  set d' := G'.countOp (ZMod 2) ∅ 0
  set d := G.countOp (ZMod 2) ∅ 0
  have hne : j ≠ j' := fun e => h.2.2.2 (by rw [e])
  have hrel : ∀ u, mulVar (ZMod 2) _ j u + mulVar (ZMod 2) _ j' u ∈ collapseRel m := by
    intro u
    obtain ⟨t, ht⟩ := hjm
    obtain ⟨t', ht'⟩ := hj'm
    have := add_mem (Submodule.mem_iSup_of_mem (p := fun t => LinearMap.range
      (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) + mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m 0)))
      t ⟨u, rfl⟩) (Submodule.mem_iSup_of_mem t' ⟨u, rfl⟩)
    rw [LinearMap.add_apply, LinearMap.add_apply, ht, ht', add_add_add_comm,
      show mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m 0) u + mulVar (ZMod 2) _ (m 0) u = 0 from
        ZModModule.add_self _, add_zero] at this
    exact this
  have hμrel : collapseRel m ≤ (collapseRel m).comap μ :=
    collapseRel_le_comap μ fun t => switchMapBack_comp_mulVar (m t)
  -- `y` is the derivative of `d' (σ z)`
  have hyD : derivVar j' (d' (σ z)) - y ∈ collapseRel m := by
    have h1 := hle (derivVar_mem_collapseRel hj'm' hy)
    rw [map_sub, map_add, derivVar_mulVar, derivVar_mulVar, if_neg hne, if_pos rfl, add_zero,
      add_comm (mulVar (ZMod 2) _ j' (derivVar j' y)) y] at h1
    have h2 := add_mem h1 (hrel (derivVar j' y))
    convert h2 using 1
    abel
  -- the commutator of the derivative and the differential, carried back, is the cell
  set Φ : Gens n := derivVar j' (d' (σ z)) + d' (derivVar j' (σ z)) with hΦ
  have hw : ∀ (H : Diagram n) (x : Equiv.Perm (Fin n)) (a : Fin n → ℕ),
      H.cellOp ∅ (Pi.single (j', G.O j) 1) (Finsupp.single (x, a) 1) =
        ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
          if H.ChainCond ∅ 0 r.rect.chain then
            (r.rect.chain (j', G.O j) : ZMod 2) •
              Finsupp.single (r.tgt, a + H.chainExponent r.rect.chain) 1 else 0 :=
    fun H x a => H.cellOp_single_single _ x a
  have hcell : μ Φ - G.cellOp ∅ (Pi.single (j', G.O j) 1) z ∈ collapseRel m := by
    obtain ⟨t, ht⟩ := hj'm
    refine mem_collapseRel_of_mulVar_mem t ?_
    rw [ht, map_sub, ← LinearMap.comp_apply (f := mulVar (ZMod 2) _ j') (g := μ),
      ← switchMapBack_comp_mulVar, LinearMap.comp_apply, hΦ, mulVar_derivVar_countOp,
      show G'.O j' = G.O j by
        rw [h.2.2.1, Equiv.Perm.mul_apply, Equiv.swap_apply_right]]
    have h1 := hμrel (h.switchMap_sub_mem hjm ⟨t, ht⟩ 0 _ (hw G) (hw G') z)
    rw [Submodule.mem_comap, map_sub, ← LinearMap.comp_apply (f := μ) (g := σ),
      switchMapBack_comp_switchMap] at h1
    have h2 := hrel (G.cellOp ∅ (Pi.single (j', G.O j) 1) z)
    convert sub_mem h2 h1 using 1
    simp only [ZModModule.sub_eq_add]
    linear_combination (norm := abel)
      -(ZModModule.add_self (mulVar (ZMod 2) _ j (G.cellOp ∅ (Pi.single (j', G.O j) 1) z)))
  obtain ⟨t, ht⟩ := hjm
  have hchain : μ (d' (derivVar j' (σ z))) - d (μ (derivVar j' (σ z))) ∈ collapseRel m :=
    h.switchMapBack_countOp_sub_mem ⟨t, ht⟩ hj'm 0 _
  have hμy : μ (derivVar j' (d' (σ z))) - μ y ∈ collapseRel m := by
    rw [← map_sub]
    exact hμrel hyD
  have key : μ y - G.cellOp ∅ (Pi.single (j', G.O j) 1) z =
      d (μ (derivVar j' (σ z))) + ((μ Φ - G.cellOp ∅ (Pi.single (j', G.O j) 1) z) +
        (μ (d' (derivVar j' (σ z))) - d (μ (derivVar j' (σ z)))) -
        (μ (derivVar j' (d' (σ z))) - μ y)) := by
    rw [hΦ, map_add]
    simp only [ZModModule.sub_eq_add]
    linear_combination (norm := abel)
      -(ZModModule.add_self (μ (derivVar j' (d' (σ z))))) -
        ZModModule.add_self (μ (d' (derivVar j' (σ z)))) -
        ZModModule.add_self (d (μ (derivVar j' (σ z))))
  rw [key]
  exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
    (Submodule.mem_sup_right (sub_mem (add_mem hcell hchain) hμy))

/-- **A join followed by the reverse split is the count weighted by one cell.**  For the maps of
`Grid.Diagram.IsOSwitch.exists_joinMaps`, `E` induced by the switch back and `F` the Bockstein of
the switched chain, the composite `E ∘ F` is the operator induced by the count weighted by the
multiplicity at the cell of the column `j'` in the row of the `O` of `j`. -/
theorem IsOSwitch.comp_eq_of_isInduced_cellOp {S : Diagram n} (h : IsOSwitch S G' j j')
    {m : Fin (l + 1 + 1) → Fin n} {m' : Fin (l + 1) → Fin n}
    (hm : Set.range m = insert j' (Set.range m')) (hj : j ∈ Set.range m')
    (hj' : j' ∉ Set.range m')
    {F : S.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'}
    {E : G'.collapsedHomology m' →ₗ[ZMod 2] S.collapsedHomology m}
    (hE : IsInduced G' m' S m (switchMapBack S j j') E)
    (hF : ∀ z (hz : S.collapsedBoundary m (Submodule.Quotient.mk z) = 0) (y : Gens n),
      G'.countOp (ZMod 2) ∅ 0 (switchMap S j j' z) + (mulVar (ZMod 2) (Equiv.Perm (Fin n)) j +
          mulVar (ZMod 2) (Equiv.Perm (Fin n)) j') y ∈ collapseRel m' →
        ∃ hy : G'.collapsedBoundary m' (Submodule.Quotient.mk y) = 0,
          F (Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩) =
            Submodule.Quotient.mk ⟨Submodule.Quotient.mk y, hy⟩)
    {R : Module.End (ZMod 2) (S.collapsedHomology m)}
    (hR : IsInduced S m S m (S.cellOp ∅ (Pi.single (j', S.O j) 1)) R) : E ∘ₗ F = R := by
  have hjm : j ∈ Set.range m := hm ▸ Set.mem_insert_of_mem _ hj
  have hjm' : j' ∈ Set.range m := hm ▸ Set.mem_insert _ _
  have hle : collapseRel m' ≤ collapseRel m := by
    refine iSup_le fun t => ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, ha⟩ : m' t ∈ Set.range m := hm ▸ Set.mem_insert_of_mem _ ⟨t, rfl⟩
    obtain ⟨b, hb⟩ : m' 0 ∈ Set.range m := hm ▸ Set.mem_insert_of_mem _ ⟨0, rfl⟩
    rw [LinearMap.add_apply, ← ha, ← hb]
    exact mulVar_add_mulVar_mem_collapseRel m a b z
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨x, hx⟩ := x
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      have hσz : G'.countOp (ZMod 2) ∅ 0 (switchMap S j j' z) ∈ collapseRel m := by
        have h1 := h.switchMap_countOp_sub_mem hjm hjm' 0 z
        have h2 : switchMap S j j' (S.countOp (ZMod 2) ∅ 0 z) ∈ collapseRel m :=
          collapseRel_le_comap _ (fun t => switchMap_comp_mulVar (m t))
            (collapsedBoundary_mk_eq_zero.1 hx)
        simpa using sub_mem h2 h1
      obtain ⟨r', hr', y, hy⟩ := exists_add_of_mem_collapseRel_insert hm hj hσz
      obtain ⟨hy', hFz⟩ := hF z hx y (by
        rw [hy, add_assoc, ZModModule.add_self, add_zero]
        exact hr')
      obtain ⟨hEy', hEy⟩ := hE y hy'
      obtain ⟨hRz', hRz⟩ := hR z hx
      rw [LinearMap.comp_apply, hFz, hEy, hRz]
      have key := h.switchMapBack_bockstein_sub_mem (z := z) (y := y) hjm' hjm
        (fun t ht => hj' ⟨t, ht⟩) hle (by
          rwa [hy, LinearMap.add_apply, add_sub_cancel_right])
      obtain ⟨_, ⟨w, rfl⟩, r, hr, hsum⟩ := Submodule.mem_sup.1 key
      refine (Submodule.Quotient.eq _).2 ⟨Submodule.Quotient.mk w, ?_⟩
      refine (Submodule.Quotient.eq _).2 ?_
      rw [ZModModule.sub_eq_add] at hsum ⊢
      simp only [ZModModule.sub_eq_add]
      rw [← hsum, show S.countOp (ZMod 2) ∅ 0 w + (S.countOp (ZMod 2) ∅ 0 w + r) = r by
        rw [← add_assoc, ZModModule.add_self, zero_add]]
      exact hr

end Diagram

end Grid
