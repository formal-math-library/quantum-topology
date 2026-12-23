/-
The maps of a switch of the `O`s of two adjacent columns.
-/
import Canon.Lemmas.Grid.Torsion.CellWeight
import Canon.Lemmas.Grid.Torsion.Collapse
import Canon.Lemmas.Grid.Diagram

/-!
# Switched `O`s

Two diagrams with the same `X`s whose `O`s are switched in two adjacent columns `j`, `j'`, on
different components of the first, have the same rectangles for every prescribed multiplicities
at the `X`s, and their exponents differ by the change of one bit of the state: whether the point
on the line between the two columns lies between the rows of the two `O`s.  So modulo the relation
`U_j = U_j'` there are diagonal maps both ways whose composites are `U_j`.

* `Grid.Diagram.IsOSwitch`: the switch.
* `Grid.Diagram.switchMap`, `Grid.Diagram.switchMapBack`: the two maps.
* `Grid.Diagram.IsOSwitch.switchMap_sub_mem`, `Grid.Diagram.IsOSwitch.switchMapBack_sub_mem`: they
  intertwine weighted counts of rectangles modulo the relations.
* `Grid.Diagram.IsOSwitch.switchMap_cellOp_sub_mem`,
  `Grid.Diagram.IsOSwitch.switchMapBack_cellOp_sub_mem`: in particular the counts of cells.
* `Grid.Diagram.IsOSwitch.exists_switchMaps`: the summary for the counts by multiplicities.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n l : ℕ} {G G' : Diagram n} {j j' : Fin n}

/-- The second diagram arises from the first by a switch of the `O`s of the adjacent columns `j`
and `j'`, which lie on different components of the first. -/
def IsOSwitch (G G' : Diagram n) (j j' : Fin n) : Prop :=
  (j : ℕ) + 1 = j' ∧ G'.X = G.X ∧ G'.O = G.O * Equiv.swap j j' ∧ G.comp j ≠ G.comp j'

/-- Whether the point of a state on the line between the two columns lies between the rows of
the two `O`s, above that of `j`. -/
def switchBit (G : Diagram n) (j j' : Fin n) (x : Equiv.Perm (Fin n)) : ℕ :=
  if InArc (x j') (G.O j) (G.O j') then 1 else 0

/-- The exponents of a rectangle at the two switched columns. -/
theorem IsOSwitch.chainExponent_add (h : IsOSwitch G G' j j') (r : EmptyRectB n) :
    G'.chainExponent r.rect.chain j + G'.chainExponent r.rect.chain j' + switchBit G j j' r.src =
      G.chainExponent r.rect.chain j + G.chainExponent r.rect.chain j' +
        switchBit G j j' r.tgt := by
  obtain ⟨hj, -, hO, -⟩ := h
  have hne : G.O j ≠ G.O j' := fun e => by
    have := congrArg Fin.val (G.O.injective e)
    omega
  have hlr := r.rect.left_ne_right
  have hbt := r.rect.bottom_ne_top
  simp only [chainExponent, RectB.chain, switchBit, hO, Equiv.Perm.mul_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  have arc : ∀ a b p q : Fin n, a ≠ b → p ≠ q →
      (if InArc q a b then (1 : ℕ) else 0) + (if InArc p q b then 1 else 0) =
        (if InArc p a b then 1 else 0) + if InArc p q a then 1 else 0 := by
    intro a b p q hab hpq
    split_ifs <;> simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at * <;> omega
  have hbit := arc (G.O j) (G.O j') r.rect.bottom r.rect.top hne hbt
  by_cases hl : r.rect.left = j'
  · have h1 : InArc r.rect.left r.rect.right j' ∧ ¬ InArc r.rect.left r.rect.right j := by
      simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *
      omega
    rw [show r.src j' = r.rect.bottom from hl ▸ r.src_left,
      show r.tgt j' = r.rect.top from hl ▸ r.tgt_left]
    simp only [h1.1, h1.2, true_and, false_and, if_false, Int.toNat_zero, zero_add]
    split_ifs at hbit ⊢ <;> omega
  by_cases hr : r.rect.right = j'
  · have h1 : InArc r.rect.left r.rect.right j ∧ ¬ InArc r.rect.left r.rect.right j' := by
      simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *
      omega
    rw [show r.src j' = r.rect.top from hr ▸ r.src_right,
      show r.tgt j' = r.rect.bottom from hr ▸ r.tgt_right]
    simp only [h1.1, h1.2, true_and, false_and, if_false, Int.toNat_zero, add_zero]
    split_ifs at hbit ⊢ <;> omega
  have h1 : InArc r.rect.left r.rect.right j ↔ InArc r.rect.left r.rect.right j' := by
    simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *
    omega
  rw [r.agree j' (Ne.symm hl) (Ne.symm hr)]
  simp only [h1]
  omega

/-- Modulo the relations, multiples of a state with the same total exponent at two marked columns
and the same exponents elsewhere agree. -/
theorem single_add_single_mem_collapseRel {m : Fin (l + 1) → Fin n} (hne : j ≠ j')
    (hjm : j ∈ Set.range m) (hjm' : j' ∈ Set.range m) (x : Equiv.Perm (Fin n))
    {e e' : Fin n → ℕ} (hoff : ∀ i, i ≠ j → i ≠ j' → e i = e' i)
    (hsum : e j + e j' = e' j + e' j') :
    Finsupp.single (x, e) (1 : ZMod 2) - Finsupp.single (x, e') 1 ∈ collapseRel m := by
  obtain ⟨t, rfl⟩ := hjm
  obtain ⟨t', rfl⟩ := hjm'
  have step : ∀ c : Fin n → ℕ, Finsupp.single (x, c + Pi.single (m t') 1) (1 : ZMod 2) -
      Finsupp.single (x, c + Pi.single (m t) 1) 1 ∈ collapseRel m := by
    intro c
    have hs : ∀ u, Finsupp.single (x, c + Pi.single (m u) 1) (1 : ZMod 2) +
        Finsupp.single (x, c + Pi.single (m 0) 1) 1 ∈ collapseRel m := fun u =>
      Submodule.mem_iSup_of_mem u ⟨Finsupp.single (x, c) 1, by
        simp [mulVar, Finsupp.lmapDomain_apply]⟩
    simpa [ZModModule.sub_eq_add, add_assoc, add_comm, add_left_comm,
      ← two_smul (ZMod 2), CharTwo.two_eq_zero] using add_mem (hs t') (hs t)
  have move : ∀ (q : ℕ) (c : Fin n → ℕ), Finsupp.single (x, c + Pi.single (m t') q) (1 : ZMod 2) -
      Finsupp.single (x, c + Pi.single (m t) q) 1 ∈ collapseRel m := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro c
      have h1 := step (c + Pi.single (m t') q)
      have h2 := ih (c + Pi.single (m t) 1)
      rw [Pi.single_add, Pi.single_add]
      have := add_mem h1 (by
        rwa [add_right_comm c (Pi.single (m t) 1) (Pi.single (m t') q),
          add_right_comm c (Pi.single (m t) 1) (Pi.single (m t) q)] at h2)
      simpa [add_assoc, sub_add_sub_cancel] using this
  have can : ∀ a : Fin n → ℕ, Finsupp.single (x, a) (1 : ZMod 2) -
      Finsupp.single (x, Function.update (Function.update a (m t') 0) (m t) (a (m t) + a (m t'))) 1
        ∈ collapseRel m := by
    intro a
    have h1 : a = Function.update a (m t') 0 + Pi.single (m t') (a (m t')) := by
      funext i
      by_cases hi : i = m t' <;> simp [hi]
    have h2 : Function.update (Function.update a (m t') 0) (m t) (a (m t) + a (m t')) =
        Function.update a (m t') 0 + Pi.single (m t) (a (m t')) := by
      funext i
      by_cases hi : i = m t
      · subst hi
        simp [hne]
      · simp [hi]
    rw [h2]
    nth_rewrite 1 [h1]
    exact move _ _
  have heq : Function.update (Function.update e (m t') 0) (m t) (e (m t) + e (m t')) =
      Function.update (Function.update e' (m t') 0) (m t) (e' (m t) + e' (m t')) := by
    funext i
    by_cases hi : i = m t
    · simp [hi, hsum]
    · by_cases hi' : i = m t'
      · simp [hi', hne.symm]
      · simp [hi, hi', hoff i hi hi']
  have := sub_mem (can e) (can e')
  rw [heq] at this
  simpa using this

/-- A diagonal map sends a weighted count of rectangles to one, modulo the relations, if it
changes the exponents of every rectangle at the two switched columns by the right amount. -/
private theorem diagonal_sub_mem {m : Fin (l + 1) → Fin n} (hne : j ≠ j')
    (hX : G'.X = G.X) (hjm : j ∈ Set.range m) (hjm' : j' ∈ Set.range m)
    (b : Equiv.Perm (Fin n) → ℕ)
    (hoff : ∀ i, i ≠ j → i ≠ j' → G'.O i = G.O i)
    (hb : ∀ r : EmptyRectB n,
      G.chainExponent r.rect.chain j + G.chainExponent r.rect.chain j' + b r.tgt =
        G'.chainExponent r.rect.chain j + G'.chainExponent r.rect.chain j' + b r.src)
    (v : Fin n → ℤ) (w : EmptyRectB n → ZMod 2) {φ φ' : Gens n →ₗ[ZMod 2] Gens n}
    (hφ : ∀ x a, φ (Finsupp.single (x, a) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        if G.ChainCond ∅ v r.rect.chain then
          w r • Finsupp.single (r.tgt, a + G.chainExponent r.rect.chain) 1 else 0)
    (hφ' : ∀ x a, φ' (Finsupp.single (x, a) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        if G'.ChainCond ∅ v r.rect.chain then
          w r • Finsupp.single (r.tgt, a + G'.chainExponent r.rect.chain) 1 else 0)
    (z : Gens n) :
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun g => (g.1, g.2 + Pi.single j (b g.1))) (φ z) -
      φ' (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun g => (g.1, g.2 + Pi.single j (b g.1))) z) ∈
      collapseRel m := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simpa [map_add, add_sub_add_comm] using add_mem hz hw
  | single g c =>
    obtain ⟨x, a⟩ := g
    rw [show Finsupp.single (x, a) c = c • Finsupp.single (x, a) (1 : ZMod 2) by simp, map_smul,
      map_smul, map_smul, map_smul, ← smul_sub, Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hφ, hφ',
      Finsupp.mapDomain_finsetSum, ← Finset.sum_sub_distrib]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr => ?_)
    have hcond : G'.ChainCond ∅ v r.rect.chain ↔ G.ChainCond ∅ v r.rect.chain := by
      simp [ChainCond, hX]
    have hsrc : r.src = x := (Finset.mem_filter.1 hr).2
    by_cases hc : G.ChainCond ∅ v r.rect.chain
    · rw [if_pos hc, if_pos (hcond.2 hc), Finsupp.mapDomain_smul, Finsupp.mapDomain_single,
        ← smul_sub]
      refine Submodule.smul_mem _ _
        (single_add_single_mem_collapseRel hne hjm hjm' _ (fun i hi hi' => ?_) ?_)
      · simp [chainExponent, hi, hoff i hi hi']
      · have := hb r
        rw [hsrc] at this
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
        omega
    · simp [hc, mt hcond.1 hc]

theorem switchBit_le_one (x : Equiv.Perm (Fin n)) : switchBit G j j' x ≤ 1 := by
  unfold switchBit
  split_ifs <;> omega

/-- The map of a switch from the first diagram to the second: `x ↦ U_j ^ (bit of x) · x`. -/
noncomputable def switchMap (G : Diagram n) (j j' : Fin n) : Gens n →ₗ[ZMod 2] Gens n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun g => (g.1, g.2 + Pi.single j (switchBit G j j' g.1))

/-- The map of a switch back from the second diagram: `x ↦ U_j ^ (1 - bit of x) · x`. -/
noncomputable def switchMapBack (G : Diagram n) (j j' : Fin n) : Gens n →ₗ[ZMod 2] Gens n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun g =>
    (g.1, g.2 + Pi.single j (1 - switchBit G j j' g.1))

theorem switchMap_comp_mulVar (i : Fin n) :
    switchMap G j j' ∘ₗ mulVar (ZMod 2) _ i = mulVar (ZMod 2) _ i ∘ₗ switchMap G j j' := by
  ext g : 2
  simp [switchMap, mulVar, Finsupp.lmapDomain_apply, add_right_comm]

theorem switchMapBack_comp_mulVar (i : Fin n) :
    switchMapBack G j j' ∘ₗ mulVar (ZMod 2) _ i = mulVar (ZMod 2) _ i ∘ₗ switchMapBack G j j' := by
  ext g : 2
  simp [switchMapBack, mulVar, Finsupp.lmapDomain_apply, add_right_comm]

theorem switchMapBack_comp_switchMap :
    switchMapBack G j j' ∘ₗ switchMap G j j' = mulVar (ZMod 2) _ j := by
  ext g : 2
  have := switchBit_le_one (G := G) (j := j) (j' := j') g.1
  simp [switchMap, switchMapBack, mulVar, Finsupp.lmapDomain_apply, add_assoc, ← Pi.single_add,
    Nat.add_sub_cancel' this]

theorem switchMap_comp_switchMapBack :
    switchMap G j j' ∘ₗ switchMapBack G j j' = mulVar (ZMod 2) _ j := by
  ext g : 2
  have := switchBit_le_one (G := G) (j := j) (j' := j') g.1
  simp [switchMap, switchMapBack, mulVar, Finsupp.lmapDomain_apply, add_assoc, ← Pi.single_add,
    Nat.sub_add_cancel this]

theorem IsOSwitch.O_eq_of_ne (h : IsOSwitch G G' j j') {i : Fin n} (hi : i ≠ j) (hi' : i ≠ j') :
    G'.O i = G.O i := by
  rw [h.2.2.1, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi hi']

/-- The map of a switch intertwines weighted counts modulo the relations. -/
theorem IsOSwitch.switchMap_sub_mem (h : IsOSwitch G G' j j') {m : Fin (l + 1) → Fin n}
    (hjm : j ∈ Set.range m) (hjm' : j' ∈ Set.range m)
    (v : Fin n → ℤ) (w : EmptyRectB n → ZMod 2) {φ φ' : Gens n →ₗ[ZMod 2] Gens n}
    (hφ : ∀ x a, φ (Finsupp.single (x, a) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        if G.ChainCond ∅ v r.rect.chain then
          w r • Finsupp.single (r.tgt, a + G.chainExponent r.rect.chain) 1 else 0)
    (hφ' : ∀ x a, φ' (Finsupp.single (x, a) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        if G'.ChainCond ∅ v r.rect.chain then
          w r • Finsupp.single (r.tgt, a + G'.chainExponent r.rect.chain) 1 else 0)
    (z : Gens n) :
    switchMap G j j' (φ z) - φ' (switchMap G j j' z) ∈ collapseRel m :=
  diagonal_sub_mem (fun e => h.2.2.2 (by rw [e])) h.2.1 hjm hjm' (switchBit G j j')
    (fun _ => h.O_eq_of_ne) (fun r => by
      have := h.chainExponent_add r
      omega) v w hφ hφ' z

/-- The map of a switch back intertwines weighted counts modulo the relations. -/
theorem IsOSwitch.switchMapBack_sub_mem (h : IsOSwitch G G' j j') {m : Fin (l + 1) → Fin n}
    (hjm : j ∈ Set.range m) (hjm' : j' ∈ Set.range m)
    (v : Fin n → ℤ) (w : EmptyRectB n → ZMod 2) {φ φ' : Gens n →ₗ[ZMod 2] Gens n}
    (hφ : ∀ x a, φ (Finsupp.single (x, a) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        if G.ChainCond ∅ v r.rect.chain then
          w r • Finsupp.single (r.tgt, a + G.chainExponent r.rect.chain) 1 else 0)
    (hφ' : ∀ x a, φ' (Finsupp.single (x, a) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        if G'.ChainCond ∅ v r.rect.chain then
          w r • Finsupp.single (r.tgt, a + G'.chainExponent r.rect.chain) 1 else 0)
    (z : Gens n) :
    switchMapBack G j j' (φ' z) - φ (switchMapBack G j j' z) ∈ collapseRel m :=
  diagonal_sub_mem (fun e => h.2.2.2 (by rw [e])) h.2.1.symm hjm hjm'
    (fun x => 1 - switchBit G j j' x) (fun _ hi hi' => (h.O_eq_of_ne hi hi').symm) (fun r => by
      have := h.chainExponent_add r
      have := switchBit_le_one (G := G) (j := j) (j' := j') r.src
      have := switchBit_le_one (G := G) (j := j) (j' := j') r.tgt
      omega) v w hφ' hφ z

/-- A weighted count of cells on a generator. -/
private theorem cellOp_single_eq (G : Diagram n) (c : Fin n × Fin n → ZMod 2)
    (x : Equiv.Perm (Fin n)) (a : Fin n → ℕ) :
    G.cellOp ∅ c (Finsupp.single (x, a) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        if G.ChainCond ∅ 0 r.rect.chain then
          chainWeight c r.rect.chain • Finsupp.single (r.tgt, a + G.chainExponent r.rect.chain) 1
        else 0 := by
  simp only [cellOp, markOp_single, if_true, markTerm_eq_ite, smul_ite, smul_zero]

/-- The map of a switch commutes with the counts weighted by cells, modulo the relations. -/
theorem IsOSwitch.switchMap_cellOp_sub_mem (h : IsOSwitch G G' j j') {m : Fin (l + 1) → Fin n}
    (hjm : j ∈ Set.range m) (hjm' : j' ∈ Set.range m) (c : Fin n × Fin n → ZMod 2) (z : Gens n) :
    switchMap G j j' (G.cellOp ∅ c z) - G'.cellOp ∅ c (switchMap G j j' z) ∈ collapseRel m :=
  h.switchMap_sub_mem hjm hjm' 0 _ (cellOp_single_eq G c) (cellOp_single_eq G' c) z

/-- The map of a switch back commutes with the counts weighted by cells, modulo the relations. -/
theorem IsOSwitch.switchMapBack_cellOp_sub_mem (h : IsOSwitch G G' j j')
    {m : Fin (l + 1) → Fin n} (hjm : j ∈ Set.range m) (hjm' : j' ∈ Set.range m)
    (c : Fin n × Fin n → ZMod 2) (z : Gens n) :
    switchMapBack G j j' (G'.cellOp ∅ c z) - G.cellOp ∅ c (switchMapBack G j j' z) ∈
      collapseRel m :=
  h.switchMapBack_sub_mem hjm hjm' 0 _ (cellOp_single_eq G c) (cellOp_single_eq G' c) z

/-- **The maps of a switch of `O`s.**  The two maps commute with all variables, their composites
are the variable of `j`, and modulo the relations of any marking with `j` and `j'` among the
marks they commute with all the counts of rectangles. -/
theorem IsOSwitch.exists_switchMaps (h : IsOSwitch G G' j j') :
    ∃ σ μ : Gens n →ₗ[ZMod 2] Gens n,
      (∀ i, σ ∘ₗ mulVar (ZMod 2) _ i = mulVar (ZMod 2) _ i ∘ₗ σ) ∧
      (∀ i, μ ∘ₗ mulVar (ZMod 2) _ i = mulVar (ZMod 2) _ i ∘ₗ μ) ∧
      μ ∘ₗ σ = mulVar (ZMod 2) _ j ∧ σ ∘ₗ μ = mulVar (ZMod 2) _ j ∧
      ∀ {l : ℕ} (m : Fin (l + 1) → Fin n), j ∈ Set.range m → j' ∈ Set.range m →
        (∀ v z, σ (G.countOp (ZMod 2) ∅ v z) - G'.countOp (ZMod 2) ∅ v (σ z) ∈ collapseRel m) ∧
        (∀ v z, μ (G'.countOp (ZMod 2) ∅ v z) - G.countOp (ZMod 2) ∅ v (μ z) ∈ collapseRel m) ∧
        (∀ D z, σ (G.oneXOp D z) - G'.oneXOp D (σ z) ∈ collapseRel m) ∧
        ∀ D z, μ (G'.oneXOp D z) - G.oneXOp D (μ z) ∈ collapseRel m := by
  refine ⟨switchMap G j j', switchMapBack G j j', switchMap_comp_mulVar,
    switchMapBack_comp_mulVar, switchMapBack_comp_switchMap, switchMap_comp_switchMapBack,
    fun {l} m hjm hjm' => ?_⟩
  have hc : ∀ (H : Diagram n) (v : Fin n → ℤ) (x : Equiv.Perm (Fin n)) (a : Fin n → ℕ),
      H.countOp (ZMod 2) ∅ v (Finsupp.single (x, a) 1) =
        ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
          if H.ChainCond ∅ v r.rect.chain then
            (1 : ZMod 2) • Finsupp.single (r.tgt, a + H.chainExponent r.rect.chain) 1 else 0 :=
    fun H v x a => by simp only [countOp_single, one_smul]
  have hσ := fun v z => h.switchMap_sub_mem hjm hjm' v (fun _ => 1) (hc G v) (hc G' v) z
  have hμ := fun v z => h.switchMapBack_sub_mem hjm hjm' v (fun _ => 1) (hc G v) (hc G' v) z
  refine ⟨hσ, hμ, fun D z => ?_, fun D z => ?_⟩ <;>
    simp only [oneXOp, LinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib]
  · exact Submodule.sum_mem _ fun c _ => hσ _ z
  · exact Submodule.sum_mem _ fun c _ => hμ _ z

end Diagram

end Grid
