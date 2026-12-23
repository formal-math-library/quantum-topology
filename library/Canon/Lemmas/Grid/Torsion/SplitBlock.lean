/-
The complex of a grid diagram with a block of two columns carrying a small unknot, against the
complex with that block merged into one blocked cell.
-/
import Canon.Lemmas.Grid.Concordance.SplitUnknot
import Canon.Lemmas.Grid.SignedStabilizationInstances
import Canon.Lemmas.Grid.StabilizationShapes
import Canon.Lemmas.Grid.Torsion.InsertOutside
import Canon.Lemmas.Grid.Torsion.MarkedCount
import Canon.Lemmas.Grid.Torsion.OneX

/-!
# A small unknot against a blocked cell

In the grid diagram `G'` the four cells around the lattice point `(c.succ, j.succ)` carry an
unknot of grid number two, the `O` of the column `c.castSucc` in the north-west.  On the grid of
`G` the four cells are the one cell `(c, j)`, which holds an `O` and, in the placement `σ`, an
`X`.  The states through the point give a chain map from the counts of the rectangles of `G`
without marks to the associated graded complex of `G'`, with a homotopy inverse up to the
variables of the old columns; it carries the counts with one mark in another column to the
counts with one `X`, and the count with one mark in the cell `(c, j)`, times the variable of `c`,
to a map homotopic to the count with one `X` on the unknot.

## Main results

* `Grid.Diagram.isSplitBlock_splitUnknot`: a split unknot is such a block.
* `Grid.Diagram.IsSplitBlock.countOp_stabEmbed`,
  `Grid.Diagram.IsSplitBlock.countOp_single_stabEmbed`: the inclusion intertwines the counts.
* `Grid.Diagram.IsSplitBlock.exists_inverse`: the homotopy inverse.
* `Grid.Diagram.IsSplitBlock.exists_oneXOp_pair_homotopy`: the unknot's count with one `X`.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- Two weighted counts whose conditions agree on the rectangles starting at a state of `A` agree
on the combinations of generators with state in `A`. -/
theorem weightedChainOp_congr_of_supported (G : Diagram n) {k : Type*} [CommRing k]
    (B : Finset (Fin n)) (w : EmptyRectB n → k) (cond cond' : RectB n → Prop)
    [DecidablePred cond] [DecidablePred cond'] (ch : RectB n → Fin n × Fin n → ℤ)
    {A : Set (Equiv.Perm (Fin n))}
    (h : ∀ r : EmptyRectB n, r.src ∈ A → (cond r.rect ↔ cond' r.rect))
    {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}
    (hz : z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 ∈ A}) :
    G.weightedChainOp k B w cond ch z = G.weightedChainOp k B w cond' ch z := by
  unfold weightedChainOp
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun g hg => ?_
  beta_reduce
  refine congrArg _ (Finset.sum_congr rfl fun r hr => if_congr (h r ?_) rfl rfl)
  rw [(Finset.mem_filter.1 hr).2]
  exact hz hg

/-- **A homotopy inverse from the identities of the block.**  If `1 + d' H₁ + H₁ d'` is `i + H₀ D₁`
with `i` and `D₁` into `I`, where `d'` and the count `Pa`, equal to `H₀` on `I`, have anticommutator
`U`, and `E` is a left inverse of the chain map `s` whose kernel on `I` consists of multiples of
the injective `U`, then `E ∘ i` is a chain map and `1 + s ∘ E ∘ i` is a boundary of a homotopy. -/
theorem exists_homotopy_of_identities {C C' : Type*} [AddCommGroup C] [Module (ZMod 2) C]
    [AddCommGroup C'] [Module (ZMod 2) C'] {d : C →ₗ[ZMod 2] C}
    {d' i D1 H0 H1 Pa U : C' →ₗ[ZMod 2] C'} {s : C →ₗ[ZMod 2] C'} {E : C' →ₗ[ZMod 2] C}
    (I : Submodule (ZMod 2) C') (hdd : ∀ z, d' (d' z) = 0)
    (hT : ∀ z, z + d' (H1 z) + H1 (d' z) = i z + H0 (D1 z))
    (hiI : ∀ z, i z ∈ I) (hD1I : ∀ z, D1 z ∈ I) (hD1 : ∀ z, d' (D1 z) = D1 (d' z))
    (hPa : ∀ z, d' (Pa z) + Pa (d' z) = U z) (hPaI : ∀ z ∈ I, Pa z = H0 z)
    (hUd : ∀ z, U (d' z) = d' (U z)) (hU : Function.Injective U) (hEU : ∀ z, E (U z) = 0)
    (hker : ∀ z ∈ I, E z = 0 → z ∈ LinearMap.range U) (hsI : ∀ u, s u ∈ I)
    (hEs : ∀ u, E (s u) = u) (hsd : ∀ u, d' (s u) = s (d u))
    (hEd : ∀ y ∈ I, E (d' y) = d (E y)) :
    ∃ w : C' →ₗ[ZMod 2] C', (∀ z, U (w z) = i z + s (E (i z))) ∧
      (∀ z, E (i (d' z)) = d (E (i z))) ∧
      ∀ z, z + s (E (i z)) = d' ((H1 + Pa ∘ₗ w) z) + (H1 + Pa ∘ₗ w) (d' z) := by
  have hc : ∀ x y : C', x + (x + y) = y := fun x y => by
    rw [← add_assoc, ZModModule.add_self, zero_add]
  -- the chain rule for `i`
  have hid : ∀ z, d' (i z) + i (d' z) = U (D1 z) := fun z => by
    have e1 : i (d' z) = d' z + d' (H1 (d' z)) + H0 (D1 (d' z)) := by
      have e := hT (d' z)
      rw [hdd, map_zero, add_zero] at e
      rw [e, add_assoc, ZModModule.add_self, add_zero]
    have e2 : d' (i z) = d' z + d' (H1 (d' z)) + d' (H0 (D1 z)) := by
      have e := congrArg d' (hT z)
      rw [map_add, map_add, hdd, add_zero, map_add] at e
      rw [e, add_assoc, ZModModule.add_self, add_zero]
    have e3 := hPa (D1 z)
    rw [hPaI _ (hD1I z), hD1, hPaI _ (hD1I (d' z))] at e3
    rw [e1, e2, ← e3]
    simp only [add_left_comm, add_comm, hc, ZModModule.add_self, zero_add]
  have hψ : ∀ z, E (i (d' z)) = d (E (i z)) := fun z => by
    rw [← hEd _ (hiI z), ← sub_eq_zero, ← map_sub, ZModModule.sub_eq_add, add_comm, hid, hEU]
  have hrange : ∀ z, (i + s ∘ₗ E ∘ₗ i) z ∈ LinearMap.range U := fun z =>
    hker _ (add_mem (hiI z) (hsI _)) (by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hEs, ZModModule.add_self])
  let w := (LinearEquiv.ofInjective U hU).symm.toLinearMap ∘ₗ
    (i + s ∘ₗ E ∘ₗ i).codRestrict (LinearMap.range U) hrange
  have hw : ∀ z, U (w z) = i z + s (E (i z)) := fun z =>
    congrArg Subtype.val ((LinearEquiv.ofInjective U hU).apply_symm_apply
      ((i + s ∘ₗ E ∘ₗ i).codRestrict (LinearMap.range U) hrange z))
  refine ⟨w, hw, hψ, fun z => ?_⟩
  have hwd : d' (w z) + w (d' z) = D1 z := hU <| by
    rw [map_add, hUd, hw, hw, map_add, hψ, hsd, ← hid]
    simp only [add_left_comm, add_comm, hc]
  have e4 := congrArg Pa hwd
  rw [map_add, hPaI _ (hD1I z)] at e4
  have e5 := hPa (w z)
  rw [hw] at e5
  have e6 := hT z
  have e7 : z = d' (H1 z) + H1 (d' z) + (i z + H0 (D1 z)) := by
    rw [← e6]
    simp only [add_left_comm, add_comm, ZModModule.add_self, add_zero]
  have e8 : d' (Pa (w z)) + Pa (w (d' z)) = i z + s (E (i z)) + H0 (D1 z) := by
    rw [← e4, ← e5]
    simp only [add_left_comm, add_comm, hc]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [show ∀ p q r t : C', p + q + (r + t) = p + r + (q + t) from fun p q r t => by abel, e8]
  nth_rewrite 1 [e7]
  simp only [add_left_comm, add_comm]

/-- The block of four cells of `G'` around `(c.succ, j.succ)` carries a small unknot, and stands
for the cell `(c, j)` of `G`, which holds an `O` and, in the placement `σ`, an `X`. -/
structure IsSplitBlock (G : Diagram n) (σ : Equiv.Perm (Fin n)) (G' : Diagram (n + 1))
    (c j : Fin n) : Prop where
  mark : σ c = j
  O_mark : G.O c = j
  X_left : G'.X c.castSucc = j.castSucc
  X_right : G'.X c.succ = j.succ
  O_left : G'.O c.castSucc = j.succ
  O_succAbove : ∀ i, G'.O (c.castSucc.succAbove i) = splitRow j j.castSucc (G.O i)
  X_succAbove : ∀ i, i ≠ c → G'.X (c.castSucc.succAbove i) = j.succ.succAbove (σ i)

/-- A small unknot added in two new columns and rows at the lattice point `(q, r)` stands for the
cell `(q, r)` of the diagram with one new column and row there whose new cell holds an `O`. -/
theorem isSplitBlock_splitUnknot (G : Diagram n) (G₁ : Diagram (n + 1)) (q r : Fin (n + 1))
    (hO : G₁.O = insertPoint q r G.O) :
    IsSplitBlock G₁ (insertPoint q r G.X) (G.splitUnknot q r false) q r := by
  have hq : ∀ i, i ≠ q → q.castSucc.succAbove i = q.succ.succAbove i := fun i hi => by
    unfold Fin.succAbove
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, ne_eq] at *
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  have hr : ∀ u, u ≠ r → r.castSucc.succAbove u = splitRow r r.castSucc u := fun u hu => by
    unfold splitRow Fin.succAbove
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, ne_eq] at *
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at *
  refine ⟨insertPoint_apply_self _ _ _, ?_, ?_, insertPoint_apply_self _ _ _, ?_, fun i => ?_,
    fun i hi => ?_⟩
  · rw [hO, insertPoint_apply_self]
  · show insertPoint q.succ r.succ (insertPoint q r G.X) q.castSucc = _
    conv_lhs => rw [← Fin.succAbove_succ_self q]
    rw [insertPoint_apply_succAbove, insertPoint_apply_self, Fin.succAbove_succ_self]
  · show insertPoint q.succ r.castSucc (insertPoint q r G.O) q.castSucc = _
    conv_lhs => rw [← Fin.succAbove_succ_self q]
    rw [insertPoint_apply_succAbove, insertPoint_apply_self, Fin.succAbove_castSucc_self]
  · show insertPoint q.succ r.castSucc (insertPoint q r G.O) _ = _
    rcases eq_or_ne i q with rfl | hi
    · rw [Fin.succAbove_castSucc_self, insertPoint_apply_self, hO, insertPoint_apply_self,
        splitRow, if_pos rfl]
    · rw [hq i hi, insertPoint_apply_succAbove, hO, hr]
      exact fun h => hi ((insertPoint q r G.O).injective
        (h.trans (insertPoint_apply_self q r G.O).symm))
  · show insertPoint q.succ r.succ (insertPoint q r G.X) _ = _
    rw [hq i hi, insertPoint_apply_succAbove]

namespace IsSplitBlock

variable {G : Diagram n} {σ : Equiv.Perm (Fin n)} {G' : Diagram (n + 1)} {c j : Fin n}

/-- The south-east cell holds the `O` of the right column. -/
theorem O_right (h : IsSplitBlock G σ G' c j) : G'.O c.succ = j.castSucc := by
  rw [← Fin.succAbove_castSucc_self c, h.O_succAbove, h.O_mark, splitRow, if_pos rfl]

/-- The `O` in the row of the left `X` is that of the right column. -/
theorem O_symm_X_left (h : IsSplitBlock G σ G' c j) :
    G'.O.symm (G'.X c.castSucc) = c.succ := by
  rw [Equiv.symm_apply_eq, h.X_left, h.O_right]

/-- The `O` in the row of the right `X` is that of the left column. -/
theorem O_symm_X_right (h : IsSplitBlock G σ G' c j) :
    G'.O.symm (G'.X c.succ) = c.castSucc := by
  rw [Equiv.symm_apply_eq, h.X_right, h.O_left]

/-- The four cells by their diagonals. -/
theorem isBlockDiagonals (h : IsSplitBlock G σ G' c j) :
    IsBlockDiagonals c.castSucc c.succ j.castSucc j.succ (c.castSucc, G'.X c.castSucc)
      (c.succ, G'.X c.succ) (c.castSucc, G'.O c.castSucc) (c.succ, j.castSucc) := by
  rw [h.X_left, h.X_right, h.O_left]
  exact ⟨by simp, by simp, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- The rows and the columns of the block are adjacent. -/
theorem adjacent (c j : Fin n) :
    (((j.castSucc : Fin (n + 1)) = j.castSucc ∧ (j.succ : Fin (n + 1)) = j.succ) ∨
      ((j.castSucc : Fin (n + 1)) = j.succ ∧ (j.succ : Fin (n + 1)) = j.castSucc)) ∧
    (((c.castSucc : Fin (n + 1)) : ℕ) + 1 = (c.castSucc.succAbove c : ℕ) ∨
      ((c.castSucc.succAbove c : Fin (n + 1)) : ℕ) + 1 = (c.castSucc : Fin (n + 1))) ∧
    ((c.castSucc : Fin (n + 1)) : ℕ) + 1 = (c.succ : Fin (n + 1)) ∧
    ((j.castSucc : Fin (n + 1)) : ℕ) + 1 = (j.succ : Fin (n + 1)) :=
  ⟨Or.inl ⟨rfl, rfl⟩, Or.inl (by simp [Fin.succAbove_castSucc_self]), by simp, by simp⟩

/-- The marks of an old column, off the cell of the block, of a rectangle between states through
the point. -/
theorem colChain_insertPoint_mark (h : IsSplitBlock G σ G' c j) (x : Equiv.Perm (Fin n))
    (a b : Fin n) {i : Fin n} (hi : i ≠ c) :
    colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b)
        (c.castSucc.succAbove i) (G'.X (c.castSucc.succAbove i)) = colChain x a b i (σ i) := by
  rw [h.X_succAbove i hi]
  exact colChain_insertPoint x a b (succAbove_eq_of_adjacent (adjacent c j).2.1 i) (Or.inl rfl)

/-! ### The parts of the counts of `G'` -/

/-- The part of a count that passes through the north-west cell maps nothing from the states
through the point. -/
theorem markedOp_one_apply (h : IsSplitBlock G σ G' c j) (v : Fin (n + 1) → ℤ)
    {z : Gens (n + 1)} (hz : z ∈ pointSubmodule (ZMod 2) c.succ j.succ) :
    G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (v, 1) z = 0 :=
  G'.weightedChainOp_eq_zero_of_supported ∅ _ _ _ (A := {x | x c.succ = j.succ})
    (fun r hr hs => by
      have h1 := ((h.isBlockDiagonals.emptyRect r).1 hs).1
      have h2 : r.rect.chain (c.castSucc, G'.O c.castSucc) = 1 := congrArg Prod.snd hr
      omega) hz

/-- A count through both `X`s of the block maps nothing from the states through the point. -/
theorem markedOp_pair_apply (h : IsSplitBlock G σ G' c j) {v : Fin (n + 1) → ℤ} (o : ℤ)
    (hl : v c.castSucc = 1) (hr' : v c.succ = 1) {z : Gens (n + 1)}
    (hz : z ∈ pointSubmodule (ZMod 2) c.succ j.succ) :
    G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (v, o) z = 0 :=
  G'.weightedChainOp_eq_zero_of_supported ∅ _ _ _ (A := {x | x c.succ = j.succ})
    (fun r hr hs => ((h.isBlockDiagonals.emptyRect r).1 hs).2.2
      ⟨(congrFun (congrArg Prod.fst hr) c.castSucc).trans hl,
        (congrFun (congrArg Prod.fst hr) c.succ).trans hr'⟩) hz

/-- A count through an `X` of the block takes its values off the point. -/
theorem markedOp_mem_pointComplement (h : IsSplitBlock G σ G' c j) {v : Fin (n + 1) → ℤ} (o : ℤ)
    (hv : v c.castSucc = 1 ∨ v c.succ = 1) (z : Gens (n + 1)) :
    G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (v, o) z ∈
      pointComplement (ZMod 2) c.succ j.succ :=
  G'.weightedChainOp_mem_supported ∅ _ _ _ (A := Set.univ) (A' := {x | x c.succ ≠ j.succ})
    (fun r hr _ ht => by
      obtain ⟨h1, h2, -⟩ := (h.isBlockDiagonals.emptyRect r).2.1 ht
      have e1 : r.rect.chain (c.castSucc, G'.X c.castSucc) = v c.castSucc :=
        congrFun (congrArg Prod.fst hr) c.castSucc
      have e2 : r.rect.chain (c.succ, G'.X c.succ) = v c.succ :=
        congrFun (congrArg Prod.fst hr) c.succ
      omega)
    (fun _ _ => Set.mem_univ _)

/-- A count avoiding both `X`s of the block keeps the states through the point. -/
theorem markedOp_mem_pointSubmodule (h : IsSplitBlock G σ G' c j) {v : Fin (n + 1) → ℤ} (o : ℤ)
    (hl : v c.castSucc = 0) (hr' : v c.succ = 0) {z : Gens (n + 1)}
    (hz : z ∈ pointSubmodule (ZMod 2) c.succ j.succ) :
    G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (v, o) z ∈
      pointSubmodule (ZMod 2) c.succ j.succ :=
  G'.weightedChainOp_mem_supported ∅ _ _ _ (A := {x | x c.succ = j.succ})
    (A' := {x | x c.succ = j.succ})
    (fun r hr hs => (h.isBlockDiagonals.emptyRect r).2.2.2.2.2
      ((congrFun (congrArg Prod.fst hr) c.castSucc).trans hl)
      ((congrFun (congrArg Prod.fst hr) c.succ).trans hr') hs)
    hz

/-- A count through the north-west cell avoiding both `X`s of the block ends at the states
through the point. -/
theorem markedOp_zero_one_mem (h : IsSplitBlock G σ G' c j) (z : Gens (n + 1)) :
    G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1) z ∈
      pointSubmodule (ZMod 2) c.succ j.succ :=
  G'.weightedChainOp_mem_supported ∅ _ _ _ (A := Set.univ) (A' := {x | x c.succ = j.succ})
    (fun r hr _ => ((h.isBlockDiagonals.emptyRect r).2.2.2.1
      (congrFun (congrArg Prod.fst hr) c.castSucc) (congrFun (congrArg Prod.fst hr) c.succ)
      (Or.inl (congrArg Prod.snd hr))).1)
    (fun _ _ => Set.mem_univ _)

/-! ### The counts on the states through the point -/

/-- A count avoiding the block, on an included chain, is the included count of `G`. -/
theorem markedOp_stabEmbed (h : IsSplitBlock G σ G' c j) {v : Fin n → ℤ} (hv : v c = 0)
    (u : Gens n) :
    G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc
        (Fin.insertNth c.castSucc 0 v, 0) (stabEmbed (ZMod 2) c.castSucc c j u) =
      stabEmbed (ZMod 2) c.castSucc c j (G.markSum σ c v u) := by
  obtain ⟨hr, hp, hu, hg⟩ := adjacent c j
  set v' : Fin (n + 1) → ℤ := Fin.insertNth c.castSucc 0 v with hv'
  have hv'a : v' c.castSucc = 0 := by rw [hv', Fin.insertNth_apply_same]
  have hv's : ∀ i, v' (c.castSucc.succAbove i) = v i := fun i => by
    rw [hv', Fin.insertNth_apply_succAbove]
  have hv'b : v' c.succ = 0 := by rw [← Fin.succAbove_castSucc_self c, hv's, hv]
  have hPQ : ∀ x a b, colChain x a b c j = 0 →
      (markKind G'.X (c.castSucc, G'.O c.castSucc) (Function.uncurry (colChain
          (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b))) = (v', 0) ↔
        (fun i => Function.uncurry (colChain x a b) (i, σ i)) = v) := by
    intro x a b h0
    have hblock : ∀ {i' r' : Fin (n + 1)}, (i' = c.castSucc ∨ i' = c.succ) →
        (r' = j.castSucc ∨ r' = j.succ) →
        colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b) i' r' =
          0 := by
      intro i' r' hi' hr'
      rw [← h0]
      refine colChain_insertPoint x a b ?_ ?_
      · rcases hi' with rfl | rfl
        · exact Or.inl (Fin.succAbove_succ_self c).symm
        · exact Or.inr ⟨rfl, rfl⟩
      · rcases hr' with rfl | rfl
        · exact Or.inl (Fin.succAbove_succ_self j).symm
        · exact Or.inr ⟨rfl, rfl⟩
    simp only [markKind, Prod.mk.injEq, Function.uncurry_apply_pair, funext_iff]
    rw [hblock (Or.inl rfl) (Or.inr h.O_left), and_iff_left rfl,
      Fin.forall_iff_succAbove c.castSucc, hv'a, hblock (Or.inl rfl) (Or.inl h.X_left),
      and_iff_right rfl]
    refine forall_congr' fun i => ?_
    rw [hv's]
    rcases eq_or_ne i c with rfl | hi
    · rw [Fin.succAbove_castSucc_self, hblock (Or.inr rfl) (Or.inr h.X_right), h.mark, h0, hv]
    · rw [h.colChain_insertPoint_mark x a b hi]
  have hQ : ∀ x a b, (fun i => Function.uncurry (colChain x a b) (i, σ i)) = v →
      colChain x a b c j = 0 := fun x a b hx => by
    have h1 := congrFun hx c
    simp only [Function.uncurry_apply_pair, h.mark, hv] at h1
    exact h1
  have key := filter_weightedChainOp_stabEmbed hr hp h.O_succAbove h.O_left
    (P := fun ch => markKind G'.X (c.castSucc, G'.O c.castSucc) ch = (v', 0))
    (Q := fun ch => (fun i => ch (i, σ i)) = v) hPQ hQ u
  have hmem := h.markedOp_mem_pointSubmodule (v := v') 0 hv'a hv'b
    (stabEmbed_mem_pointSubmodule c.castSucc c j u)
  have hsum : G.markSum σ c v =
      G.weightedChainOp (ZMod 2) ∅ (fun _ => 1) (fun r => (fun i => r.chain (i, σ i)) = v)
        RectB.chain := by
    refine lhom_ext_single_one fun x m => ?_
    rw [markSum, weightedChainOp_single, weightedChainOp_single]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hr'
    · have h1 := congrFun hr' c
      simp only [h.mark, hv] at h1
      rw [h.O_mark, Function.update_eq_self_iff.2 h1.symm]
    · rfl
  rw [hsum]
  refine Eq.trans (Eq.symm ?_) key
  refine (Finsupp.filter_eq_self_iff _ _).2 fun g hg => ?_
  rw [pointSubmodule, Finsupp.mem_supported] at hmem
  exact hmem (Finsupp.mem_support_iff.2 hg)

/-- **The inclusion is a chain map**: from the count without marks of `G` to the differential of
`G'`. -/
theorem countOp_stabEmbed (h : IsSplitBlock G σ G' c j) (u : Gens n) :
    G'.countOp (ZMod 2) ∅ 0 (stabEmbed (ZMod 2) c.castSucc c j u) =
      stabEmbed (ZMod 2) c.castSucc c j (G.markSum σ c 0 u) := by
  rw [G'.countOp_eq_markedOp_add c.castSucc, LinearMap.add_apply, LinearMap.comp_apply,
    h.markedOp_one_apply _ (stabEmbed_mem_pointSubmodule _ _ _ u), map_zero, add_zero,
    ← h.markedOp_stabEmbed (v := 0) rfl u]
  congr 2
  refine Prod.ext (funext fun i => ?_) rfl
  induction i using Fin.succAboveCases c.castSucc with
  | x => simp
  | p i => simp

/-- **The counts with one `X` in an old column** correspond exactly. -/
theorem countOp_single_stabEmbed (h : IsSplitBlock G σ G' c j) {i : Fin n} (hi : i ≠ c)
    (u : Gens n) :
    G'.countOp (ZMod 2) ∅ (Pi.single (c.castSucc.succAbove i) 1)
        (stabEmbed (ZMod 2) c.castSucc c j u) =
      stabEmbed (ZMod 2) c.castSucc c j (G.markSum σ c (Pi.single i 1) u) := by
  rw [G'.countOp_eq_markedOp_add c.castSucc, LinearMap.add_apply, LinearMap.comp_apply,
    h.markedOp_one_apply _ (stabEmbed_mem_pointSubmodule _ _ _ u), map_zero, add_zero,
    ← h.markedOp_stabEmbed (v := Pi.single i 1) (Pi.single_eq_of_ne hi.symm 1) u]
  congr 2
  refine Prod.ext (funext fun i' => ?_) rfl
  induction i' using Fin.succAboveCases c.castSucc with
  | x => simp
  | p i' => simp [Pi.single_apply]

/-- **The three rectangles through the point.**  The count with the north-east cell, then the one
with the south-west cell and then the one with the north-west cell are on an included chain the
included count with one mark in the cell `(c, j)`, times the variable of `c`. -/
theorem markedOp_three_stabEmbed (h : IsSplitBlock G σ G' c j) (u : Gens n) :
    G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1)
        (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc
          (Pi.single c.castSucc 1, 0)
          (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.succ 1, 0)
            (stabEmbed (ZMod 2) c.castSucc c j u))) =
      stabEmbed (ZMod 2) c.castSucc c j
        (mulVar (ZMod 2) (Equiv.Perm (Fin n)) c (G.markSum σ c (Pi.single c 1) u)) := by
  obtain ⟨T, T', -, -, hS⟩ := exists_signAssignment_isSignRestriction_three n c.succ j.succ
  obtain ⟨hr, hp, hu, hg⟩ := adjacent c j
  have hone : ∀ {N : ℕ} (S : EmptyRectB N → ℤˣ),
      (fun r => (((S r : ℤˣ) : ℤ) : ZMod 2)) = fun _ => 1 := fun S => funext fun r => by
    rcases Int.units_eq_one_or (S r) with e | e <;> simp [e]
  let Φ' : (Fin (n + 1) × Fin (n + 1) → ℤ) → Prop := fun ch =>
    ∀ i, i ≠ c → ch (c.castSucc.succAbove i, G'.X (c.castSucc.succAbove i)) = 0
  let Φ : (Fin n × Fin n → ℤ) → Prop := fun ch => ∀ i, i ≠ c → ch (i, σ i) = 0
  -- the vectors of marks in the old columns
  have hmk : ∀ (ch : Fin (n + 1) × Fin (n + 1) → ℤ) (v : Fin (n + 1) → ℤ),
      (∀ i, i ≠ c → v (c.castSucc.succAbove i) = 0) →
      ((fun i => ch (i, G'.X i)) = v ↔ ch (c.castSucc, j.castSucc) = v c.castSucc ∧
        ch (c.succ, j.succ) = v c.succ ∧ Φ' ch) := by
    intro ch v hv
    constructor
    · intro hc
      refine ⟨?_, ?_, fun i hi => (congrFun hc _).trans (hv i hi)⟩
      · rw [← h.X_left]
        exact congrFun hc _
      · rw [← h.X_right]
        exact congrFun hc _
    · rintro ⟨h1, h2, h3⟩
      funext i'
      induction i' using Fin.succAboveCases c.castSucc with
      | x => rw [h.X_left, h1]
      | p i =>
        rcases eq_or_ne i c with rfl | hi
        · rw [Fin.succAbove_castSucc_self, h.X_right, h2]
        · rw [h3 i hi, hv i hi]
  have hsucc : ∀ i, i ≠ c → c.castSucc.succAbove i ≠ c.succ := fun i hi e =>
    hi (Fin.succAbove_right_injective (e.trans (Fin.succAbove_castSucc_self c).symm))
  have key := weightedChainOp_three_stabEmbed'_of_add (k := ZMod 2) (G := G) (G' := G') (c := c)
    (j := j) (p := c.castSucc) (rO := j.castSucc) (rX := j.succ)
    (Φ₀ := Φ') (Φ₁ := Φ') (Φ₂ := Φ') (Φ := Φ) hr hp h.O_succAbove hS
    (cond₀ := fun r => (r.chain (c.castSucc, j.succ) = 0 ∧ r.chain (c.succ, j.succ) = 1 ∧
      r.chain (c.castSucc, j.castSucc) = 0 ∧ r.chain (c.succ, j.castSucc) = 0) ∧ Φ' r.chain)
    (cond₁ := fun r => (r.chain (c.castSucc, j.succ) = 0 ∧ r.chain (c.succ, j.succ) = 0 ∧
      r.chain (c.castSucc, j.castSucc) = 1 ∧ r.chain (c.succ, j.castSucc) = 1) ∧ Φ' r.chain)
    (cond₂ := fun r => (r.chain (c.castSucc, j.succ) = 1 ∧ r.chain (c.succ, j.succ) = 0 ∧
      r.chain (c.castSucc, j.castSucc) = 0 ∧ r.chain (c.succ, j.castSucc) = 0) ∧ Φ' r.chain)
    (fun x a b r₀ r₁ r₂ _ _ _ hsum => by
      refine ⟨fun hh i hi => ?_, fun hh => ?_⟩
      · rw [Function.uncurry_apply_pair, ← h.colChain_insertPoint_mark x a b hi]
        refine (congrFun hsum (c.castSucc.succAbove i, _)).symm.trans ?_
        rw [Pi.add_apply, Pi.add_apply, hh.1 i hi, hh.2.1 i hi, hh.2.2 i hi]
        rfl
      · have hall : ∀ i, i ≠ c → ∀ q, q = (c.castSucc.succAbove i,
            G'.X (c.castSucc.succAbove i)) →
            r₀.chain q = 0 ∧ r₁.chain q = 0 ∧ r₂.chain q = 0 := by
          rintro i hi _ rfl
          have e : r₀.chain (c.castSucc.succAbove i, G'.X (c.castSucc.succAbove i)) +
              r₁.chain (c.castSucc.succAbove i, G'.X (c.castSucc.succAbove i)) +
              r₂.chain (c.castSucc.succAbove i, G'.X (c.castSucc.succAbove i)) = 0 := by
            refine (congrFun hsum _).trans ?_
            rw [Function.uncurry_apply_pair, h.colChain_insertPoint_mark x a b hi]
            exact hh i hi
          have := r₀.chain_nonneg (c.castSucc.succAbove i, G'.X (c.castSucc.succAbove i))
          have := r₁.chain_nonneg (c.castSucc.succAbove i, G'.X (c.castSucc.succAbove i))
          have := r₂.chain_nonneg (c.castSucc.succAbove i, G'.X (c.castSucc.succAbove i))
          omega
        exact ⟨fun i hi => (hall i hi _ rfl).1, fun i hi => (hall i hi _ rfl).2.1,
          fun i hi => (hall i hi _ rfl).2.2⟩)
    (fun r => and_congr_left fun _ => r.chain_ne_iff hu hg)
    (fun r => and_congr_left fun _ => r.chain_south_iff hu hg)
    (fun r => and_congr_left fun _ => r.chain_nw_iff hu hg) u
  simp only [hone, ZModModule.neg_eq_self] at key
  -- the count of `G` with a mark in the cell of the block
  have hG : G.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
      (fun r => r.chain (c, j) = 1 ∧ Φ r.chain) RectB.chain u =
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) c (G.markSum σ c (Pi.single c 1) u) := by
    refine LinearMap.congr_fun (g := mulVar (ZMod 2) (Equiv.Perm (Fin n)) c ∘ₗ
      G.markSum σ c (Pi.single c 1)) (lhom_ext_single_one fun x m => ?_) u
    rw [LinearMap.comp_apply, markSum, weightedChainOp_single, weightedChainOp_single, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : (r.rect.chain (c, j) = 1 ∧ Φ r.rect.chain) ↔
        (fun i => r.rect.chain (i, σ i)) = Pi.single c 1 := by
      constructor
      · rintro ⟨h1, h2⟩
        funext i
        rcases eq_or_ne i c with rfl | hi
        · rw [h.mark, h1, Pi.single_eq_same]
        · rw [h2 i hi, Pi.single_eq_of_ne hi]
      · intro hc
        refine ⟨?_, fun i hi => (congrFun hc i).trans (Pi.single_eq_of_ne hi 1)⟩
        rw [← h.mark]
        exact (congrFun hc c).trans (Pi.single_eq_same c 1)
    by_cases hc : r.rect.chain (c, j) = 1 ∧ Φ r.rect.chain
    · rw [if_pos hc, if_pos (hiff.1 hc), one_smul, one_smul, chainTermOn, chainTermOn,
        if_pos (fun i hi => absurd hi (Finset.notMem_empty i)),
        if_pos (fun i hi => absurd hi (Finset.notMem_empty i)), mulVar_single, add_assoc]
      congr 3
      funext i
      simp only [chainExponent, Pi.add_apply, h.O_mark]
      rcases eq_or_ne i c with rfl | hi
      · simp [h.O_mark, hc.1]
      · rw [Function.update_of_ne (fun e => hi (congrArg Prod.fst e)), Pi.single_eq_of_ne hi,
          add_zero]
    · rw [if_neg hc, if_neg (fun h' => hc (hiff.2 h')), map_zero]
  rw [← hG, ← key]
  -- the three counts of `G'`
  have hvb : ∀ i, i ≠ c →
      (Pi.single c.succ 1 : Fin (n + 1) → ℤ) (c.castSucc.succAbove i) = 0 :=
    fun i hi => Pi.single_eq_of_ne (hsucc i hi) 1
  have hva : ∀ i, i ≠ c →
      (Pi.single c.castSucc 1 : Fin (n + 1) → ℤ) (c.castSucc.succAbove i) = 0 :=
    fun i _ => Pi.single_eq_of_ne (Fin.succAbove_ne _ i) 1
  have hne : (c.castSucc : Fin (n + 1)) ≠ c.succ := Fin.castSucc_lt_succ.ne
  have hD := h.isBlockDiagonals
  rw [h.X_left, h.X_right, h.O_left] at hD
  have e₀ : G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.succ 1, 0)
      (stabEmbed (ZMod 2) c.castSucc c j u) =
      G'.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
        (fun r => (r.chain (c.castSucc, j.succ) = 0 ∧ r.chain (c.succ, j.succ) = 1 ∧
          r.chain (c.castSucc, j.castSucc) = 0 ∧ r.chain (c.succ, j.castSucc) = 0) ∧ Φ' r.chain)
        (fun r => Function.update r.chain (c.castSucc, G'.O c.castSucc) 0)
        (stabEmbed (ZMod 2) c.castSucc c j u) :=
    G'.weightedChainOp_congr_of_supported ∅ _ _ _ _ (A := {x | x c.succ = j.succ})
      (fun r hs => by
        obtain ⟨f1, f2, -⟩ := (hD.emptyRect r).1 hs
        simp only [markKind, Prod.mk.injEq, hmk r.rect.chain _ hvb, Pi.single_eq_same,
          Pi.single_eq_of_ne hne, h.O_left, f1, f2]
        tauto)
      (stabEmbed_mem_pointSubmodule _ _ _ u)
  have e₁ : ∀ z ∈ pointComplement (ZMod 2) c.succ j.succ,
      G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 0) z =
      G'.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
        (fun r => (r.chain (c.castSucc, j.succ) = 0 ∧ r.chain (c.succ, j.succ) = 0 ∧
          r.chain (c.castSucc, j.castSucc) = 1 ∧ r.chain (c.succ, j.castSucc) = 1) ∧ Φ' r.chain)
        (fun r => Function.update r.chain (c.castSucc, G'.O c.castSucc) 0) z := fun z hz =>
    G'.weightedChainOp_congr_of_supported ∅ _ _ _ _ (A := {x | x c.succ ≠ j.succ})
      (fun r hs => by
        have f3 := (hD.emptyRect r).2.2.1
        have f4 := r.rect.chain_eq_zero_or_eq_one (c.succ, j.castSucc)
        simp only [markKind, Prod.mk.injEq, hmk r.rect.chain _ hva, Pi.single_eq_same,
          Pi.single_eq_of_ne hne.symm, h.O_left]
        constructor
        · rintro ⟨⟨a1, a2, a3⟩, a4⟩
          refine ⟨⟨a4, a2, a1, f4.resolve_left fun a5 => hs ?_⟩, a3⟩
          exact (f3 a4 a5 (Or.inl a1)).1
        · tauto)
      hz
  have e₂ : ∀ z, G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1) z =
      G'.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
        (fun r => (r.chain (c.castSucc, j.succ) = 1 ∧ r.chain (c.succ, j.succ) = 0 ∧
          r.chain (c.castSucc, j.castSucc) = 0 ∧ r.chain (c.succ, j.castSucc) = 0) ∧ Φ' r.chain)
        (fun r => Function.update r.chain (c.castSucc, G'.O c.castSucc) 0) z := fun z =>
    G'.weightedChainOp_congr_of_supported ∅ _ _ _ _ (A := Set.univ)
      (fun r _ => by
        simp only [markKind, Prod.mk.injEq, hmk r.rect.chain 0 (fun _ _ => rfl), Pi.zero_apply,
          h.O_left]
        constructor
        · rintro ⟨⟨a1, a2, a3⟩, a4⟩
          refine ⟨⟨a4, a2, a1, (r.rect.chain_eq_zero_or_eq_one _).resolve_right fun a5 => ?_⟩, a3⟩
          have := ((hD.emptyRect r).1)
          obtain ⟨t1, -⟩ := (hD.emptyRect r).2.2.2.1 a1 a2 (Or.inl a4)
          exact ((hD.emptyRect r).2.1 t1).2.2 ⟨a4, a5⟩
        · tauto)
      (by simp [Finsupp.supported_univ])
  rw [e₀, e₂, e₁]
  rw [← e₀]
  exact h.markedOp_mem_pointComplement 0 (Or.inr (Pi.single_eq_same _ _)) _

/-! ### The homotopy inverse -/

/-- The counts through an `X` of the block on an included chain, after the part through the
north-west cell, give the chain back. -/
theorem markedOp_zero_one_markedOp_single (h : IsSplitBlock G σ G' c j) {z : Gens (n + 1)}
    (hz : z ∈ pointSubmodule (ZMod 2) c.succ j.succ) :
    G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1)
        (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc
          (Pi.single c.castSucc 1, 0) z) = z ∧
      G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1)
        (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.succ 1, 0) z) =
        z := by
  have hD0 := h.markedOp_mem_pointSubmodule (v := (0 : Fin (n + 1) → ℤ)) 0 rfl rfl hz
  constructor
  · have e := LinearMap.congr_fun ((G'.markedOp_comp_single G'.X (c.castSucc, G'.O c.castSucc)
      c.castSucc (G'.two_le_of_column c.castSucc) c.castSucc).2.1) z
    rw [if_neg (G'.O_ne_X _), if_pos rfl, dropVar_self, zero_add] at e
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      h.markedOp_one_apply _ hD0, h.markedOp_one_apply _ hz, map_zero, add_zero,
      zero_add] at e
    exact e
  · have e := LinearMap.congr_fun ((G'.markedOp_comp_single G'.X (c.castSucc, G'.O c.castSucc)
      c.castSucc (G'.two_le_of_column c.castSucc) c.succ).2.1) z
    rw [if_pos (h.O_left.trans h.X_right.symm), if_neg Fin.castSucc_lt_succ.ne,
      h.O_symm_X_right, dropVar_self, add_zero] at e
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      h.markedOp_one_apply _ hD0, h.markedOp_one_apply _ hz, map_zero, add_zero,
      zero_add] at e
    exact e

/-- The decomposition of `1 + d' H₁ + H₁ d'`, for `H₁` the part of the count with one `X` in the
left column through the north-west cell. -/
theorem add_countOp_markedOp (h : IsSplitBlock G σ G' c j) (z : Gens (n + 1)) :
    z + G'.countOp (ZMod 2) ∅ 0
        (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 1) z)
      + G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 1)
        (G'.countOp (ZMod 2) ∅ 0 z) =
      G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1)
          (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc
            (Pi.single c.castSucc 1, 0) z) +
        mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) c.castSucc
          (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1)
            (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc
              (Pi.single c.castSucc 1, 1) z)) +
        G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 0)
          (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1) z) := by
  have e := LinearMap.congr_fun ((G'.markedOp_comp_single G'.X (c.castSucc, G'.O c.castSucc)
    c.castSucc (G'.two_le_of_column c.castSucc) c.castSucc).2.1) z
  rw [if_neg (G'.O_ne_X _), if_pos rfl, dropVar_self, zero_add] at e
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at e
  have hc := LinearMap.congr_fun (G'.mulVar_comp_markedOp G'.X (c.castSucc, G'.O c.castSucc)
    c.castSucc (Pi.single c.castSucc 1, 1) c.castSucc)
    (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1) z)
  simp only [LinearMap.comp_apply] at hc
  simp only [G'.countOp_eq_markedOp_add c.castSucc, LinearMap.add_apply, LinearMap.comp_apply,
    map_add, ← hc, h.markedOp_one_apply _ (h.markedOp_zero_one_mem z), map_zero, add_zero]
  have key : ∀ a b p q t : Gens (n + 1), a + b + (p + q) = z → z + (q + t) + a = p + t + b := by
    intro a b p q t h'
    rw [← h', show a + b + (p + q) + (q + t) + a = (a + a) + (q + q) + (p + t + b) by abel,
      ZModModule.add_self, ZModModule.add_self, zero_add, zero_add]
  exact key _ _ _ _ _ e

/-- The two variables of the block together are injective. -/
theorem mulVar_add_mulVar_injective (c : Fin n) :
    Function.Injective (mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) c.castSucc +
      mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) c.succ) := by
  intro x y hxy
  refine mulVar_sub_mulVar_injective (k := ZMod 2) (σ := Equiv.Perm (Fin (n + 1)))
    (Fin.castSucc_lt_succ (i := c)).ne ?_
  simpa only [LinearMap.add_apply, LinearMap.sub_apply, ZModModule.sub_eq_add] using hxy

/-- The projection of the differential on a chain through the point. -/
theorem stabProj_countOp (h : IsSplitBlock G σ G' c j) {y : Gens (n + 1)}
    (hy : y ∈ pointSubmodule (ZMod 2) c.succ j.succ) :
    stabProj (ZMod 2) c.castSucc c j c (G'.countOp (ZMod 2) ∅ 0 y) =
      G.markSum σ c 0 (stabProj (ZMod 2) c.castSucc c j c y) := by
  set s := stabEmbed (ZMod 2) c.castSucc c j
  set E := stabProj (ZMod 2) c.castSucc c j c
  obtain ⟨w, -, hw⟩ := exists_eq_mulVar_sub_of_stabProj_eq_zero c.castSucc c j c (y - s (E y))
    (sub_mem hy (stabEmbed_mem_pointSubmodule _ _ _ _)) (by rw [map_sub, stabProj_stabEmbed,
      sub_self])
  have hy' : y = s (E y) + (mulVar (ZMod 2) _ c.castSucc w -
      mulVar (ZMod 2) _ (c.castSucc.succAbove c) w) := by rw [← hw, add_sub_cancel]
  have hcomm : ∀ l z, G'.countOp (ZMod 2) ∅ 0 (mulVar (ZMod 2) _ l z) =
      mulVar (ZMod 2) _ l (G'.countOp (ZMod 2) ∅ 0 z) := fun l z =>
    (LinearMap.congr_fun (G'.mulVar_comp_countOp (k := ZMod 2) ∅ 0 l) z).symm
  conv_lhs => rw [hy']
  rw [map_add, map_sub, hcomm, hcomm, h.countOp_stabEmbed, map_add, map_sub, stabProj_mulVar_new,
    stabProj_mulVar_succAbove, sub_self, add_zero, stabProj_stabEmbed]

/-- **The homotopy inverse.**  A chain map back that is a left inverse of the inclusion, and a
homotopy of the other composite to the identity that commutes with the variables of the old
columns. -/
theorem exists_inverse (h : IsSplitBlock G σ G' c j) :
    ∃ (ψ : Gens (n + 1) →ₗ[ZMod 2] Gens n) (L : Gens (n + 1) →ₗ[ZMod 2] Gens (n + 1)),
      (∀ i z, ψ (mulVar (ZMod 2) _ (c.castSucc.succAbove i) z) =
        mulVar (ZMod 2) _ i (ψ z)) ∧
      (∀ z, ψ (mulVar (ZMod 2) _ c.castSucc z) = mulVar (ZMod 2) _ c (ψ z)) ∧
      (∀ i z, L (mulVar (ZMod 2) _ (c.castSucc.succAbove i) z) =
        mulVar (ZMod 2) _ (c.castSucc.succAbove i) (L z)) ∧
      (∀ u, ψ (stabEmbed (ZMod 2) c.castSucc c j u) = u) ∧
      (∀ z, ψ (G'.countOp (ZMod 2) ∅ 0 z) = G.markSum σ c 0 (ψ z)) ∧
      ∀ z, z + stabEmbed (ZMod 2) c.castSucc c j (ψ z) =
        G'.countOp (ZMod 2) ∅ 0 (L z) + L (G'.countOp (ZMod 2) ∅ 0 z) := by
  have hVV : ∀ (l l' : Fin (n + 1)) (z : Gens (n + 1)),
      mulVar (ZMod 2) _ l (mulVar (ZMod 2) _ l' z) =
        mulVar (ZMod 2) _ l' (mulVar (ZMod 2) _ l z) := fun l l' z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g t => simp only [mulVar_single, add_right_comm]
  have hVP : ∀ α l z, mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) l
      (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc α z) =
      G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc α (mulVar (ZMod 2) _ l z) :=
    fun α l z => LinearMap.congr_fun
      (G'.mulVar_comp_markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc α l) z
  have hVd : ∀ (v : Fin (n + 1) → ℤ) l z, mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) l
      (G'.countOp (ZMod 2) ∅ v z) = G'.countOp (ZMod 2) ∅ v (mulVar (ZMod 2) _ l z) :=
    fun v l z => LinearMap.congr_fun (G'.mulVar_comp_countOp (k := ZMod 2) ∅ v l) z
  obtain ⟨i, hi⟩ : ∃ i : Gens (n + 1) →ₗ[ZMod 2] Gens (n + 1), ∀ z, i z =
      G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1)
          (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc
            (Pi.single c.castSucc 1, 0) z) +
        mulVar (ZMod 2) _ c.castSucc
          (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1)
            (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc
              (Pi.single c.castSucc 1, 1) z)) :=
    ⟨G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1) ∘ₗ
        G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 0) +
      mulVar (ZMod 2) _ c.castSucc ∘ₗ
        G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1) ∘ₗ
          G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 1),
      fun _ => rfl⟩
  have hiV : ∀ l z, i (mulVar (ZMod 2) _ l z) = mulVar (ZMod 2) _ l (i z) := fun l z => by
    rw [hi, hi, map_add, hVV l c.castSucc, hVP _ l, hVP _ l, hVP _ l, hVP _ l]
  obtain ⟨w, hw, hψ, hhom⟩ := exists_homotopy_of_identities
    (d := G.markSum σ c 0) (d' := G'.countOp (ZMod 2) ∅ 0) (i := i)
    (D1 := G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1))
    (H0 := G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 0))
    (H1 := G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 1))
    (Pa := G'.countOp (ZMod 2) ∅ (Pi.single c.castSucc 1))
    (U := mulVar (ZMod 2) _ c.castSucc + mulVar (ZMod 2) _ c.succ)
    (s := stabEmbed (ZMod 2) c.castSucc c j) (E := stabProj (ZMod 2) c.castSucc c j c)
    (pointSubmodule (ZMod 2) c.succ j.succ)
    (fun z => LinearMap.congr_fun (G'.countOp_zero_comp_self ∅) z)
    (fun z => by rw [hi]; exact h.add_countOp_markedOp z)
    (fun z => by
      rw [hi]
      exact add_mem (h.markedOp_zero_one_mem _)
        (mulVar_mem_pointSubmodule _ _ _ _ (h.markedOp_zero_one_mem _)))
    h.markedOp_zero_one_mem
    (fun z => by
      have e := LinearMap.congr_fun (G'.markedOp_comp_zero G'.X (c.castSucc, G'.O c.castSucc)
        c.castSucc (G'.two_le_of_column c.castSucc)) z
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at e
      rw [← ZModModule.sub_eq_add, sub_eq_zero] at e
      simp only [G'.countOp_eq_markedOp_add c.castSucc, LinearMap.add_apply, LinearMap.comp_apply,
        map_add, ← hVP, h.markedOp_one_apply _ (h.markedOp_zero_one_mem z), map_zero, add_zero]
      exact e.symm)
    (fun z => by
      have e := LinearMap.congr_fun (G'.countOp_homotopy (k := ZMod 2) ∅ c.castSucc) z
      simp only [LinearMap.add_apply, LinearMap.comp_apply, blockedMulVar,
        Finset.notMem_empty, if_false, h.O_symm_X_left] at e
      rw [e, LinearMap.add_apply]
      exact add_comm _ _)
    (fun z hz => by
      rw [G'.countOp_eq_markedOp_add c.castSucc, LinearMap.add_apply, LinearMap.comp_apply,
        h.markedOp_one_apply _ hz, map_zero, add_zero])
    (fun z => by simp only [LinearMap.add_apply, map_add, hVd])
    (mulVar_add_mulVar_injective c)
    (fun z => by
      rw [LinearMap.add_apply, map_add, stabProj_mulVar_new, ← Fin.succAbove_castSucc_self c,
        stabProj_mulVar_succAbove, ZModModule.add_self])
    (fun z hz hE => by
      obtain ⟨y, -, hy⟩ := exists_eq_mulVar_sub_of_stabProj_eq_zero c.castSucc c j c z hz hE
      refine ⟨y, ?_⟩
      rw [hy, Fin.succAbove_castSucc_self, ZModModule.sub_eq_add, LinearMap.add_apply])
    (stabEmbed_mem_pointSubmodule _ _ _) (stabProj_stabEmbed _ _ _ _) h.countOp_stabEmbed
    (fun y hy => h.stabProj_countOp hy)
  refine ⟨stabProj (ZMod 2) c.castSucc c j c ∘ₗ i,
    G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 1) +
      G'.countOp (ZMod 2) ∅ (Pi.single c.castSucc 1) ∘ₗ w,
    fun l z => ?_, fun z => ?_, fun l z => ?_, fun u => ?_, hψ, hhom⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hiV, stabProj_mulVar_succAbove]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hiV, stabProj_mulVar_new]
  · have hwl : w (mulVar (ZMod 2) _ (c.castSucc.succAbove l) z) =
        mulVar (ZMod 2) _ (c.castSucc.succAbove l) (w z) := by
      refine mulVar_add_mulVar_injective c ?_
      have e : ∀ y, (mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) c.castSucc +
          mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) c.succ)
            (mulVar (ZMod 2) _ (c.castSucc.succAbove l) y) =
          mulVar (ZMod 2) _ (c.castSucc.succAbove l)
            ((mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) c.castSucc +
              mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) c.succ) y) := fun y => by
        simp only [LinearMap.add_apply, map_add, hVV (c.castSucc.succAbove l)]
      rw [e, hw, hw, hiV, stabProj_mulVar_succAbove, stabEmbed_mulVar, map_add]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hwl, hVP, hVd]
  · rw [LinearMap.comp_apply, hi, h.markedOp_one_apply _ (stabEmbed_mem_pointSubmodule _ _ _ u),
      map_zero, map_zero, add_zero,
      (h.markedOp_zero_one_markedOp_single (stabEmbed_mem_pointSubmodule _ _ _ u)).1,
      stabProj_stabEmbed]

/-- On an included chain, the parts through an `X` of the block of the count with one `X` on the
unknot, followed by the parts of `1 + d' H₁ + H₁ d'`. -/
theorem markedOp_pair_stabEmbed (h : IsSplitBlock G σ G' c j) (u : Gens n) :
    G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 0)
        (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 0)
          (stabEmbed (ZMod 2) c.castSucc c j u)) = 0 ∧
      G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1)
        (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 1)
          (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 0)
            (stabEmbed (ZMod 2) c.castSucc c j u))) = 0 ∧
      G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (0, 1)
        (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 1)
          (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.succ 1, 0)
            (stabEmbed (ZMod 2) c.castSucc c j u))) = 0 := by
  have hn := G'.two_le_of_column c.castSucc
  have hne : (c.castSucc : Fin (n + 1)) ≠ c.succ := Fin.castSucc_lt_succ.ne
  have hsu := stabEmbed_mem_pointSubmodule (k := ZMod 2) c.castSucc c j u
  have hd0 := h.markedOp_mem_pointSubmodule (v := (0 : Fin (n + 1) → ℤ)) 0 rfl rfl hsu
  obtain ⟨hA, -⟩ := h.markedOp_zero_one_markedOp_single hsu
  have e0 := LinearMap.congr_fun (G'.markedOp_comp_double G'.X (c.castSucc, G'.O c.castSucc)
    c.castSucc hn c.castSucc 0 {0} (fun x hx hy => by simp at hx hy ⊢; omega))
    (stabEmbed (ZMod 2) c.castSucc c j u)
  simp only [Finset.sum_singleton, sub_zero, LinearMap.comp_apply, LinearMap.zero_apply] at e0
  have e1 := LinearMap.congr_fun (G'.markedOp_comp_double G'.X (c.castSucc, G'.O c.castSucc)
    c.castSucc hn c.castSucc 1 {0, 1} (fun x hx _ => hx)) (stabEmbed (ZMod 2) c.castSucc c j u)
  simp only [Finset.sum_pair (show (0 : ℤ) ≠ 1 from zero_ne_one), sub_zero, sub_self,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    h.markedOp_one_apply _ hsu, map_zero, add_zero] at e1
  refine ⟨e0, by rw [e1, map_zero], ?_⟩
  -- both orders of the two columns
  have hv : ∀ (o : ℤ) (y : Gens (n + 1)), y ∈ pointSubmodule (ZMod 2) c.succ j.succ →
      G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc
        (Pi.single c.castSucc 1 + Pi.single c.succ 1, o) y = 0 := fun o y hy =>
    h.markedOp_pair_apply o (by simp [hne]) (by simp [hne.symm]) hy
  have e2 := LinearMap.congr_fun (G'.markedOp_comp_pair G'.X (c.castSucc, G'.O c.castSucc)
    c.castSucc hn hne 1 {0, 1} (fun x hx _ => hx)) (stabEmbed (ZMod 2) c.castSucc c j u)
  simp only [Finset.sum_pair (show (0 : ℤ) ≠ 1 from zero_ne_one), sub_zero, sub_self,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    h.markedOp_one_apply _ hsu, hv _ _ hd0, hv _ _ hsu, map_zero, add_zero, zero_add] at e2
  rw [← ZModModule.sub_eq_add, sub_eq_zero] at e2
  have e3 := LinearMap.congr_fun ((G'.markedOp_comp_single G'.X (c.castSucc, G'.O c.castSucc)
    c.castSucc hn c.succ).2.2) (G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc
      (Pi.single c.castSucc 1, 0) (stabEmbed (ZMod 2) c.castSucc c j u))
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, hA,
    h.markedOp_one_apply _ hsu, zero_add] at e3
  rw [← e2]
  exact e3

/-- **The count with one `X` on the unknot.**  On included chains it is homotopic to the included
count with one mark in the cell `(c, j)`, times the variable of `c`. -/
theorem exists_oneXOp_pair_homotopy (h : IsSplitBlock G σ G' c j) :
    ∃ L : Gens n →ₗ[ZMod 2] Gens (n + 1),
      (∀ i u, L (mulVar (ZMod 2) _ i u) =
        mulVar (ZMod 2) _ (c.castSucc.succAbove i) (L u)) ∧
      ∀ u, G'.oneXOp {c.castSucc, c.succ} (stabEmbed (ZMod 2) c.castSucc c j u) +
          stabEmbed (ZMod 2) c.castSucc c j
            (mulVar (ZMod 2) _ c (G.markSum σ c (Pi.single c 1) u)) =
        G'.countOp (ZMod 2) ∅ 0 (L u) + L (G.markSum σ c 0 u) := by
  have hne : (c.castSucc : Fin (n + 1)) ≠ c.succ := Fin.castSucc_lt_succ.ne
  have hclosed : ∀ l, l ∈ ({c.castSucc, c.succ} : Finset (Fin (n + 1))) ↔
      G'.next l ∈ ({c.castSucc, c.succ} : Finset (Fin (n + 1))) := by
    intro l
    have e1 : G'.next c.castSucc = c.succ := by
      rw [next, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq, h.X_right,
        h.O_left]
    have e2 : G'.next c.succ = c.castSucc := by
      rw [next, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq, h.X_left,
        h.O_right]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr e1
      · exact Or.inl e2
    · rintro (e | e)
      · exact Or.inr (G'.next.injective (e.trans e2.symm))
      · exact Or.inl (G'.next.injective (e.trans e1.symm))
  refine ⟨G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 1) ∘ₗ
    G'.oneXOp {c.castSucc, c.succ} ∘ₗ stabEmbed (ZMod 2) c.castSucc c j,
    fun l u => ?_, fun u => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [stabEmbed_mulVar, ← LinearMap.comp_apply (f := G'.oneXOp _), G'.oneXOp_comp_mulVar,
      LinearMap.comp_apply]
    exact (LinearMap.congr_fun (G'.mulVar_comp_markedOp G'.X (c.castSucc, G'.O c.castSucc)
      c.castSucc (Pi.single c.castSucc 1, 1) (c.castSucc.succAbove l))
      (G'.oneXOp {c.castSucc, c.succ} (stabEmbed (ZMod 2) c.castSucc c j u))).symm
  have hsu := stabEmbed_mem_pointSubmodule (k := ZMod 2) c.castSucc c j u
  obtain ⟨hA, hB⟩ := h.markedOp_zero_one_markedOp_single hsu
  obtain ⟨hAA, hAA', hAB⟩ := h.markedOp_pair_stabEmbed u
  have hfs : G'.oneXOp {c.castSucc, c.succ} (stabEmbed (ZMod 2) c.castSucc c j u) =
      G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.castSucc 1, 0)
          (stabEmbed (ZMod 2) c.castSucc c j u) +
        G'.markedOp G'.X (c.castSucc, G'.O c.castSucc) c.castSucc (Pi.single c.succ 1, 0)
          (stabEmbed (ZMod 2) c.castSucc c j u) := by
    rw [oneXOp, Finset.sum_pair hne, LinearMap.add_apply,
      G'.countOp_eq_markedOp_add c.castSucc, G'.countOp_eq_markedOp_add c.castSucc]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, h.markedOp_one_apply _ hsu, map_zero,
      add_zero]
  have hT := h.add_countOp_markedOp
    (G'.oneXOp {c.castSucc, c.succ} (stabEmbed (ZMod 2) c.castSucc c j u))
  rw [← G'.oneXOp_apply_countOp hclosed, h.countOp_stabEmbed, hfs] at hT
  simp only [map_add, hA, hB, hAA, hAA', hAB, h.markedOp_three_stabEmbed, map_zero, add_zero,
    zero_add, ZModModule.add_self] at hT
  simp only [LinearMap.comp_apply, hfs, map_add]
  generalize stabEmbed (ZMod 2) c.castSucc c j (mulVar (ZMod 2) _ c
    (G.markSum σ c (Pi.single c 1) u)) = X at hT ⊢
  rw [← hT]
  have key : ∀ A B P Q : Gens (n + 1), A + B + (A + B + P + Q) = P + Q := fun A B P Q => by
    rw [add_assoc (A + B) P Q, ← add_assoc, ZModModule.add_self, zero_add]
  exact key _ _ _ _

end IsSplitBlock

end Diagram

end Grid
