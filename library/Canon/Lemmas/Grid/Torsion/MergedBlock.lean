/-
The graded complex of a grid diagram with a point inserted and the square below and to the right
of it blocked, as two copies of the complex of the diagram.
-/
import Canon.Lemmas.Grid.Concordance.InsertMaps
import Canon.Lemmas.Grid.StabilizationMaps
import Canon.Lemmas.Grid.StabilizationShapes
import Canon.Lemmas.Grid.Torsion.CollapseBasic
import Canon.Lemmas.Grid.Torsion.InsertOutside
import Canon.Lemmas.Grid.Torsion.MarkedCount

/-!
# A merged block

Let `G` be a grid diagram, `c` a column, `j` the row of its `X`, and let the `O`s of `H` be those
of `G` with a new column `c.succ` whose `O` is in the row `j.castSucc`.  Take as marks the `X`s of
`G` and, in the new column, the square of this `O`: the four squares at the lattice point
`(c.succ, j.succ)` then hold a mark to the north-west and the blocked square to the south-east.

The count `d⁺` of the empty rectangles without marks is a differential with two copies of the
collapsed complex of `G` inside it: the count of those through the south-west square of an
included chain, and its image under the count of those with the blocked mark.  These two
inclusions and the two projections are homotopy inverse to one another.

## Main definitions

* `Grid.Diagram.blockMarks`, `Grid.Diagram.blockPart`: the marks and the counts by marks.
* `Grid.Diagram.blockSnd`, `Grid.Diagram.blockFst`: the two inclusions.

## Main results

* `Grid.Diagram.stabProj_blockPart_zero`, `Grid.Diagram.blockPart_zero_blockFst`,
  `Grid.Diagram.blockPart_zero_blockSnd`: the maps are chain maps.
* `Grid.Diagram.stabProj_blockFst`, `Grid.Diagram.stabProj_blockSnd`,
  `Grid.Diagram.blockPart_self_blockFst`,
  `Grid.Diagram.block_homotopy`: they are homotopy inverse.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n l l' : ℕ}

/-- Maps that turn each marked variable into a marked one respect the relations. -/
theorem collapseRel_le_comap_of_exists {n' : ℕ} {m : Fin (l + 1) → Fin n}
    {m' : Fin (l' + 1) → Fin n'} (φ : Gens n →ₗ[ZMod 2] Gens n')
    (h : ∀ t, ∃ a, ∀ z, φ (mulVar (ZMod 2) _ (m t) z) = mulVar (ZMod 2) _ (m' a) (φ z)) :
    collapseRel m ≤ (collapseRel m').comap φ := by
  refine iSup_le fun t => ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨a, ha⟩ := h t
  obtain ⟨b, hb⟩ := h 0
  rw [Submodule.mem_comap, LinearMap.add_apply, map_add, ha, hb]
  exact mulVar_add_mulVar_mem_collapseRel m' a b _

/-- Maps on the larger grid that do not distinguish two variables and vanish off a lattice point
are determined by their values on the included chains. -/
theorem apply_eq_apply_stabEmbed_stabProj {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (c j q : Fin n) (φ : Gens (n + 1) →ₗ[ZMod 2] M)
    (hN : ∀ z ∈ pointComplement (ZMod 2) c.succ j.succ, φ z = 0)
    (hU : ∀ z, φ (mulVar (ZMod 2) _ c.succ z) =
      φ (mulVar (ZMod 2) _ (c.succ.succAbove q) z))
    (z : Gens (n + 1)) :
    φ z = φ (stabEmbed (ZMod 2) c.succ c j (stabProj (ZMod 2) c.succ c j q z)) := by
  obtain ⟨i, hi, w, hw, rfl⟩ := exists_add_of_point c.succ j.succ z
  obtain ⟨u, -, hu⟩ := exists_sub_substVar_eq c.succ (c.succ.succAbove q)
    {x : Equiv.Perm (Fin (n + 1)) | x c.succ = j.succ} i hi
  rw [map_add φ, hN w hw, add_zero, map_add, stabProj_eq_zero_of_mem_pointComplement _ _ _ _ _ hw,
    add_zero, stabEmbed_stabProj _ _ _ _ _ hi, ← sub_eq_zero, ← map_sub, hu, map_sub, hU,
    sub_self]

variable (G : Diagram n) (H : Diagram (n + 1)) (c : Fin n)

/-- The counting operator as a weighted count. -/
theorem weightedChainOp_eq_countOp (v : Fin n → ℤ) :
    G.weightedChainOp (ZMod 2) ∅ (fun _ => 1) (fun r => (fun i => r.chain (i, G.X i)) = v)
      RectB.chain = G.countOp (ZMod 2) ∅ v := by
  refine lhom_ext_single_one fun x μ => ?_
  rw [weightedChainOp_single, countOp_single, one_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine if_congr ⟨fun h => ⟨h, fun i hi => absurd hi (Finset.notMem_empty i)⟩, And.left⟩ ?_ rfl
  rw [one_smul, chainTermOn, if_pos fun i hi => absurd hi (Finset.notMem_empty i)]

/-- The marks: the `X`s with the square of the new `O` as a mark of the new column. -/
def blockMarks : Equiv.Perm (Fin (n + 1)) :=
  insertPoint c.succ (G.X c).castSucc G.X

/-- The count of the rectangles with marks `v` and multiplicity `o` at the south-west square. -/
noncomputable def blockOp (α : (Fin (n + 1) → ℤ) × ℤ) : Gens (n + 1) →ₗ[ZMod 2] Gens (n + 1) :=
  H.markedOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ α

/-- The count of the rectangles with marks `v`. -/
noncomputable def blockPart (v : Fin (n + 1) → ℤ) : Gens (n + 1) →ₗ[ZMod 2] Gens (n + 1) :=
  G.blockOp H c (v, 0) + G.blockOp H c (v, 1)

/-- The inclusion as the second summand: the rectangles through the south-west square. -/
noncomputable def blockSnd : Gens n →ₗ[ZMod 2] Gens (n + 1) :=
  G.blockOp H c (0, 1) ∘ₗ stabEmbed (ZMod 2) c.succ c (G.X c)

/-- The inclusion as the first summand. -/
noncomputable def blockFst : Gens n →ₗ[ZMod 2] Gens (n + 1) :=
  G.blockPart H c (Pi.single c.succ 1) ∘ₗ G.blockSnd H c

/-- The counts by marks commute with the variables. -/
theorem blockOp_mulVar (α : (Fin (n + 1) → ℤ) × ℤ) (i : Fin (n + 1)) (z : Gens (n + 1)) :
    G.blockOp H c α (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ i (G.blockOp H c α z) := by
  rw [blockOp]
  exact (LinearMap.congr_fun (H.mulVar_comp_markedOp (G.blockMarks c)
    (c.castSucc, (G.X c).castSucc) c.succ α i) z).symm

/-- The counts by marks commute with the variables. -/
theorem blockPart_mulVar (v : Fin (n + 1) → ℤ) (i : Fin (n + 1)) (z : Gens (n + 1)) :
    G.blockPart H c v (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ i (G.blockPart H c v z) := by
  simp only [blockPart, LinearMap.add_apply, G.blockOp_mulVar, map_add]

/-- The second inclusion moves the variables along the columns. -/
theorem blockSnd_mulVar (i : Fin n) (z : Gens n) :
    G.blockSnd H c (mulVar (ZMod 2) _ i z) =
      mulVar (ZMod 2) _ (c.succ.succAbove i) (G.blockSnd H c z) := by
  simp only [blockSnd, LinearMap.comp_apply, stabEmbed_mulVar, G.blockOp_mulVar]

/-- The first inclusion moves the variables along the columns. -/
theorem blockFst_mulVar (i : Fin n) (z : Gens n) :
    G.blockFst H c (mulVar (ZMod 2) _ i z) =
      mulVar (ZMod 2) _ (c.succ.succAbove i) (G.blockFst H c z) := by
  simp only [blockFst, LinearMap.comp_apply, G.blockSnd_mulVar, G.blockPart_mulVar]

/-- The count of the rectangles with marks `v` as one sum. -/
theorem blockPart_eq (v : Fin (n + 1) → ℤ) :
    G.blockPart H c v = H.weightedChainOp (ZMod 2) ∅ (fun _ => 1)
      (fun r => (fun i => r.chain (i, G.blockMarks c i)) = v)
      (fun r => Function.update r.chain (c.succ, H.O c.succ) 0) := by
  rw [blockPart, blockOp, blockOp, markedOp_add_markedOp]
  rfl

/-- The four squares around the inserted point. -/
theorem blockMarks_diagonals :
    IsBlockDiagonals c.castSucc c.succ (G.X c).castSucc (G.X c).succ
      (c.succ, (G.X c).succ) (c.castSucc, (G.X c).castSucc)
      (c.castSucc, G.blockMarks c c.castSucc) (c.succ, G.blockMarks c c.succ) := by
  have h : G.blockMarks c c.castSucc = (G.X c).succ := by
    conv_lhs => rw [← Fin.succAbove_succ_self c]
    rw [blockMarks, insertPoint_apply_succAbove, Fin.succAbove_castSucc_self]
  rw [h, blockMarks, insertPoint_apply_self]
  exact ⟨by simp, by simp, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

/-! ### The counts at the inserted point -/

/-- A rectangle through the south-west square does not end at the inserted point. -/
theorem blockOp_one_mem_pointComplement (v : Fin (n + 1) → ℤ) (z : Gens (n + 1)) :
    G.blockOp H c (v, 1) z ∈ pointComplement (ZMod 2) c.succ (G.X c).succ := by
  rw [blockOp, markedOp]
  exact H.weightedChainOp_mem_supported ∅ _ _ _ (A := Set.univ)
    (A' := {x | x c.succ ≠ (G.X c).succ})
    (fun r hr _ ht => by
      have h0 := (((G.blockMarks_diagonals c).emptyRect r).2.1 ht).2.1
      exact zero_ne_one (h0.symm.trans (congrArg Prod.snd hr)))
    (fun _ _ => Set.mem_univ _)

/-- A count without the two marks of the block keeps the states off the point among them. -/
theorem blockPart_mem_pointComplement {v : Fin (n + 1) → ℤ} (hv : v c.castSucc = 0)
    (hv' : v c.succ = 0) {z : Gens (n + 1)}
    (hz : z ∈ pointComplement (ZMod 2) c.succ (G.X c).succ) :
    G.blockPart H c v z ∈ pointComplement (ZMod 2) c.succ (G.X c).succ := by
  rw [blockPart_eq]
  exact H.weightedChainOp_mem_pointComplement_of_mem ∅ _ _ _ (G.blockMarks_diagonals c)
    (fun r hr => ⟨(congrFun hr c.castSucc).trans hv, (congrFun hr c.succ).trans hv'⟩) hz

/-- The rectangles through the south-west square and no mark of the block start at the point. -/
theorem blockOp_eq_zero_of_mem_pointComplement {z : Gens (n + 1)}
    (hz : z ∈ pointComplement (ZMod 2) c.succ (G.X c).succ) :
    G.blockOp H c (0, 1) z = 0 := by
  rw [blockOp, markedOp]
  exact H.weightedChainOp_eq_zero_of_supported ∅ _ _ _ (A := {x | x c.succ ≠ (G.X c).succ})
    (fun r hr hs => hs (((G.blockMarks_diagonals c).emptyRect r).2.2.1
      (congrFun (congrArg Prod.fst hr) c.castSucc) (congrFun (congrArg Prod.fst hr) c.succ)
      (Or.inr (congrArg Prod.snd hr))).1) hz

/-- The projection kills the rectangles through the south-west square. -/
theorem stabProj_blockOp_one (q : Fin n) (v : Fin (n + 1) → ℤ) (z : Gens (n + 1)) :
    stabProj (ZMod 2) c.succ c (G.X c) q (G.blockOp H c (v, 1) z) = 0 :=
  stabProj_eq_zero_of_mem_pointComplement _ _ _ _ _ (G.blockOp_one_mem_pointComplement H c v z)

/-! ### The projection and the counts of the old grid -/

variable {H} (hO : H.O = insertPoint c.succ (G.X c).castSucc G.O)

include hO in
/-- **The counts on the included chains.** -/
theorem filter_blockPart_stabEmbed (v : Fin (n + 1) → ℤ) (w : Fin n → ℤ)
    (hvw : ∀ i, v (c.succ.succAbove i) = w i) (hv : v c.succ = 0) (hw : w c = 0) (q : Fin n)
    (u : Gens n) :
    Finsupp.filter
        (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) => g.1 c.succ = (G.X c).succ)
        (G.blockPart H c v (stabEmbed (ZMod 2) c.succ c (G.X c) u)) =
      stabEmbed (ZMod 2) c.succ c (G.X c) (G.countOp (ZMod 2) ∅ w u) ∧
    stabProj (ZMod 2) c.succ c (G.X c) q
        (G.blockPart H c v (stabEmbed (ZMod 2) c.succ c (G.X c) u)) =
      G.countOp (ZMod 2) ∅ w u := by
  have hp : ((c.succ : Fin (n + 1)) : ℕ) + 1 = (c.succ.succAbove c : ℕ) ∨
      ((c.succ.succAbove c : Fin (n + 1)) : ℕ) + 1 = (c.succ : Fin (n + 1)) :=
    Or.inr (by simp [Fin.succAbove_succ_self])
  have hr : ((G.X c).succ = (G.X c).castSucc ∧ (G.X c).castSucc = (G.X c).succ) ∨
      (((G.X c).succ : Fin (n + 1)) = (G.X c).succ ∧
        ((G.X c).castSucc : Fin (n + 1)) = (G.X c).castSucc) := Or.inr ⟨rfl, rfl⟩
  have hO₁ : ∀ i, H.O (c.succ.succAbove i) = splitRow (G.X c) (G.X c).succ (G.O i) := fun i => by
    rw [hO, insertPoint_apply_succAbove, succAbove_castSucc_eq_splitRow]
  have hOp : H.O c.succ = (G.X c).castSucc := by rw [hO, insertPoint_apply_self]
  have hσ : ∀ i, G.blockMarks c (c.succ.succAbove i) = splitRow (G.X c) (G.X c).succ (G.X i) :=
    fun i => by rw [blockMarks, insertPoint_apply_succAbove, succAbove_castSucc_eq_splitRow]
  have hσp : G.blockMarks c c.succ = (G.X c).castSucc := insertPoint_apply_self _ _ _
  have hPQ : ∀ x a b, colChain x a b c (G.X c) = 0 →
      ((fun i => Function.uncurry (colChain (insertPoint c.succ (G.X c).succ x)
        (c.succ.succAbove a) (c.succ.succAbove b)) (i, G.blockMarks c i)) = v ↔
      (fun i => Function.uncurry (colChain x a b) (i, G.X i)) = w) := by
    intro x a b h0
    rw [funext_iff, funext_iff, Fin.forall_iff_succAbove c.succ]
    have hk : colChain (insertPoint c.succ (G.X c).succ x) (c.succ.succAbove a)
        (c.succ.succAbove b) c.succ (G.blockMarks c c.succ) = v c.succ := by
      rw [hσp, hv, ← h0]
      exact colChain_insertPoint x a b (Or.inr ⟨rfl, rfl⟩)
        (Or.inl (Fin.succAbove_succ_self _).symm)
    simp only [Function.uncurry_apply_pair, hk, true_and]
    refine forall_congr' fun i => ?_
    rw [← hvw i, hσ]
    rw [colChain_insertPoint x a b (Or.inl rfl) (splitRow_eq _ (Or.inr rfl) _)]
  have hQ : ∀ x a b, (fun i => Function.uncurry (colChain x a b) (i, G.X i)) = w →
      colChain x a b c (G.X c) = 0 := fun x a b h => (congrFun h c).trans hw
  rw [blockPart_eq, ← G.weightedChainOp_eq_countOp w]
  exact ⟨filter_weightedChainOp_stabEmbed hr hp hO₁ hOp
      (P := fun ch => (fun i => ch (i, G.blockMarks c i)) = v)
      (Q := fun ch => (fun i => ch (i, G.X i)) = w) hPQ hQ u,
    stabProj_weightedChainOp_stabEmbed hr hp hO₁ hOp
      (P := fun ch => (fun i => ch (i, G.blockMarks c i)) = v)
      (Q := fun ch => (fun i => ch (i, G.X i)) = w) hPQ hQ q u⟩

include hO in
/-- The projection commutes with a count that avoids both marks of the block. -/
theorem stabProj_blockPart (v : Fin (n + 1) → ℤ) (w : Fin n → ℤ)
    (hvw : ∀ i, v (c.succ.succAbove i) = w i) (hv : v c.succ = 0) (hw : w c = 0) (q : Fin n)
    (z : Gens (n + 1)) :
    stabProj (ZMod 2) c.succ c (G.X c) q (G.blockPart H c v z) =
      G.countOp (ZMod 2) ∅ w (stabProj (ZMod 2) c.succ c (G.X c) q z) := by
  have hv0 : v c.castSucc = 0 := by rw [← Fin.succAbove_succ_self c, hvw, hw]
  refine (apply_eq_apply_stabEmbed_stabProj c (G.X c) q
    (stabProj (ZMod 2) c.succ c (G.X c) q ∘ₗ G.blockPart H c v) (fun z hz => ?_) (fun z => ?_)
    z).trans ((G.filter_blockPart_stabEmbed c hO v w hvw hv hw q _).2)
  · exact stabProj_eq_zero_of_mem_pointComplement _ _ _ _ _
      (G.blockPart_mem_pointComplement H c hv0 hv hz)
  · simp only [LinearMap.comp_apply, G.blockPart_mulVar, stabProj_mulVar_new,
      stabProj_mulVar_succAbove]

include hO in
/-- The projection is a chain map. -/
theorem stabProj_blockPart_zero (q : Fin n) (z : Gens (n + 1)) :
    stabProj (ZMod 2) c.succ c (G.X c) q (G.blockPart H c 0 z) =
      G.countOp (ZMod 2) ∅ 0 (stabProj (ZMod 2) c.succ c (G.X c) q z) :=
  G.stabProj_blockPart c hO 0 0 (fun _ => rfl) rfl rfl q z

/-! ### The relations of the marked counts -/

include hO in
/-- The blocked square is the `O` of the new column. -/
theorem O_symm_blockMarks_self : H.O.symm (G.blockMarks c c.succ) = c.succ := by
  rw [Equiv.symm_apply_eq, hO, blockMarks, insertPoint_apply_self, insertPoint_apply_self]

variable {c}

include hO in
/-- The count with the blocked mark commutes with the differential, and its part through the
south-west square. -/
theorem blockPart_self_comm :
    G.blockPart H c (Pi.single c.succ 1) ∘ₗ G.blockPart H c 0 +
        G.blockPart H c 0 ∘ₗ G.blockPart H c (Pi.single c.succ 1) = 0 ∧
      G.blockPart H c (Pi.single c.succ 1) ∘ₗ G.blockOp H c (0, 1) +
          G.blockOp H c (0, 1) ∘ₗ G.blockPart H c (Pi.single c.succ 1) +
        (G.blockOp H c (Pi.single c.succ 1, 1) ∘ₗ G.blockPart H c 0 +
          G.blockPart H c 0 ∘ₗ G.blockOp H c (Pi.single c.succ 1, 1)) = LinearMap.id := by
  have hn : 2 ≤ n + 1 := by have := c.isLt; omega
  have hz2 : (G.X c).castSucc = G.blockMarks c c.succ := (insertPoint_apply_self _ _ _).symm
  obtain ⟨h0, h1, h2⟩ := H.markedOp_comp_single (G.blockMarks c)
    (c.castSucc, (G.X c).castSucc) c.succ hn c.succ
  rw [if_pos hz2, if_neg (Fin.castSucc_lt_succ (i := c)).ne, dropVar_self, zero_add] at h0
  rw [if_pos hz2, if_neg (Fin.castSucc_lt_succ (i := c)).ne, G.O_symm_blockMarks_self c hO,
    dropVar_self, add_zero] at h1
  unfold blockPart blockOp
  revert h0 h1 h2
  generalize H.markedOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ (0, 0) = A₀,
    H.markedOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ (0, 1) = A₁,
    H.markedOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ (Pi.single c.succ 1, 0) = B₀,
    H.markedOp (G.blockMarks c) (c.castSucc, (G.X c).castSucc) c.succ (Pi.single c.succ 1, 1) = B₁
  intro h0 h1 h2
  simp only [LinearMap.add_comp, LinearMap.comp_add]
  refine ⟨?_, ?_⟩
  · calc _ = (B₀ ∘ₗ A₀ + A₀ ∘ₗ B₀) + ((B₁ ∘ₗ A₀ + B₀ ∘ₗ A₁) + (A₁ ∘ₗ B₀ + A₀ ∘ₗ B₁)) +
          (B₁ ∘ₗ A₁ + A₁ ∘ₗ B₁) := by abel
      _ = 0 := by
        rw [h0, h1, h2, add_zero]
        exact LinearMap.ext fun z => gens_add_self z
  · calc _ = ((B₁ ∘ₗ A₀ + B₀ ∘ₗ A₁) + (A₁ ∘ₗ B₀ + A₀ ∘ₗ B₁)) +
          ((B₁ ∘ₗ A₁ + A₁ ∘ₗ B₁) + (B₁ ∘ₗ A₁ + A₁ ∘ₗ B₁)) := by abel
      _ = LinearMap.id := by rw [h1, h2, add_zero, add_zero]

/-- The count with the blocked mark squares to zero. -/
theorem blockPart_self_comp_self :
    G.blockPart H c (Pi.single c.succ 1) ∘ₗ G.blockPart H c (Pi.single c.succ 1) = 0 := by
  have hn : 2 ≤ n + 1 := by have := c.isLt; omega
  have h := fun o S hS => H.markedOp_comp_double (G.blockMarks c)
    (c.castSucc, (G.X c).castSucc) c.succ hn c.succ o S hS
  have a := h 0 {0} (fun a ha hb => by simp at ha hb ⊢; omega)
  have b := h 1 {0, 1} (fun a ha _ => ha)
  have d := h 2 {1} (fun a ha hb => by simp at ha hb ⊢; omega)
  simp only [Finset.sum_singleton, Finset.sum_pair (show (0 : ℤ) ≠ 1 from zero_ne_one), sub_zero,
    sub_self, show (2 : ℤ) - 1 = 1 from rfl] at a b d
  simp only [blockPart, blockOp, LinearMap.add_comp, LinearMap.comp_add]
  refine Eq.trans ?_ ((congrArg₂ (· + ·) (congrArg₂ (· + ·) a b) d).trans (by simp))
  abel

/-- The rectangles through the south-west square commute with the differential. -/
theorem blockOp_one_comm (z : Gens (n + 1)) :
    G.blockPart H c 0 (G.blockOp H c (0, 1) z) = G.blockOp H c (0, 1) (G.blockPart H c 0 z) := by
  have hn : 2 ≤ n + 1 := by have := c.isLt; omega
  have h := LinearMap.congr_fun (H.markedOp_comp_zero (G.blockMarks c)
    (c.castSucc, (G.X c).castSucc) c.succ hn) z
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    ← ZModModule.sub_eq_add, sub_eq_zero] at h
  simp only [blockPart, LinearMap.add_apply, map_add, blockOp] at h ⊢
  rw [h]

include hO in
/-- The second inclusion is a chain map. -/
theorem blockPart_zero_blockSnd (u : Gens n) :
    G.blockPart H c 0 (G.blockSnd H c u) = G.blockSnd H c (G.countOp (ZMod 2) ∅ 0 u) := by
  simp only [blockSnd, LinearMap.comp_apply, G.blockOp_one_comm]
  set w := G.blockPart H c 0 (stabEmbed (ZMod 2) c.succ c (G.X c) u) with hw
  rw [← Finsupp.filter_add_filter_not w
      (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) => g.1 c.succ = (G.X c).succ),
    map_add, hw, (G.filter_blockPart_stabEmbed c hO 0 0 (fun _ => rfl) rfl rfl c u).1,
    add_eq_left]
  refine G.blockOp_eq_zero_of_mem_pointComplement H c ?_
  rw [pointComplement, Finsupp.mem_supported]
  intro g hg
  rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hg
  exact hg.2

include hO in
/-- The count with the blocked mark commutes with the differential on chains. -/
theorem blockPart_self_comm_apply (z : Gens (n + 1)) :
    G.blockPart H c (Pi.single c.succ 1) (G.blockPart H c 0 z) =
      G.blockPart H c 0 (G.blockPart H c (Pi.single c.succ 1) z) := by
  have h := LinearMap.congr_fun (G.blockPart_self_comm hO).1 z
  rwa [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    ← ZModModule.sub_eq_add, sub_eq_zero] at h

include hO in
/-- The first inclusion is a chain map. -/
theorem blockPart_zero_blockFst (u : Gens n) :
    G.blockPart H c 0 (G.blockFst H c u) = G.blockFst H c (G.countOp (ZMod 2) ∅ 0 u) := by
  simp only [blockFst, LinearMap.comp_apply, ← G.blockPart_self_comm_apply hO,
    G.blockPart_zero_blockSnd hO]

/-- The projection kills the second inclusion. -/
theorem stabProj_blockSnd (q : Fin n) (u : Gens n) :
    stabProj (ZMod 2) c.succ c (G.X c) q (G.blockSnd H c u) = 0 :=
  G.stabProj_blockOp_one H c q 0 _

include hO in
/-- The projection is left inverse to the first inclusion. -/
theorem stabProj_blockFst (q : Fin n) (u : Gens n) :
    stabProj (ZMod 2) c.succ c (G.X c) q (G.blockFst H c u) = u := by
  have h := congrArg (stabProj (ZMod 2) c.succ c (G.X c) q)
    (LinearMap.congr_fun (G.blockPart_self_comm hO).2 (stabEmbed (ZMod 2) c.succ c (G.X c) u))
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add,
    stabProj_stabEmbed, G.stabProj_blockOp_one, G.stabProj_blockPart_zero c hO, map_zero,
    add_zero] at h
  exact h

/-- The count with the blocked mark kills the first inclusion. -/
theorem blockPart_self_blockFst (u : Gens n) :
    G.blockPart H c (Pi.single c.succ 1) (G.blockFst H c u) = 0 :=
  LinearMap.congr_fun (G.blockPart_self_comp_self (H := H) (c := c)) _

/-! ### The marks -/

variable {m : Fin (l + 1) → Fin n} {m₁ : Fin (l' + 1) → Fin (n + 1)}
  (hm₁ : Set.range m₁ = insert c.succ (c.succ.succAbove '' Set.range m))

/-- The counts respect the relations. -/
theorem collapseRel_le_comap_blockOp (α : (Fin (n + 1) → ℤ) × ℤ) :
    collapseRel m₁ ≤ (collapseRel m₁).comap (G.blockOp H c α) :=
  collapseRel_le_comap_of_exists _ fun t => ⟨t, G.blockOp_mulVar H c α _⟩

/-- The counts by marks respect the relations. -/
theorem collapseRel_le_comap_blockPart (v : Fin (n + 1) → ℤ) :
    collapseRel m₁ ≤ (collapseRel m₁).comap (G.blockPart H c v) :=
  collapseRel_le_comap_of_exists _ fun t => ⟨t, G.blockPart_mulVar H c v _⟩

include hm₁ in
/-- The second inclusion respects the relations. -/
theorem collapseRel_le_comap_blockSnd :
    collapseRel m ≤ (collapseRel m₁).comap (G.blockSnd H c) :=
  collapseRel_le_comap_of_exists _ fun t => by
    obtain ⟨a, ha⟩ : c.succ.succAbove (m t) ∈ Set.range m₁ :=
      hm₁ ▸ Set.mem_insert_of_mem _ ⟨m t, ⟨t, rfl⟩, rfl⟩
    exact ⟨a, fun z => ha ▸ G.blockSnd_mulVar H c (m t) z⟩

include hm₁ in
/-- The first inclusion respects the relations. -/
theorem collapseRel_le_comap_blockFst :
    collapseRel m ≤ (collapseRel m₁).comap (G.blockFst H c) :=
  fun _ hz => G.collapseRel_le_comap_blockPart (H := H) _
    (G.collapseRel_le_comap_blockSnd (H := H) hm₁ hz)

include hm₁ in
/-- The projection respects the relations. -/
theorem collapseRel_le_comap_stabProj_block :
    collapseRel m₁ ≤ (collapseRel m).comap (stabProj (ZMod 2) c.succ c (G.X c) (m 0)) :=
  collapseRel_le_comap_of_exists _ fun t => by
    have ht : m₁ t ∈ insert c.succ (c.succ.succAbove '' Set.range m) := hm₁ ▸ ⟨t, rfl⟩
    rcases ht with ht | ⟨_, ⟨a, rfl⟩, ht⟩
    · exact ⟨0, fun z => by rw [ht]; exact stabProj_mulVar_new _ _ _ _ _⟩
    · exact ⟨a, fun z => by rw [← ht]; exact stabProj_mulVar_succAbove _ _ _ _ _ _⟩

include hm₁ in
/-- Up to the relations the rectangles through the south-west square factor through the
projection. -/
theorem blockOp_one_sub_blockSnd_mem (z : Gens (n + 1)) :
    G.blockOp H c (0, 1) z - G.blockSnd H c (stabProj (ZMod 2) c.succ c (G.X c) (m 0) z) ∈
      collapseRel m₁ := by
  have h := apply_eq_apply_stabEmbed_stabProj c (G.X c) (m 0)
    ((collapseRel m₁).mkQ ∘ₗ G.blockOp H c (0, 1))
    (fun w hw => by
      rw [LinearMap.comp_apply, G.blockOp_eq_zero_of_mem_pointComplement H c hw, map_zero])
    (fun w => by
      obtain ⟨a, ha⟩ : c.succ ∈ Set.range m₁ := hm₁ ▸ Set.mem_insert _ _
      obtain ⟨b, hb⟩ : c.succ.succAbove (m 0) ∈ Set.range m₁ :=
        hm₁ ▸ Set.mem_insert_of_mem _ ⟨m 0, ⟨0, rfl⟩, rfl⟩
      simp only [LinearMap.comp_apply, G.blockOp_mulVar, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq, ZModModule.sub_eq_add, ← hb]
      conv in mulVar _ _ c.succ => rw [← ha]
      exact mulVar_add_mulVar_mem_collapseRel m₁ a b _)
    z
  exact (Submodule.Quotient.eq _).1 h

include hO hm₁ in
/-- **The two copies.**  The inclusions after the projections are homotopic to the identity up to
the relations. -/
theorem block_homotopy (z : Gens (n + 1)) :
    G.blockFst H c (stabProj (ZMod 2) c.succ c (G.X c) (m 0) z) +
        G.blockSnd H c (stabProj (ZMod 2) c.succ c (G.X c) (m 0)
          (G.blockPart H c (Pi.single c.succ 1) z)) - z -
      (G.blockOp H c (Pi.single c.succ 1, 1) (G.blockPart H c 0 z) +
        G.blockPart H c 0 (G.blockOp H c (Pi.single c.succ 1, 1) z)) ∈ collapseRel m₁ := by
  have h := LinearMap.congr_fun (G.blockPart_self_comm hO).2 z
  have h1 := G.collapseRel_le_comap_blockPart (H := H) (c := c) (Pi.single c.succ 1)
    (G.blockOp_one_sub_blockSnd_mem (H := H) hm₁ z)
  have h2 := G.blockOp_one_sub_blockSnd_mem (H := H) hm₁
    (G.blockPart H c (Pi.single c.succ 1) z)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
  rw [Submodule.mem_comap, map_sub] at h1
  have h3 := add_mem h1 h2
  simp only [blockFst, LinearMap.comp_apply, ZModModule.sub_eq_add] at h3 ⊢
  have hre : ∀ p q x y t : Gens (n + 1), p + x + (q + y) = x + y + (p + q + t) + t :=
    fun p q x y t => by
      rw [show x + y + (p + q + t) + t = p + x + (q + y) + (t + t) by abel, gens_add_self,
        add_zero]
  rw [hre _ _ _ _ (G.blockOp H c (Pi.single c.succ 1, 1) (G.blockPart H c 0 z) +
    G.blockPart H c 0 (G.blockOp H c (Pi.single c.succ 1, 1) z)), h] at h3
  exact h3

end Diagram

end Grid
