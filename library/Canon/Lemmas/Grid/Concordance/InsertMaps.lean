/-
The stabilization maps for a new column whose `O` is next to a given lattice point, over the
field with two elements and for arbitrary placements of the `X`s.
-/
import Canon.Lemmas.Grid.Concordance.PlacementDegree
import Canon.Lemmas.Grid.SignRestrictionThree
import Canon.Lemmas.Grid.StabilizationFiltered

/-!
# The stabilization maps for arbitrary placements of the `X`s

Let the `O`s of `G'` be those of `G` with a new column `c.succ` and a new row inserted at a
square next to the lattice point `(c.succ, j.succ)`.  The filtered stabilization maps only count
rectangles, and their compatibility with the differential only needs the pattern of the block
and the `O`s: neither is the column `c` that of an `X` of `G`, nor need the placement of the
`X`s that measures the level be that of a diagram.

## Main results

* `Grid.Diagram.BlockTwo.exists_insertEmbed`: the embedding, for a new `O` below and to the right
  of the point; it keeps the coefficient at the top state.
* `Grid.Diagram.BlockOne.exists_insertProj`: the projection, for a new `O` above and to the
  right of the point; it keeps the coefficient at the top state of a chain whose boundary has no
  constant coefficient.
* `Grid.Diagram.exists_blockOne`, `Grid.Diagram.exists_blockTwo`: a new square with an `O`, next
  to the square of an `X`, is the block of some stabilization.
-/

open MonomialGenerators

namespace Grid

variable {n : ℕ}

/-! ### Rows -/

/-- The old rows under a row inserted below the row `j`. -/
theorem succAbove_castSucc_eq_splitRow (j u : Fin n) :
    j.castSucc.succAbove u = Diagram.splitRow j j.succ u := by
  unfold Diagram.splitRow Fin.succAbove
  simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- The old rows under a row inserted above the row `j`. -/
theorem succAbove_succ_eq_splitRow (j u : Fin n) :
    j.succ.succAbove u = Diagram.splitRow j j.castSucc u := by
  unfold Diagram.splitRow Fin.succAbove
  simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- The upper side of an old row, a row being inserted below the row `j`. -/
theorem finRotate_succAbove_castSucc (j u : Fin n) :
    finRotate (n + 1) (j.castSucc.succAbove u) = j.succ.succAbove (finRotate n u) := by
  have h1 := coe_finRotate_eq (j.castSucc.succAbove u)
  have h2 := coe_finRotate_eq u
  have hu := u.isLt
  have hj := j.isLt
  unfold Fin.succAbove at *
  simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at *
  split_ifs at h1 h2 ⊢ <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- The upper side of an old row other than `j`, a row being inserted above the row `j`. -/
theorem finRotate_succAbove_succ (j u : Fin n) (h : u ≠ j) :
    finRotate (n + 1) (j.succ.succAbove u) = j.succ.succAbove (finRotate n u) := by
  have h1 := coe_finRotate_eq (j.succ.succAbove u)
  have h2 := coe_finRotate_eq u
  have hu := u.isLt
  have hj := j.isLt
  unfold Fin.succAbove at *
  simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, ne_eq] at *
  split_ifs at h1 h2 ⊢ <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- The upper side of the row inserted above the row `j`. -/
theorem finRotate_succ_row (j : Fin n) :
    finRotate (n + 1) j.succ = j.succ.succAbove (finRotate n j) := by
  have h1 := coe_finRotate_eq j.succ
  have h2 := coe_finRotate_eq j
  have hj := j.isLt
  unfold Fin.succAbove at *
  simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at *
  split_ifs at h1 h2 ⊢ <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- The upper side of the lower half of the row `j`. -/
theorem finRotate_castSucc_row (j : Fin n) : finRotate (n + 1) j.castSucc = j.succ := by
  have h1 := coe_finRotate_eq j.castSucc
  have hj := j.isLt
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at *
  split_ifs at h1 <;> omega

namespace Diagram

variable {G : Diagram n} {G' : Diagram (n + 1)} {c j : Fin n}

/-! ### Coefficients -/

/-- The constant coefficient of a count of rectangles at a state vanishes if those of the chain
at the initial states of the counted rectangles do. -/
theorem weightedChainOp_apply_zero_of_forall {N : ℕ} (H : Diagram N) {k : Type*} [CommRing k]
    (w : EmptyRectB N → k) (cond : RectB N → Prop) [DecidablePred cond]
    (ch : RectB N → Fin N × Fin N → ℤ) (y : Equiv.Perm (Fin N))
    (z : (Equiv.Perm (Fin N) × (Fin N → ℕ)) →₀ k)
    (h : ∀ r : EmptyRectB N, cond r.rect → r.tgt = y → H.chainExponent (ch r.rect) = 0 →
      z (r.src, 0) = 0) :
    H.weightedChainOp k ∅ w cond ch z (y, 0) = 0 := by
  rw [weightedChainOp, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun g _ => ?_
  obtain ⟨x, m⟩ := g
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.smul_sum]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hx : r.src = x := (Finset.mem_filter.1 hr).2
  split_ifs with hc
  · rw [chainTermOn, if_pos fun i hi => absurd hi (Finset.notMem_empty i), Finsupp.smul_apply,
      Finsupp.single_apply]
    split_ifs with he
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      have h3 : m = 0 ∧ H.chainExponent (ch r.rect) = 0 := by
        constructor <;> funext i <;> have := congrFun h2 i <;>
          simp only [Pi.add_apply, Pi.zero_apply] at * <;> omega
      rw [← hx, h3.1, h r hc h1 h3.2, zero_smul]
    · rw [smul_zero, smul_zero]
  · rw [Finsupp.zero_apply, smul_zero]

/-- A count of rectangles without `O`s has no constant coefficient at the top state. -/
theorem stabOp_apply_topState {N : ℕ} (H : Diagram N) {k : Type*} [CommRing k]
    (S : EmptyRectB N → ℤˣ) (p q : Fin N) {a : ℤ × ℤ × ℤ × ℤ} (ha : a.1 = 0)
    (z : (Equiv.Perm (Fin N) × (Fin N → ℕ)) →₀ k) :
    H.stabOp k S p q a z (H.topState, 0) = 0 := by
  refine H.weightedChainOp_apply_zero_of_forall _ _ _ _ z fun r hr ht he => ?_
  exfalso
  obtain ⟨i, hi⟩ :=
    Finset.nonempty_iff_ne_empty.2 (H.rectContent_ne_empty_of_tgt_eq_topState r ht)
  have h1 : r.rect.chain (i, H.O i) = 1 := (Finset.mem_filter.1 hi).2
  have h2 : r.rect.chain (p, H.O p) = 0 := (congrArg Prod.fst hr).trans ha
  have h3 := congrFun he i
  rw [chainExponent, Function.update_of_ne (fun h => by rw [h, h2] at h1; omega), h1] at h3
  simp at h3

/-- The inclusion keeps the constant coefficients. -/
theorem stabEmbed_apply_zero {k : Type*} [CommRing k] (p : Fin (n + 1)) (c j : Fin n)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) (x : Equiv.Perm (Fin n)) :
    stabEmbed k p c j z (insertPoint c.succ j.succ x, 0) = z (x, 0) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb]
  | single g t =>
    obtain ⟨y, m⟩ := g
    rw [single_eq_smul_single_one, map_smul, stabEmbed_single, Finsupp.smul_apply,
      Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
    refine congrArg (t • ·) (if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      refine Prod.ext ?_ (funext fun i => ?_)
      · have := congrArg (removePoint c.succ j.succ) h1
        simpa using this
      · simpa using congrFun h2 (p.succAbove i)
    · cases h
      exact Prod.ext rfl (funext fun i => by
        induction i using Fin.succAboveCases p <;> simp)

/-- The projection keeps the constant coefficients. -/
theorem stabProj_apply_zero {k : Type*} [CommRing k] (p : Fin (n + 1)) (c j q : Fin n)
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) (x : Equiv.Perm (Fin n)) :
    stabProj k p c j q z (x, 0) = z (insertPoint c.succ j.succ x, 0) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb]
  | single g t =>
    obtain ⟨y, m⟩ := g
    rw [single_eq_smul_single_one, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    refine congrArg (t • ·) ?_
    by_cases hy : y c.succ = j.succ
    · rw [stabProj_single_of_eq _ _ _ _ _ hy, Finsupp.single_apply, Finsupp.single_apply]
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        refine Prod.ext ?_ (funext fun i => ?_)
        · simp only at h1
          rw [← h1, insertPoint_removePoint _ _ _ hy]
        · induction i using Fin.succAboveCases p with
          | x =>
            have := congrFun h2 q
            simp only [if_true, Pi.zero_apply] at this ⊢
            omega
          | p i =>
            have := congrFun h2 i
            simp only [Pi.zero_apply] at this ⊢
            split_ifs at this <;> omega
      · cases h
        refine Prod.ext (removePoint_insertPoint _ _ _) (funext fun i => ?_)
        simp
    · rw [stabProj_single_of_ne _ _ _ _ _ hy, Finsupp.zero_apply, Finsupp.single_apply,
        if_neg fun h => hy ?_]
      have h1 : y = insertPoint c.succ j.succ x := (Prod.ext_iff.1 h).1
      rw [h1, insertPoint_apply_self]

/-! ### The degrees of the inclusion and of the projection -/

/-- The degrees of a state with the point inserted. -/
theorem placementDegree_insertPoint (O X : Equiv.Perm (Fin n)) (c j : Fin n)
    {rO tX : Fin (n + 1)} (hr : rO = j.castSucc ∨ rO = j.succ)
    (ht : tX = j.castSucc ∨ tX = j.succ) (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) (e : ℕ) :
    placementDegree (insertPoint c.succ rO O) (insertPoint c.succ tX X)
        (insertPoint c.succ j.succ x, Fin.insertNth c.succ e m) =
      placementDegree O X (x, m) -
        ((if rO = j.succ then 1 else 0) + 2 * (e : ℤ),
          (if rO = j.succ then 1 else 0) - (if tX = j.succ then 1 else 0) + 2 * (e : ℤ)) := by
  have key : ∀ (f : Equiv.Perm (Fin n)) (t : Fin (n + 1)), t = j.castSucc ∨ t = j.succ →
      maslovSum (insertPoint c.succ t f) (insertPoint c.succ j.succ x) =
        maslovSum f x - (if t = j.succ then 1 else 0) := by
    intro f t ht'
    rw [maslovSum_insertPoint f (insertPoint c.succ t f) x c j c.succ t
      (if t = j.succ then j.castSucc else j.succ) (Or.inr rfl) ?_ (fun i => ?_)
      (insertPoint_apply_self _ _ _)]
    · simp [Fin.castSucc_lt_succ.ne']
    · rcases ht' with rfl | rfl
      · exact Or.inl ⟨rfl, if_neg Fin.castSucc_lt_succ.ne⟩
      · exact Or.inr ⟨rfl, if_pos rfl⟩
    · rw [insertPoint_apply_succAbove]
      rcases ht' with rfl | rfl
      · rw [if_neg Fin.castSucc_lt_succ.ne, succAbove_castSucc_eq_splitRow]
      · rw [if_pos rfl, succAbove_succ_eq_splitRow]
  have hs : ∑ i, (((Fin.insertNth c.succ e m : Fin (n + 1) → ℕ) i : ℕ) : ℤ) =
      e + ∑ i, (m i : ℤ) := by
    rw [Fin.sum_univ_succAbove _ c.succ]
    simp
  simp only [placementDegree, key O rO hr, key X tX ht, hs, Prod.mk_sub_mk]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-! ### The second pattern -/

/-- **The embedding.**  If the new `O` lies below and to the right of the lattice point, a linear
map commutes with the counts of all empty rectangles and with the variables, keeps the Maslov
grading, shifts twice the level by at most `1` or `0` as the new `X` of the placement lies above
the point or not, is undone by the projection at the point, and keeps the coefficient at the top
state. -/
theorem BlockTwo.exists_insertEmbed (hB : G'.BlockTwo c.succ c j)
    (hO : G'.O = insertPoint c.succ j.castSucc G.O) {X : Equiv.Perm (Fin n)} (hX : X c = j)
    {t : Fin (n + 1)} (ht : t = j.castSucc ∨ t = j.succ) :
    ∃ f : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
        ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ ZMod 2),
      (∀ z, G'.rectOp (ZMod 2) (fun _ => 1) ∅ (f z) = f (G.rectOp (ZMod 2) (fun _ => 1) ∅ z)) ∧
      (∀ i z, f (mulVar (ZMod 2) _ i z) =
        mulVar (ZMod 2) _ (c.succ.succAbove i) (f z)) ∧
      ShiftsPlacement (placementDegree G.O X) (placementDegree G'.O (insertPoint c.succ t X)) f
        0 (if t = j.succ then 1 else 0) ∧
      (∀ q z, stabProj (ZMod 2) c.succ c j q (f z) = z) ∧
      ∀ z, f z (G'.topState, 0) = z (G.topState, 0) := by
  obtain ⟨T, T', hS, hS₁, hS₂⟩ := exists_signAssignment_isSignRestriction_three n c.succ j.succ
  have hS' : IsSignFunction (ZMod 2) T'.sign := Or.inl (by decide)
  have hpc : c.succ.succAbove c = c.castSucc := Fin.succAbove_succ_self c
  have hu : ((c.castSucc : Fin (n + 1)) : ℕ) + 1 = (c.succ : Fin (n + 1)) := by simp
  have hg : ((j.castSucc : Fin (n + 1)) : ℕ) + 1 = (j.succ : Fin (n + 1)) := by simp
  have hp : ((c.succ : Fin (n + 1)) : ℕ) + 1 = (c.succ.succAbove c : ℕ) ∨
      ((c.succ.succAbove c : Fin (n + 1)) : ℕ) + 1 = (c.succ : Fin (n + 1)) :=
    Or.inr (by rw [hpc]; exact hu)
  have hr : (j.succ = j.castSucc ∧ j.castSucc = j.succ) ∨
      ((j.succ : Fin (n + 1)) = j.succ ∧ (j.castSucc : Fin (n + 1)) = j.castSucc) :=
    Or.inr ⟨rfl, rfl⟩
  have hO₁ : ∀ i, G'.O (c.succ.succAbove i) = splitRow j j.succ (G.O i) := fun i => by
    rw [hO, insertPoint_apply_succAbove, succAbove_castSucc_eq_splitRow]
  have hOp : G'.O c.succ = j.castSucc := by rw [hO, insertPoint_apply_self]
  have hq : G'.X (c.succ.succAbove c) = G'.O c.succ := by rw [hpc, hB.1, hOp]
  obtain ⟨M, hM⟩ := G'.exists_pow_comp_stabOp_eq_zero (k := ZMod 2) T'.sign
    (Fin.succAbove_ne c.succ c).symm hq
    (o := 0) (xp := 0) (xq := 1) (e := 1) (o' := 1) (xp' := 1) (xq' := 0) (e' := 0)
    (by decide) (by decide)
  -- the counts of the rectangles inside the block
  have hX₂ : ∀ u, (G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) 0 -
        G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 0, 0, 1) ∘ₗ
          G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (1, 0, 1, 0) ∘ₗ
            G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 1, 0, 0))
        (stabEmbed (ZMod 2) c.succ c j u) =
      stabEmbed (ZMod 2) c.succ c j (G.rectOp (ZMod 2) T.sign ∅ u) := by
    intro u
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      G.rectOp_empty_eq_add T.sign c j, LinearMap.add_apply, map_add, sub_eq_add_neg]
    unfold stabOp
    congr 1
    · refine weightedChainOp_stabEmbed_of_outside hr hp hO₁ hOp hS (fun r => ?_) u
      rw [show (0 : ℤ × ℤ × ℤ × ℤ) = (0, 0, 0, 0) from rfl]
      simp only [kindOf, Prod.mk.injEq, hOp, hB.2.1, hpc]
      tauto
    · rw [neg_eq_iff_eq_neg]
      refine weightedChainOp_three_stabEmbed' hr hp hO₁ hS₂ (fun r => ?_) (fun r => ?_)
        (fun r => ?_) u
      · rw [← r.chain_ne_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hOp, hB.2.1, hpc]
        tauto
      · rw [← r.chain_south_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hOp, hB.2.1, hpc]
        tauto
      · rw [← r.chain_nw_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hOp, hB.2.1, hpc]
        tauto
  have hb := hB.stabBlockTwo hS'
  replace hM : (G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (1, 1, 0, 0) *
      G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 0, 1, 1)) ^ M = 0 := hM
  refine ⟨G'.filteredStabEmbed (ZMod 2) T'.sign c.succ c j M, fun z => ?_,
    fun i z => filteredStabEmbed_mulVar c.succ c j i M z, ?_, fun q z => ?_, fun z => ?_⟩
  · have hX2 := mul_geom_sum_mul_eq
      (a := G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 0, 0, 1) *
        G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (1, 0, 1, 0))
      (b := G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 1, 0, 0)) hM fun i => by
        have := G'.stabOp_return_of_blockTwo (k := ZMod 2) (S := T'.sign) hB i
        rw [mul_assoc, mul_assoc]
        exact this
    have key := hb.differential_comp (s := stabEmbed (ZMod 2) c.succ c j)
      (d := G.rectOp (ZMod 2) T.sign ∅) hM
      (G'.rectOp_empty_eq_stabOp T'.sign c.succ (c.succ.succAbove c))
      (fun u => pointProj_of_mem_pointSubmodule _ _
        (stabEmbed_mem_pointSubmodule c.succ c j u))
      (fun u => by
        rw [hX2, ← hX₂ u]
        rfl) z
    rw [← G'.rectOp_zmod_two T'.sign, ← G.rectOp_zmod_two T.sign, filteredStabEmbed,
      LinearMap.comp_apply, LinearMap.comp_apply]
    exact key
  · -- the degrees
    have hσp : (insertPoint c.succ t X) c.succ = t := insertPoint_apply_self _ _ _
    have hσq : (insertPoint c.succ t X) (c.succ.succAbove c) = t.succAbove j := by
      rw [insertPoint_apply_succAbove, hX]
    have hop : ∀ a : ℤ × ℤ × ℤ × ℤ, (a.1 = 0 ∨ (a.1 = 1 ∧ (a.2.1 = 1 ∨ a.2.2.1 = 1))) →
        ShiftsPlacement (placementDegree G'.O (insertPoint c.succ t X))
          (placementDegree G'.O (insertPoint c.succ t X))
          (G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) a) (2 * a.1 - 1) 0 := by
      intro a ha
      refine ((G'.stabOp_shiftsPlacement T'.sign c.succ (c.succ.succAbove c) a _
        (Fin.succAbove_ne c.succ c).symm a.1) fun r hra => ?_).mono rfl (by simp)
      rw [hσp, hσq]
      have h01 := fun x => r.chain_eq_zero_or_eq_one x
      simp only [kindOf, hOp, hB.2.1] at hra
      subst hra
      rcases ht with rfl | rfl
      · have := h01 (c.succ.succAbove c, j.castSucc.succAbove j)
        omega
      · rw [Fin.succAbove_succ_self j]
        have h1 := h01 (c.succ, j.succ)
        have h2 := h01 (c.succ.succAbove c, j.castSucc)
        simp only at ha ⊢
        omega
    have hE : ShiftsPlacement (placementDegree G.O X)
        (placementDegree G'.O (insertPoint c.succ t X)) (stabEmbed (ZMod 2) c.succ c j) 0
        (if t = j.succ then 1 else 0) := by
      rintro ⟨x, m⟩
      rw [stabEmbed_single]
      refine Finsupp.single_mem_supported _ _ ?_
      rw [hO]
      have h := placementDegree_insertPoint G.O X c j (Or.inl rfl) ht x m 0
      simp only [if_neg (Fin.castSucc_lt_succ (i := j)).ne, Nat.cast_zero, mul_zero,
        add_zero] at h
      rw [Set.mem_ofPred_eq, h]
      simp
    have hK : ShiftsPlacement (placementDegree G'.O (insertPoint c.succ t X))
        (placementDegree G'.O (insertPoint c.succ t X))
        (G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (1, 1, 0, 0) ∘ₗ
          G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 0, 1, 1)) 0 0 :=
      ((hop (1, 1, 0, 0) (by simp)).comp (hop (0, 0, 1, 1) (Or.inl rfl))).mono (by norm_num)
        (le_of_eq (add_zero _))
    have hcor : ShiftsPlacement (placementDegree G'.O (insertPoint c.succ t X))
        (placementDegree G'.O (insertPoint c.succ t X))
        (G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (1, 0, 1, 0) ∘ₗ
          (∑ i ∈ Finset.range M,
            (G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (1, 1, 0, 0) ∘ₗ
              G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 0, 1, 1)) ^ i) ∘ₗ
          G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 1, 0, 0)) 0 0 :=
      ((hop (1, 0, 1, 0) (by simp)).comp ((ShiftsPlacement.sum _ _ fun i _ => hK.pow i).comp
        (hop (0, 1, 0, 0) (Or.inl rfl)))).mono (by norm_num) (by norm_num)
    exact (((ShiftsPlacement.one _).sub hcor).comp hE).mono (add_zero 0) (le_of_eq (add_zero _))
  · -- the projection
    rw [filteredStabEmbed, LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply,
      Module.End.mul_apply, Module.End.mul_apply, map_sub, stabProj_stabEmbed,
      stabProj_eq_zero_of_mem_pointComplement _ _ _ _ _
        (hB.stabOp_mem_pointComplement (k := ZMod 2) T'.sign (o := 1) (xp := 0) (xq := 1)
          (e := 0) (by decide) _), sub_zero]
  · -- the coefficient at the top state
    have htop : G'.topState = insertPoint c.succ j.succ G.topState := by
      refine Equiv.ext fun i => ?_
      show finRotate (n + 1) (G'.O i) = _
      rw [hO]
      induction i using Fin.succAboveCases c.succ with
      | x => rw [insertPoint_apply_self, insertPoint_apply_self, finRotate_castSucc_row]
      | p i =>
        rw [insertPoint_apply_succAbove, insertPoint_apply_succAbove,
          finRotate_succAbove_castSucc]
        rfl
    have hmem : ∀ w, G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (1, 0, 1, 0) w
        (G'.topState, 0) = 0 := fun w => by
      have h := hB.stabOp_mem_pointComplement (k := ZMod 2) T'.sign (o := 1) (xp := 0) (xq := 1)
        (e := 0) (by decide) w
      by_contra hne
      exact ((Finsupp.mem_supported _ _).1 h (Finsupp.mem_support_iff.2 hne))
        (by rw [htop, insertPoint_apply_self])
    rw [filteredStabEmbed, LinearMap.comp_apply, LinearMap.sub_apply, Finsupp.sub_apply,
      Module.End.one_apply, Module.End.mul_apply, Module.End.mul_apply, hmem, sub_zero, htop,
      stabEmbed_apply_zero]

/-! ### The first pattern -/

/-- The top state of `G'` if the new `O` lies above and to the right of the lattice point: the
top state of `G` with the point inserted, but with the point exchanged with that on the circle
of the column of the `O` of the row `j`. -/
theorem topState_eq_insertPoint_mul_swap (hO : G'.O = insertPoint c.succ j.succ G.O) :
    G'.topState = insertPoint c.succ j.succ G.topState *
      Equiv.swap (c.succ.succAbove (G.O.symm j)) c.succ := by
  refine Equiv.ext fun i => ?_
  show finRotate (n + 1) (G'.O i) = _
  rw [hO, Equiv.Perm.mul_apply]
  induction i using Fin.succAboveCases c.succ with
  | x =>
    rw [insertPoint_apply_self, Equiv.swap_apply_right, insertPoint_apply_succAbove,
      finRotate_succ_row]
    show _ = j.succ.succAbove (finRotate n (G.O (G.O.symm j)))
    rw [Equiv.apply_symm_apply]
  | p i =>
    rw [insertPoint_apply_succAbove]
    rcases eq_or_ne i (G.O.symm j) with rfl | hi
    · rw [Equiv.swap_apply_left, insertPoint_apply_self, Equiv.apply_symm_apply,
        Fin.succAbove_succ_self, finRotate_castSucc_row]
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_right_injective.ne hi)
        (Fin.succAbove_ne _ _), insertPoint_apply_succAbove, finRotate_succAbove_succ]
      · rfl
      · exact fun h => hi ((Equiv.eq_symm_apply G.O).2 h)

/-- The rectangles without `O` that end at the top state of `G` with the point inserted contain
the `X` of the new column alone among the four cells, but for one, which starts at the top state
of `G'` and does not contain it. -/
theorem kindOf_of_tgt_eq_insertPoint_topState (hB : G'.BlockOne c.succ c j)
    (hO : G'.O = insertPoint c.succ j.succ G.O) (r : EmptyRectB (n + 1))
    (ht : r.tgt = insertPoint c.succ j.succ G.topState)
    (h0 : ∀ i, r.rect.chain (i, G'.O i) = 0) :
    G'.kindOf c.succ (c.succ.succAbove c) r.rect.chain = (0, 1, 0, 0) ∨
      (r.src = G'.topState ∧ r.rect.left = c.succ.succAbove (G.O.symm j) ∧
        r.rect.right = c.succ ∧
        G'.kindOf c.succ (c.succ.succAbove c) r.rect.chain = (0, 0, 1, 0)) := by
  have hl := r.rect.left_ne_right
  have hb := r.rect.bottom_ne_top
  have hOp : G'.O c.succ = j.succ := by rw [hO, insertPoint_apply_self]
  have hXp : G'.X c.succ = j.castSucc := hB.2.1
  have hpc : c.succ.succAbove c = c.castSucc := Fin.succAbove_succ_self c
  rcases Fin.eq_self_or_eq_succAbove c.succ r.rect.left with hleft | ⟨i, hleft⟩
  · left
    have htop : r.rect.top = j.succ := by
      rw [← r.tgt_left, hleft, ht, insertPoint_apply_self]
    have ho := h0 c.succ
    rw [hOp] at ho
    simp only [kindOf, hOp, hXp, hpc, Prod.mk.injEq]
    rw [RectB.chain_eq_zero_iff] at ho
    rw [RectB.chain_eq_zero_iff, RectB.chain_eq_one_iff, RectB.chain_eq_zero_iff,
      RectB.chain_eq_zero_iff]
    simp only [hleft, htop, InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, ne_eq] at *
    omega
  · have htop : r.rect.top = j.succ.succAbove (finRotate n (G.O i)) := by
      rw [← r.tgt_left, hleft, ht, insertPoint_apply_succAbove]
      rfl
    have hOi : G'.O r.rect.left = j.succ.succAbove (G.O i) := by
      rw [hleft, hO, insertPoint_apply_succAbove]
    have hz := h0 r.rect.left
    rw [hOi, RectB.chain_eq_zero_iff] at hz
    by_cases hi : G.O i = j
    · right
      have hw : i = G.O.symm j := (Equiv.eq_symm_apply G.O).2 hi
      have htop' : r.rect.top = finRotate (n + 1) j.succ := by
        rw [htop, hi, finRotate_succ_row]
      have hv := coe_finRotate_eq (j.succ : Fin (n + 1))
      rw [← htop'] at hv
      have hbot : r.rect.bottom = j.succ := by
        rw [hi, Fin.succAbove_succ_self] at hz
        simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
          ne_eq] at *
        have := r.rect.bottom.isLt
        split_ifs at hv <;> omega
      have hright : r.rect.right = c.succ := by
        refine r.tgt.injective ?_
        rw [r.tgt_right, hbot, ht, insertPoint_apply_self]
      have hk : G'.kindOf c.succ (c.succ.succAbove c) r.rect.chain = (0, 0, 1, 0) := by
        simp only [kindOf, hOp, hXp, hpc, Prod.mk.injEq]
        rw [RectB.chain_eq_zero_iff, RectB.chain_eq_zero_iff, RectB.chain_eq_one_iff,
          RectB.chain_eq_zero_iff]
        simp only [hright, hbot, InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_succ, ne_eq] at *
        have := r.rect.left.isLt
        have := r.rect.top.isLt
        split_ifs at hv <;> omega
      refine ⟨?_, by rw [hleft, hw], hright, hk⟩
      rw [topState_eq_insertPoint_mul_swap hO, ← ht, r.tgt_eq, hleft, hright, hw]
      exact (Equiv.mul_swap_mul_self _ _ _).symm
    · exfalso
      have hv := coe_finRotate_eq (j.succ.succAbove (G.O i))
      rw [finRotate_succAbove_succ j _ hi, ← htop] at hv
      simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *
      have := r.rect.bottom.isLt
      split_ifs at hv <;> omega

/-- The constant coefficient of the boundary at the top state of `G` with the point inserted is
that of the count of the rectangles through the `X` of the new column alone plus that of the
chain at the top state of `G'`. -/
theorem rectOp_apply_insertPoint_topState (hB : G'.BlockOne c.succ c j)
    (hO : G'.O = insertPoint c.succ j.succ G.O) (S : EmptyRectB (n + 1) → ℤˣ)
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ ZMod 2) :
    G'.rectOp (ZMod 2) S ∅ z (insertPoint c.succ j.succ G.topState, 0) =
      G'.stabOp (ZMod 2) S c.succ (c.succ.succAbove c) (0, 1, 0, 0) z
          (insertPoint c.succ j.succ G.topState, 0) + z (G'.topState, 0) := by
  classical
  set s := insertPoint c.succ j.succ G.topState with hs
  set w := c.succ.succAbove (G.O.symm j) with hw
  have hwp : w ≠ c.succ := Fin.succAbove_ne _ _
  have htopw : G'.topState w = j.succ := by
    rw [topState_eq_insertPoint_mul_swap hO, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      insertPoint_apply_self]
  have htopp : G'.topState c.succ = finRotate (n + 1) j.succ := by
    show finRotate (n + 1) (G'.O c.succ) = _
    rw [hO, insertPoint_apply_self]
  have hv := coe_finRotate_eq (j.succ : Fin (n + 1))
  have hemp : EmptyAt G'.topState w c.succ := by
    intro i _
    rw [htopw, htopp]
    simp only [InOpenArc, Fin.lt_def, Fin.val_succ] at *
    have := (G'.topState i).isLt
    split_ifs at hv <;> omega
  set r₀ := EmptyRectB.ofCols G'.topState w c.succ hwp hemp with hr₀
  have hr₀t : r₀.tgt = s := by
    rw [hr₀]
    show G'.topState * Equiv.swap w c.succ = _
    rw [topState_eq_insertPoint_mul_swap hO, Equiv.mul_swap_mul_self]
  have hr₀0 : ∀ i, r₀.rect.chain (i, G'.O i) = 0 := by
    intro i
    rw [hr₀, EmptyRectB.chain_ofCols, htopw, htopp, if_neg]
    rintro ⟨h1, h2⟩
    rw [inArc_finRotate_iff (by have := j.isLt; omega)] at h2
    have h3 : i = c.succ := G'.O.injective (h2.trans (by rw [hO, insertPoint_apply_self]))
    subst h3
    simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at h1 hwp
    omega
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Finsupp.add_apply, ha, hb]
    abel
  | single g t =>
    obtain ⟨x, m⟩ := g
    rw [single_eq_smul_single_one, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, ← smul_add]
    refine congrArg (t • ·) ?_
    rw [stabOp_single, rectOp_empty_single, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    have hz : (Finsupp.single (x, m) (1 : ZMod 2) :
        (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ ZMod 2) (G'.topState, 0) =
        ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB (n + 1) => r.src = x),
          if r = r₀ ∧ m = 0 then 1 else 0 := by
      rw [Finsupp.single_apply]
      by_cases h : x = G'.topState ∧ m = 0
      · rw [if_pos (Prod.ext h.1 h.2), Finset.sum_eq_single r₀ (fun r _ hr => if_neg fun h' =>
          hr h'.1) (fun h' => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ r₀, by
            rw [h.1]
            rfl⟩) h'), if_pos ⟨rfl, h.2⟩]
      · rw [if_neg fun h' => h ⟨(Prod.ext_iff.1 h').1, (Prod.ext_iff.1 h').2⟩]
        refine (Finset.sum_eq_zero fun r hr => if_neg fun h' => h ⟨?_, h'.2⟩).symm
        rw [← (Finset.mem_filter.1 hr).2, h'.1]
        rfl
    rw [hz, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have h1 : ∀ u : ℤˣ, (((u : ℤˣ) : ℤ) : ZMod 2) = 1 := fun u => by
      rcases Int.units_eq_one_or u with h | h <;> simp [h]
    rw [one_mul, h1, Finsupp.single_apply]
    by_cases hA : (r.tgt, m + G'.chainExponent r.rect.chain) = (s, 0)
    · rw [if_pos hA]
      obtain ⟨hA1, hA2⟩ := Prod.ext_iff.1 hA
      have hm : m = 0 := funext fun i => by
        have := congrFun hA2 i
        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        omega
      have h0 : ∀ i, r.rect.chain (i, G'.O i) = 0 := fun i => by
        have := congrFun hA2 i
        simp only [hm, Pi.add_apply, Pi.zero_apply, zero_add, chainExponent] at this
        rcases r.rect.chain_eq_zero_or_eq_one (i, G'.O i) with h | h
        · exact h
        · rw [h] at this
          simp at this
      rcases kindOf_of_tgt_eq_insertPoint_topState hB hO r hA1 h0 with
        hk | ⟨hsrc, hleft, hright, hk⟩
      · have hne : r ≠ r₀ := by
          rintro rfl
          have h2 := congrArg (fun a => a.2.1) hk
          simp only [kindOf, hr₀, EmptyRectB.chain_ofCols] at h2
          split_ifs at h2 with h3
          · have h4 := h3.1
            simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at h4 hwp
            omega
          · exact absurd h2 (by decide)
        rw [if_pos hk, if_neg fun h => hne h.1, add_zero,
          Function.update_eq_self_iff.2 (h0 c.succ).symm, Finsupp.single_apply, if_pos hA]
      · have heq : r = r₀ := EmptyRectB.ext_cols hsrc hleft hright
        rw [if_neg (by rw [hk]; decide), if_pos ⟨heq, hm⟩, Finsupp.zero_apply, zero_add]
    · rw [if_neg hA]
      have hB₀ : ¬ (r = r₀ ∧ m = 0) := by
        rintro ⟨rfl, rfl⟩
        exact hA (Prod.ext hr₀t (funext fun i => by simp [chainExponent, hr₀0 i]))
      rw [if_neg hB₀, add_zero]
      split_ifs with hk
      · have h0 : r.rect.chain (c.succ, G'.O c.succ) = 0 := congrArg Prod.fst hk
        rw [Function.update_eq_self_iff.2 h0.symm, Finsupp.single_apply, if_neg hA]
      · rfl

/-- The composites of the counts with the total `(0, 1, 1, 1)` of multiplicities at the four
cells of a block. -/
theorem stabOp_rel_0111 {N : ℕ} (H : Diagram N) {k : Type*} [CommRing k] {S : EmptyRectB N → ℤˣ}
    (hS : IsSignFunction k S) {p q : Fin N} (hpq : p ≠ q) :
    H.stabOp k S p q (0, 1, 0, 0) * H.stabOp k S p q (0, 0, 1, 1) +
      H.stabOp k S p q (0, 0, 1, 1) * H.stabOp k S p q (0, 1, 0, 0) +
      H.stabOp k S p q (0, 0, 1, 0) * H.stabOp k S p q (0, 1, 0, 1) +
      H.stabOp k S p q (0, 1, 0, 1) * H.stabOp k S p q (0, 0, 1, 0) = 0 := by
  refine Eq.trans ?_ ((H.stabOp_comp_sum' hS hpq (0, 1, 1, 1)).trans ?_)
  · simp (disch := decide) only [Prod.mk_sub_mk, sub_zero, sub_self, zero_sub, Int.reduceNeg,
      Prod.zero_eq_mk,
      stabOp_eq_zero, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, zero_add,
      Module.End.mul_eq_comp]
    abel
  · exact H.stabConst_eq_zero p q (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The filtered projection keeps the coefficient at the top state of a chain whose boundary has
no constant coefficient. -/
theorem filteredStabProj_apply_topState (hB : G'.BlockOne c.succ c j)
    (hO : G'.O = insertPoint c.succ j.succ G.O) {S : EmptyRectB (n + 1) → ℤˣ}
    (hS : IsSignFunction (ZMod 2) S) (M : ℕ) (hM : M ≠ 0)
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ ZMod 2)
    (hz : ∀ y, G'.rectOp (ZMod 2) S ∅ z (y, 0) = 0) :
    G'.filteredStabProj (ZMod 2) S c.succ c j (G.O.symm j) M z (G.topState, 0) =
      z (G'.topState, 0) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM
  set K := G'.stabOp (ZMod 2) S c.succ (c.succ.succAbove c) (0, 0, 1, 1) *
    G'.stabOp (ZMod 2) S c.succ (c.succ.succAbove c) (1, 1, 0, 0) with hKdef
  have hzero : ∀ u, G'.stabOp (ZMod 2) S c.succ (c.succ.succAbove c) (0, 1, 0, 0) (K u)
      (insertPoint c.succ j.succ G.topState, 0) = 0 := by
    intro u
    have hIn : ∀ (a : ℤ × ℤ × ℤ × ℤ) v, a = (0, 0, 1, 1) ∨ a = (0, 1, 0, 1) →
        G'.stabOp (ZMod 2) S c.succ (c.succ.succAbove c) a v
          (insertPoint c.succ j.succ G.topState, 0) = 0 := by
      intro a v ha
      by_contra hne
      have hmem : G'.stabOp (ZMod 2) S c.succ (c.succ.succAbove c) a v ∈
          pointComplement (ZMod 2) c.succ j.succ := by
        rcases ha with rfl | rfl <;> exact hB.stabOp_mem_pointComplement S (by decide) v
      exact ((Finsupp.mem_supported _ _).1 hmem (Finsupp.mem_support_iff.2 hne))
        (insertPoint_apply_self _ _ _)
    have hXq : ∀ v, v (G'.topState, 0) = 0 →
        G'.stabOp (ZMod 2) S c.succ (c.succ.succAbove c) (0, 0, 1, 0) v
          (insertPoint c.succ j.succ G.topState, 0) = 0 := by
      intro v hv
      refine G'.weightedChainOp_apply_zero_of_forall _ _ _ _ v fun r hk ht' he => ?_
      have hu' : Function.update r.rect.chain (c.succ, G'.O c.succ) 0 = r.rect.chain :=
        Function.update_eq_self_iff.2 (congrArg Prod.fst hk).symm
      have h0 : ∀ i, r.rect.chain (i, G'.O i) = 0 := fun i => by
        have := congrFun he i
        rw [hu'] at this
        simp only [chainExponent, Pi.zero_apply] at this
        rcases r.rect.chain_eq_zero_or_eq_one (i, G'.O i) with h | h
        · exact h
        · rw [h] at this
          simp at this
      rcases kindOf_of_tgt_eq_insertPoint_topState hB hO r ht' h0 with h | ⟨h, -⟩
      · exact absurd (h.symm.trans hk) (by decide)
      · rw [h, hv]
    have h := congrArg (fun A : Module.End (ZMod 2) _ =>
      A (G'.stabOp (ZMod 2) S c.succ (c.succ.succAbove c) (1, 1, 0, 0) u)
        (insertPoint c.succ j.succ G.topState, 0))
      (G'.stabOp_rel_0111 hS (Fin.succAbove_ne c.succ c).symm)
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply,
      Finsupp.zero_apply, Finsupp.add_apply, hIn _ _ (Or.inl rfl), hIn _ _ (Or.inr rfl),
      hXq _ (G'.stabOp_apply_topState S _ _ (a := (0, 1, 0, 1)) rfl _), add_zero] at h
    rw [hKdef, Module.End.mul_apply]
    exact h
  have hPz := rectOp_apply_insertPoint_topState hB hO S z
  rw [hz] at hPz
  rw [filteredStabProj, LinearMap.comp_apply, stabProj_apply_zero, Module.End.mul_apply,
    ← hKdef, Finset.sum_range_succ', LinearMap.add_apply, pow_zero, Module.End.one_apply,
    map_add, Finsupp.add_apply, LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_zero fun i _ => ?_, zero_add]
  · rw [← sub_eq_zero, ZModModule.sub_eq_add]
    exact hPz.symm
  · rw [pow_succ', Module.End.mul_apply]
    exact hzero _

/-- **The projection.**  If the new `O` lies above and to the right of the lattice point, a
linear map commutes with the counts of all empty rectangles, carries the variables to the
variables, that of the new column to that of the column of the `O` of the row `j`, keeps the
Maslov grading, shifts twice the level by at most `-1` or `0` as the new `X` of the placement lies
below the point or not, and keeps the coefficient at the top state of a chain whose boundary has
no constant coefficient. -/
theorem BlockOne.exists_insertProj (hB : G'.BlockOne c.succ c j)
    (hO : G'.O = insertPoint c.succ j.succ G.O) {X : Equiv.Perm (Fin n)} (hX : X c = j)
    {t : Fin (n + 1)} (ht : t = j.castSucc ∨ t = j.succ) :
    ∃ f : ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
        ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2),
      (∀ z, G.rectOp (ZMod 2) (fun _ => 1) ∅ (f z) = f (G'.rectOp (ZMod 2) (fun _ => 1) ∅ z)) ∧
      (∀ i z, f (mulVar (ZMod 2) _ (c.succ.succAbove i) z) = mulVar (ZMod 2) _ i (f z)) ∧
      (∀ z, f (mulVar (ZMod 2) _ c.succ z) = mulVar (ZMod 2) _ (G.O.symm j) (f z)) ∧
      ShiftsPlacement (placementDegree G'.O (insertPoint c.succ t X)) (placementDegree G.O X) f
        0 (if t = j.succ then 0 else -1) ∧
      ∀ z, (∀ y, G'.rectOp (ZMod 2) (fun _ => 1) ∅ z (y, 0) = 0) →
        f z (G.topState, 0) = z (G'.topState, 0) := by
  obtain ⟨T, T', hS, hS₁, hS₂⟩ := exists_signAssignment_isSignRestriction_three n c.succ j.succ
  have hS' : IsSignFunction (ZMod 2) T'.sign := Or.inl (by decide)
  have hpc : c.succ.succAbove c = c.castSucc := Fin.succAbove_succ_self c
  have hu : ((c.castSucc : Fin (n + 1)) : ℕ) + 1 = (c.succ : Fin (n + 1)) := by simp
  have hg : ((j.castSucc : Fin (n + 1)) : ℕ) + 1 = (j.succ : Fin (n + 1)) := by simp
  have hp : ((c.succ : Fin (n + 1)) : ℕ) + 1 = (c.succ.succAbove c : ℕ) ∨
      ((c.succ.succAbove c : Fin (n + 1)) : ℕ) + 1 = (c.succ : Fin (n + 1)) :=
    Or.inr (by rw [hpc]; exact hu)
  have hr : (j.castSucc = j.castSucc ∧ j.succ = j.succ) ∨
      ((j.castSucc : Fin (n + 1)) = j.succ ∧ (j.succ : Fin (n + 1)) = j.castSucc) :=
    Or.inl ⟨rfl, rfl⟩
  have hO₁ : ∀ i, G'.O (c.succ.succAbove i) = splitRow j j.castSucc (G.O i) := fun i => by
    rw [hO, insertPoint_apply_succAbove, succAbove_succ_eq_splitRow]
  have hOp : G'.O c.succ = j.succ := by rw [hO, insertPoint_apply_self]
  have hq : G'.X (c.succ.succAbove c) = G'.O c.succ := by rw [hpc, hB.1, hOp]
  have hw : G'.O.symm (G'.X c.succ) = c.succ.succAbove (G.O.symm j) := by
    rw [Equiv.symm_apply_eq, hB.2.1, hO, insertPoint_apply_succAbove, Equiv.apply_symm_apply,
      Fin.succAbove_succ_self]
  obtain ⟨M, hM⟩ := G'.exists_pow_comp_stabOp_eq_zero (k := ZMod 2) T'.sign
    (Fin.succAbove_ne c.succ c).symm hq
    (o := 1) (xp := 1) (xq := 0) (e := 0) (o' := 0) (xp' := 0) (xq' := 1) (e' := 1)
    (by decide) (by decide)
  have hX₁ : ∀ u, (G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) 0 -
        G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 1, 0, 0) ∘ₗ
          G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (1, 0, 1, 0) ∘ₗ
            G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 0, 0, 1))
        (stabEmbed (ZMod 2) c.succ c j u) =
      stabEmbed (ZMod 2) c.succ c j (G.rectOp (ZMod 2) T.sign ∅ u) := by
    intro u
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      G.rectOp_empty_eq_add T.sign c j, LinearMap.add_apply, map_add, sub_eq_add_neg]
    unfold stabOp
    congr 1
    · refine weightedChainOp_stabEmbed_of_outside hr hp hO₁ hOp hS (fun r => ?_) u
      rw [show (0 : ℤ × ℤ × ℤ × ℤ) = (0, 0, 0, 0) from rfl]
      simp only [kindOf, Prod.mk.injEq, hOp, hB.2.1, hpc]
      tauto
    · rw [neg_eq_iff_eq_neg]
      refine weightedChainOp_three_stabEmbed hr hp hO₁ hS₁ (fun r => ?_) (fun r => ?_)
        (fun r => ?_) u
      · rw [← r.chain_sw_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hOp, hB.2.1, hpc]
        tauto
      · rw [← r.chain_north_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hOp, hB.2.1, hpc]
        tauto
      · rw [← r.chain_se_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hOp, hB.2.1, hpc]
        tauto
  have hb := hB.stabBlockOne hS'
  set K := G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 0, 1, 1) *
    G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (1, 1, 0, 0) with hKdef
  replace hM : K ^ (M + 1) = 0 := by
    rw [pow_succ, show K ^ M = 0 from hM, zero_mul]
  refine ⟨G'.filteredStabProj (ZMod 2) T'.sign c.succ c j (G.O.symm j) (M + 1), fun z => ?_,
    fun i z => filteredStabProj_mulVar c.succ c j _ i _ z, fun z => ?_, ?_, fun z hz => ?_⟩
  · have key := hb.comp_differential (E := stabProj (ZMod 2) c.succ c j (G.O.symm j))
      (d := G.rectOp (ZMod 2) T.sign ∅) hM
      (G'.rectOp_empty_eq_stabOp T'.sign c.succ (c.succ.succAbove c))
      (fun w => by rw [hw, stabProj_mulVar_new, stabProj_mulVar_succAbove])
      (fun v hv => by
        have hX2 := mul_geom_sum_mul_eq
          (a := G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 1, 0, 0) *
            G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (1, 0, 1, 0))
          (b := G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 0, 0, 1)) hM fun i => by
            have := G'.stabOp_return_of_blockOne (k := ZMod 2) (S := T'.sign) hB i
            rw [mul_assoc, mul_assoc]
            exact this
        rw [hX2]
        have hvI : v ∈ pointSubmodule (ZMod 2) c.succ j.succ := hv ▸ pointProj_mem c.succ j.succ v
        set E := G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) 0 -
          G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 1, 0, 0) ∘ₗ
            G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (1, 0, 1, 0) ∘ₗ
              G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 0, 0, 1) with hE
        have hEV : ∀ l u, E (mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) l u) =
            mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) l (E u) := fun l u => by
          simp only [hE, LinearMap.sub_apply, LinearMap.comp_apply, stabOp_mulVar_apply, map_sub]
        obtain ⟨u, -, hu'⟩ := exists_eq_mulVar_sub_of_stabProj_eq_zero c.succ c j (G.O.symm j)
          (v - stabEmbed (ZMod 2) c.succ c j (stabProj (ZMod 2) c.succ c j (G.O.symm j) v))
          (Submodule.sub_mem _ hvI (stabEmbed_mem_pointSubmodule c.succ c j _))
          (by rw [map_sub, stabProj_stabEmbed, sub_self])
        symm
        calc stabProj (ZMod 2) c.succ c j (G.O.symm j) (E v)
            = stabProj (ZMod 2) c.succ c j (G.O.symm j)
                (E (stabEmbed (ZMod 2) c.succ c j (stabProj (ZMod 2) c.succ c j (G.O.symm j) v) +
                  (mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1))) c.succ u -
                    mulVar (ZMod 2) (Equiv.Perm (Fin (n + 1)))
                      (c.succ.succAbove (G.O.symm j)) u))) := by
              rw [← hu', add_sub_cancel]
          _ = G.rectOp (ZMod 2) T.sign ∅ (stabProj (ZMod 2) c.succ c j (G.O.symm j) v) := by
              rw [map_add, map_sub, hX₁, hEV, hEV, map_add, map_sub, stabProj_stabEmbed,
                stabProj_mulVar_new, stabProj_mulVar_succAbove, sub_self, add_zero]) z
    rw [← G'.rectOp_zmod_two T'.sign, ← G.rectOp_zmod_two T.sign]
    refine Eq.trans ?_ key.symm
    rw [ZModModule.neg_eq_self]
    rfl
  · have h1 := geom_sum_mulVar_apply (K := K) (l := c.succ) (fun u => by
      rw [hKdef, Module.End.mul_apply, Module.End.mul_apply, stabOp_mulVar_apply,
        stabOp_mulVar_apply]) (M + 1) z
    rw [filteredStabProj, LinearMap.comp_apply, LinearMap.comp_apply, Module.End.mul_apply,
      Module.End.mul_apply, h1, stabOp_mulVar_apply, stabProj_mulVar_new]
  · -- the degrees
    have hσp : (insertPoint c.succ t X) c.succ = t := insertPoint_apply_self _ _ _
    have hσq : (insertPoint c.succ t X) (c.succ.succAbove c) = t.succAbove j := by
      rw [insertPoint_apply_succAbove, hX]
    have hop : ∀ (a : ℤ × ℤ × ℤ × ℤ) (v : ℤ),
        (v = 0 ∨ (v = 1 ∧ ((t = j.succ ∧ (a.1 = 1 ∨ a.2.2.2 = 1)) ∨
          (t = j.castSucc ∧ (a.2.1 = 1 ∨ a.2.2.1 = 1))))) →
        ShiftsPlacement (placementDegree G'.O (insertPoint c.succ t X))
          (placementDegree G'.O (insertPoint c.succ t X))
          (G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) a) (2 * a.1 - 1)
          (2 * a.1 - 2 * v) := by
      intro a v hv
      refine (G'.stabOp_shiftsPlacement T'.sign c.succ (c.succ.succAbove c) a _
        (Fin.succAbove_ne c.succ c).symm v) fun r hra => ?_
      rw [hσp, hσq]
      have h01 := fun x => r.chain_eq_zero_or_eq_one x
      have e1 := h01 (c.succ, t)
      have e2 := h01 (c.succ.succAbove c, t.succAbove j)
      simp only [kindOf, hOp, hB.2.1] at hra
      subst hra
      rcases hv with rfl | ⟨rfl, ⟨rfl, hv⟩ | ⟨rfl, hv⟩⟩
      · omega
      · rw [Fin.succAbove_succ_self j] at e2 ⊢
        simp only at hv
        omega
      · rw [Fin.succAbove_castSucc_self j] at e2 ⊢
        simp only at hv
        omega
    have hE : ShiftsPlacement (placementDegree G'.O (insertPoint c.succ t X))
        (placementDegree G.O X) (stabProj (ZMod 2) c.succ c j (G.O.symm j)) 1
        (if t = j.succ then 0 else 1) := by
      rintro ⟨x', m'⟩
      by_cases hx : x' c.succ = j.succ
      · rw [stabProj_single_of_eq _ _ _ _ _ hx]
        refine Finsupp.single_mem_supported _ _ ?_
        obtain ⟨x, rfl⟩ : ∃ x, x' = insertPoint c.succ j.succ x :=
          ⟨_, (insertPoint_removePoint _ _ _ hx).symm⟩
        obtain ⟨e, m, rfl⟩ : ∃ e m, m' = (Fin.insertNth c.succ e m : Fin (n + 1) → ℕ) :=
          ⟨_, _, (Fin.insertNth_self_removeNth c.succ m').symm⟩
        rw [hO]
        have h := placementDegree_insertPoint G.O X c j (Or.inr rfl) ht x m e
        simp only [if_true] at h
        rw [Set.mem_ofPred_eq, h, removePoint_insertPoint]
        have hs : ∑ i, (((m i + if i = G.O.symm j then e else 0 : ℕ)) : ℤ) =
            (∑ i, (m i : ℤ)) + e := by
          simp [Finset.sum_add_distrib]
        simp only [placementDegree, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, hs,
          Prod.mk_sub_mk]
        refine ⟨by ring, ?_⟩
        split_ifs <;> linarith
      · rw [stabProj_single_of_ne _ _ _ _ _ hx]
        exact zero_mem _
    have hK : ShiftsPlacement (placementDegree G'.O (insertPoint c.succ t X))
        (placementDegree G'.O (insertPoint c.succ t X)) K 0 0 := by
      rcases ht with rfl | rfl
      · exact ((hop (0, 0, 1, 1) 0 (Or.inl rfl)).comp
          (hop (1, 1, 0, 0) 1 (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩))).mono (by norm_num)
          (by norm_num)
      · exact ((hop (0, 0, 1, 1) 0 (Or.inl rfl)).comp
          (hop (1, 1, 0, 0) 1 (Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩))).mono (by norm_num)
          (by norm_num)
    have hall : ShiftsPlacement (placementDegree G'.O (insertPoint c.succ t X))
        (placementDegree G.O X)
        (stabProj (ZMod 2) c.succ c j (G.O.symm j) ∘ₗ
          (G'.stabOp (ZMod 2) T'.sign c.succ (c.succ.succAbove c) (0, 1, 0, 0) ∘ₗ
            ∑ i ∈ Finset.range (M + 1), K ^ i)) 0 (if t = j.succ then 0 else -1) := by
      rcases ht with rfl | rfl
      · refine (hE.comp ((hop (0, 1, 0, 0) 1 (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩)).comp
          (ShiftsPlacement.sum _ _ fun i _ => hK.pow i))).mono (by norm_num) ?_
        rw [if_neg Fin.castSucc_lt_succ.ne, if_neg Fin.castSucc_lt_succ.ne]
        norm_num
      · refine (hE.comp ((hop (0, 1, 0, 0) 0 (Or.inl rfl)).comp
          (ShiftsPlacement.sum _ _ fun i _ => hK.pow i))).mono (by norm_num) ?_
        simp
    exact hall
  · rw [← G'.rectOp_zmod_two T'.sign] at hz
    exact filteredStabProj_apply_topState hB hO hS' (M + 1) (Nat.succ_ne_zero M) z
      fun y => hz y

/-! ### Blocks -/

/-- A new column whose `O` lies below and to the right of a point next to the square of an `X`
is the block of a stabilization of the second pattern. -/
theorem exists_blockTwo (G : Diagram n) (c : Fin n) :
    ∃ G' : Diagram (n + 1), G'.O = insertPoint c.succ (G.X c).castSucc G.O ∧
      G'.BlockTwo c.succ c (G.X c) := by
  refine ⟨⟨insertPoint c.succ (G.X c).castSucc G.O, insertPoint c.succ (G.X c).succ G.X,
    fun i => ?_⟩, rfl, ?_, insertPoint_apply_self _ _ _,
    Or.inr ⟨rfl, insertPoint_apply_self _ _ _⟩⟩
  · induction i using Fin.succAboveCases c.succ with
    | x =>
      rw [insertPoint_apply_self, insertPoint_apply_self]
      exact Fin.castSucc_lt_succ.ne
    | p i =>
      rw [insertPoint_apply_succAbove, insertPoint_apply_succAbove]
      have hne := G.O_ne_X i
      unfold Fin.succAbove
      simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, ne_eq] at *
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  · show insertPoint c.succ (G.X c).succ G.X c.castSucc = _
    conv_lhs => rw [← Fin.succAbove_succ_self c]
    rw [insertPoint_apply_succAbove, Fin.succAbove_succ_self]

/-- A new column whose `O` lies above and to the right of a point next to the square of an `X`
is the block of a stabilization of the first pattern. -/
theorem exists_blockOne (G : Diagram n) (c : Fin n) :
    ∃ G' : Diagram (n + 1), G'.O = insertPoint c.succ (G.X c).succ G.O ∧
      G'.BlockOne c.succ c (G.X c) := by
  refine ⟨⟨insertPoint c.succ (G.X c).succ G.O, insertPoint c.succ (G.X c).castSucc G.X,
    fun i => ?_⟩, rfl, ?_, insertPoint_apply_self _ _ _,
    Or.inl ⟨rfl, insertPoint_apply_self _ _ _⟩⟩
  · induction i using Fin.succAboveCases c.succ with
    | x =>
      rw [insertPoint_apply_self, insertPoint_apply_self]
      exact Fin.castSucc_lt_succ.ne'
    | p i =>
      rw [insertPoint_apply_succAbove, insertPoint_apply_succAbove]
      have hne := G.O_ne_X i
      unfold Fin.succAbove
      simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, ne_eq] at *
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  · show insertPoint c.succ (G.X c).castSucc G.X c.castSucc = _
    conv_lhs => rw [← Fin.succAbove_succ_self c]
    rw [insertPoint_apply_succAbove, Fin.succAbove_castSucc_self]

end Diagram

end Grid
