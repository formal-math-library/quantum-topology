/-
The class of Maslov grading zero of the grid complex and the functional that detects it.
-/
import Canon.Lemmas.Grid.Concordance.ClusterFamily
import Canon.Lemmas.Grid.ConstantTerms
import Canon.Lemmas.Grid.FilteredGraded
import Canon.Lemmas.Grid.ShiftedUnknot

/-!
# The top class of the grid complex

The differential of `C⁻(G)` and the Maslov grading do not see the `X`s, so the homology of the
grid complex with all filtrations forgotten is that of the unknot: nothing in the positive
gradings and one class in the grading zero.  The coefficient at the state of the upper left
corners of the `O`s, into which no rectangle without `O` enters, tells this class from zero.

## Main results

* `Grid.Diagram.maslov_topState`: that state has Maslov grading zero.
* `Grid.Diagram.sub_mem_range_differential`: two cycles of a grading that do not bound differ by
  a boundary, and the grading is even.
* `Grid.Diagram.mem_range_differential_of_X_pow_smul`: the homology has no torsion.
* `Grid.Diagram.exists_differential_eq`: a cycle of non-negative grading with coefficient zero
  bounds.
* `Grid.Diagram.exists_cycle_topCoeff_eq_one`: some cycle of grading zero has coefficient one.
* `Grid.Diagram.exists_cycle_of_family`: a member of grading zero of a family of chains with the
  differential of a cluster family is a cycle up to multiples of the variables.
-/

open Finset MvPolynomial

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The functional at the top state, spelt out. -/
theorem topCoeff_apply (G : Diagram n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G.topCoeff c = MvPolynomial.constantCoeff (c G.topState) :=
  rfl

/-- Every rectangle into the top state contains the `O` of its left column. -/
theorem rectContent_ne_empty_of_tgt_eq_topState (G : Diagram n) (r : EmptyRectB n)
    (h : r.tgt = G.topState) : G.rectContent r.rect ≠ ∅ := by
  have ht : finRotate n (G.O r.rect.left) = r.rect.top := by
    rw [← r.tgt_left, h]
    rfl
  refine Finset.ne_empty_of_mem (a := r.rect.left) ?_
  rw [rectContent, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold RectB.chain
  dsimp only
  rw [if_pos]
  refine ⟨?_, ?_⟩
  · have := r.rect.left_ne_right
    unfold InArc
    omega
  · have h1 := r.rect.bottom_ne_top
    revert ht h1
    cases n with
    | zero => exact r.rect.left.elim0
    | succ m =>
      intro ht h1
      rw [finRotate_apply, Fin.ext_iff, Fin.val_add_one] at ht
      unfold InArc
      simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_last, ne_eq] at ht h1 ⊢
      split_ifs at ht <;> omega

/-- The functional at the top state kills boundaries. -/
theorem topCoeff_differential (G : Diagram n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G.topCoeff (G.differential (ZMod 2) (fun _ => 1) c) = 0 := by
  rw [topCoeff_apply, constantCoeff_eq, ← coeffMap_apply, coeffMap_zero_differential]
  induction coeffMap n 0 c using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply]
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, add_zero]
  | single x a =>
    rcases zmod_two_eq_zero_or_one a with rfl | rfl
    · rw [Finsupp.single_zero, map_zero, Finsupp.zero_apply]
    · rw [rectCount_single, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with h
      · rw [Finsupp.single_eq_of_ne]
        exact fun he => G.rectContent_ne_empty_of_tgt_eq_topState r he.symm h
      · rfl

/-- The functional at the top state kills the multiples of the variables. -/
theorem topCoeff_X_smul (G : Diagram n) (i : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G.topCoeff ((MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • c) = 0 := by
  rw [topCoeff_apply, Finsupp.smul_apply, smul_eq_mul, map_mul, constantCoeff_X, zero_mul]

/-- The numbers of pairs in increasing position that enter the gradings of the top state. -/
theorem pairCount_topState {m : ℕ} (G : Diagram (m + 1)) :
    (pairCount (statePointsB G.topState) (statePointsB G.topState) : ℤ) =
        pairCount (markPoints G.O univ) (markPoints G.O univ) +
          (m - 2 * (G.O.symm (Fin.last m) : ℕ)) ∧
      (pairCount (statePointsB G.topState) (markPoints G.O univ) : ℤ) =
        pairCount (markPoints G.O univ) (markPoints G.O univ) +
          (m + 1 - (G.O.symm (Fin.last m) : ℕ)) := by
  set w := G.O.symm (Fin.last m) with hw
  have hOw : G.O w = Fin.last m := G.O.apply_symm_apply _
  have hv : ∀ i, (G.topState i : ℕ) = if i = w then 0 else (G.O i : ℕ) + 1 := by
    intro i
    have h : G.topState i = G.O i + 1 := by
      rw [topState, Equiv.trans_apply, finRotate_apply]
    rw [h, Fin.val_add_one]
    refine if_congr ?_ rfl rfl
    rw [← hOw]
    exact G.O.injective.eq_iff
  have hmax : ∀ i, i ≠ w → (G.O i : ℕ) < m := by
    intro i hi
    have h1 : G.O i ≠ Fin.last m := fun h => hi (G.O.injective (h.trans hOw.symm))
    have h2 := (G.O i).isLt
    rw [ne_eq, Fin.ext_iff, Fin.val_last] at h1
    omega
  have hwv : (G.O w : ℕ) = m := by rw [hOw, Fin.val_last]
  have hI : (pairCount (markPoints G.O univ) (markPoints G.O univ) : ℤ) =
      ∑ i, ∑ j, if i < j ∧ G.O i < G.O j then 1 else 0 := by
    rw [pairCount_markPoints_markPoints]
  have hlt : (#{i : Fin (m + 1) | i < w} : ℤ) = (w : ℕ) := by
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have hgt : (#{j : Fin (m + 1) | w < j} : ℤ) = m - (w : ℕ) := by
    rw [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
    omega
  have hge : (#{j : Fin (m + 1) | w ≤ j} : ℤ) = m + 1 - (w : ℕ) := by
    rw [Finset.filter_le_eq_Ici, Fin.card_Ici]
    omega
  constructor
  · have h : ∀ i j, ((if i < j ∧ G.topState i < G.topState j then 1 else 0 : ℤ)) =
        (if i < j ∧ G.O i < G.O j then 1 else 0) - (if j = w then if i < w then 1 else 0 else 0) +
          if i = w then if w < j then 1 else 0 else 0 := by
      intro i j
      have hi := hv i
      have hj := hv j
      by_cases hiw : i = w
      · subst hiw
        by_cases hjw : j = w <;> simp [hjw, ← Fin.val_fin_lt, hi, hj, hwv]
        omega
      · have := hmax i hiw
        by_cases hjw : j = w
        · subst hjw
          simp [hiw, ← Fin.val_fin_lt, hi, hj, hwv, this]
        · simp [hiw, hjw, ← Fin.val_fin_lt, hi, hj]
    rw [pairCount_statePoints_statePoints, hI]
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Finset.natCast_card_filter, ← Finset.natCast_card_filter, hlt, hgt]
    ring
  · have h : ∀ i j, ((if i ≤ j ∧ G.topState i ≤ G.O j then 1 else 0 : ℤ)) =
        (if i < j ∧ G.O i < G.O j then 1 else 0) + if i = w then if w ≤ j then 1 else 0 else 0 := by
      intro i j
      have hi := hv i
      by_cases hiw : i = w
      · subst hiw
        simp [← Fin.val_fin_lt, ← Fin.val_fin_le, hi, hwv]
        try intro
        have := (G.O j).isLt
        omega
      · have := hmax i hiw
        rcases eq_or_ne i j with rfl | hij
        · simp [hiw, ← Fin.val_fin_le, hi]
        · have hne : (G.O i : ℕ) ≠ G.O j := fun h => hij (G.O.injective (Fin.ext h))
          have hne' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
          simp [hiw, ← Fin.val_fin_lt, ← Fin.val_fin_le, hi]
          try (split_ifs <;> omega)
    rw [pairCount_statePoints_markPoints, hI]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Finset.natCast_card_filter, hge]

/-- **The Maslov grading of the top state is zero.** -/
theorem maslov_topState {m : ℕ} (G : Diagram (m + 1)) : G.maslov G.topState = 0 := by
  obtain ⟨h1, h2⟩ := G.pairCount_topState
  have h3 := pairCount_markPoints_univ_statePoints G.topState G.O
  unfold maslov symPairCount
  push_cast at h3 ⊢
  linarith

/-- A chain has the Maslov grading `e` if every monomial in it has. -/
theorem mem_maslovPiece_iff (G : Diagram n) {e : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} :
    c ∈ G.maslovPiece (ZMod 2) e ↔
      ∀ x, ∀ a ∈ (c x).support, G.maslov x - 2 * ∑ i, (a i : ℤ) = e := by
  constructor
  · intro hc
    unfold maslovPiece at hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨x, m, hm, rfl⟩ := hc
      intro y a ha
      rw [Finsupp.single_apply] at ha
      split_ifs at ha with hxy
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha), ← hxy]
        exact hm
      · simp at ha
    | zero => simp
    | add u v _ _ hu hv =>
      intro x a ha
      rw [Finsupp.add_apply] at ha
      rcases Finset.mem_union.1 (support_add ha) with h | h
      · exact hu x a h
      · exact hv x a h
    | smul q u _ hu =>
      intro x a ha
      rw [Finsupp.smul_apply] at ha
      exact hu x a (support_smul ha)
  · intro h
    rw [← Finsupp.sum_single c]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← support_sum_monomial_coeff (c x), ← Finsupp.singleAddHom_apply, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [Finsupp.singleAddHom_apply, show monomial a (coeff a (c x)) =
      coeff a (c x) • monomial a 1 by rw [smul_monomial, smul_eq_mul, mul_one],
      ← Finsupp.smul_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, a, h x a ha, rfl⟩)

/-- A chain lies in a level of the total Alexander function if every monomial in it does. -/
theorem mem_totalLevel_iff (G : Diagram n) {K : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} :
    c ∈ G.totalLevel K ↔
      ∀ x, ∀ a ∈ (c x).support, G.totalAlexander x - ∑ i, (a i : ℤ) ≤ K := by
  constructor
  · intro hc
    unfold totalLevel at hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨x, m, hm, rfl⟩ := hc
      intro y a ha
      rw [Finsupp.single_apply] at ha
      split_ifs at ha with hxy
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha), ← hxy]
        exact hm
      · simp at ha
    | zero => simp
    | add u v _ _ hu hv =>
      intro x a ha
      rw [Finsupp.add_apply] at ha
      rcases Finset.mem_union.1 (support_add ha) with h | h
      · exact hu x a h
      · exact hv x a h
    | smul q u _ hu =>
      intro x a ha
      rw [Finsupp.smul_apply, smul_eq_mul] at ha
      obtain ⟨a₁, -, a₂, ha₂, rfl⟩ := Finset.mem_add.1 (support_mul q (u x) ha)
      refine le_trans ?_ (hu x a₂ ha₂)
      have h : ∑ i, (a₂ i : ℤ) ≤ ∑ i, ((a₁ + a₂) i : ℤ) := Finset.sum_le_sum fun i _ => by
        rw [Finsupp.add_apply]
        exact_mod_cast Nat.le_add_left _ _
      linarith
  · intro h
    rw [← Finsupp.sum_single c]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← support_sum_monomial_coeff (c x), ← Finsupp.singleAddHom_apply, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [Finsupp.singleAddHom_apply, show monomial a (coeff a (c x)) =
      C (coeff a (c x)) * monomial a 1 by rw [C_mul_monomial, mul_one], ← smul_eq_mul,
      ← Finsupp.smul_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, a, h x a ha, rfl⟩)

/-- Off the grading zero the functional at the top state vanishes. -/
theorem topCoeff_eq_zero_of_ne {m : ℕ} (G : Diagram (m + 1)) {e : ℤ} (he : e ≠ 0)
    {c : Equiv.Perm (Fin (m + 1)) →₀ MvPolynomial (Fin (m + 1)) (ZMod 2)}
    (hc : c ∈ G.maslovPiece (ZMod 2) e) : G.topCoeff c = 0 := by
  by_contra h
  have h1 := G.mem_maslovPiece_iff.1 hc G.topState 0 (mem_support_iff.2 h)
  simp [maslov_topState] at h1
  exact he h1.symm

section Unknot

private theorem shifted_alexander_topState {m : ℕ} (G : Diagram (m + 2))
    (c : (shifted G.O).Component) : (shifted G.O).alexander G.topState c = 0 := by
  have hX : (shifted G.O).X = G.topState := rfl
  obtain ⟨h1, h2⟩ := G.pairCount_topState
  have h0 : ∀ c', c' = c := fun c' => by
    obtain ⟨i, rfl⟩ := (shifted G.O).comp_surjective c'
    obtain ⟨j, rfl⟩ := (shifted G.O).comp_surjective c
    exact shifted_comp_eq G.O i j
  have h3 := (shifted G.O).sum_alexander G.topState
  rw [Finset.sum_eq_single c (fun c' _ h => absurd (h0 c') h) (by simp), Fintype.card_eq_one_iff.2
    ⟨c, h0⟩, hX, show (shifted G.O).O = G.O from rfl] at h3
  have h4 : (pairCount (markPoints G.topState univ) (markPoints G.topState univ) : ℤ) =
      pairCount (statePointsB G.topState) (statePointsB G.topState) := by
    rw [pairCount_markPoints_markPoints, pairCount_statePoints_statePoints]
  have h5 : (pairCount (statePointsB G.topState) (markPoints G.topState univ) : ℤ) =
      pairCount (statePointsB G.topState) (statePointsB G.topState) + (m + 2) := by
    rw [pairCount_statePoints_markPoints, pairCount_statePoints_statePoints]
    have h : ∀ i j : Fin (m + 2), ((if i ≤ j ∧ G.topState i ≤ G.topState j then 1 else 0 : ℤ)) =
        (if i < j ∧ G.topState i < G.topState j then 1 else 0) + if i = j then 1 else 0 := by
      intro i j
      rcases eq_or_ne i j with rfl | hij
      · simp
      · have hne : G.topState i ≠ G.topState j := fun h => hij (G.topState.injective h)
        simp only [hij, if_false, add_zero, le_iff_lt_or_eq, or_false, hne]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp
  have e1 := congrArg (fun z : ℤ => (z : ℚ)) h1
  have e2 := congrArg (fun z : ℤ => (z : ℚ)) h2
  have e4 := congrArg (fun z : ℤ => (z : ℚ)) h4
  have e5 := congrArg (fun z : ℤ => (z : ℚ)) h5
  push_cast at e1 e2 e4 e5 h3
  rw [h3]
  linarith

private theorem shifted_chain_bottom {m : ℕ} (G : Diagram (m + 2)) (r : EmptyRectB (m + 2))
    (h : r.src = G.topState) :
    r.rect.chain (r.rect.left, (shifted G.O).X r.rect.left) = 1 := by
  have hb : (shifted G.O).X r.rect.left = r.rect.bottom := by rw [← r.src_left, h]; rfl
  rw [hb, RectB.chain, if_pos]
  have h1 := r.rect.left_ne_right
  have h2 := r.rect.bottom_ne_top
  refine ⟨?_, ?_⟩ <;>
    · unfold InArc
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *
      omega

private theorem shifted_differential_topState_mem {m : ℕ} (G : Diagram (m + 2)) :
    G.differential (ZMod 2) (fun _ => 1) (Finsupp.single G.topState 1) ∈
      (shifted G.O).alexanderFiltration (ZMod 2) fun _ => (-1 : ℚ) := by
  change (shifted G.O).differential (ZMod 2) (fun _ => 1)
    (Finsupp.single G.topState (monomial 0 1)) ∈ _
  rw [differential_single_monomial]
  refine Submodule.sum_mem _ fun r hr => Submodule.smul_of_tower_mem _ _
    (Submodule.subset_span ⟨r.tgt, _, fun comp => ?_, rfl⟩)
  have hx : r.src = G.topState := (Finset.mem_filter.1 hr).2
  have h := (shifted G.O).alexander_src_sub_tgt r comp
  rw [hx, shifted_alexander_topState, Finset.sum_sub_distrib, Int.cast_sub] at h
  have hmem : r.rect.left ∈ (shifted G.O).columns comp := by
    simp only [columns, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨j, rfl⟩ := (shifted G.O).comp_surjective comp
    exact shifted_comp_eq G.O _ _
  have h0 : (1 : ℚ) ≤
      ((∑ i ∈ (shifted G.O).columns comp, r.rect.chain (i, (shifted G.O).X i) : ℤ) : ℚ) := by
    rw [← Int.cast_one, Int.cast_le, ← shifted_chain_bottom G r hx]
    refine Finset.single_le_sum (f := fun i => r.rect.chain (i, (shifted G.O).X i))
      (fun i _ => ?_) hmem
    unfold RectB.chain
    split_ifs <;> norm_num
  have h1 : ∑ i ∈ (shifted G.O).columns comp,
      ((0 + (shifted G.O).oExponent r.rect : Fin (m + 2) →₀ ℕ) i : ℚ) =
      ((∑ i ∈ (shifted G.O).columns comp, r.rect.chain (i, (shifted G.O).O i) : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zero_add, ← coe_oExponent, Int.cast_natCast]
  rw [h1]
  linarith

private theorem shifted_filteredEquiv {m : ℕ} (G : Diagram (m + 2)) (μ : Fin (m + 2)) :
    (shifted G.O).FilteredEquiv (ZMod 2) unknotTwo (fun _ : Fin 1 => μ) (fun _ => 0)
      ((shifted G.O).componentEquivFinOne 0 (shifted_comp_eq G.O))
      (unknotTwo.componentEquivFinOne 0 (by decide)) (fun _ => 1) (fun _ => 1) :=
  (isMoveInvariant_filteredEquiv (ZMod 2)).of_lMoveEquiv (shifted_lMoveEquiv G.O) _
    (fun _ => Subsingleton.elim _ _) _ (fun _ => Subsingleton.elim _ _) _
    (fun _ => Subsingleton.elim _ _) _ (fun _ => Subsingleton.elim _ _)
    (isSignFunction_of_two_eq_zero rfl fun _ => 1) (isSignFunction_of_two_eq_zero rfl fun _ => 1)

/-- A cycle of the grid complex of the unknot of grid number two of grading `e`, in a level `s`,
bounds in that level if `e` is positive, or `e = -1` and the level is negative. -/
private theorem unknotTwo_eq_zero_of_cycle {e : ℤ}
    {c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)}
    (hc : c ∈ unknotTwo.maslovPiece (ZMod 2) e) (he : 0 < e ∨ e = -1)
    (hdc : unknotTwo.differential (ZMod 2) (fun _ => 1) c = 0) : c = 0 := by
  have h1 : c 1 = 0 := by
    have h := congrArg (fun z => z (Equiv.swap 0 1)) hdc
    simp only [unknotTwo_differential_apply_swap, Finsupp.zero_apply, mul_eq_zero] at h
    exact h.resolve_left fun h0 => not_X_dvd_X_zero_add_X_one 0 (h0 ▸ dvd_zero _)
  ext x : 1
  rcases perm_fin_two x with rfl | rfl
  · rw [h1, Finsupp.zero_apply]
  · rw [Finsupp.zero_apply, ← support_eq_empty]
    refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    have h := unknotTwo.mem_maslovPiece_iff.1 hc _ a ha
    rw [unknotTwo_maslov_swap, Fin.sum_univ_two] at h
    omega

/-- The cycles of a grading of the shifted diagram bound in a level when the unknot of grid number
two has no cycle of that grading. -/
private theorem shifted_exists_boundary {m : ℕ} (G : Diagram (m + 2)) {e : ℤ}
    (he : 0 < e ∨ e = -1) (s : ℚ)
    {c : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hs : c ∈ (shifted G.O).alexanderFiltration (ZMod 2) fun _ => s)
    (hc : c ∈ G.maslovPiece (ZMod 2) e)
    (hdc : G.differential (ZMod 2) (fun _ => 1) c = 0) :
    ∃ b ∈ (shifted G.O).alexanderFiltration (ZMod 2) (fun _ => s),
      G.differential (ZMod 2) (fun _ => 1) b = c :=
  (FilteredQuasiIsomorphicAlong.forall_exists_boundary_iff
    ((shifted G.O).isFilteredComplex_labelled _ (isSignFunction_of_two_eq_zero rfl fun _ => 1))
    (unknotTwo.isFilteredComplex_labelled _ (isSignFunction_of_two_eq_zero rfl fun _ => 1))
    (shifted_filteredEquiv G 0) (fun _ => s) e).2
    (fun a _ ha hda => ⟨0, zero_mem _, by rw [map_zero, unknotTwo_eq_zero_of_cycle ha he hda]⟩)
    c hs hc hdc

/-- The part of degree `e + 1` of a chain with boundary of degree `e` has the same boundary. -/
private theorem exists_homogeneous {m : ℕ} (G : Diagram (m + 2)) {e : ℤ} {s : ℚ}
    {b c : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hb : b ∈ (shifted G.O).alexanderFiltration (ZMod 2) fun _ => s)
    (hdb : G.differential (ZMod 2) (fun _ => 1) b = c) (hc : c ∈ G.maslovPiece (ZMod 2) e) :
    ∃ b' ∈ (shifted G.O).alexanderFiltration (ZMod 2) (fun _ => s),
      b' ∈ G.maslovPiece (ZMod 2) (e + 1) ∧ G.differential (ZMod 2) (fun _ => 1) b' = c := by
  have h := (shifted G.O).isFilteredComplex_labelled
    ((shifted G.O).componentEquivFinOne 0 (shifted_comp_eq G.O))
    (isSignFunction_of_two_eq_zero (rfl : (2 : ZMod 2) = 0) fun _ => 1)
  obtain ⟨b₁, hb₁, hb₁e, r, -, hre, hbr⟩ := h.exists_add_of_mem_level (s := fun _ => s) hb (e + 1)
  refine ⟨b₁, hb₁, hb₁e, ?_⟩
  have h1 : G.differential (ZMod 2) (fun _ => 1) b₁ ∈ G.maslovPiece (ZMod 2) e := by
    simpa using G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hb₁e
  have h2 := h.d_mem_iSup_ne hre
  rw [add_sub_cancel_right] at h2
  rw [← hbr, map_add] at hdb
  have h3 : G.differential (ZMod 2) (fun _ => 1) b₁ - c =
      -(G.differential (ZMod 2) fun _ => 1) r := by
    rw [← hdb]
    abel
  have hind := ((GradedModule.isInternal_addSubgroup_iff _).1 h.grade_isInternal).1 e
  refine sub_eq_zero.1 ?_
  simpa using hind.le_bot (AddSubgroup.mem_inf.2 ⟨sub_mem h1 hc, by rw [h3]; exact neg_mem h2⟩)

private theorem exists_level (G : Diagram n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    ∃ s : ℚ, c ∈ G.alexanderFiltration (ZMod 2) fun _ => s := by
  obtain ⟨s, hs⟩ := G.exists_alexanderFiltration_eq_top (ZMod 2)
  obtain ⟨B, hB⟩ := (Set.finite_range s).bddAbove
  exact ⟨B, by rw [hs _ fun i => hB ⟨i, rfl⟩]; trivial⟩

/-- **Some cycle of grading zero has coefficient one at the top state.** -/
theorem exists_cycle_topCoeff_eq_one {m : ℕ} (G : Diagram (m + 2)) :
    ∃ z ∈ G.maslovPiece (ZMod 2) 0, G.differential (ZMod 2) (fun _ => 1) z = 0 ∧
      G.topCoeff z = 1 := by
  set d := G.differential (ZMod 2) fun _ => 1
  have he : (Finsupp.single G.topState (1 : MvPolynomial (Fin (m + 2)) (ZMod 2))) ∈
      G.maslovPiece (ZMod 2) 0 :=
    Submodule.subset_span ⟨G.topState, 0, by simp [maslov_topState], by simp⟩
  have hde : d (Finsupp.single G.topState 1) ∈ G.maslovPiece (ZMod 2) (-1) :=
    by simpa only [zero_sub] using G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) he
  have hdd : d (d (Finsupp.single G.topState 1)) = 0 := LinearMap.congr_fun
    (G.differential_comp_differential_of_two_eq_zero (ZMod 2) rfl fun _ => 1)
    (Finsupp.single G.topState 1)
  obtain ⟨b, hb, hdb⟩ := shifted_exists_boundary G (Or.inr (rfl : (-1 : ℤ) = -1)) (-1 : ℚ)
    (c := d (Finsupp.single G.topState 1)) G.shifted_differential_topState_mem hde hdd
  obtain ⟨w, hw, hwe, hdw⟩ := exists_homogeneous G (e := -1) (s := -1) hb hdb hde
  rw [show (-1 : ℤ) + 1 = 0 from rfl] at hwe
  refine ⟨Finsupp.single G.topState 1 - w, sub_mem he hwe,
    by rw [map_sub, hdw, sub_self], ?_⟩
  have hw0 : G.topCoeff w = 0 := by
    by_contra h
    obtain ⟨comp⟩ : Nonempty (shifted G.O).Component := ⟨(shifted G.O).comp 0⟩
    have h1 := ((shifted G.O).mem_alexanderFiltration_iff (ZMod 2)).1 hw G.topState 0
      (mem_support_iff.2 h) comp
    rw [shifted_alexander_topState] at h1
    simp at h1
    norm_num at h1
  rw [map_sub, hw0, sub_zero, topCoeff_apply, Finsupp.single_eq_same, map_one]

/-- Modulo `U_0 + U_1` a polynomial is its value at `U_0 = U_1`. -/
private theorem X_zero_add_X_one_dvd_sub_aeval (q : MvPolynomial (Fin 2) (ZMod 2)) :
    MvPolynomial.X 0 + MvPolynomial.X 1 ∣
      q - aeval (fun _ : Fin 2 => (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2))) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add q r hq hr => rw [map_add, add_sub_add_comm]; exact dvd_add hq hr
  | mul_X q i hq =>
    rw [map_mul, aeval_X, show q * MvPolynomial.X i -
        aeval (fun _ : Fin 2 => (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2))) q *
          MvPolynomial.X 0 =
      (q - aeval (fun _ : Fin 2 => (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2))) q) *
          MvPolynomial.X i +
        aeval (fun _ : Fin 2 => (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2))) q *
          (MvPolynomial.X i - MvPolynomial.X 0) by ring]
    refine dvd_add (hq.mul_right _) (Dvd.dvd.mul_left ?_ _)
    fin_cases i
    · simp
    · simp [CharTwo.sub_eq_add, add_comm]

private theorem unknotTwo_cycle_unique {e : ℤ}
    {c c' : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)}
    (hc : c ∈ unknotTwo.maslovPiece (ZMod 2) e) (hc' : c' ∈ unknotTwo.maslovPiece (ZMod 2) e)
    (hdc : unknotTwo.differential (ZMod 2) (fun _ => 1) c = 0)
    (hdc' : unknotTwo.differential (ZMod 2) (fun _ => 1) c' = 0)
    (h : c ∉ LinearMap.range (unknotTwo.differential (ZMod 2) fun _ => 1))
    (h' : c' ∉ LinearMap.range (unknotTwo.differential (ZMod 2) fun _ => 1)) :
    Even e ∧ c - c' ∈ LinearMap.range (unknotTwo.differential (ZMod 2) fun _ => 1) := by
  -- a cycle of grading `e` with value zero at all variables equal to one bounds
  have bounds : ∀ {c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)},
      c ∈ unknotTwo.maslovPiece (ZMod 2) e → unknotTwo.differential (ZMod 2) (fun _ => 1) c = 0 →
      eval (fun _ => (1 : ZMod 2)) (c (Equiv.swap 0 1)) = 0 →
        c ∈ LinearMap.range (unknotTwo.differential (ZMod 2) fun _ => 1) := by
    intro c hc hdc h0
    have h1 : c 1 = 0 := by
      have h := congrArg (fun z => z (Equiv.swap 0 1)) hdc
      simp only [unknotTwo_differential_apply_swap, Finsupp.zero_apply, mul_eq_zero] at h
      exact h.resolve_left fun h0 => not_X_dvd_X_zero_add_X_one 0 (h0 ▸ dvd_zero _)
    set p := c (Equiv.swap 0 1) with hp
    set A : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin 2) (ZMod 2) :=
      aeval fun _ => MvPolynomial.X 0
    have hA : A p = 0 := by
      have hk : ∀ a ∈ p.support, A (monomial a (coeff a p)) =
          monomial (Finsupp.single 0 (-e / 2).toNat) (coeff a p) := by
        intro a ha
        have h := unknotTwo.mem_maslovPiece_iff.1 hc _ a ha
        rw [unknotTwo_maslov_swap, Fin.sum_univ_two] at h
        rw [show (-e / 2).toNat = a 0 + a 1 by omega, aeval_monomial,
          Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two, ← pow_add,
          X_pow_eq_monomial, algebraMap_eq, C_mul_monomial, mul_one]
      calc A p = ∑ a ∈ p.support, A (monomial a (coeff a p)) := by
            rw [← map_sum, support_sum_monomial_coeff]
        _ = monomial (Finsupp.single 0 (-e / 2).toNat) (∑ a ∈ p.support, coeff a p) := by
            rw [map_sum]; exact Finset.sum_congr rfl hk
        _ = 0 := by
            rw [eval_eq] at h0
            simp only [one_pow, Finset.prod_const_one, mul_one] at h0
            rw [h0, map_zero]
    obtain ⟨q, hq⟩ := X_zero_add_X_one_dvd_sub_aeval p
    rw [hA, sub_zero] at hq
    refine ⟨Finsupp.single 1 q, ?_⟩
    rw [unknotTwo_differential_single_one, ← hq]
    ext x : 1
    rcases perm_fin_two x with rfl | rfl
    · rw [h1, Finsupp.single_eq_of_ne (by decide)]
    · rw [Finsupp.single_eq_same]
  refine ⟨?_, bounds (sub_mem hc hc') (by rw [map_sub, hdc, hdc', sub_self]) ?_⟩
  · obtain ⟨a, ha⟩ : (c (Equiv.swap 0 1)).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun h0 => h (bounds hc hdc (by
        rw [support_eq_empty.1 h0, map_zero]))
    have h1 := unknotTwo.mem_maslovPiece_iff.1 hc _ a ha
    rw [unknotTwo_maslov_swap] at h1
    exact ⟨-∑ i, (a i : ℤ), by omega⟩
  rw [Finsupp.sub_apply, map_sub,
    (zmod_two_eq_zero_or_one _).resolve_left fun h0 => h (bounds hc hdc h0),
    (zmod_two_eq_zero_or_one _).resolve_left fun h0 => h' (bounds hc' hdc' h0), sub_self]

/-- **The classes of a grading.**  The gradings of the cycles that do not bound are even and two
such cycles of one grading differ by a boundary. -/
theorem sub_mem_range_differential {m : ℕ} (G : Diagram (m + 2)) {e : ℤ}
    {c c' : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hc : c ∈ G.maslovPiece (ZMod 2) e) (hc' : c' ∈ G.maslovPiece (ZMod 2) e)
    (hdc : G.differential (ZMod 2) (fun _ => 1) c = 0)
    (hdc' : G.differential (ZMod 2) (fun _ => 1) c' = 0)
    (hnc : c ∉ LinearMap.range (G.differential (ZMod 2) fun _ => 1))
    (hnc' : c' ∉ LinearMap.range (G.differential (ZMod 2) fun _ => 1)) :
    Even e ∧ c - c' ∈ LinearMap.range (G.differential (ZMod 2) fun _ => 1) := by
  obtain ⟨C, i₁, i₂, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := shifted_filteredEquiv G 0
  obtain ⟨sC, hsC⟩ := hC.exists_level_eq_top
  have hA := (shifted G.O).isFilteredComplex_labelled
    ((shifted G.O).componentEquivFinOne 0 (shifted_comp_eq G.O))
    (isSignFunction_of_two_eq_zero (rfl : (2 : ZMod 2) = 0) fun _ => 1)
  obtain ⟨sA, hsA⟩ := hA.exists_level_eq_top
  have hB := unknotTwo.isFilteredComplex_labelled (unknotTwo.componentEquivFinOne 0 (by decide))
    (isSignFunction_of_two_eq_zero (rfl : (2 : ZMod 2) = 0) fun _ => 1)
  obtain ⟨sB, hsB⟩ := hB.exists_level_eq_top
  have hA_top : ∀ a, a ∈ (fun s : Fin 1 → ℚ => (shifted G.O).alexanderFiltration (ZMod 2) fun c =>
      s ((shifted G.O).componentEquivFinOne 0 (shifted_comp_eq G.O) c)) (sC ⊔ sA) := fun a => by
    have := hsA (sC ⊔ sA) le_sup_right
    beta_reduce at this ⊢
    rw [this]
    trivial
  -- the preimage of a class of the grading
  have lift : ∀ {a}, a ∈ G.maslovPiece (ZMod 2) e → G.differential (ZMod 2) (fun _ => 1) a = 0 →
      ∃ u, u ∈ gradeC e ∧ dC u = 0 ∧ ∃ b, G.differential (ZMod 2) (fun _ => 1) b = φ u - a := by
    intro a ha hda
    obtain ⟨u, hu, hdu, b, -, hb⟩ :=
      (hφ.2.2.2 (sC ⊔ sA)).2 a (hA_top a) hda
    obtain ⟨u₀, -, hu₀, hdu₀, r, hr, hre, hur⟩ := hC.exists_cycle_of_mem_level hu hdu e
    have hre' : φ r ∈ ⨆ j, ⨆ (_ : j ≠ e), ((shifted G.O).maslovPiece (ZMod 2) j).toAddSubgroup
        := by
      have hle : (⨆ j, ⨆ (_ : j ≠ e), gradeC j) ≤
          (⨆ j, ⨆ (_ : j ≠ e),
            ((shifted G.O).maslovPiece (ZMod 2) j).toAddSubgroup).comap φ.toAddMonoidHom := by
        refine iSup₂_le fun j hj x hx => ?_
        exact (le_iSup₂ (f := fun j (_ : j ≠ e) =>
          ((shifted G.O).maslovPiece (ZMod 2) j).toAddSubgroup) j hj) (hφ.1 j x hx)
      exact hle hre
    obtain ⟨b₁, -, hb₁, r', -, hr', hbr⟩ :=
      hA.exists_add_of_mem_level (hA_top b) (e + 1)
    refine ⟨u₀, hu₀, hdu₀, b₁, ?_⟩
    have hdb₁ := hA.d_mem_grade (e + 1) b₁ hb₁
    have hdr' := hA.d_mem_iSup_ne hr'
    rw [add_sub_cancel_right] at hdb₁ hdr'
    have hkey : (shifted G.O).differential (ZMod 2) (fun _ => 1) b₁ - (φ u₀ - a) =
        φ r - (shifted G.O).differential (ZMod 2) (fun _ => 1) r' := by
      rw [← hbr, ← hur, map_add, map_add] at hb
      linear_combination (norm := abel) hb
    have hind := ((GradedModule.isInternal_addSubgroup_iff _).1 hA.grade_isInternal).1 e
    refine sub_eq_zero.1 ?_
    exact AddSubgroup.mem_bot.1 (hind.le_bot (AddSubgroup.mem_inf.2
      ⟨sub_mem hdb₁ (sub_mem (hφ.1 e u₀ hu₀) ha), by
        have hmem := sub_mem hre' hdr'
        rw [← hkey] at hmem
        exact hmem⟩))
  -- a class that dies in the unknot dies in `C`
  have dies : ∀ {u}, dC u = 0 →
      ψ u ∈ LinearMap.range (unknotTwo.differential (ZMod 2) fun _ => 1) → ∃ u', dC u' = u :=
    fun {u} hdu ⟨w, hw⟩ =>
    let ⟨u', _, hu'⟩ := (hψ.2.2.2 (sC ⊔ sB)).1 u
      ((hsC _ le_sup_left).symm ▸ Submodule.mem_top) hdu
      ⟨w, by have := hsB (sC ⊔ sB) le_sup_right; beta_reduce at this ⊢; rw [this]; trivial, hw⟩
    ⟨u', hu'⟩
  obtain ⟨u, hu, hdu, b, hb⟩ := lift hc hdc
  obtain ⟨v, hv, hdv, b', hb'⟩ := lift hc' hdc'
  have notMem : ∀ {a}, a ∉ LinearMap.range (G.differential (ZMod 2) fun _ => 1) →
      ∀ {u b}, dC u = 0 → G.differential (ZMod 2) (fun _ => 1) b = φ u - a →
        ψ u ∉ LinearMap.range (unknotTwo.differential (ZMod 2) fun _ => 1) := by
    intro a ha u b hdu hb hmem
    obtain ⟨u', hu'⟩ := dies hdu hmem
    refine ha ⟨φ u' - b, ?_⟩
    rw [map_sub, hb, show G.differential (ZMod 2) (fun _ => 1) (φ u') = φ u by
      rw [← hu']; exact (hφ.2.2.1 u').symm, sub_sub_cancel]
  obtain ⟨he, hsub⟩ := unknotTwo_cycle_unique (hψ.1 e u hu) (hψ.1 e v hv)
    (by rw [← hψ.2.2.1, hdu, map_zero]) (by rw [← hψ.2.2.1, hdv, map_zero])
    (notMem hnc hdu hb) (notMem hnc' hdv hb')
  obtain ⟨w, hw⟩ := dies (u := u - v) (by rw [map_sub, hdu, hdv, sub_zero])
    (by rw [map_sub]; exact hsub)
  refine ⟨he, φ w - b + b', ?_⟩
  rw [map_add, map_sub, hb, hb', show G.differential (ZMod 2) (fun _ => 1) (φ w) = φ (u - v) by
    rw [← hw]; exact (hφ.2.2.1 w).symm, map_sub]
  abel

/-- A boundary of a grading is the boundary of a chain of the next. -/
theorem exists_mem_maslovPiece_differential_eq {m : ℕ} (G : Diagram (m + 2)) {e : ℤ}
    {c : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hc : c ∈ G.maslovPiece (ZMod 2) e)
    (h : ∃ b, G.differential (ZMod 2) (fun _ => 1) b = c) :
    ∃ b ∈ G.maslovPiece (ZMod 2) (e + 1), G.differential (ZMod 2) (fun _ => 1) b = c := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨s, hs⟩ := (shifted G.O).exists_level b
  obtain ⟨b', -, hb', hdb'⟩ := exists_homogeneous G hs hb hc
  exact ⟨b', hb', hdb'⟩

/-- **A cycle of non-negative grading with coefficient zero at the top state bounds.** -/
theorem exists_differential_eq {m : ℕ} (G : Diagram (m + 2)) {e : ℤ} (he : 0 ≤ e)
    {c : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hc : c ∈ G.maslovPiece (ZMod 2) e) (hdc : G.differential (ZMod 2) (fun _ => 1) c = 0)
    (h : G.topCoeff c = 0) :
    ∃ b ∈ G.maslovPiece (ZMod 2) (e + 1), G.differential (ZMod 2) (fun _ => 1) b = c := by
  suffices hs : ∃ b, G.differential (ZMod 2) (fun _ => 1) b = c by
    exact G.exists_mem_maslovPiece_differential_eq hc hs
  rcases he.lt_or_eq with he | rfl
  · obtain ⟨s, hs⟩ := (shifted G.O).exists_level c
    obtain ⟨b, -, hb⟩ := shifted_exists_boundary G (Or.inl he) s hs hc hdc
    exact ⟨b, hb⟩
  obtain ⟨z, hz, hdz, hz1⟩ := G.exists_cycle_topCoeff_eq_one
  by_contra hnc
  obtain ⟨-, b, hb⟩ := G.sub_mem_range_differential hc hz hdc hdz (fun hmem => hnc hmem)
    fun ⟨b, hb⟩ => zero_ne_one (α := ZMod 2) (by rw [← hz1, ← hb, topCoeff_differential])
  have h2 := congrArg G.topCoeff hb
  rw [topCoeff_differential, map_sub, h, hz1] at h2
  exact absurd h2 (by decide)

/-- **No torsion.**  A cycle whose multiple by a power of a variable bounds is a boundary. -/
theorem mem_range_differential_of_X_pow_smul {m : ℕ} (G : Diagram (m + 2)) (μ : Fin (m + 2))
    (k : ℕ) {c : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hdc : G.differential (ZMod 2) (fun _ => 1) c = 0)
    (h : (MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ k • c ∈
      LinearMap.range (G.differential (ZMod 2) fun _ => 1)) :
    c ∈ LinearMap.range (G.differential (ZMod 2) fun _ => 1) := by
  obtain ⟨C, i₁, i₂, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := shifted_filteredEquiv G μ
  obtain ⟨sC, hsC⟩ := hC.exists_level_eq_top
  have hA := (shifted G.O).isFilteredComplex_labelled
    ((shifted G.O).componentEquivFinOne 0 (shifted_comp_eq G.O))
    (isSignFunction_of_two_eq_zero (rfl : (2 : ZMod 2) = 0) fun _ => 1)
  obtain ⟨sA, hsA⟩ := hA.exists_level_eq_top
  have hB := unknotTwo.isFilteredComplex_labelled (unknotTwo.componentEquivFinOne 0 (by decide))
    (isSignFunction_of_two_eq_zero (rfl : (2 : ZMod 2) = 0) fun _ => 1)
  obtain ⟨sB, hsB⟩ := hB.exists_level_eq_top
  have topC : ∀ {s} (a), sC ≤ s → a ∈ levelC s := fun a hs => (hsC _ hs).symm ▸ Submodule.mem_top
  have topA : ∀ {s} (a), sA ≤ s → a ∈ (fun s : Fin 1 → ℚ =>
      (shifted G.O).alexanderFiltration (ZMod 2) fun c =>
        s ((shifted G.O).componentEquivFinOne 0 (shifted_comp_eq G.O) c)) s := fun a hs => by
    have := hsA _ hs
    beta_reduce at this ⊢
    rw [this]
    trivial
  obtain ⟨u, -, hdu, b, -, hb⟩ := (hφ.2.2.2 (sC ⊔ sA)).2 c (topA c le_sup_right) hdc
  obtain ⟨w, hw⟩ := h
  obtain ⟨v, -, hv⟩ := (hφ.2.2.2 (sC ⊔ sA)).1
    ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ k • u)
    (topC _ le_sup_left) (by rw [map_smul, hdu, smul_zero])
    ⟨w + (MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ k • b, topA _ le_sup_right, by
      show G.differential (ZMod 2) (fun _ => 1) _ = _
      rw [map_add, map_smul, hw,
        show G.differential (ZMod 2) (fun _ => 1) b = φ u - c from hb, smul_sub,
        add_sub_cancel, map_smulₛₗ]
      simp⟩
  set p := ψ u (Equiv.swap 0 1)
  have hψu : unknotTwo.differential (ZMod 2) (fun _ => 1) (ψ u) = 0 := by
    rw [← hψ.2.2.1, hdu, map_zero]
  have h1 : ψ u 1 = 0 := by
    have h := congrArg (fun z => z (Equiv.swap 0 1)) hψu
    simp only [unknotTwo_differential_apply_swap, Finsupp.zero_apply, mul_eq_zero] at h
    exact h.resolve_left fun h0 => not_X_dvd_X_zero_add_X_one 0 (h0 ▸ dvd_zero _)
  -- modulo `U_0 + U_1` the value in the unknot vanishes
  have hp : aeval (fun _ : Fin 2 => (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2))) p = 0 := by
    have h2 := congrArg (fun z => z (Equiv.swap 0 1)) ((hψ.2.2.1 v).symm.trans (congrArg ψ hv))
    rw [map_smulₛₗ] at h2
    simp only [unknotTwo_differential_apply_swap, Finsupp.smul_apply, smul_eq_mul] at h2
    have h3 := congrArg
      (aeval fun _ : Fin 2 => (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2))) h2
    simpa [CharTwo.add_self_eq_zero, p] using h3.symm
  obtain ⟨q, hq⟩ := X_zero_add_X_one_dvd_sub_aeval p
  rw [hp, sub_zero] at hq
  obtain ⟨u', -, hu'⟩ := (hψ.2.2.2 (sC ⊔ sB)).1 u (topC _ le_sup_left) hdu
    ⟨Finsupp.single 1 q, by
      have := hsB (sC ⊔ sB) le_sup_right; beta_reduce at this ⊢; rw [this]; trivial, by
      rw [unknotTwo_differential_single_one, ← hq]
      ext x : 1
      rcases perm_fin_two x with rfl | rfl
      · rw [h1, Finsupp.single_eq_of_ne (by decide)]
      · rw [Finsupp.single_eq_same]⟩
  refine ⟨φ u' - b, ?_⟩
  rw [map_sub, show G.differential (ZMod 2) (fun _ => 1) b = φ u - c from hb,
    show G.differential (ZMod 2) (fun _ => 1) (φ u') = φ u by
      rw [← hu']; exact (hφ.2.2.1 u').symm, sub_sub_cancel]

end Unknot

/-- **A member of grading zero of a family is a cycle up to multiples of the variables.** -/
theorem exists_cycle_of_family {m l : ℕ} (G : Diagram (m + 2)) {μ : Fin l → Fin (m + 2)} {c : ℤ}
    {v : Finset (Fin l) → Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hd : ∀ T, G.differential (ZMod 2) (fun _ => 1) (v T) =
      ∑ t ∈ T, (MvPolynomial.X (μ t) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • v (T.erase t))
    (hdeg : ∀ T, v T ∈ G.maslovPiece (ZMod 2) (c - T.card))
    {T : Finset (Fin l)} (hT : (T.card : ℤ) = c) :
    ∃ z ∈ G.maslovPiece (ZMod 2) 0, G.differential (ZMod 2) (fun _ => 1) z = 0 ∧
      ∃ y : Fin l → Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2),
        v T = z + ∑ t ∈ T, (MvPolynomial.X (μ t) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • y t := by
  classical
  set d := G.differential (ZMod 2) fun _ => 1
  -- for a choice of multipliers, the chain left is a cycle
  have cyc : ∀ (R : Finset (Fin l))
      (b : Finset (Fin l) → Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)),
      (∀ t ∈ R, d (b (R.erase t)) = v (R.erase t) -
        ∑ u ∈ R.erase t, (MvPolynomial.X (μ u) : MvPolynomial (Fin (m + 2)) (ZMod 2)) •
          b ((R.erase t).erase u)) →
      d (v R - ∑ t ∈ R,
        (MvPolynomial.X (μ t) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • b (R.erase t)) = 0 := by
    intro R b hb
    rw [map_sub, hd, map_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun t ht => show
      (MvPolynomial.X (μ t) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • v (R.erase t) -
        d ((MvPolynomial.X (μ t) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • b (R.erase t)) =
      ∑ u ∈ R.erase t, ((MvPolynomial.X (μ t) : MvPolynomial (Fin (m + 2)) (ZMod 2)) *
          MvPolynomial.X (μ u)) • b ((R.erase t).erase u) by
        rw [map_smul, hb t ht, ← smul_sub, sub_sub_cancel, Finset.smul_sum]
        exact Finset.sum_congr rfl fun u _ => smul_smul _ _ _]
    rw [Finset.sum_sigma']
    refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun p hp => ?_) (fun p hp _ => ?_)
      (fun p hp => ?_) fun p _ => rfl
    · rw [mul_comm, Finset.erase_right_comm]
      rw [← add_smul, CharTwo.add_self_eq_zero, zero_smul]
    · intro h
      exact (Finset.mem_erase.1 (Finset.mem_sigma.1 hp).2).1 (congrArg Sigma.fst h)
    · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hp
      obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h2
      exact Finset.mem_sigma.2 ⟨h4, Finset.mem_erase.2 ⟨h3.symm, h1⟩⟩
  have homog : ∀ (R : Finset (Fin l))
      (b : Finset (Fin l) → Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)),
      (∀ t ∈ R, b (R.erase t) ∈ G.maslovPiece (ZMod 2) (c - (R.erase t).card + 1)) →
      v R - ∑ t ∈ R, (MvPolynomial.X (μ t) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • b (R.erase t) ∈
        G.maslovPiece (ZMod 2) (c - R.card) := by
    intro R b hb
    refine sub_mem (hdeg R) (Submodule.sum_mem _ fun t ht => ?_)
    have h := G.X_smul_mem_maslovPiece (ZMod 2) (μ t) (hb t ht)
    rwa [← Finset.card_erase_add_one ht, show c - (((R.erase t).card + 1 : ℕ) : ℤ) =
      c - (R.erase t).card + 1 - 2 by push_cast; ring]
  -- the members of positive grading bound up to multiples of the variables
  have key : ∀ k : ℕ, ∃ b : Finset (Fin l) →
      Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2),
      ∀ R : Finset (Fin l), R.card < k → (R.card : ℤ) < c →
        b R ∈ G.maslovPiece (ZMod 2) (c - R.card + 1) ∧ d (b R) = v R -
          ∑ t ∈ R,
            (MvPolynomial.X (μ t) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • b (R.erase t) := by
    intro k
    induction k with
    | zero => exact ⟨0, fun R hR => absurd hR (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      have hstep : ∀ R : Finset (Fin l), R.card = k → (R.card : ℤ) < c →
          ∃ y ∈ G.maslovPiece (ZMod 2) (c - R.card + 1), d y = v R -
            ∑ t ∈ R,
              (MvPolynomial.X (μ t) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • b (R.erase t) := by
        intro R hk hc
        have hb' : ∀ t ∈ R, (R.erase t).card < k ∧ ((R.erase t).card : ℤ) < c := fun t ht => by
          have := Finset.card_erase_add_one ht
          omega
        have h1 := homog R b fun t ht => (hb _ (hb' t ht).1 (hb' t ht).2).1
        exact G.exists_differential_eq (by omega) h1
          (cyc R b fun t ht => (hb _ (hb' t ht).1 (hb' t ht).2).2)
          (G.topCoeff_eq_zero_of_ne (m := m + 1) (by omega) h1)
      choose! y hy hdy using hstep
      refine ⟨fun R => if R.card = k then y R else b R, fun R hR hc => ?_⟩
      have hsum : ∑ t ∈ R, (MvPolynomial.X (μ t) : MvPolynomial (Fin (m + 2)) (ZMod 2)) •
          (if (R.erase t).card = k then y (R.erase t) else b (R.erase t)) =
          ∑ t ∈ R, (MvPolynomial.X (μ t) : MvPolynomial (Fin (m + 2)) (ZMod 2)) • b (R.erase t) :=
        Finset.sum_congr rfl fun t ht => by
          rw [if_neg]
          have := Finset.card_erase_add_one ht
          omega
      beta_reduce
      rw [hsum]
      split_ifs with hk
      · exact ⟨hy R hk hc, hdy R hk hc⟩
      · exact hb R (by omega) hc
  obtain ⟨b, hb⟩ := key T.card
  have hb' : ∀ t ∈ T, (T.erase t).card < T.card ∧ ((T.erase t).card : ℤ) < c := fun t ht => by
    have := Finset.card_erase_add_one ht
    omega
  have h1 := homog T b fun t ht => (hb _ (hb' t ht).1 (hb' t ht).2).1
  rw [hT, sub_self] at h1
  exact ⟨_, h1, cyc T b fun t ht => (hb _ (hb' t ht).1 (hb' t ht).2).2,
    fun t => b (T.erase t), (sub_add_cancel _ _).symm⟩

/-- The large levels are the whole complex. -/
theorem mem_totalLevel_sum_abs (G : Diagram n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    c ∈ G.totalLevel (∑ x, |G.totalAlexander x|) := by
  refine G.mem_totalLevel_iff.2 fun x a _ => ?_
  have h1 : (0 : ℤ) ≤ ∑ i, (a i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
  have h2 := Finset.single_le_sum (fun y _ => abs_nonneg (G.totalAlexander y)) (Finset.mem_univ x)
  linarith [le_abs_self (G.totalAlexander x)]

/-- The differential squares to zero. -/
theorem differential_differential_two (G : Diagram n)
    (z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G.differential (ZMod 2) (fun _ => 1) (G.differential (ZMod 2) (fun _ => 1) z) = 0 := by
  rw [← LinearMap.comp_apply,
    G.differential_comp_differential_of_two_eq_zero (ZMod 2) rfl fun _ => 1, LinearMap.zero_apply]

/-- The differential keeps the total levels. -/
theorem differential_mem_totalLevel {G : Diagram n} {K : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} (hc : c ∈ G.totalLevel K) :
    G.differential (ZMod 2) (fun _ => 1) c ∈ G.totalLevel K := by
  have hsum : ∀ (x : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ),
      ((G.totalAlexander x - ∑ i, (a i : ℤ) : ℤ) : ℚ) =
        ∑ cmp, (G.alexander x cmp - ∑ i ∈ G.columns cmp, (a i : ℚ)) := fun x a => by
    rw [Finset.sum_sub_distrib, Int.cast_sub, totalAlexander_cast, Int.cast_sum,
      ← Finset.sum_fiberwise Finset.univ G.comp fun i => ((a i : ℤ) : ℚ)]
    simp only [Int.cast_natCast]
    rfl
  unfold totalLevel at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, a, ha, rfl⟩ := hc
    have hs : Finsupp.single x (MvPolynomial.monomial a (1 : ZMod 2)) ∈
        G.alexanderFiltration (ZMod 2) fun cmp =>
          G.alexander x cmp - ∑ i ∈ G.columns cmp, (a i : ℚ) :=
      Submodule.subset_span ⟨x, a, fun _ => le_rfl, rfl⟩
    refine G.mem_totalLevel_iff.2 fun y b hb => le_trans ?_ ha
    have h := (G.mem_alexanderFiltration_iff (ZMod 2)).1
      (G.differential_mem_alexanderFiltration (ZMod 2) (fun _ => 1) hs) y b hb
    rw [← Int.cast_le (R := ℚ), hsum, hsum]
    exact Finset.sum_le_sum fun cmp _ => h cmp
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul q z _ hz => rw [map_smul]; exact Submodule.smul_mem _ q hz

end Diagram

end Grid
