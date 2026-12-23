/-
The minus complex of a fused grid.
-/
import Canon.Lemmas.FloerAnalysis.Grid.GradedSymmetry
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.Fusion
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.SpecialisedBound

/-!
# The minus complex of a fused grid

Read the minus complex of a grid diagram, with some variables zero, on the states that take fixed
values off some given circles, the blocks holding the fixed points having weight zero.  It is a
complex graded by the Maslov function and the total Alexander function of the states.  When the
column of a mark `X` and its row are each alone over their block, the derivative at this mark is a
null homotopy of the difference of the variables of the two marks `O` in its column and row.  So
if the variables of the columns that are not alone are zero and every component meets such a
column, every variable is null-homotopic, and one class over the ring gives an interval with all
variables zero.

## Main declarations

* `Grid.Diagram.minusWeight`.
* `Grid.Diagram.exists_fused_interval`: the interval.
-/

open Finset Function MvPolynomial Module

namespace Grid.Diagram

variable {N q : ℕ} (G : Diagram N) {V : Type*} (ν : Fin N → Option V) (K : Type*) [Field K]

/-- The weights of the minus complex: zero at the `X`s, the variable or zero at the `O` of each
column, one elsewhere. -/
noncomputable def minusWeight (p : Fin N × Fin N) : MvPolynomial V K :=
  if p.2 = G.X p.1 then 0 else if p.2 = G.O p.1 then (ν p.1).elim 0 MvPolynomial.X else 1

variable {G ν K}

/-- The weight of an `O`. -/
theorem minusWeight_O (i : Fin N) :
    G.minusWeight ν K (i, G.O i) = (ν i).elim 0 MvPolynomial.X := by
  rw [minusWeight, if_neg (G.O_ne_X i), if_pos rfl]

/-- The weight of an `X`. -/
theorem minusWeight_X (i : Fin N) : G.minusWeight ν K (i, G.X i) = 0 := if_pos rfl

/-- The weight of a cell without a mark. -/
theorem minusWeight_of_ne {p : Fin N × Fin N} (hO : p.2 ≠ G.O p.1) (hX : p.2 ≠ G.X p.1) :
    G.minusWeight ν K p = 1 := by rw [minusWeight, if_neg hX, if_neg hO]

/-- An `O` has degree one, every other cell degree zero. -/
theorem isHomogeneous_minusWeight (p : Fin N × Fin N) :
    (G.minusWeight ν K p).IsHomogeneous (if p.2 = G.O p.1 then 1 else 0) := by
  unfold minusWeight
  by_cases hX : p.2 = G.X p.1
  · rw [if_pos hX]; exact isHomogeneous_zero _ _ _
  rw [if_neg hX]
  split_ifs
  · cases ν p.1
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X _ _
  · exact isHomogeneous_one _ _

variable (ι κ : Fin (q + 1) ↪o Fin N) {y₀ : Equiv.Perm (Fin N)}

/-- A rectangle of the fused grid off the fixed points is one of the grid. -/
theorem exists_fused_rect (hy : ∀ i, y₀ (ι i) = κ i) (r : EmptyRectB (q + 1))
    (hr : ∀ c ∉ Set.range ι, r.rect.chain (fuseIndex ι c, fuseIndex κ (y₀ c)) = 0) :
    ∃ r' : EmptyRectB N, r'.src = fuseLift ι y₀ r.src ∧ r'.tgt = fuseLift ι y₀ r.tgt ∧
      (∀ z, r'.rect.chain z = r.rect.chain (fuseIndex ι z.1, fuseIndex κ z.2)) ∧
      ∀ {A : Type _} [CommRing A] (w : Fin N × Fin N → A),
        cellWeight (fuseWeight ι κ w) r.rect.chain = cellWeight w r'.rect.chain := by
  set a := r.rect.left
  set b := r.rect.right
  have hab : ι a ≠ ι b := ι.injective.ne r.rect.left_ne_right
  have he : EmptyAt (fuseLift ι y₀ r.src) (ι a) (ι b) := by
    intro c hc hv
    rw [fuseLift_apply hy, fuseLift_apply hy] at hv
    by_cases hmem : c ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hmem
      rw [fuseLift_apply hy, inOpenArc_fuse] at hv
      exact r.emptyAt i ((inOpenArc_fuse ι a b i).1 hc) hv
    · rw [fuseLift_of_notMem _ hmem,
        inOpenArc_iff_inArc_of_notMem κ (fuseLift_notMem_range hy hmem)] at hv
      have h := hr c hmem
      rw [RectB.chain, r.bottom_eq, r.top_eq,
        if_pos ⟨(inOpenArc_iff_inArc_of_notMem ι hmem).1 hc, hv⟩] at h
      exact one_ne_zero h
  refine ⟨EmptyRectB.ofCols _ _ _ hab he, rfl, ?_, fun z => ?_, fun w => ?_⟩
  · show fuseLift ι y₀ r.src * Equiv.swap (ι a) (ι b) = _
    rw [r.tgt_eq, fuseLift_mul_swap hy]
  · rw [EmptyRectB.chain_ofCols, fuseLift_apply hy, fuseLift_apply hy, RectB.chain, r.bottom_eq,
      r.top_eq]
    simp only [inArc_fuseIndex]
    rfl
  · have h := cellWeight_fuse (ι := ι) (κ := κ) w a b (r.src a) (r.src b)
    rw [← fuseLift_apply hy r.src a, ← fuseLift_apply hy r.src b] at h
    refine Eq.trans ?_ h.symm
    congr 1
    funext p
    rw [RectB.chain, r.bottom_eq, r.top_eq]

variable (G ν K y₀) in
/-- The blocks of the fixed points have weight zero. -/
def FixedBlocksVanish : Prop :=
  ∀ c ∉ Set.range ι,
    fuseWeight ι κ (G.minusWeight ν K) (fuseIndex ι c, fuseIndex κ (y₀ c)) = 0

variable [Fintype V] (hy : ∀ i, y₀ (ι i) = κ i) (hfix : G.FixedBlocksVanish ν K ι κ y₀)
  (T : SignAssignment (q + 1))

include hy hfix

/-- **The gradings**: the boundary keeps `A` and lowers `M - A` by one, every variable having
degree `-1` in both. -/
theorem isShift_fused :
    IsShift (fun x => G.maslov (fuseLift ι y₀ x) - G.totalAlexander (fuseLift ι y₀ x))
      (fun x => G.maslov (fuseLift ι y₀ x) - G.totalAlexander (fuseLift ι y₀ x)) (-1)
      (weightedMatrix T (fuseWeight ι κ (G.minusWeight ν K))) ∧
    IsShift (fun x => G.totalAlexander (fuseLift ι y₀ x))
      (fun x => G.totalAlexander (fuseLift ι y₀ x)) 0
      (weightedMatrix T (fuseWeight ι κ (G.minusWeight ν K))) := by
  have key : ∀ r : EmptyRectB (q + 1),
      cellWeight (fuseWeight ι κ (G.minusWeight ν K)) r.rect.chain = 0 ∨ ∃ n : ℕ,
        (cellWeight (fuseWeight ι κ (G.minusWeight ν K)) r.rect.chain).IsHomogeneous n ∧
        G.totalAlexander (fuseLift ι y₀ r.tgt) = G.totalAlexander (fuseLift ι y₀ r.src) + n ∧
        G.maslov (fuseLift ι y₀ r.tgt) = G.maslov (fuseLift ι y₀ r.src) - 1 + 2 * n := by
    intro r
    refine or_iff_not_imp_left.2 fun h0 => ?_
    obtain ⟨r', hs, ht, hch, hcw⟩ := exists_fused_rect ι κ hy r fun c hc => by
      rcases RectB.chain_eq_zero_or_eq_one r.rect (fuseIndex ι c, fuseIndex κ (y₀ c)) with h | h
      · exact h
      · exact absurd (prod_eq_zero (mem_univ (fuseIndex ι c, fuseIndex κ (y₀ c)))
          (by rw [hfix c hc, h, Int.toNat_one, pow_one])) h0
    rw [hcw] at h0 ⊢
    have hX : ∀ i, r'.rect.chain (i, G.X i) = 0 := fun i => by
      rcases RectB.chain_eq_zero_or_eq_one r'.rect (i, G.X i) with h | h
      · exact h
      · exact absurd (prod_eq_zero (mem_univ (i, G.X i))
          (by rw [minusWeight_X, h, Int.toNat_one, pow_one])) h0
    refine ⟨_, isHomogeneous_cellWeight (G.isHomogeneous_minusWeight) _, ?_, ?_⟩
    all_goals
      push_cast [fun p => Int.toNat_of_nonneg (r'.rect.chain_nonneg p)]
      simp only [ite_mul, one_mul, zero_mul, Fintype.sum_prod_type, sum_ite_eq', mem_univ, if_true]
      rw [← hs, ← ht]
    · have h := FloerAnalysis.Grid.totalAlexander_src_sub_tgt G r'
      simp only [hX, zero_sub, sum_neg_distrib] at h
      linarith
    · linarith [G.maslov_src r']
  constructor <;> refine isShift_rectMatrix T fun r => (key r).imp id ?_ <;>
    rintro ⟨n, hn, hA, hM⟩ <;> exact ⟨n, hn, by omega⟩

omit [Fintype V] in
/-- The square of the boundary vanishes. -/
theorem weightedMatrix_fused_mul_self :
    weightedMatrix T (fuseWeight ι κ (G.minusWeight ν K)) *
      weightedMatrix T (fuseWeight ι κ (G.minusWeight ν K)) = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine Matrix.ext fun x y => ?_
    have he : IsEmpty (EmptyRectB (0 + 1)) :=
      ⟨fun r => r.rect.left_ne_right (Fin.ext (by omega))⟩
    simp [Matrix.mul_apply, weightedMatrix, rectMatrix_apply]
  rw [weightedMatrix_mul_self T (by omega)]
  have hz : ∀ z : Fin N × Fin N, G.minusWeight ν K z = 0 →
      fuseWeight ι κ (G.minusWeight ν K) (fuseIndex ι z.1, fuseIndex κ z.2) = 0 := fun z hz =>
    prod_eq_zero (mem_filter.2 ⟨mem_univ z, rfl, rfl⟩) hz
  have : potential (fuseWeight ι κ (G.minusWeight ν K)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have hrow : ∏ c, fuseWeight ι κ (G.minusWeight ν K) (c, i) = 0 := by
      have h := hz (G.X.symm (κ i), G.X (G.X.symm (κ i))) (minusWeight_X _)
      rw [Equiv.apply_symm_apply, fuseIndex_apply] at h
      exact prod_eq_zero (mem_univ _) h
    have hcol : ∏ c, fuseWeight ι κ (G.minusWeight ν K) (i, c) = 0 := by
      have h := hz (ι i, G.X (ι i)) (minusWeight_X _)
      rw [fuseIndex_apply] at h
      exact prod_eq_zero (mem_univ _) h
    rw [hrow, hcol, sub_zero]
  rw [this, zero_smul]

/-- **The homotopy at an `X`** whose column and row are alone over their block: the difference of
the variables of the marks `O` in its row and its column is null-homotopic. -/
theorem exists_fused_homotopy {i j : Fin N} (hij : G.X j = G.O i) (hq : 0 < q)
    (hcol : ∀ c, fuseIndex ι c = fuseIndex ι j → c = j)
    (hrow : ∀ c, fuseIndex κ c = fuseIndex κ (G.X j) → c = G.X j) :
    ∃ H, weightedMatrix T (fuseWeight ι κ (G.minusWeight ν K)) * H +
        H * weightedMatrix T (fuseWeight ι κ (G.minusWeight ν K)) =
          (((ν i).elim 0 MvPolynomial.X - (ν j).elim 0 MvPolynomial.X : MvPolynomial V K)) •
            (1 : Matrix (Equiv.Perm (Fin (q + 1))) _ _) ∧
      IsShift (fun x => G.maslov (fuseLift ι y₀ x) - G.totalAlexander (fuseLift ι y₀ x))
        (fun x => G.maslov (fuseLift ι y₀ x) - G.totalAlexander (fuseLift ι y₀ x)) 0 H ∧
      IsShift (fun x => G.totalAlexander (fuseLift ι y₀ x))
        (fun x => G.totalAlexander (fuseLift ι y₀ x)) (-1) H := by
  classical
  set w := G.minusWeight ν K with hw
  set v : Fin (q + 1) × Fin (q + 1) := (fuseIndex ι j, fuseIndex κ (G.X j)) with hv
  set w' := update w (j, G.X j) 1 with hw'
  have hblock : ∀ z : Fin N × Fin N,
      (fuseIndex ι z.1, fuseIndex κ z.2) = v ↔ z = (j, G.X j) := fun z => by
    refine ⟨fun h => ?_, fun h => by rw [h, hv]⟩
    rw [hv, Prod.ext_iff] at h
    exact Prod.ext (hcol _ h.1) (hrow _ h.2)
  have hupd : update (fuseWeight ι κ w) v 1 = fuseWeight ι κ w' := by
    funext p
    rcases eq_or_ne p v with rfl | hp
    · rw [update_self]
      refine (prod_eq_one fun z hz => ?_).symm
      rw [(hblock z).1 (Prod.ext (mem_filter.1 hz).2.1 (mem_filter.1 hz).2.2), hw', update_self]
    · rw [update_of_ne hp]
      refine prod_congr rfl fun z hz => ?_
      rw [hw', update_of_ne]
      rintro rfl
      exact hp (Prod.ext (mem_filter.1 hz).2.1.symm (mem_filter.1 hz).2.2.symm)
  refine ⟨cellDerivative T (fuseWeight ι κ w) v, ?_, ?_⟩
  · rw [weightedMatrix_mul_cellDerivative_add T (by omega)]
    congr 1
    rw [potentialDerivative, hupd]
    congr 1
    · have h1 : ∏ c, fuseWeight ι κ w' (c, v.2) = ∏ c, w' (c, G.X j) := by
        simp only [fuseWeight]
        rw [show (∏ c : Fin (q + 1), ∏ z ∈ univ.filter (fun z : Fin N × Fin N =>
            fuseIndex ι z.1 = c ∧ fuseIndex κ z.2 = v.2), w' z) =
          ∏ z ∈ univ.filter (fun z : Fin N × Fin N => fuseIndex κ z.2 = v.2), w' z by
          rw [← prod_fiberwise (univ.filter fun z : Fin N × Fin N => fuseIndex κ z.2 = v.2)
            (fun z => fuseIndex ι z.1)]
          refine prod_congr rfl fun c _ => prod_congr ?_ fun _ _ => rfl
          ext z; simp [and_comm]]
        refine prod_bij (fun z _ => z.1) (fun _ _ => mem_univ _) (fun a ha b hb h => ?_)
          (fun c _ => ⟨(c, G.X j), mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩) fun z hz => ?_
        · exact Prod.ext h ((hrow _ (mem_filter.1 ha).2).trans (hrow _ (mem_filter.1 hb).2).symm)
        · rw [← hrow _ (mem_filter.1 hz).2]
      rw [h1, Fintype.prod_eq_single i fun c hc => ?_]
      · have hne : i ≠ j := fun h => G.O_ne_X i (by rw [← hij, h])
        rw [hw', update_of_ne (by simp [hne]), hij, hw, minusWeight_O]
      · rcases eq_or_ne c j with rfl | hcj
        · rw [hw', update_self]
        · rw [hw', update_of_ne (by simp [hcj])]
          exact minusWeight_of_ne (fun h => hc (G.O.injective (h.symm.trans hij)))
            fun h => hcj (G.X.injective h.symm)
    · have h1 : ∏ c, fuseWeight ι κ w' (v.1, c) = ∏ c, w' (j, c) := by
        simp only [fuseWeight]
        rw [show (∏ c : Fin (q + 1), ∏ z ∈ univ.filter (fun z : Fin N × Fin N =>
            fuseIndex ι z.1 = v.1 ∧ fuseIndex κ z.2 = c), w' z) =
          ∏ z ∈ univ.filter (fun z : Fin N × Fin N => fuseIndex ι z.1 = v.1), w' z by
          rw [← prod_fiberwise (univ.filter fun z : Fin N × Fin N => fuseIndex ι z.1 = v.1)
            (fun z => fuseIndex κ z.2)]
          refine prod_congr rfl fun c _ => prod_congr ?_ fun _ _ => rfl
          ext z; simp]
        refine prod_bij (fun z _ => z.2) (fun _ _ => mem_univ _) (fun a ha b hb h => ?_)
          (fun c _ => ⟨(j, c), mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩) fun z hz => ?_
        · exact Prod.ext ((hcol _ (mem_filter.1 ha).2).trans (hcol _ (mem_filter.1 hb).2).symm) h
        · rw [← hcol _ (mem_filter.1 hz).2]
      rw [h1, Fintype.prod_eq_single (G.O j) fun c hc => ?_]
      · rw [hw', update_of_ne (by simp [G.O_ne_X j]), hw, minusWeight_O]
      · rcases eq_or_ne c (G.X j) with rfl | hcj
        · rw [hw', update_self]
        · rw [hw', update_of_ne (by simp [hcj]), hw]
          exact minusWeight_of_ne hc hcj
  · have key : ∀ r : EmptyRectB (q + 1),
        (r.rect.chain v : MvPolynomial V K) *
            cellWeight (update (fuseWeight ι κ w) v 1) r.rect.chain = 0 ∨ ∃ n : ℕ,
          ((r.rect.chain v : MvPolynomial V K) *
            cellWeight (update (fuseWeight ι κ w) v 1) r.rect.chain).IsHomogeneous n ∧
          G.totalAlexander (fuseLift ι y₀ r.tgt) =
            G.totalAlexander (fuseLift ι y₀ r.src) + n - 1 ∧
          G.maslov (fuseLift ι y₀ r.tgt) = G.maslov (fuseLift ι y₀ r.src) - 1 + 2 * n := by
      intro r
      refine or_iff_not_imp_left.2 fun h0 => ?_
      rcases RectB.chain_eq_zero_or_eq_one r.rect v with hv0 | hv1
      · exact absurd (by rw [hv0, Int.cast_zero, zero_mul]) h0
      rw [hv1, Int.cast_one, one_mul] at h0 ⊢
      obtain ⟨r', hs, ht, hch, hcw⟩ := exists_fused_rect ι κ hy r fun c hc => by
        rcases RectB.chain_eq_zero_or_eq_one r.rect (fuseIndex ι c, fuseIndex κ (y₀ c))
          with h | h
        · exact h
        · refine absurd (prod_eq_zero (mem_univ (fuseIndex ι c, fuseIndex κ (y₀ c))) ?_) h0
          rw [h, Int.toNat_one, pow_one, update_of_ne ?_]
          · exact hfix c hc
          · intro e
            have hc' := hcol c (Prod.ext_iff.1 e).1
            obtain rfl := hc'
            obtain ⟨l, hl⟩ : ∃ l, ι l = c := ⟨fuseIndex ι c, hcol _ (fuseIndex_apply ι _)⟩
            exact hc ⟨l, hl⟩
      rw [hupd, hcw] at h0 ⊢
      have hj : r'.rect.chain (j, G.X j) = 1 := by rw [hch]; exact hv1
      have hX : ∀ c, r'.rect.chain (c, G.X c) = if c = j then 1 else 0 := fun c => by
        split_ifs with hc
        · rw [hc, hj]
        rcases RectB.chain_eq_zero_or_eq_one r'.rect (c, G.X c) with h | h
        · exact h
        · exact absurd (prod_eq_zero (mem_univ (c, G.X c))
            (by rw [hw', update_of_ne (by simp [hc]), hw, minusWeight_X, h, Int.toNat_one,
              pow_one])) h0
      have hhom : ∀ p, (w' p).IsHomogeneous (if p.2 = G.O p.1 then 1 else 0) := fun p => by
        rcases eq_or_ne p (j, G.X j) with rfl | hp
        · rw [hw', update_self, if_neg (G.O_ne_X j).symm]
          exact isHomogeneous_one _ _
        · rw [hw', update_of_ne hp]
          exact G.isHomogeneous_minusWeight p
      refine ⟨_, isHomogeneous_cellWeight hhom _, ?_, ?_⟩
      all_goals
        push_cast [fun p => Int.toNat_of_nonneg (r'.rect.chain_nonneg p)]
        simp only [ite_mul, one_mul, zero_mul, Fintype.sum_prod_type, sum_ite_eq', mem_univ,
          if_true]
        rw [← hs, ← ht]
      · have h := FloerAnalysis.Grid.totalAlexander_src_sub_tgt G r'
        simp only [hX, sum_sub_distrib, sum_ite_eq', mem_univ, if_true] at h
        linarith
      · linarith [G.maslov_src r']
    constructor <;> refine isShift_rectMatrix T fun r => (key r).imp id ?_ <;>
      rintro ⟨n, hn, hA, hM⟩ <;> exact ⟨n, hn, by omega⟩

/-- **The interval of a fused grid.**  If every variable is carried by some column, the variables
of the columns that are not alone vanish, the row of every `O` whose successor is alone is alone,
every component meets a column without a variable, and some square-zero matrix with the same
reduction has at most one class over the ring, the homology with all variables at zero fills one
interval, read off the Euler characteristic, unless this vanishes. -/
theorem exists_fused_interval (hq : 0 < q)
    (hsurj : ∀ u, ∃ i, ν i = some u)
    (halone : ∀ i, ν (G.next i) ≠ none →
      (∀ c, fuseIndex ι c = fuseIndex ι (G.next i) → c = G.next i) ∧
        ∀ c, fuseIndex κ c = fuseIndex κ (G.O i) → c = G.O i)
    (hcomp : ∀ i, ∃ i₀, ν i₀ = none ∧ G.comp i = G.comp i₀)
    (D : Matrix (Equiv.Perm (Fin (q + 1))) (Equiv.Perm (Fin (q + 1))) (MvPolynomial V K))
    (hDD : D * D = 0)
    (hD : D.map constantCoeff =
      (weightedMatrix T (fuseWeight ι κ (G.minusWeight ν K))).map constantCoeff)
    [Module.Finite K (↥(LinearMap.ker (D.vecMulLinear.restrictScalars K)) ⧸
      (LinearMap.range (D.vecMulLinear.restrictScalars K)).comap
        (LinearMap.ker (D.vecMulLinear.restrictScalars K)).subtype)]
    (hone : finrank K (↥(LinearMap.ker (D.vecMulLinear.restrictScalars K)) ⧸
      (LinearMap.range (D.vecMulLinear.restrictScalars K)).comap
        (LinearMap.ker (D.vecMulLinear.restrictScalars K)).subtype) ≤ 1)
    (hne : ∑ x, ((G.maslov (fuseLift ι y₀ x)).negOnePow : ℤ) •
      (LaurentPolynomial.T (G.totalAlexander (fuseLift ι y₀ x)) : LaurentPolynomial ℤ) ≠ 0) :
    ∃ h₀ s₀ : ℤ, (∀ p : ℤ × ℤ, finrank K (SpecialisedHomology
        (weightedMatrix T (fuseWeight ι κ (G.minusWeight ν K)))
        (fun x => G.maslov (fuseLift ι y₀ x)) (fun x => G.totalAlexander (fuseLift ι y₀ x)) p) =
        if p.1 = h₀ ∧ p.2 ≤ s₀ then (Fintype.card V).choose (s₀ - p.2).toNat else 0) ∧
      ∑ x, ((G.maslov (fuseLift ι y₀ x)).negOnePow : ℤ) •
          (LaurentPolynomial.T (G.totalAlexander (fuseLift ι y₀ x)) : LaurentPolynomial ℤ) =
        ((h₀ + s₀).negOnePow : ℤ) • (LaurentPolynomial.T s₀ *
          (1 - LaurentPolynomial.T (-1)) ^ Fintype.card V) := by
  classical
  obtain ⟨h1, h2⟩ := G.isShift_fused (ν := ν) (K := K) ι κ hy hfix T
  set M := weightedMatrix T (fuseWeight ι κ (G.minusWeight ν K)) with hM
  let Null : MvPolynomial V K → Prop := fun P => ∃ H, M * H + H * M = P • 1 ∧
    IsShift (fun x => G.maslov (fuseLift ι y₀ x) - G.totalAlexander (fuseLift ι y₀ x))
      (fun x => G.maslov (fuseLift ι y₀ x) - G.totalAlexander (fuseLift ι y₀ x)) 0 H ∧
    IsShift (fun x => G.totalAlexander (fuseLift ι y₀ x))
      (fun x => G.totalAlexander (fuseLift ι y₀ x)) (-1) H
  have hnone : ∀ i, ν i = none → Null ((ν i).elim 0 MvPolynomial.X) := fun i hi =>
    ⟨0, by simp [hi], fun x y e he => absurd (by simp) he, fun x y e he => absurd (by simp) he⟩
  have hstep : ∀ i, Null ((ν i).elim 0 MvPolynomial.X) →
      Null ((ν (G.next i)).elim 0 MvPolynomial.X) := by
    rintro i ⟨H, hE, hh, hA⟩
    by_cases hn : ν (G.next i) = none
    · exact hnone _ hn
    obtain ⟨hc, hr⟩ := halone i hn
    have hX : G.X (G.next i) = G.O i := by rw [G.next_apply, Equiv.apply_symm_apply]
    obtain ⟨H', hE', hh', hA'⟩ := G.exists_fused_homotopy (ν := ν) (K := K) ι κ hy hfix T hX hq hc
      (by rw [hX]; exact hr)
    refine ⟨H + -H', ?_, hh.add fun x y e he => hh' x y e ?_, hA.add fun x y e he => hA' x y e ?_⟩
    · rw [mul_add, add_mul, Matrix.mul_neg, Matrix.neg_mul, add_add_add_comm, hE, ← neg_add, hE',
        ← sub_eq_add_neg, ← sub_smul, sub_sub_cancel]
    · simpa [Matrix.neg_apply] using he
    · simpa [Matrix.neg_apply] using he
  have hall : ∀ i, Null ((ν i).elim 0 MvPolynomial.X) := by
    intro i
    obtain ⟨i₀, hi₀, hc⟩ := hcomp i
    obtain ⟨m, rfl⟩ := (Quotient.exact hc.symm :
      Equiv.Perm.SameCycle G.next i₀ i).exists_nat_pow_eq
    clear hc
    induction m with
    | zero => exact hnone _ hi₀
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hstep _ ih
  refine exists_specialisedHomology_interval (weightedMatrix_fused_mul_self ι κ hy hfix T) h1 h2
    (fun u => ?_) (fun B => ?_) hne
  · obtain ⟨i, hi⟩ := hsurj u
    have h := hall i
    simp only [hi, Option.elim] at h
    exact h
  · refine (sum_finrank_specialisedHomology_le M _ _ (fun x y h => ?_) B).trans ?_
    · have e1 := h1 x y 0 h
      have e2 := h2 x y 0 h
      simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, sum_const_zero, sub_zero] at e1 e2
      omega
    · rw [← hD]
      exact (finrank_specialised_le D hDD).trans
        ((Nat.mul_le_mul_left _ hone).trans (mul_one _).le)

end Grid.Diagram
