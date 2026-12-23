/-
Lemmas only: the number of points of a grid state inside a tile, and potentials for weights on
the cells.
-/
import Canon.Grid.Homology
import Canon.Lemmas.Grid.GradingRect
import Canon.Lemmas.Grid.Diagram

/-!
# Points of a state inside a tile

A *tile* is an embedded rectangle of the torus whose four corners are centres of cells; it is
recorded by a `Grid.RectB`, `left` and `right` being the columns and `bottom` and `top` the rows of
the four corner cells.  The lattice points inside it are those `(i, j)` with `i` in the cyclic
interval `(left, right]` and `j` in `(bottom, top]`.

* `Grid.EmptyRectB.tileCount_src_sub_tgt`: across an empty rectangle the number of points inside
  a tile changes by the signed count of the corners of the tile that lie on the rectangle.
* `Grid.Diagram.exists_potential`: for a diagram of a knot, every integer weight on the cells is
  the drop of a function on the states across every rectangle without marks.
-/

namespace Grid

variable {n : ℕ}

/-- The index `i` lies on the cyclic interval from `a` (excluded) to `b` (included). -/
def InTileArc (a b i : Fin n) : Prop := InOpenArc a b i ∨ i = b

/-- Membership in a cyclic interval open at its start is decidable. -/
instance (a b i : Fin n) : Decidable (InTileArc a b i) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The difference of the indicator of a tile interval at two indices, through the two ends of
the tile. -/
theorem inTileArc_sub {a b : Fin n} (hab : a ≠ b) {L R : Fin n} (hLR : L ≠ R) :
    ((if InTileArc a b L then 1 else 0) - (if InTileArc a b R then 1 else 0) : ℤ) =
      (if InArc L R b then 1 else 0) - (if InArc L R a then 1 else 0) := by
  unfold InTileArc InOpenArc InArc
  split_ifs <;> omega

/-- The columns of the points of the state `x` inside the tile `T`. -/
def tileColumns (T : RectB n) (x : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => InTileArc T.left T.right i ∧ InTileArc T.bottom T.top (x i)

/-- The signed sum of a function on the cells over the four corner cells of a tile. -/
def cornerSum (T : RectB n) (f : Fin n × Fin n → ℤ) : ℤ :=
  f (T.left, T.bottom) + f (T.right, T.top) - f (T.left, T.top) - f (T.right, T.bottom)

/-- The signs of the corners of a tile, as a function on the cells. -/
def cornerChain (T : RectB n) (p : Fin n × Fin n) : ℤ :=
  cornerSum T fun q => if q = p then 1 else 0

/-- The signed sum over the corners is the pairing with the chain of the corners. -/
theorem cornerSum_eq_sum (T : RectB n) (f : Fin n × Fin n → ℤ) :
    cornerSum T f = ∑ p, cornerChain T p * f p := by
  simp only [cornerChain, cornerSum, sub_mul, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Across an empty rectangle the number of points inside a tile changes by the signed count of
the corners of the tile on the rectangle. -/
theorem EmptyRectB.tileCount_src_sub_tgt (r : EmptyRectB n) (T : RectB n) :
    ((tileColumns T r.src).card : ℤ) - (tileColumns T r.tgt).card =
      cornerSum T r.rect.chain := by
  have hc : ∀ x : Equiv.Perm (Fin n), ((tileColumns T x).card : ℤ) =
      ∑ i, (if InTileArc T.left T.right i then 1 else 0) *
        (if InTileArc T.bottom T.top (x i) then 1 else 0) := by
    intro x
    unfold tileColumns
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ite_and]
    split_ifs <;> simp
  rw [hc, hc, r.sum_src_sub_sum_tgt fun i v =>
    (if InTileArc T.left T.right i then 1 else 0) * (if InTileArc T.bottom T.top v then 1 else 0)]
  have h1 := inTileArc_sub T.left_ne_right r.rect.left_ne_right
  have h2 := inTileArc_sub T.bottom_ne_top r.rect.bottom_ne_top
  have e : ∀ p q p' q' : ℤ, p * q + p' * q' - p * q' - p' * q = (p - p') * (q - q') :=
    fun _ _ _ _ => by ring
  rw [e, h1, h2]
  unfold cornerSum RectB.chain
  simp only [ite_and]
  split_ifs <;> norm_num

namespace Diagram

variable (G : Diagram n)

/-- On a permutation of one cycle, every function of total zero is a difference `u ∘ σ - u`. -/
theorem exists_difference_eq (hG : ∀ i j, G.comp i = G.comp j) (e : Fin n → ℤ)
    (he : ∑ i, e i = 0) : ∃ u : Fin n → ℤ, ∀ i, u (G.next i) - u i = e i := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  have hreach : ∀ i, ∃ q : ℕ, (G.next ^ q) i₀ = i := by
    intro i
    have h : Equiv.Perm.SameCycle G.next i₀ i := Quotient.exact (hG i₀ i)
    exact h.exists_nat_pow_eq
  let q : Fin n → ℕ := fun i => Nat.find (hreach i)
  refine ⟨fun i => ∑ p ∈ Finset.range (q i), e ((G.next ^ p) i₀), ?_⟩
  have hstep : ∀ i, G.next i ≠ i₀ → q (G.next i) = q i + 1 := by
    intro i hi
    have hsucc : (G.next ^ (q i + 1)) i₀ = G.next i := by
      rw [pow_succ', Equiv.Perm.mul_apply, Nat.find_spec (hreach i)]
    refine le_antisymm (Nat.find_min' _ hsucc) ?_
    rcases Nat.eq_zero_or_pos (q (G.next i)) with h0 | hpos
    · exact absurd ((Nat.find_eq_zero (hreach (G.next i))).1 h0) (by
        rw [pow_zero, Equiv.Perm.one_apply]
        exact fun h => hi h.symm)
    · obtain ⟨p, hp⟩ : ∃ p, q (G.next i) = p + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      have hs := Nat.find_spec (hreach (G.next i))
      change (G.next ^ q (G.next i)) i₀ = _ at hs
      rw [hp, pow_succ', Equiv.Perm.mul_apply] at hs
      have : q i ≤ p := Nat.find_min' _ (G.next.injective hs)
      omega
  set u : Fin n → ℤ := fun i => ∑ p ∈ Finset.range (q i), e ((G.next ^ p) i₀) with hu
  have hoff : ∀ i, G.next i ≠ i₀ → u (G.next i) - u i - e i = 0 := by
    intro i hi
    simp only [hu, hstep i hi, Finset.sum_range_succ]
    rw [show (G.next ^ q i) i₀ = i from Nat.find_spec (hreach i)]
    ring
  intro i
  by_cases hi : G.next i = i₀
  · have h := Fintype.sum_eq_single (f := fun j => u (G.next j) - u j - e j) i fun j hj =>
      hoff j fun h => hj (G.next.injective (h.trans hi.symm))
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp G.next u, he] at h
    simp only [sub_self] at h
    linarith
  · linarith [hoff i hi]

/-- For a diagram of a knot, every integer weight on the cells is the drop of a function on the
states across every empty rectangle that contains no decoration. -/
theorem exists_potential (hG : ∀ i j, G.comp i = G.comp j) (w : Fin n × Fin n → ℤ) :
    ∃ Φ : Equiv.Perm (Fin n) → ℤ, ∀ r : EmptyRectB n, (∀ i, r.rect.chain (i, G.X i) = 0) →
      (∀ i, r.rect.chain (i, G.O i) = 0) →
        Φ r.src - Φ r.tgt = ∑ p, r.rect.chain p * w p := by
  classical
  obtain ⟨u, hu⟩ := G.exists_difference_eq hG
    (fun i => (∑ j, w (i, j)) - ∑ l, w (l, G.O i)) (by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp G.O (fun j => ∑ l, w (l, j)), sub_eq_zero]
      exact Finset.sum_comm)
  set v : Fin n → ℤ := fun i => -(∑ j, w (i, j)) - u i with hv
  set w' : Fin n → Fin n → ℤ := fun i j =>
    w (i, j) + (if j = G.X i then u i else 0) + (if j = G.O i then v i else 0) with hw'
  have hcol : ∀ i, ∑ j, w' i j = 0 := by
    intro i
    simp only [hw', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hv]
    ring
  have hrow : ∀ j, ∑ i, w' i j = 0 := by
    intro j
    obtain ⟨m, rfl⟩ := G.O.surjective j
    have h1 : ∑ i, (if G.O m = G.X i then u i else 0) = u (G.next m) := by
      rw [Fintype.sum_eq_single (G.next m)]
      · rw [G.next_apply, Equiv.apply_symm_apply, if_pos rfl]
      · intro i hi
        rw [if_neg]
        intro h
        apply hi
        rw [G.next_apply, h, Equiv.symm_apply_apply]
    have h2 : ∑ i, (if G.O m = G.O i then v i else 0) = v m := by
      rw [Fintype.sum_eq_single m]
      · rw [if_pos rfl]
      · intro i hi
        rw [if_neg (fun h => hi (G.O.injective h).symm)]
    simp only [hw', Finset.sum_add_distrib, h1, hv]
    try simp only [h2]
    linarith [hu m]
  refine ⟨fun x => ∑ i, ∑ p : Fin n × Fin n,
    w' p.1 p.2 * ((if p.1 < i then 1 else 0) * (if p.2 < x i then 1 else 0)), fun r hX hO => ?_⟩
  beta_reduce
  rw [r.sum_src_sub_sum_tgt fun i t => ∑ p : Fin n × Fin n,
    w' p.1 p.2 * ((if p.1 < i then 1 else 0) * (if p.2 < t then 1 else 0))]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hterm : ∀ p : Fin n × Fin n,
      w' p.1 p.2 * ((if p.1 < r.rect.left then 1 else 0) * (if p.2 < r.rect.bottom then 1 else 0))
      + w' p.1 p.2 * ((if p.1 < r.rect.right then 1 else 0) * (if p.2 < r.rect.top then 1 else 0))
      - w' p.1 p.2 * ((if p.1 < r.rect.left then 1 else 0) * (if p.2 < r.rect.top then 1 else 0))
      - w' p.1 p.2 * ((if p.1 < r.rect.right then 1 else 0) * (if p.2 < r.rect.bottom then 1 else 0))
      = r.rect.chain p * w' p.1 p.2
        - (if r.rect.top < r.rect.bottom then 1 else 0)
            * ((if InArc r.rect.left r.rect.right p.1 then 1 else 0) * w' p.1 p.2)
        - (if r.rect.right < r.rect.left then 1 else 0)
            * ((if InArc r.rect.bottom r.rect.top p.2 then 1 else 0) * w' p.1 p.2)
        + (if r.rect.right < r.rect.left then 1 else 0)
            * (if r.rect.top < r.rect.bottom then 1 else 0) * w' p.1 p.2 := by
    intro p
    have h1 : ((if p.1 < r.rect.left then 1 else 0) - (if p.1 < r.rect.right then 1 else 0) : ℤ) =
        -stepDiff r.rect.left r.rect.right p.1 := by
      unfold stepDiff
      split_ifs <;> omega
    have h2 : ((if p.2 < r.rect.bottom then 1 else 0) - (if p.2 < r.rect.top then 1 else 0) : ℤ) =
        -stepDiff r.rect.bottom r.rect.top p.2 := by
      unfold stepDiff
      split_ifs <;> omega
    have hchain : r.rect.chain p = (if InArc r.rect.left r.rect.right p.1 then 1 else 0) *
        (if InArc r.rect.bottom r.rect.top p.2 then 1 else 0) := by
      unfold RectB.chain
      rw [ite_and]
      split_ifs <;> simp
    rw [hchain]
    linear_combination (w' p.1 p.2) * (((if p.2 < r.rect.bottom then 1 else 0)
      - (if p.2 < r.rect.top then 1 else 0) : ℤ)) * h1
      + (w' p.1 p.2) * (-stepDiff r.rect.left r.rect.right p.1) * h2
      + (w' p.1 p.2) * stepDiff r.rect.bottom r.rect.top p.2
        * stepDiff_eq r.rect.left_ne_right p.1
      + (w' p.1 p.2) * ((if InArc r.rect.left r.rect.right p.1 then 1 else 0)
        - (if r.rect.right < r.rect.left then 1 else 0) : ℤ)
        * stepDiff_eq r.rect.bottom_ne_top p.2
  rw [Finset.sum_congr rfl fun p _ => hterm p]
  have z1 : ∑ p : Fin n × Fin n,
      (if InArc r.rect.left r.rect.right p.1 then 1 else 0) * w' p.1 p.2 = 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun i _ => by
      dsimp only
      rw [show (∑ j, (if InArc r.rect.left r.rect.right i then (1 : ℤ) else 0) * w' i j) =
          (if InArc r.rect.left r.rect.right i then (1 : ℤ) else 0) * ∑ j, w' i j from
          (Finset.mul_sum Finset.univ (w' i) _).symm, hcol i, mul_zero]
  have z2 : ∑ p : Fin n × Fin n,
      (if InArc r.rect.bottom r.rect.top p.2 then 1 else 0) * w' p.1 p.2 = 0 := by
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_eq_zero fun j _ => by
      dsimp only
      rw [show (∑ l, (if InArc r.rect.bottom r.rect.top j then (1 : ℤ) else 0) * w' l j) =
          (if InArc r.rect.bottom r.rect.top j then (1 : ℤ) else 0) * ∑ l, w' l j from
          (Finset.mul_sum Finset.univ (fun l => w' l j) _).symm, hrow j, mul_zero]
  have z3 : ∑ p : Fin n × Fin n, w' p.1 p.2 = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [hcol, Finset.sum_const_zero]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, z1, z2, z3,
    mul_zero, sub_zero, add_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨i, j⟩ := p
  by_cases h : r.rect.chain (i, j) = 0
  · rw [h, zero_mul, zero_mul]
  · have h1 : j ≠ G.X i := by
      rintro rfl
      exact h (hX i)
    have h2 : j ≠ G.O i := by
      rintro rfl
      exact h (hO i)
    simp only [hw', if_neg h1, if_neg h2, add_zero]

end Diagram

end Grid
