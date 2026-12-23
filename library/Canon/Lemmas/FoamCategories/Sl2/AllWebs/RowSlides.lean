/-
Rows of a closed web that move past a repeated level.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Drawing
import Canon.Lemmas.FoamCategories.Sl2.Webs.MoveValues
import Canon.Lemmas.FoamCategories.Sl2.Webs.Stretches

/-!
# Rows move past a repeated level

In a closed web the bricks of one row repeat the heights of the row below it.  They can be given the
heights of the row above it, one after the other from right to left: what lies between the two rows
moves down past the repeated level.  Each of these membranes is an isotopy, and its weight is one
for all colourings.  So together they act on colourings by a bijection, and the membranes back, from
left to right, act by its inverse.

* `FoamCat.Sl2.IsDrawnEquiv`: foams that act by a bijection of colourings, and foams back.
* `FoamCat.Sl2.specialValue_stepWeight_slid`: the weights.
* `FoamCat.Sl2.exists_rowEquiv`: **rows move past a repeated level.**
-/

open GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {H H' : ℤ × ℤ →₀ ℤ}
  {R : Set (ℤ × ℤ)} {p : ℤ × ℤ} {k : Fin 6} {i j c : ℤ}

/-- Two lists of elementary foams lead from the web of `H` to that of `H'` and back, in degree zero,
and act on colourings by the bijection `e` and by its inverse. -/
structure IsDrawnEquiv (φ : MvPolynomial (Fin 2) ℤ →+* K) (R : Set (ℤ × ℤ)) (l l' : List Move)
    (e : HeightFamily H 2 ≃ HeightFamily H' 2) : Prop where
  /-- The foams. -/
  exists_isComposite : ∃ T : Continuation H H', IsComposite R l T 0
  /-- The foams back. -/
  exists_isComposite_symm : ∃ T : Continuation H' H, IsComposite R l' T 0
  /-- Their operator. -/
  apply : ∀ (a : HeightFamily H 2) (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K),
    moveHom φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod v a.1 = v (e a).1
  /-- The operator back. -/
  symm_apply : ∀ (a : HeightFamily H 2) (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K),
    moveHom φ (l'.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod v (e a).1 = v a.1

/-- Nothing happens. -/
theorem IsDrawnEquiv.refl : IsDrawnEquiv φ R [] [] (.refl (HeightFamily H 2)) :=
  ⟨⟨_, .nil⟩, ⟨_, .nil⟩, fun a v => by simp, fun a v => by simp⟩

/-- One after the other. -/
theorem IsDrawnEquiv.trans {H'' : ℤ × ℤ →₀ ℤ} {l l' m m' : List Move}
    {e : HeightFamily H 2 ≃ HeightFamily H' 2} {f : HeightFamily H' 2 ≃ HeightFamily H'' 2}
    (h : IsDrawnEquiv φ R l l' e) (h' : IsDrawnEquiv φ R m m' f) :
    IsDrawnEquiv φ R (l ++ m) (m' ++ l') (e.trans f) := by
  obtain ⟨⟨T, hT⟩, ⟨T', hT'⟩, h₁, h₂⟩ := h
  obtain ⟨⟨S, hS⟩, ⟨S', hS'⟩, h₃, h₄⟩ := h'
  refine ⟨⟨_, by simpa using hT.trans hS⟩, ⟨_, by simpa using hS'.trans hT'⟩, fun a v => ?_,
    fun a v => ?_⟩
  · rw [List.map_append, List.prod_append, map_mul, Module.End.mul_apply, h₁, h₃]
    rfl
  · rw [List.map_append, List.prod_append, map_mul, Module.End.mul_apply, Equiv.trans_apply, h₄, h₂]

/-! ### One brick -/

/-- The exponents of a membrane and of the membrane back, at a brick whose neighbours on each side
are level: the heights of the first pigment are `x` above, `0` below, `l` on the left and `r` on the
right, and those of the second one are `x' + s`, `s`, `l' + s` and `r' + s`. -/
theorem slide_exponents : ∀ s ∈ Finset.Icc (0 : ℤ) 1,
    ∀ x ∈ Finset.Icc (-1 : ℤ) 1, ∀ x' ∈ Finset.Icc (-1 : ℤ) 1, IsJump x x' →
    ∀ r ∈ Finset.Icc (-1 : ℤ) 1, ∀ r' ∈ Finset.Icc (-1 : ℤ) 1, IsJump r r' →
      IsJump (r - x) (r' - x') →
    ∀ l ∈ Finset.Icc (-1 : ℤ) 1, ∀ l' ∈ Finset.Icc (-1 : ℤ) 1, IsJump l l' →
      IsJump (x - l) (x' - l') →
      let G := ![x, r, r, 0, l, l]
      let F := ![x' + s, r' + s, r' + s, s, l' + s, l' + s]
      (Even (ringTurn G 0 x + ringEuler G F 0 s x (x' + s)) ∧
        ringTurn (fun k => G k - F k) (0 - s) (x - (x' + s)) = 0) ∧
      Even (ringTurn G x 0 + ringEuler G F x (x' + s) 0 s) ∧
        ringTurn (fun k => G k - F k) (x - (x' + s)) (0 - s) = 0 := by
  decide +kernel

/-- The brick `(i, j + 1)` has the height of the one below it, and its two neighbours on each side
are level. -/
structure IsLevelAt (H : ℤ × ℤ →₀ ℤ) (i j : ℤ) : Prop where
  /-- The brick below. -/
  below : H (i, j + 2) = H (i, j + 1)
  /-- The neighbours on the left. -/
  left : H (i - 1, j + 2) = H (i - 1, j + 1)
  /-- The neighbours on the right. -/
  right : H (i + 1, j + 1) = H (i + 1, j)

/-- The brick can get the height of the one above it. -/
theorem IsLevelAt.canSlide (h : IsLevelAt H i j) : CanSlide H i j :=
  ⟨h.below, .inl h.left, .inl h.right⟩

/-- **The weights** of the membrane that gives the brick the height of the one above it, and of the
membrane back, are one. -/
theorem specialValue_stepWeight_slid (hφ : φ (X 0) ≠ φ (X 1)) (h : IsLevelAt H i j)
    (b : HeightFamily H 2) :
    specialValue φ (stepWeight (i, j + 1) b.1 (slideEquiv h.canSlide b).1) = 1 ∧
      specialValue φ (stepWeight (i, j + 1) (slideEquiv h.canSlide b).1 b.1) = 1 := by
  obtain ⟨G, hG, h₁, h₃⟩ := b.2.exists_ring (i, j + 1)
  have hn : ∀ k, G 0 k + G 1 k = H (hexNeighbour (i, j + 1) k) - H (i, j + 1) := fun k => by
    have hsum : ∀ q, H q = b.1 0 q + b.1 1 q := fun q => by
      simpa [Fin.sum_univ_two] using (DFunLike.congr_fun b.2.1 q).symm
    rw [hsum, hsum, hG, hG]
    ring
  have ring : ∀ x k, G x k = ![G x 0, G x 1, G x 1, 0, G x 5, G x 5] k := by
    have l₂ := (h₃ 2).2.2
    have l₃ := (h₁ 3).2.2
    have l₅ := (h₃ 5).2.2
    have hn₁ := hn 1
    have hn₂ := hn 2
    have hn₃ := hn 3
    have hn₄ := hn 4
    have hn₅ := hn 5
    simp only [hexNeighbour, Matrix.cons_val, show j + 1 - 1 = j by ring,
      show j + 1 + 1 = j + 2 by ring, h.below, h.left, h.right] at hn₁ hn₂ hn₃ hn₄ hn₅
    simp only [show (2 : Fin 6) - 1 = 1 by decide, show (5 : Fin 6) - 1 = 4 by decide] at l₂ l₅
    intro x k
    fin_cases x <;> fin_cases k <;> simp <;> omega
  have mem : ∀ k, G 0 k ∈ Finset.Icc (-1 : ℤ) 1 ∧ G 1 k ∈ Finset.Icc (-1 : ℤ) 1 := fun k =>
    ⟨Finset.mem_Icc.2 (h₁ k).1, Finset.mem_Icc.2 (h₁ k).2.1⟩
  have key := slide_exponents (b.1 1 (i, j + 1) % 2) (Finset.mem_Icc.2 (by omega)) _ (mem 0).1 _
    (mem 0).2 (h₁ 0) _ (mem 1).1 _ (mem 1).2 (h₁ 1) (h₃ 1) _ (mem 5).1 _ (mem 5).2 (h₁ 5) (h₃ 0)
  have hd : ∀ z, z + b.1 1 (i, j + 1) = z + b.1 1 (i, j + 1) % 2 + 2 * (b.1 1 (i, j + 1) / 2) :=
    fun z => by rw [add_assoc, Int.emod_add_mul_ediv]
  have hF : ∀ k, b.1 1 (hexNeighbour (i, j + 1) k) = ![G 1 0 + b.1 1 (i, j + 1) % 2,
      G 1 1 + b.1 1 (i, j + 1) % 2, G 1 1 + b.1 1 (i, j + 1) % 2, b.1 1 (i, j + 1) % 2,
      G 1 5 + b.1 1 (i, j + 1) % 2, G 1 5 + b.1 1 (i, j + 1) % 2] k +
        2 * (b.1 1 (i, j + 1) / 2) := fun k => by
    rw [hG, ring 1 k]
    fin_cases k <;> simp [hd]
  have hs : ∀ x k, (slideEquiv h.canSlide b).1 x (hexNeighbour (i, j + 1) k) =
      b.1 x (hexNeighbour (i, j + 1) k) := fun x k => by
    rw [slideEquiv_apply, copyValue_apply, if_neg (hexNeighbour_ne _ k)]
  have hs' : ∀ x, (slideEquiv h.canSlide b).1 x (i, j + 1) = G x 0 + b.1 x (i, j + 1) := fun x => by
    rw [slideEquiv_apply, copyValue_apply, if_pos rfl, ← hG]
    simp [hexNeighbour]
  constructor
  · rw [Brick.specialValue_stepWeight hφ hs (fun k => by rw [hG, ring 0 k]) hF (zero_add _).symm
      (Int.emod_add_mul_ediv _ _).symm (hs' 0) ((hs' 1).trans (hd _)), key.1.1.neg_one_zpow,
      key.1.2]
    simp
  · rw [Brick.specialValue_stepWeight hφ (fun x k => (hs x k).symm)
      (fun k => by rw [hs, hG, ring 0 k]) (fun k => (hs 1 k).trans (hF k)) (hs' 0)
      ((hs' 1).trans (hd _)) (zero_add _).symm (Int.emod_add_mul_ediv _ _).symm,
      key.2.1.neg_one_zpow, key.2.2]
    simp

/-- Where the height is level across a side of a brick, so is every pigment. -/
theorem apply_hexNeighbour_eq (h : H (hexNeighbour p k) = H p) (b : HeightFamily H 2) (x : Fin 2) :
    b.1 x (hexNeighbour p k) = b.1 x p := by
  obtain ⟨τ, hτ, e⟩ := exists_jump_hexSide p k
  have := b.2.jump_eq_zero x (s := hexSide p k) (by rw [e, h, sub_self, mul_zero])
  rw [e] at this
  rcases hτ with rfl | rfl <;> omega

/-- A membrane after which a brick has the height of a neighbour leads from each colouring to one
colouring.  If its weight is one, it acts so. -/
theorem moveOp_membrane_eq (hc : c ≠ 0) (hH' : H' = H + single p c)
    (hk : H' (hexNeighbour p k) = H' p) {b : HeightFamily H 2} {a : HeightFamily H' 2}
    (hoff : ∀ x, ∀ r ≠ p, a.1 x r = b.1 x r) (hw : specialValue φ (stepWeight p b.1 a.1) = 1)
    (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) : moveOp φ (.membrane p c) v b.1 = v a.1 := by
  have hne := hexNeighbour_ne p k
  rw [moveOp_membrane_apply hc hH', Finset.sum_eq_single a]
  · rw [stepMatrix, if_pos, hw, one_mul]
    refine fun x => Finsupp.ext fun r => ?_
    rcases eq_or_ne r p with rfl | hr
    · have h : b.1 x (hexNeighbour r k) - b.1 x r = 0 ∨
          b.1 x (hexNeighbour r k) - b.1 x r = c.sign := by
        have hc' : H (hexNeighbour r k) - H r = c := by
          rw [hH', Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hne] at hk
          omega
        obtain ⟨τ, hτ, e⟩ := exists_jump_hexSide r k
        have h := b.2.2 x (hexSide r k)
        rw [e, e, Int.sign_mul] at h
        rw [← hc', ← neg_sub (H r), Int.sign_neg]
        rcases hτ with rfl | rfl <;> simp at h <;> omega
      rw [← hoff x _ hne, apply_hexNeighbour_eq hk a x] at h
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      split_ifs <;> omega
    · rw [hoff x r hr, Finsupp.add_apply, Finsupp.single_eq_of_ne hr, add_zero]
  · intro a' _ hne'
    rw [stepMatrix, if_neg, zero_mul]
    refine fun h => hne' (Subtype.ext (funext fun x => Finsupp.ext fun r => ?_))
    have hoff' : ∀ r ≠ p, a'.1 x r = b.1 x r := fun r hr => by
      rw [h x, Finsupp.add_apply, Finsupp.single_eq_of_ne hr, add_zero]
    rcases eq_or_ne r p with rfl | hr
    · rw [← apply_hexNeighbour_eq hk a x, ← apply_hexNeighbour_eq hk a' x, hoff x _ hne,
        hoff' _ hne]
    · rw [hoff x r hr, hoff' r hr]
  · simp

/-- A membrane of degree zero can be drawn. -/
theorem exists_isComposite_membrane (hp : p ∈ R) (hc₀ : c ≠ 0) (hc : c.natAbs ≤ 2)
    (hH' : H' = H + single p c) (hd : Odd c → thinDegree H p = 0) :
    ∃ T : Continuation H H', IsComposite R [.membrane p c] T 0 := by
  subst hH'
  obtain ⟨S, hS⟩ := exists_membrane H p hc₀
  have hc' := Int.abs_eq_natAbs c
  have := (IsComposite.nil (R := R)).membrane hp (c := c) (by omega) rfl hS
  rw [zero_add, ite_eq_right_iff.2 fun h' => hd (by rw [Int.odd_iff]; omega)] at this
  exact ⟨_, this⟩

/-- The membrane that gives a brick the height of the one above it, and the membrane back. -/
theorem IsLevelAt.isDrawnEquiv (h : IsLevelAt H i j) (hφ : φ (X 0) ≠ φ (X 1))
    (hc : H (i, j) - H (i, j + 1) = c) (hc₀ : c ≠ 0) (hc₂ : c.natAbs ≤ 2) (hR : (i, j + 1) ∈ R) :
    IsDrawnEquiv φ R [.membrane (i, j + 1) c] [.membrane (i, j + 1) (-c)]
      (slideEquiv h.canSlide) := by
  have hH : slid H i j = H + single (i, j + 1) c := by rw [slid, copyValue, hc]
  have hH' : H = slid H i j + single (i, j + 1) (-c) := by
    rw [hH, add_assoc, ← Finsupp.single_add]
    simp
  have hd : Odd c → thinDegree H (i, j + 1) = 0 := fun ho =>
    thinDegree_eq_zero_of_odd (x := H (i, j)) (r := H (i + 1, j)) (y := H (i, j + 1))
      (l := H (i - 1, j + 1)) (fun k => by
        fin_cases k <;>
          simp [hexNeighbour, h.right, h.left, h.below, show j + 1 + 1 = j + 2 by ring])
      (by rwa [← neg_sub, odd_neg, hc])
  have hoff : ∀ (a : HeightFamily H 2) x, ∀ r ≠ (i, j + 1),
      (slideEquiv h.canSlide a).1 x r = a.1 x r := fun a x r hr => by
    rw [slideEquiv_apply, copyValue_apply, if_neg hr]
  have h₀ : hexNeighbour (i, j + 1) 0 = (i, j) := by simp [hexNeighbour]
  have h₃ : hexNeighbour (i, j + 1) 3 = (i, j + 2) := by simp [hexNeighbour, add_assoc]
  refine ⟨exists_isComposite_membrane hR hc₀ hc₂ hH hd, exists_isComposite_membrane hR
    (neg_ne_zero.2 hc₀) (by omega) hH' fun ho => ?_, fun a v => ?_, fun a v => ?_⟩
  · rw [hH, thinDegree_add_single]
    exact hd (odd_neg.1 ho)
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, moveHom_ι]
    refine moveOp_membrane_eq (k := 0) hc₀ hH ?_ (hoff a) (specialValue_stepWeight_slid hφ h a).1 v
    rw [h₀, copyValue_apply, copyValue_apply, if_pos rfl, if_neg (by simp)]
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, moveHom_ι]
    exact moveOp_membrane_eq (k := 3) (neg_ne_zero.2 hc₀) hH' (by rw [h₃, h.below])
      (fun x r hr => (hoff a x r hr).symm) (specialValue_stepWeight_slid hφ h a).2 v

/-! ### Rows -/

/-- The membranes of a row with one more column on the left. -/
theorem row_single_add {r : AllWebs.Row} (hi : ∀ k ∈ r.support, i < k) (hc : c ≠ 0) (j : ℤ) :
    AllWebs.rowDown (single i c + r) j = AllWebs.rowDown r j ++ [.membrane (i, j) c] ∧
      AllWebs.rowUp (single i c + r) j = .membrane (i, j) (-c) :: AllWebs.rowUp r j := by
  have hi' : i ∉ r.support := fun h => (hi i h).false
  have hv : ∀ k ∈ r.support, (single i c + r) k = r k := fun k hk => by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (hi k hk).ne', zero_add]
  have hvi : (single i c + r) i = c := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.1 hi', add_zero]
  have hdown : (Finset.cons i r.support hi').sort (· ≥ ·) = r.support.sort (· ≥ ·) ++ [i] := by
    rw [show Finset.cons i r.support hi' = (r.support.sort (· ≥ ·) ++ [i]).toFinset by
      ext; simp, List.toFinset_sort]
    · simpa [List.pairwise_append] using fun k hk => (hi k (by simpa using hk)).le
    · simpa [List.nodup_append] using fun k hk => by
        rintro rfl
        exact hi' (by simpa using hk)
  constructor
  · rw [AllWebs.rowDown, Finsupp.support_single_add hi' hc, hdown, List.map_append, AllWebs.rowDown]
    congr 1
    · exact List.map_congr_left fun k hk => by rw [hv k (by simpa using hk)]
    · rw [List.map_singleton, hvi]
  · rw [AllWebs.rowUp, Finsupp.support_single_add hi' hc,
      Finset.sort_cons _ fun k hk => (hi k hk).le, List.map_cons, hvi, AllWebs.rowUp]
    congr 1
    exact List.map_congr_left fun k hk => by rw [hv k (by simpa using hk)]

/-- **Rows move past a repeated level.**  Near the columns in which the row `r` changes the heights,
the bricks `(i, j + 1)` of the web of `H` repeat the level below them, and the row `r` leads from
them to the level above.  In the web of `H'` the row has moved down, so they repeat the level above.
The colourings of both webs correspond.  The membranes that move the row down act by this bijection,
and those that move it up by its inverse. -/
theorem exists_rowEquiv (hφ : φ (X 0) ≠ φ (X 1)) {r : AllWebs.Row}
    (hr : ∀ i ∈ r.support, (r i).natAbs ≤ 2)
    (below : ∀ i ∈ r.support, H (i, j + 2) = H (i, j + 1) ∧ H (i - 1, j + 2) = H (i - 1, j + 1))
    (above : ∀ i ∈ r.support, H (i, j) = H (i, j + 1) + r i ∧
      H (i + 1, j) = H (i + 1, j + 1) + r (i + 1))
    (hH' : ∀ p, H' p = H p + if p.2 = j + 1 then r p.1 else 0)
    (hR : ∀ i ∈ r.support, (i, j + 1) ∈ R) :
    ∃ e : HeightFamily H 2 ≃ HeightFamily H' 2,
      (∀ a x p, (e a).1 x p =
        if p.2 = j + 1 ∧ p.1 ∈ r.support then a.1 x (p.1, j) else a.1 x p) ∧
      IsDrawnEquiv φ R (AllWebs.rowDown r (j + 1)) (AllWebs.rowUp r (j + 1)) e := by
  induction r using Finsupp.induction_on_min generalizing H' with
  | zero =>
    obtain rfl : H' = H := Finsupp.ext fun p => by simpa using hH' p
    exact ⟨.refl _, fun a x p => by simp, by simpa [AllWebs.rowDown, AllWebs.rowUp] using .refl⟩
  | single_add i c r hi hc ih =>
    have hi' : i ∉ r.support := fun h => (hi i h).false
    have hv : ∀ k, i < k → (single i c + r) k = r k := fun k hk => by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hk.ne', zero_add]
    have h0 : ∀ k ≤ i, r k = 0 := fun k hk => Finsupp.notMem_support_iff.1 fun h =>
      (hi k h).not_ge hk
    have hvi : (single i c + r) i = c := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, h0 i le_rfl, add_zero]
    rw [Finsupp.support_single_add hi' hc, Finset.forall_mem_cons] at hr below above hR
    rw [hvi, hv _ (lt_add_one i)] at above
    obtain ⟨H₁, hH₁⟩ : ∃ H₁ : ℤ × ℤ →₀ ℤ, H' = H₁ + single (i, j + 1) c :=
      ⟨H' - single (i, j + 1) c, by simp⟩
    have h₁ : ∀ p, H₁ p = H p + if p.2 = j + 1 then r p.1 else 0 := fun p => by
      have h := hH' p
      simp only [hH₁, Finsupp.add_apply, Finsupp.single_apply, Prod.ext_iff] at h
      split_ifs at h ⊢ <;> omega
    obtain ⟨e, he, h⟩ := ih (fun k hk => hv k (hi k hk) ▸ hr.2 k hk) below.2 (fun k hk => by
      rw [← hv k (hi k hk), ← hv (k + 1) (by have := hi k hk; omega)]
      exact above.2 k hk) h₁ hR.2
    have hlevel : IsLevelAt H₁ i j := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [h₁, h₁] <;> simp
      · rw [h0 i le_rfl, add_zero]
        exact below.1.1
      · rw [h0 (i - 1) (by omega), add_zero]
        exact below.1.2
      · exact above.1.2.symm
    have hc' : H₁ (i, j) - H₁ (i, j + 1) = c := by
      rw [h₁, h₁, above.1.1]
      simp [h0 i le_rfl]
    obtain rfl : H' = slid H₁ i j := by rw [hH₁, slid, copyValue, hc']
    refine ⟨e.trans (slideEquiv hlevel.canSlide), fun a x p => ?_, ?_⟩
    · rw [Equiv.trans_apply, slideEquiv_apply, copyValue_apply, he, he,
        Finsupp.support_single_add hi' hc]
      by_cases hp : p.2 = j + 1 <;> by_cases hpi : p.1 = i <;> simp [Prod.ext_iff, hp, hpi]
    · rw [(row_single_add hi hc _).1, (row_single_add hi hc _).2]
      exact h.trans (hlevel.isDrawnEquiv hφ hc' hc (hvi ▸ hr.1) hR.1)

end FoamCat.Sl2
