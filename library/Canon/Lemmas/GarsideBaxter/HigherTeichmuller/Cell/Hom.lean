/-
The representation of a point of the cell.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Cycle
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Eigenframe
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.SymmetricWord

/-!
# The representation of a point of the cell

The pairings of the developed polygon and the twist of the two monodromies satisfy the relation
of the symmetric word, so they give a homomorphism of the group of the closed surface.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.cycleDiagonal`: the eigenvalues of a monodromy.
* `GarsideBaxter.HigherTeichmuller.cellTwist`: the gluing element of the two monodromies.
* `GarsideBaxter.HigherTeichmuller.sidePairing`: the element of the group that pairs a side.
* `GarsideBaxter.HigherTeichmuller.cellHom`: the homomorphism, with `cellHom_sidePairing`.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ} (x : CellCoord r m)

/-- The half turn of the polygon, from a side to the opposite one. -/
def halfTurn (r : ℕ) : Fin (4 * r + 6) :=
  ⟨2 * r + 3, by omega⟩

/-- The pairing of the opposite side is the inverse. -/
theorem vertexMove_add_halfTurn (j : Fin (4 * r + 6)) :
    vertexMove x (j + halfTurn r) = (vertexMove x j)⁻¹ :=
  vertexMove_opposite x j

/-- Two half turns are a full one. -/
theorem halfTurn_add_halfTurn : halfTurn r + halfTurn r = 0 := by
  refine Fin.ext ?_
  rw [Fin.val_add, Fin.val_zero]
  show (2 * r + 3 + (2 * r + 3)) % (4 * r + 6) = 0
  rw [show 2 * r + 3 + (2 * r + 3) = 4 * r + 6 by ring, Nat.mod_self]

/-- The inverse of a product along a chain. -/
theorem chainProduct_inv {K : Type*} [Field K] (A : ℕ → PGL(m, K)) (n : ℕ) :
    (chainProduct A n)⁻¹ = (List.ofFn fun i : Fin n => (A i)⁻¹).prod := by
  induction n with
  | zero => simp [chainProduct]
  | succ n ih =>
    rw [chainProduct, _root_.mul_inv_rev, ih, List.ofFn_succ', List.concat_eq_append,
      List.prod_append,
      List.prod_singleton]
    rfl

/-! ### The monodromies -/

/-- The diagonal of the monodromies at the vertices of parity `p`, in the frames of their sides. -/
def cycleDiagonal (p : ℕ) : Fin m → ℝ :=
  logDiagonal fun n => ∑ q ∈ cornersOfParity r p, stepLog x q n

/-- The eigenvalues of a monodromy are positive. -/
theorem cycleDiagonal_pos (p : ℕ) (i : Fin m) : 0 < cycleDiagonal x p i :=
  Real.exp_pos _

/-- The cycle at a vertex in the frame of its side. -/
theorem isTriangularClass_monodromy (hm : 0 < m) (j : Fin (4 * r + 6)) :
    IsTriangularClass
      (devFrame x (polygonSide j) * cycleMove x j * (devFrame x (polygonSide j))⁻¹)
      (cycleDiagonal x ((j : ℕ) % 2)) :=
  isTriangularClass_cycleMove x hm j

variable {x}

/-- Both gaps of a gap point are positive. -/
theorem IsGapPoint.gapForm_pos (hx : IsGapPoint x) {p : ℕ} (hp : p < 2) (k : Fin (m - 1)) :
    0 < gapForm p k x := by
  interval_cases p
  · exact (hx k).2
  · have := hx k.rev
    rw [Fin.rev_rev] at this
    exact this.1 ▸ this.2

/-- At a gap point the eigenvalues of a monodromy increase in the frame of its side. -/
theorem IsGapPoint.strictMono_cycleDiagonal (hx : IsGapPoint x) {p : ℕ} (hp : p < 2) :
    StrictMono (cycleDiagonal x p) := by
  cases m with
  | zero => exact fun i => i.elim0
  | succ m =>
    refine Fin.strictMono_iff_lt_succ.2 fun k => ?_
    have h := logDiagonal_gap x p (k : Fin (m + 1 - 1))
    show logDiagonal _ (⟨(k : ℕ), by omega⟩ : Fin (m + 1)) <
      logDiagonal _ (⟨(k : ℕ) + 1, by omega⟩ : Fin (m + 1))
    rw [h]
    exact lt_mul_of_one_lt_left (Real.exp_pos _) (Real.one_lt_exp_iff.2 (hx.gapForm_pos hp k))

/-- At a gap point the eigenvalues of one monodromy are, up to a factor, those of the inverse of
the other in the opposite order. -/
theorem IsGapPoint.exists_cycleDiagonal_mul_rev (hx : IsGapPoint x) :
    ∃ c, ∀ i : Fin m, cycleDiagonal x 1 i * cycleDiagonal x 0 i.rev = c := by
  refine exists_mul_rev_eq fun i j hij => ?_
  have hk : (i : ℕ) < m - 1 := by omega
  have h1 := logDiagonal_gap x 1 ⟨i, hk⟩
  have h0 := logDiagonal_gap x 0 (Fin.rev (⟨i, hk⟩ : Fin (m - 1)))
  have e : gapForm 1 (⟨i, hk⟩ : Fin (m - 1)) x = gapForm 0 (Fin.rev (⟨i, hk⟩ : Fin (m - 1))) x := by
    rw [(hx _).1, Fin.rev_rev]
  rw [show (⟨((⟨i, hk⟩ : Fin (m - 1)) : ℕ) + 1, by omega⟩ : Fin m) = j from Fin.ext hij.symm] at h1
  rw [show (⟨(Fin.rev (⟨i, hk⟩ : Fin (m - 1)) : ℕ) + 1, by omega⟩ : Fin m) = i.rev from
      Fin.ext (by simp only [Fin.val_rev]; omega),
    show (⟨(Fin.rev (⟨i, hk⟩ : Fin (m - 1)) : ℕ), by omega⟩ : Fin m) = j.rev from
      Fin.ext (by simp only [Fin.val_rev]; omega), ← e] at h0
  simp only [Fin.eta] at h1
  simp only [cycleDiagonal]
  rw [h0, h1]
  ring

/-! ### The twist -/

/-- The values of a twist. -/
def twistValue (t : Fin (m - 1) → ℝ) (a : ℕ) : ℝ :=
  if h : a - 1 < m - 1 then Real.exp (t ⟨a - 1, h⟩) else 1

/-- The values of a twist are positive. -/
theorem twistValue_pos (t : Fin (m - 1) → ℝ) (a : ℕ) : 0 < twistValue t a := by
  unfold twistValue
  split
  exacts [Real.exp_pos _, one_pos]

/-- The value of a twist at `k + 1` is the exponential of its `k`-th number. -/
theorem twistValue_succ (t : Fin (m - 1) → ℝ) (k : Fin (m - 1)) :
    twistValue t ((k : ℕ) + 1) = Real.exp (t k) := by
  simp [twistValue]

variable (x) in
/-- The element that glues the two monodromies with the given twist. -/
def cellTwist (t : Fin (m - 1) → ℝ) : PGL(m, ℝ) :=
  twistClass (devFrame x (polygonSide 0)) (cycleMove x 0)
    (devFrame x (polygonSide (halfTurn r))) (cycleMove x (halfTurn r)) (twistValue t)

/-- The twist conjugates the inverse of the first monodromy to the second. -/
theorem cellTwist_conj (hm : 0 < m) (hx : IsGapPoint x) (t : Fin (m - 1) → ℝ) :
    cellTwist x t * (cycleMove x 0)⁻¹ * (cellTwist x t)⁻¹ = cycleMove x (halfTurn r) := by
  obtain ⟨c, hc⟩ := hx.exists_cycleDiagonal_mul_rev
  refine twistClass_conj (isTriangularClass_monodromy x hm 0)
    (hx.strictMono_cycleDiagonal (Nat.mod_lt _ two_pos)).injective
    (isTriangularClass_monodromy x hm (halfTurn r))
    (hx.strictMono_cycleDiagonal (Nat.mod_lt _ two_pos)).injective (c := c) ?_ hm
    fun a _ _ => (twistValue_pos t a).ne'
  have h1 : (halfTurn r : ℕ) % 2 = 1 := by simp [halfTurn, Nat.add_mod]
  simpa [h1] using hc

/-! ### The group and the homomorphism -/

/-- The group of the closed surface of genus `r + 2`, by the symmetric word. -/
abbrev CellGroup (r : ℕ) : Type :=
  PresentedGroup {symmetricWord (FreeGroup.of : Fin (2 * r + 3 + 1) → _)}

variable (x) in
/-- The images of the letters: the twist, then the pairings of the sides on the cycle of `0`. -/
def cellLetter (t : Fin (m - 1) → ℝ) : Fin (2 * r + 3 + 1) → PGL(m, ℝ) :=
  Fin.cons (cellTwist x t) fun i => (vertexMove x ((i : ℕ) • vertexStep r))⁻¹

/-- The letters after the first are pairings. -/
theorem cellLetter_succ (t : Fin (m - 1) → ℝ) (i : Fin (2 * r + 3)) :
    cellLetter x t i.succ = (vertexMove x ((i : ℕ) • vertexStep r))⁻¹ :=
  rfl

/-- The two products of letters are the inverse monodromies. -/
theorem prod_cellLetter (t : Fin (m - 1) → ℝ) :
    (List.ofFn fun i : Fin (2 * r + 3) => cellLetter x t i.succ).prod = (cycleMove x 0)⁻¹ ∧
      (List.ofFn fun i : Fin (2 * r + 3) => (cellLetter x t i.succ)⁻¹).prod =
        (cycleMove x (halfTurn r))⁻¹ := by
  simp only [cycleMove, zero_add, chainProduct_inv]
  refine ⟨rfl, congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))⟩
  rw [add_comm (halfTurn r), vertexMove_add_halfTurn]
  rfl

/-- The letters satisfy the relation. -/
theorem symmetricWord_cellLetter (hx : IsGapPoint x) (t : Fin (m - 1) → ℝ) :
    symmetricWord (cellLetter x t) = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨A, hA⟩ := ProjGenLinGroup.mk_surjective (symmetricWord (cellLetter x t))
    rw [← hA, Subsingleton.elim A 1, map_one]
  · rw [symmetricWord_succ, (prod_cellLetter t).1, (prod_cellLetter t).2]
    show cellTwist x t * (cycleMove x 0)⁻¹ * (cellTwist x t)⁻¹ * (cycleMove x (halfTurn r))⁻¹ = _
    rw [cellTwist_conj hm hx t]
    exact mul_inv_cancel _

/-- **The homomorphism of a point of the cell.** -/
def cellHom (c : CellParam r m) : CellGroup r →* RealPGL m :=
  show CellGroup r →* PGL(m, ℝ) from
  PresentedGroup.toGroup (f := cellLetter c.1.1 c.2) fun R hR => by
    rw [Set.mem_singleton_iff.1 hR, map_symmetricWord]
    simpa using symmetricWord_cellLetter c.1.2 c.2

/-- The value on a letter. -/
theorem cellHom_of (c : CellParam r m) (i : Fin (2 * r + 3 + 1)) :
    cellHom c (PresentedGroup.of i) = cellLetter c.1.1 c.2 i :=
  by unfold cellHom; exact PresentedGroup.toGroup.of (G := PGL(m, ℝ)) _

/-- The place of a vertex on the cycle of the vertex `0`, for an even vertex. -/
def cyclePlace (j : Fin (4 * r + 6)) : Fin (2 * r + 3) :=
  ⟨(j : ℕ) % (2 * r + 3), Nat.mod_lt _ (by omega)⟩

/-- An even vertex is on the cycle of `0`, at its place. -/
theorem cyclePlace_nsmul {j : Fin (4 * r + 6)} (hj : (j : ℕ) % 2 = 0) :
    (cyclePlace j : ℕ) • vertexStep r = j := by
  refine Fin.ext ?_
  rw [val_nsmul_vertexStep]
  show (j : ℕ) % (2 * r + 3) * (2 * r + 4) % (4 * r + 6) = j
  have := j.isLt
  obtain ⟨e, he⟩ := Nat.dvd_of_mod_eq_zero hj
  by_cases h : (j : ℕ) < 2 * r + 3
  · rw [Nat.mod_eq_of_lt h, he]
    rw [show 2 * e * (2 * r + 4) = 2 * e + (4 * r + 6) * e by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨u, hu⟩ : ∃ u, (j : ℕ) = 2 * r + 3 + (2 * u + 1) := ⟨e - (r + 2), by omega⟩
    simp only [show (j : ℕ) % (2 * r + 3) = 2 * u + 1 by
      rw [hu, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
    rw [show (2 * u + 1) * (2 * r + 4) = (j : ℕ) + (4 * r + 6) * u by rw [hu]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

/-- A half turn makes an odd vertex even. -/
theorem add_halfTurn_even {j : Fin (4 * r + 6)} (hj : ¬ (j : ℕ) % 2 = 0) :
    ((j + halfTurn r : Fin (4 * r + 6)) : ℕ) % 2 = 0 := by
  rw [Fin.val_add, Nat.mod_mod_of_dvd _ ⟨2 * r + 3, by ring⟩]
  simp only [halfTurn]
  omega

/-- The element of the group that carries the side at `j` to the opposite one. -/
def sidePairing (j : Fin (4 * r + 6)) : CellGroup r :=
  if (j : ℕ) % 2 = 0 then (PresentedGroup.of (cyclePlace j).succ)⁻¹
  else PresentedGroup.of (cyclePlace (j + halfTurn r)).succ

/-- The homomorphism carries the pairings to the developed pairings. -/
theorem cellHom_sidePairing (c : CellParam r m) (j : Fin (4 * r + 6)) :
    cellHom c (sidePairing j) = vertexMove c.1.1 j := by
  unfold sidePairing
  split_ifs with hj
  · rw [map_inv, cellHom_of, cellLetter_succ, cyclePlace_nsmul hj]
    exact inv_inv _
  · rw [cellHom_of, cellLetter_succ, cyclePlace_nsmul (add_halfTurn_even hj),
      vertexMove_add_halfTurn]
    exact inv_inv _

/-- Opposite vertices have the same place. -/
theorem cyclePlace_add_halfTurn (j : Fin (4 * r + 6)) :
    cyclePlace (j + halfTurn r) = cyclePlace j := by
  refine Fin.ext ?_
  show ((j + halfTurn r : Fin (4 * r + 6)) : ℕ) % (2 * r + 3) = (j : ℕ) % (2 * r + 3)
  rw [Fin.val_add, Nat.mod_mod_of_dvd _ ⟨2, by ring⟩]
  exact Nat.add_mod_right _ _

/-- The pairing of the opposite side is the inverse. -/
theorem sidePairing_add_halfTurn (j : Fin (4 * r + 6)) :
    sidePairing (j + halfTurn r) = (sidePairing j)⁻¹ := by
  have h : ((j + halfTurn r : Fin (4 * r + 6)) : ℕ) % 2 = ((j : ℕ) + 1) % 2 := by
    rw [Fin.val_add, Nat.mod_mod_of_dvd _ ⟨2 * r + 3, by ring⟩]
    simp only [halfTurn]
    omega
  unfold sidePairing
  simp only [cyclePlace_add_halfTurn]
  by_cases hj : (j : ℕ) % 2 = 0
  · rw [if_neg (by omega), if_pos hj, inv_inv]
  · rw [if_pos (by omega), if_neg hj]

/-- The image of the product round the vertex `0`. -/
theorem cellHom_prod (c : CellParam r m) :
    cellHom c (List.ofFn fun i : Fin (2 * r + 3) => PresentedGroup.of i.succ).prod =
      (cycleMove c.1.1 0)⁻¹ := by
  rw [← (prod_cellLetter c.2).1, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, cellHom_of]
  rfl

end GarsideBaxter.HigherTeichmuller
