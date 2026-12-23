/-
The monodromies round the two classes of vertices of the polygon.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Develop

/-!
# The cycles of the vertices

Following the pairings from a vertex leads round all the vertices of its parity.  In the frame of
the side at the first of them the product of the pairings is upper triangular, and the logarithms
of the quotients of neighbouring diagonal entries are the gaps of the parity.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.cycleMove`: the product of the pairings round a vertex.
* `GarsideBaxter.HigherTeichmuller.isTriangularClass_cycleMove`: its diagonal, from the gaps.
-/

open FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ} (x : CellCoord r m)

/-- The corner after a side round the corner at which it starts. -/
def cornerNext (q : CellFace r × Fin 3) : CellFace r × Fin 3 :=
  ((mateSide q).1, (mateSide q).2 + 1)

/-- The change from the chart of the face `0` to the frame of a side. -/
def devFrame (q : CellFace r × Fin 3) : PGL(m, ℝ) :=
  projFrame (sideTriple (cellTriple x) q) * develop x q.1

/-- The logarithm of the product of a level at a corner. -/
def levelLog (q : CellFace r × Fin 3) (n : ℕ) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : TripleIndex m => w.1 q.2 = n), x (.inl (q.1, w))

/-- The logarithms of the diagonal quotients of one step round a corner. -/
def stepLog (q : CellFace r × Fin 3) (n : ℕ) : ℝ :=
  sideLog q n x + levelLog x (cornerNext q) n

/-- The diagonal with given logarithms of the quotients of neighbours. -/
def logDiagonal (L : ℕ → ℝ) (i : Fin m) : ℝ :=
  Real.exp (∑ n ∈ Finset.range (i : ℕ), L (n + 1))

/-- `A` carries the frame of the side `q` to that of `q'` by an upper triangular class with the
diagonal of the logarithms `L`. -/
def IsTriangularPath (q q' : CellFace r × Fin 3) (A : PGL(m, ℝ)) (L : ℕ → ℝ) : Prop :=
  IsTriangularClass (devFrame x q' * A * (devFrame x q)⁻¹) (logDiagonal L)

/-- The empty path. -/
theorem isTriangularPath_refl (q : CellFace r × Fin 3) :
    IsTriangularPath x q q 1 fun _ => 0 := by
  have e : (logDiagonal (m := m) fun _ => (0 : ℝ)) = fun _ => 1 := by
    funext i
    simp [logDiagonal]
  rw [IsTriangularPath, mul_one, mul_inv_cancel, e]
  exact isTriangularClass_one

/-- Paths compose and their logarithms add. -/
theorem IsTriangularPath.trans {q q' q'' : CellFace r × Fin 3} {A A' : PGL(m, ℝ)} {L L' : ℕ → ℝ}
    (h : IsTriangularPath x q q' A L) (h' : IsTriangularPath x q' q'' A' L') :
    IsTriangularPath x q q'' (A' * A) fun n => L n + L' n := by
  have h2 := IsTriangularClass.mul h' h
  unfold IsTriangularPath
  convert h2 using 1
  · group
  · funext i
    rw [logDiagonal, logDiagonal, logDiagonal, ← Real.exp_add, Finset.sum_add_distrib, add_comm]

/-- **One step round a corner.** -/
theorem isTriangularPath_step (hm : 0 < m) (q : CellFace r × Fin 3) :
    IsTriangularPath x q (cornerNext q) (sideMove x q) (stepLog x q) := by
  have h := isTriangularClass_step (isGenericTriple_cellTriple x) hm q (mateSide q).1
    (mateSide q).2 (ξ := sideValue x q) fun a _ _ => (sideValue_pos x q a).ne'
  unfold IsTriangularPath
  convert h using 1
  · simp only [devFrame, sideMove, cornerNext, cellCrossing, Prod.mk.eta]
    group
  · funext i
    rw [logDiagonal, Real.exp_sum]
    refine Finset.prod_congr rfl fun n _ => ?_
    rw [stepLog, Real.exp_add, levelLog, Real.exp_sum, levelProduct]
    exact congrArg _ (Finset.prod_congr rfl fun w _ =>
      (vertexCoordinate_cellTriple x _ w).symm)

/-- The sides at a vertex that are diagonals. -/
def diagonalsAt (r σ : ℕ) : Finset (CellFace r × Fin 3) :=
  Finset.univ.filter fun q => cornerVertex q = σ ∧ (sideEdge q).1.isLeft

/-- The diagonals at a vertex, by corners. -/
theorem mem_diagonalsAt {q : CellFace r × Fin 3} {σ : ℕ} : q ∈ diagonalsAt r σ ↔
    cornerVertex q = σ ∧ (q.2 = 0 ∧ (q.1 : ℕ) ≠ 0 ∨ q.2 = 2 ∧ (q.1 : ℕ) ≠ 4 * r + 3) := by
  obtain ⟨t, k⟩ := q
  rw [diagonalsAt, Finset.mem_filter, and_iff_right (Finset.mem_univ _), and_congr_right_iff]
  intro _
  fin_cases k <;> simp [sideEdge] <;> split_ifs <;> simp_all

/-- Back along the diagonals at the vertex `0`. -/
theorem isTriangularPath_zero (hm : 0 < m) (s : CellFace r) :
    IsTriangularPath x (s, 0) (0, 0) 1 fun n =>
      ∑ t ∈ Finset.univ.filter (fun t : CellFace r => (t : ℕ) ≠ 0 ∧ (t : ℕ) ≤ s),
        stepLog x (t, 0) n := by
  induction s using Fin.induction with
  | zero =>
    convert isTriangularPath_refl x ((0 : CellFace r), (0 : Fin 3)) using 2 with n
    exact Finset.sum_eq_zero fun t ht => by simp at ht
  | succ s ih =>
    have hs : mateSide (r := r) (s.succ, 0) = (s.castSucc, 2) := by
      rw [← mateSide_diagonal, mateSide_mateSide]
    have hnext : cornerNext (r := r) (s.succ, 0) = (s.castSucc, 0) := by
      rw [cornerNext, hs]
      rfl
    have hmove : sideMove x (s.succ, 0) = 1 := by
      rw [← mateSide_diagonal, sideMove_mateSide, sideMove_diagonal, inv_one]
    have h := isTriangularPath_step x hm (s.succ, 0)
    rw [hnext, hmove] at h
    have h2 := h.trans x ih
    rw [one_mul] at h2
    convert h2 using 2 with n
    rw [show (Finset.univ.filter fun t : CellFace r => (t : ℕ) ≠ 0 ∧ (t : ℕ) ≤ s.succ) =
      insert s.succ (Finset.univ.filter fun t : CellFace r =>
        (t : ℕ) ≠ 0 ∧ (t : ℕ) ≤ s.castSucc) from ?_, Finset.sum_insert (by simp)]
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega

/-- The step to the next vertex of the same parity. -/
def vertexStep (r : ℕ) : Fin (4 * r + 6) :=
  ⟨2 * r + 4, by omega⟩

/-- Across a side and on to its other end is one step of the cycle. -/
theorem add_vertexStep (j : Fin (4 * r + 6)) :
    j + ⟨2 * r + 3, by omega⟩ + 1 = j + vertexStep r := by
  rw [add_assoc]
  congr 1
  refine Fin.ext ?_
  rw [Fin.val_add_one, if_neg (fun h => by simp [Fin.ext_iff] at h; omega)]
  rfl

/-- The logarithms from one polygon side to that at the next vertex of its cycle. -/
def vertexLog (j : Fin (4 * r + 6)) (n : ℕ) : ℝ :=
  stepLog x (polygonSide j) n + ∑ q ∈ diagonalsAt r (j + vertexStep r : Fin (4 * r + 6)),
    stepLog x q n

/-- **From one vertex of a cycle to the next.** -/
theorem isTriangularPath_vertexMove (hm : 0 < m) (j : Fin (4 * r + 6)) :
    IsTriangularPath x (polygonSide j) (polygonSide (j + vertexStep r)) (vertexMove x j)
      (vertexLog x j) := by
  have h := isTriangularPath_step x hm (polygonSide j)
  set σ := j + vertexStep r with hσ
  have hv := cornerVertex_polygonSide_add_one (j + ⟨2 * r + 3, by omega⟩ : Fin (4 * r + 6))
  rw [add_vertexStep, ← hσ] at hv
  rw [cornerNext, mateSide_polygonSide] at h
  suffices hd : IsTriangularPath x ((polygonSide (j + ⟨2 * r + 3, by omega⟩)).1,
      (polygonSide (j + ⟨2 * r + 3, by omega⟩)).2 + 1) (polygonSide σ) 1
      fun n => ∑ q ∈ diagonalsAt r (σ : ℕ), stepLog x q n by
    have h2 := h.trans x hd
    rwa [one_mul] at h2
  rcases polygonSide_eq (j + ⟨2 * r + 3, by omega⟩ : Fin (4 * r + 6)) with
    ⟨-, e⟩ | ⟨t, -, e⟩ | ⟨-, e⟩
  · rw [e] at hv ⊢
    have hσ1 : (σ : ℕ) = 1 := hv.symm
    have he : polygonSide σ = ((0 : CellFace r), (1 : Fin 3)) := by
      rcases polygonSide_eq σ with ⟨h0, _⟩ | ⟨t', h0, e'⟩ | ⟨h0, _⟩
      · omega
      · rw [e', Fin.ext (show (t' : ℕ) = (0 : CellFace r) by
          simp only [Fin.val_zero]; omega)]
      · omega
    rw [he]
    show IsTriangularPath x ((0 : CellFace r), (1 : Fin 3)) _ 1 _
    convert isTriangularPath_refl x ((0 : CellFace r), (1 : Fin 3)) using 2 with n
    refine Finset.sum_eq_zero fun q hq => ?_
    obtain ⟨t', k⟩ := q
    obtain ⟨hc, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := mem_diagonalsAt.1 hq <;>
      simp only [cornerVertex_mk] at hc <;> omega
  · rw [e] at hv ⊢
    have hσt : (σ : ℕ) = t + 2 := hv.symm
    have hrange := t.isLt
    by_cases ht : (t : ℕ) = 4 * r + 3
    · have he : polygonSide σ = (t, (1 : Fin 3) + 1) := by
        rcases polygonSide_eq σ with ⟨h0, _⟩ | ⟨t', h0, _⟩ | ⟨_, e'⟩
        · omega
        · have := t'.isLt; omega
        · rw [e', Fin.ext (show ((Fin.last _ : CellFace r) : ℕ) = t by simp; omega)]
          rfl
      rw [he]
      convert isTriangularPath_refl x (t, (1 : Fin 3) + 1) using 2 with n
      refine Finset.sum_eq_zero fun q hq => ?_
      obtain ⟨t', k⟩ := q
      have := t'.isLt
      obtain ⟨hc, ⟨rfl, -⟩ | ⟨rfl, hne⟩⟩ := mem_diagonalsAt.1 hq <;>
        simp only [cornerVertex_mk] at hc <;> simp only at * <;> omega
    · obtain ⟨s, rfl⟩ : ∃ s : Fin (4 * r + 3), s.castSucc = t := ⟨⟨t, by omega⟩, rfl⟩
      simp only [Fin.val_castSucc] at hσt
      have he : polygonSide σ = cornerNext (s.castSucc, (2 : Fin 3)) := by
        rw [cornerNext, mateSide_diagonal]
        rcases polygonSide_eq σ with ⟨h0, _⟩ | ⟨t', h0, e'⟩ | ⟨h0, _⟩
        · omega
        · rw [e', Fin.ext (show (t' : ℕ) = s.succ by simp only [Fin.val_succ]; omega)]
          rfl
        · omega
      have hset : diagonalsAt r (σ : ℕ) = {(s.castSucc, (2 : Fin 3))} := by
        ext ⟨t', k⟩
        rw [mem_diagonalsAt, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hc, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> simp only [cornerVertex_mk] at hc
          · omega
          · exact ⟨Fin.ext (by simp only [Fin.val_castSucc]; omega), rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨by simp only [cornerVertex_mk, Fin.val_castSucc]; omega,
            .inr ⟨rfl, by simp only [Fin.val_castSucc]; omega⟩⟩
      have h2 := isTriangularPath_step x hm (s.castSucc, (2 : Fin 3))
      rw [sideMove_diagonal] at h2
      rw [he, hset]
      show IsTriangularPath x (s.castSucc, (2 : Fin 3)) _ 1 _
      convert h2 using 2 with n
      exact Finset.sum_singleton _ _
  · rw [e] at hv ⊢
    have hσ0 : σ = 0 := Fin.ext hv.symm
    have he : polygonSide σ = ((0 : CellFace r), (0 : Fin 3)) := by
      rw [hσ0]
      rfl
    rw [he, hσ0, show ((2 : Fin 3) + 1) = 0 from rfl]
    convert isTriangularPath_zero x hm (Fin.last (4 * r + 3)) using 2 with n
    have hkey : ∀ q ∈ diagonalsAt r ((0 : Fin (4 * r + 6)) : ℕ), q.2 = 0 ∧ (q.1 : ℕ) ≠ 0 := by
      rintro ⟨t', k⟩ hq
      obtain ⟨hc, h | ⟨h, -⟩⟩ := mem_diagonalsAt.1 hq
      · exact h
      · simp only at h
        subst h
        simp only [cornerVertex_mk, Fin.val_zero] at hc
        omega
    refine Finset.sum_nbij' Prod.fst (fun t => (t, 0)) (fun q hq => ?_) (fun t ht => ?_)
      (fun q hq => Prod.ext rfl (hkey q hq).1.symm) (fun t _ => rfl) fun q hq => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hkey q hq).2, by have := q.1.isLt; simp only [Fin.val_last]; omega⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact mem_diagonalsAt.2 ⟨by simp [cornerVertex_mk], .inl ⟨rfl, ht.1⟩⟩
    · rw [show q = (q.1, 0) from Prod.ext rfl (hkey q hq).1]

/-- The product of the pairings round the vertex `j`. -/
def cycleMove (j : Fin (4 * r + 6)) : PGL(m, ℝ) :=
  chainProduct (fun i => vertexMove x (j + i • vertexStep r)) (2 * r + 3)

/-- The number of the vertex after `i` steps. -/
theorem val_nsmul_vertexStep (i : ℕ) :
    ((i • vertexStep r : Fin (4 * r + 6)) : ℕ) = i * (2 * r + 4) % (4 * r + 6) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod, Nat.succ_mul]
    simp only [vertexStep]
    ring_nf

/-- A cycle closes after as many steps as there are pairs of sides. -/
theorem nsmul_vertexStep_period : (2 * r + 3) • vertexStep r = 0 := by
  refine Fin.ext ?_
  rw [val_nsmul_vertexStep, Fin.val_zero,
    show (2 * r + 3) * (2 * r + 4) = (r + 2) * (4 * r + 6) by ring, Nat.mul_mod_left]

/-- The vertices of one parity, along a cycle. -/
theorem sum_cycle {M : Type*} [AddCommMonoid M] (j : Fin (4 * r + 6))
    (f : Fin (4 * r + 6) → M) :
    ∑ i ∈ Finset.range (2 * r + 3), f (j + i • vertexStep r) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin (4 * r + 6) => (σ : ℕ) % 2 = (j : ℕ) % 2), f σ := by
  refine Finset.sum_nbij' (fun i => j + i • vertexStep r)
    (fun σ => ((σ - j : Fin (4 * r + 6)) : ℕ) % (2 * r + 3)) (fun i _ => ?_) (fun σ _ => ?_)
    (fun i hi => ?_) (fun σ hσ => ?_) fun i _ => rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_add,
      val_nsmul_vertexStep]
    rw [Nat.mod_mod_of_dvd _ ⟨2 * r + 3, by ring⟩, Nat.add_mod,
      Nat.mod_mod_of_dvd _ ⟨2 * r + 3, by ring⟩,
      show i * (2 * r + 4) = 2 * (i * (r + 2)) by ring, Nat.mul_mod_right]
    simp
  · simp only [Finset.mem_range]
    exact Nat.mod_lt _ (by omega)
  · simp only [add_sub_cancel_left, val_nsmul_vertexStep]
    rw [Nat.mod_mod_of_dvd _ ⟨2, by ring⟩, show i * (2 * r + 4) = i * (2 * r + 3) + i by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]
  · show j + _ = σ
    conv_rhs => rw [← add_sub_cancel j σ]
    congr 1
    refine Fin.ext ?_
    have hd := (σ - j : Fin (4 * r + 6)).isLt
    have hpar : ((σ - j : Fin (4 * r + 6)) : ℕ) % 2 = 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [Fin.val_sub, Nat.mod_mod_of_dvd _ ⟨2 * r + 3, by ring⟩]
      omega
    rw [val_nsmul_vertexStep]
    generalize ((σ - j : Fin (4 * r + 6)) : ℕ) = d at hd hpar
    obtain ⟨e, rfl⟩ := Nat.dvd_of_mod_eq_zero hpar
    by_cases he : 2 * e < 2 * r + 3
    · rw [Nat.mod_eq_of_lt he, show 2 * e * (2 * r + 4) = 2 * e + (4 * r + 6) * e by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    · obtain ⟨u, hu⟩ : ∃ u, 2 * e = 2 * r + 3 + (2 * u + 1) := ⟨e - (r + 2), by omega⟩
      have hmod : 2 * e % (2 * r + 3) = 2 * u + 1 := by
        rw [hu, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hu,
        show (2 * u + 1) * (2 * r + 4) = 2 * r + 3 + (2 * u + 1) + (4 * r + 6) * u by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- The corners of one parity go round to themselves. -/
theorem cornerVertex_cornerNext (q : CellFace r × Fin 3) :
    cornerVertex (cornerNext q) % 2 = cornerVertex q % 2 := by
  by_cases hd : q ∈ diagonalsAt r (cornerVertex q)
  · obtain ⟨t, k⟩ := q
    obtain ⟨-, ⟨rfl, ht⟩ | ⟨rfl, ht⟩⟩ := mem_diagonalsAt.1 hd
    · obtain ⟨s, rfl⟩ : ∃ s : Fin (4 * r + 3), s.succ = t :=
        ⟨⟨t - 1, by simp only at ht; omega⟩, Fin.ext (by simp only [Fin.val_succ] at *; omega)⟩
      rw [cornerNext, ← mateSide_diagonal, mateSide_mateSide, mateSide_diagonal]
      rfl
    · obtain ⟨s, rfl⟩ : ∃ s : Fin (4 * r + 3), s.castSucc = t :=
        ⟨⟨t, by simp only at ht; omega⟩, rfl⟩
      rw [cornerNext, mateSide_diagonal]
      rfl
  · obtain ⟨j, rfl⟩ := exists_polygonSide_eq (fun h => hd (Finset.mem_filter.2
      ⟨Finset.mem_univ _, rfl, h⟩))
    rw [cornerNext, mateSide_polygonSide, cornerVertex_polygonSide_add_one, add_vertexStep,
      cornerVertex_polygonSide, Fin.val_add, Nat.mod_mod_of_dvd _ ⟨2 * r + 3, by ring⟩]
    show ((j : ℕ) + (2 * r + 4)) % 2 = _
    omega

/-- **The steps at the vertices of one parity add up to the gaps.** -/
theorem sum_stepLog (p : ℕ) (k : Fin (m - 1)) :
    ∑ q ∈ cornersOfParity r p, stepLog x q ((k : ℕ) + 1) = gapForm p k x := by
  simp only [stepLog, Finset.sum_add_distrib, gapForm, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.add_apply, LinearMap.coe_proj, Function.eval, levelLog]
  congr 1
  refine Finset.sum_nbij' cornerNext (fun q => mateSide (q.1, q.2 - 1)) (fun q hq => ?_)
    (fun q hq => ?_) (fun q _ => ?_) (fun q _ => ?_) fun q _ => rfl
  · simp only [cornersOfParity, Finset.mem_filter, Finset.mem_univ,
      true_and] at hq ⊢
    rw [cornerVertex_cornerNext, hq]
  · simp only [cornersOfParity, Finset.mem_filter, Finset.mem_univ,
      true_and] at hq ⊢
    rw [← cornerVertex_cornerNext, cornerNext, mateSide_mateSide, sub_add_cancel, hq]
  · simp [cornerNext, mateSide_mateSide]
  · simp [cornerNext, mateSide_mateSide]

/-- The sides of a parity are the polygon sides and the diagonals at its vertices. -/
theorem sum_vertexLog (j : Fin (4 * r + 6)) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * r + 3), vertexLog x (j + i • vertexStep r) n =
      ∑ q ∈ cornersOfParity r ((j : ℕ) % 2), stepLog x q n := by
  simp only [vertexLog, Finset.sum_add_distrib]
  have hshift : ∀ i : ℕ,
      j + i • vertexStep r + vertexStep r = j + vertexStep r + i • vertexStep r :=
    fun i => by abel
  simp only [hshift]
  rw [sum_cycle j fun σ => stepLog x (polygonSide σ) n,
    sum_cycle (j + vertexStep r) fun σ => ∑ q ∈ diagonalsAt r (σ : ℕ), stepLog x q n]
  have hpar : ((j + vertexStep r : Fin (4 * r + 6)) : ℕ) % 2 = (j : ℕ) % 2 := by
    rw [Fin.val_add, Nat.mod_mod_of_dvd _ ⟨2 * r + 3, by ring⟩]
    show ((j : ℕ) + (2 * r + 4)) % 2 = _
    omega
  rw [hpar, ← Finset.sum_filter_add_sum_filter_not (cornersOfParity r ((j : ℕ) % 2))
    (fun q => (sideEdge q).1.isLeft), add_comm]
  congr 1
  · rw [Finset.sum_sigma' _ _ fun σ q => stepLog x q n]
    refine Finset.sum_nbij' (fun s => s.2)
      (fun q => ⟨⟨cornerVertex q, cornerVertex_lt q⟩, q⟩) ?_ ?_ ?_ (fun q _ => rfl)
      fun s _ => rfl
    · rintro ⟨σ, q⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        diagonalsAt] at hs
      simp [cornersOfParity, hs.2.1, hs.1, hs.2.2]
    · intro q hq
      simp only [Finset.mem_filter, cornersOfParity, Finset.mem_univ,
        true_and] at hq
      simp [diagonalsAt, hq.1, hq.2]
    · rintro ⟨σ, q⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        diagonalsAt] at hs
      obtain rfl : σ = ⟨cornerVertex q, cornerVertex_lt q⟩ := Fin.ext hs.2.1.symm
      rfl
  · refine Finset.sum_nbij' polygonSide (fun q => ⟨cornerVertex q, cornerVertex_lt q⟩)
      (fun σ hσ => ?_) (fun q hq => ?_) (fun σ _ => Fin.ext (cornerVertex_polygonSide σ))
      (fun q hq => ?_) fun σ _ => rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine Finset.mem_filter.2 ⟨?_, by rw [isLeft_polygonSide]; simp⟩
      simp [cornersOfParity, cornerVertex_polygonSide, hσ]
    · simp only [Finset.mem_filter, cornersOfParity, Finset.mem_univ,
        true_and] at hq
      simp [hq.1]
    · simp only [Finset.mem_filter] at hq
      obtain ⟨σ, rfl⟩ := exists_polygonSide_eq hq.2
      exact congrArg polygonSide (Fin.ext (cornerVertex_polygonSide σ))

/-- **The cycle at a vertex is triangular in the frame of its side, with the gaps as
logarithms.** -/
theorem isTriangularClass_cycleMove (hm : 0 < m) (j : Fin (4 * r + 6)) :
    IsTriangularPath x (polygonSide j) (polygonSide j) (cycleMove x j)
      fun n => ∑ q ∈ cornersOfParity r ((j : ℕ) % 2), stepLog x q n := by
  suffices h : ∀ n, IsTriangularPath x (polygonSide j) (polygonSide (j + n • vertexStep r))
      (chainProduct (fun i => vertexMove x (j + i • vertexStep r)) n)
      fun k => ∑ i ∈ Finset.range n, vertexLog x (j + i • vertexStep r) k by
    have h2 := h (2 * r + 3)
    rw [nsmul_vertexStep_period, add_zero] at h2
    simpa only [cycleMove, sum_vertexLog] using h2
  intro n
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_nsmul, add_zero]
    exact isTriangularPath_refl x _
  | succ n ih =>
    have h2 := ih.trans x (isTriangularPath_vertexMove x hm (j + n • vertexStep r))
    rw [add_assoc j, ← succ_nsmul] at h2
    simpa only [chainProduct, Finset.sum_range_succ] using h2

/-- The quotient of neighbours of the diagonal of a cycle. -/
theorem logDiagonal_gap (p : ℕ) (k : Fin (m - 1)) :
    logDiagonal (fun n => ∑ q ∈ cornersOfParity r p, stepLog x q n)
        (⟨(k : ℕ) + 1, by omega⟩ : Fin m) =
      Real.exp (gapForm p k x) *
        logDiagonal (fun n => ∑ q ∈ cornersOfParity r p, stepLog x q n)
          (⟨(k : ℕ), by omega⟩ : Fin m) := by
  simp only [logDiagonal]
  rw [Finset.sum_range_succ, Real.exp_add, sum_stepLog, mul_comm]

end GarsideBaxter.HigherTeichmuller
