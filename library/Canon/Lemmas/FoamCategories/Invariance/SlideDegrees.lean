/-
The degrees of the maps of a column.
-/
import Canon.Lemmas.FoamCategories.Invariance.ColumnFixed
import Canon.Lemmas.KLR.MarkedStrandDegree
import Canon.Lemmas.KacMoody.HalfMarkedStrand

/-!
# Degrees of the maps of a column

When a dot on any strand has degree `d + d`, a crossing with the marked strand degree `d` and a
crossing of two other strands degree `-(d + d)`, the maps of `FoamCat.cornerColumn` for the
merge of `p + 1` strands are homogeneous: the crossing and the homotopy of degrees `d` and `-d`,
the thick crossing of degree `(p + 1) d`, the maps to and from `i^(p+1) j` of degrees `p d` and
`-p d`, those to and from `j i^(p+1)` of degree zero.

## Main results

* `FoamCat.IsLinearMarked.cornerColumn_mem`.
* `FoamCat.markedP_mul_markedX_self_mem`: the dot of the marked strand in `R(N s + t)`.
-/

namespace FoamCat

open KLRAlgebra MarkedColumn MulOpposite

/-- The degrees of the seven maps of a column. -/
structure ColumnDegrees {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]
    (G : ℤ → Submodule k A) (d : ℤ) (p : ℕ) (M : MergedColumn A) : Prop where
  /-- the crossing -/
  cross : M.cross ∈ G d
  /-- the thick crossing -/
  low : M.low ∈ G ((p + 1 : ℕ) * d)
  /-- the projection of the source -/
  projA : M.projA ∈ G 0
  /-- the projection of the target -/
  projB : M.projB ∈ G (p * d)
  /-- the inclusion in the source -/
  inclA : M.inclA ∈ G 0
  /-- the inclusion in the target -/
  inclB : M.inclB ∈ G (-(p * d))
  /-- the homotopy -/
  back : M.back ∈ G (-d)

namespace IsLinearMarked

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {a b : k} {P X T : ℕ → A}
  {n : ℕ} {G : ℤ → Submodule k A} {d : ℤ} (h : IsLinearMarked a b P X T n)
  (hG : IsMarkedGraded P X T n (fun e => (G e : Set A)) (d + d) d)

include h hG

/-- The idempotent of a block after the idempotent of a sequence can be written before an
element without changing its degree. -/
theorem idem_block_mul_mem {j lo N : ℕ} (hj : j < n) (hN : lo + N ≤ n)
    (hjb : j < lo ∨ lo + N ≤ j) {M : A} {e : ℤ} (hM : P j * M ∈ G e) :
    P j * blockIdem X T lo N * M ∈ G e := by
  have h1 := h.toIsMarkedHecke.blockIdem_mem_commPiece hG hj hN hjb
  have h2 := hG.mul_mem _ _ _ _ h1.2 hM
  rw [zero_add, ← mul_assoc, mul_assoc (P j) (blockIdem X T lo N) (P j), ← h1.1.eq, ← mul_assoc,
    h.idem j hj] at h2
  exact h2

/-- A run to the right of crossings of unmarked strands. -/
theorem upRun_mem_commPiece {j lo m : ℕ} (hj : j < n) (hm : lo + m < n)
    (hjb : j < lo ∨ lo + m < j) :
    upRun T lo m ∈ commPiece (fun e => (G e : Set A)) (P j) (m * -(d + d)) :=
  nilCycUp_mem_piece (one_mem_commPiece (hG.idem_mem j hj))
    (mul_mem_commPiece hG.mul_mem (h.idem j hj)) m fun c _ =>
    ⟨h.cross_idem j (lo + c) hj (by omega) (by omega) (by omega),
      hG.cross_mem j (lo + c) hj (by omega) (by omega) (by omega)⟩

/-- A run that moves the marked strand to the right has the degree of its crossings. -/
theorem idem_mul_upRun_mem {lo m : ℕ} (hm : lo + m < n) :
    P lo * upRun T lo m ∈ G (m * d) := by
  induction m with
  | zero => simpa using hG.idem_mem lo (by omega)
  | succ m ih =>
    have e : P lo * upRun T lo m * (P (lo + m) * T (lo + m)) = P lo * upRun T lo (m + 1) := by
      rw [h.idem_mul_upRun (by omega), mul_assoc (upRun T lo m), ← mul_assoc (P (lo + m)),
        h.idem _ (by omega), ← mul_assoc, ← h.idem_mul_upRun (by omega), upRun_succ, mul_assoc]
    have h2 := hG.mul_mem _ _ _ _ (ih (by omega)) (hG.cross_mem_lo (lo + m) (by omega))
    rw [e] at h2
    simpa [add_mul] using h2

/-- A run that moves the marked strand to the left has the degree of its crossings. -/
theorem idem_mul_downRun_mem {lo m : ℕ} (hm : lo + m < n) :
    P (lo + m) * downRun T lo m ∈ G (m * d) := by
  induction m with
  | zero => simpa using hG.idem_mem lo (by omega)
  | succ m ih =>
    have e : P (lo + m + 1) * T (lo + m) * (P (lo + m) * downRun T lo m) =
        P (lo + (m + 1)) * downRun T lo (m + 1) := by
      have h1 := h.cross_idem_hi (lo + m) (by omega)
      rw [h1, mul_assoc (T (lo + m)), ← mul_assoc (P (lo + m)), h.idem _ (by omega), ← mul_assoc,
        ← h1, downRun_succ, add_assoc, mul_assoc]
    have h2 := hG.mul_mem _ _ _ _ (hG.cross_mem_hi (lo + m) (by omega)) (ih (by omega))
    rw [e] at h2
    simpa [add_mul, add_comm] using h2

variable (hy : ∀ j, j < n → P j * X j ∈ G (d + d))

include hy

/-- A product of linear forms in a dot of an unmarked strand and the dot of the marked one. -/
theorem linProd_mem_commPiece {j lo m : ℕ} (hj : j < n) (hm : lo + m ≤ n)
    (hjb : j < lo ∨ lo + m ≤ j) :
    linProd a b X (X j) lo m ∈ commPiece (fun e => (G e : Set A)) (P j) (m * (d + d)) := by
  induction m generalizing lo with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact one_mem_commPiece (hG.idem_mem j hj)
  | succ m ih =>
    have h1 : linForm a b (X lo) (X j) ∈ commPiece (fun e => (G e : Set A)) (P j) (d + d) := by
      refine ⟨(((show Commute (P j) (X lo) from h.dot_idem j lo hj
          (by omega)).smul_right a)).add_right
        ((show Commute (P j) (X j) from h.dot_idem j j hj hj).smul_right b), ?_⟩
      show P j * linForm a b (X lo) (X j) ∈ G (d + d)
      rw [linForm, mul_add, mul_smul_comm, mul_smul_comm]
      exact add_mem (Submodule.smul_mem _ _ (hG.dot_mem j lo hj (by omega) (by omega)))
        (Submodule.smul_mem _ _ (hy j hj))
    have h2 := mul_mem_commPiece hG.mul_mem (h.idem j hj) _ _ _ _ h1
      (ih (lo := lo + 1) (by omega) (by omega))
    rw [show ((m + 1 : ℕ) : ℤ) * (d + d) = d + d + m * (d + d) by push_cast; ring]
    exact h2

omit hy in
/-- The degree of a corner map. -/
theorem cornerMap_mem {j lo N j' lo' N' : ℕ} (hj : j < n) (hN : lo + N ≤ n)
    (hjb : j < lo ∨ lo + N ≤ j) (hj' : j' < n) (hN' : lo' + N' ≤ n)
    (hjb' : j' < lo' ∨ lo' + N' ≤ j') {x : A} {e : ℤ} (h1 : P j * blockIdem X T lo N * x = x)
    (h2 : x * (P j' * blockIdem X T lo' N') = x) (hx : x ∈ G e) :
    cornerMap X T lo N lo' N' x ∈
      G (N.choose 2 * -(d + d) + e + N'.choose 2 * (d + d)) := by
  have hl : P j * x = x := by
    conv_lhs => rw [← h1, ← mul_assoc, ← mul_assoc, h.idem j hj]
    exact h1
  have hr : x * P j' = x := by
    conv_lhs => rw [← h2, mul_assoc, mul_assoc,
      ← (h.commute_idem_block hj' hN' hjb').eq, ← mul_assoc (P j'), h.idem j' hj']
    exact h2
  have hL := nilLong_mem_piece (T := fun c => T (lo + c)) (b := -(d + d))
    (one_mem_commPiece (hG.idem_mem j hj)) (mul_mem_commPiece hG.mul_mem (h.idem j hj)) N
    fun c _ => ⟨h.cross_idem j (lo + c) hj (by omega) (by omega) (by omega),
      hG.cross_mem j (lo + c) hj (by omega) (by omega) (by omega)⟩
  have hS := nilStair_mem_piece (X := fun c => X (lo' + c)) (a := d + d)
    (one_mem_commPiece (hG.idem_mem j' hj')) (mul_mem_commPiece hG.mul_mem (h.idem j' hj')) N'
    fun c _ => ⟨h.dot_idem j' (lo' + c) hj' (by omega),
      hG.dot_mem j' (lo' + c) hj' (by omega) (by omega)⟩
  have h3 := hG.mul_mem _ _ _ _ (hG.mul_mem _ _ _ _ hL.2 hx) hS.2
  rw [hL.1.eq, mul_assoc (nilLong _ N) (P j) x, hl, ← mul_assoc, mul_assoc (nilLong _ N) x,
    hr] at h3
  exact h3

omit h hG hy in
/-- The degrees of the maps between the idempotents of a column. -/
theorem cornerColumn_mem {u : kˣ} (h : IsLinearMarked (-(u : k)) b P X T n)
    (hG : IsMarkedGraded P X T n (fun e => (G e : Set A)) (d + d) d)
    (hy : ∀ j, j < n → P j * X j ∈ G (d + d)) {p : ℕ} (hn : p + 2 ≤ n) :
    ColumnDegrees G d p (cornerColumn b P X T u p) := by
  have hmul := mul_mem_commPiece hG.mul_mem (h.idem 0 (by omega))
  have e2 : ∀ m : ℕ, ((m + 1).choose 2 : ℤ) = m + m.choose 2 := fun m => by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    ring
  have hcast : ∀ {x : A} {e e' : ℤ}, x ∈ G e → e = e' → x ∈ G e' := fun h1 h2 => h2 ▸ h1
  refine ⟨?_, ?_, ?_, ?_, Submodule.smul_mem _ _ ?_, Submodule.smul_mem _ _ ?_,
    Submodule.smul_mem _ _ ?_⟩
  · have hx : MarkedColumn.crossAB P X T p ∈ G d :=
      h.idem_block_mul_mem hG (by omega) (by omega) (by omega) (hG.cross_mem_lo 0 (by omega))
    refine hcast (h.cornerMap_mem hG (j := 0) (j' := 1) (lo := 2) (lo' := 2) (N := p) (N' := p)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (mul_eq_self_of_idem (h.idA_mul_self hn) _) (h.crossAB_mul_idB hn) hx) ?_
    ring
  · have hx : crossLW P X T p ∈ G ((p + 1 : ℕ) * d) :=
      h.idem_block_mul_mem hG (by omega) (by omega) (by omega)
        (h.idem_mul_upRun_mem hG (by omega))
    refine hcast (h.cornerMap_mem hG (j := 0) (j' := p + 1) (lo := 1) (lo' := 0) (N := p + 1)
      (N' := p + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (mul_eq_self_of_idem (h.idL_mul_self hn) _) (h.crossLW_mul_idW hn) hx) ?_
    ring
  · have hx : MarkedColumn.projA P X T p ∈ G (p * -(d + d)) :=
      h.idem_block_mul_mem hG (by omega) (by omega) (by omega)
        (h.upRun_mem_commPiece hG (by omega) (by omega) (by omega)).2
    refine hcast (h.cornerMap_mem hG (j := 0) (j' := 0) (lo := 2) (lo' := 1) (N := p) (N' := p + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (mul_eq_self_of_idem (h.idA_mul_self hn) _) (h.projA_mul_idL hn) hx) ?_
    rw [e2]; ring
  · have hx : MarkedColumn.projB P X T p ∈ G (p * d + p * -(d + d)) := by
      refine h.idem_block_mul_mem hG (by omega) (by omega) (by omega) ?_
      have h1 := hG.mul_mem _ _ _ _ (h.idem_mul_upRun_mem hG (lo := 1) (m := p) (by omega))
        (h.upRun_mem_commPiece hG (j := 1 + p) (lo := 0) (m := p) (by omega) (by omega)
          (by omega)).2
      rw [h.idem_mul_upRun (by omega), mul_assoc (upRun T 1 p), ← mul_assoc (P (1 + p)),
        h.idem _ (by omega), ← mul_assoc (upRun T 1 p), ← h.idem_mul_upRun (by omega),
        mul_assoc] at h1
      exact h1
    refine hcast (h.cornerMap_mem hG (j := 1) (j' := p + 1) (lo := 2) (lo' := 0)
        (N := p) (N' := p + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (mul_eq_self_of_idem (h.idB_mul_self hn) _) (h.projB_mul_idW hn) hx) ?_
    rw [e2]; ring
  · have hx : MarkedColumn.inclA (-(u : k)) b P X T p ∈ G (p * (d + d)) :=
      h.idem_block_mul_mem hG (by omega) (by omega) (by omega)
        (h.linProd_mem_commPiece hG hy (by omega) (by omega) (by omega)).2
    refine hcast (h.cornerMap_mem hG (j := 0) (j' := 0) (lo := 1) (lo' := 2) (N := p + 1) (N' := p)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (mul_eq_self_of_idem (h.idL_mul_self hn) _) (h.inclA_mul_idA hn) hx) ?_
    rw [e2]; ring
  · have hx : MarkedColumn.inclB P X T p ∈ G (p * d) :=
      h.idem_block_mul_mem hG (by omega) (by omega) (by omega)
        (add_comm 1 p ▸ h.idem_mul_downRun_mem hG (lo := 1) (m := p) (by omega))
    refine hcast (h.cornerMap_mem hG (j := p + 1) (j' := 1) (lo := 0) (lo' := 2)
        (N := p + 1) (N' := p)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (mul_eq_self_of_idem (h.idW_mul_self hn) _) (h.inclB_mul_idB hn) hx) ?_
    rw [e2]; ring
  · obtain _ | m := p
    · simp [cornerMap, MarkedColumn.htpy]
    have hx : MarkedColumn.htpy (-(u : k)) b P X T (m + 1) ∈ G (-d) := by
      rw [MarkedColumn.htpy]
      refine neg_mem ?_
      have h0 : T 1 * (linProd (-(u : k)) b X (X 0) 3 m * upRun T 2 m) ∈
          commPiece (fun e => (G e : Set A)) (P 0) (-(d + d) + (m * (d + d) + m * -(d + d))) :=
        hmul _ _ _ _ ⟨h.cross_idem 0 1 (by omega) (by omega) (by omega) (by omega),
            hG.cross_mem 0 1 (by omega) (by omega) (by omega) (by omega)⟩
          (hmul _ _ _ _ (h.linProd_mem_commPiece hG hy (by omega) (by omega) (by omega))
            (h.upRun_mem_commPiece hG (by omega) (by omega) (by omega)))
      have hT : P 1 * T 0 = T 0 * P 0 := h.cross_idem_hi 0 (by omega)
      have h1 := hG.mul_mem _ _ _ _ (hG.cross_mem_hi 0 (by omega)) h0.2
      rw [zero_add, hT, mul_assoc (T 0), ← mul_assoc (P 0), h.idem 0 (by omega), ← mul_assoc,
        ← hT, mul_assoc] at h1
      have h2 := h.idem_block_mul_mem hG (j := 1) (lo := 2) (N := m + 1) (by omega) (by omega)
        (by omega) h1
      exact hcast h2 (by ring)
    refine hcast (h.cornerMap_mem hG (j := 1) (j' := 0) (lo := 2) (lo' := 2) (N := m + 1)
      (N' := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [MarkedColumn.htpy, mul_neg, ← mul_assoc, ← idB, h.idB_mul_self hn])
      (h.htpy_mul_idA hn) hx) ?_
    ring

end IsLinearMarked

open KacMoody in
/-- The dot of the marked strand of `R(N s + t)` has the degree of a dot of colour `t`. -/
theorem markedP_mul_markedX_self_mem {I : Type*} {k : Type*} [CommRing k]
    (Q : I → I → MvPolynomial (Fin 2) k) (s t : I) (N : ℕ) (c : I → I → ℤ) {j : ℕ} (hj : j ≤ N) :
    unop (markedP Q s t N j * markedX Q s t N j) ∈ grading c Q (markedLetters s t N) (c t t) := by
  have hcard := card_markedLetters s t N
  change dotAt Q (markedLetters s t N) j *
    wordIdem Q (markedLetters s t N) (markedWord s t N j) ∈ _
  rw [show wordIdem Q (markedLetters s t N) (markedWord s t N j) =
      idem Q (markedSeq s t N hj) from wordIdem_of_eq _,
    dotAt_of_lt Q (by rw [hcard]; omega), dotSum_mul_idem]
  have h1 := dot_mem_grading c Q (markedLetters s t N) ⟨j, by rw [hcard]; omega⟩
    (markedSeq s t N hj)
  rwa [markedSeq_apply, if_pos rfl] at h1

end FoamCat
