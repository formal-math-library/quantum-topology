import Canon.Lemmas.KhovanovRozansky.Rasmussen.KoszulExterior
import Canon.Lemmas.KhovanovRozansky.Cube

/-!
# The cube of resolutions in exterior coordinates

The tensor product of `c` complexes of graded factorizations, each split into two summands with
coordinates of rank one and with one possibly nonzero matrix entry, diagonal in these
coordinates, and of a list of factors whose product is split with one summand with exterior
coordinates, is split over the vertices of the cube `Fin c → Bool`
(`KhovanovRozansky.complex.exists_splitting_cube`).  This file gives the summand of every
vertex its exterior coordinates, for the Koszul pairs of the chosen summands followed by those
of the factors, and computes in them the matrix entries on the edges of the cube: the entry on
the edge in direction `i` multiplies the coefficient at a set by one of the two diagonal
entries of the `i`-th complex, according to whether the set contains the index of `i`, and by
the sign of the sum of the degrees of the summands before `i`.

## Main definitions and results

* `KhovanovRozansky.complex.cubeVec`, `KhovanovRozansky.complex.cubeShift`: the Koszul pairs,
  the degrees and the grading shift at a vertex of the cube.
* `KhovanovRozansky.complex.exists_splitting_cube_coord`: the cube of resolutions in
  coordinates.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

open Rasmussen

namespace complex

variable {ι : Type} {n : ℕ}

/-- The family at the vertex `t` of a cube of `c` complexes of two terms followed by `m₀`
factors: the entry of the chosen term of every complex, in the order of the complexes, followed
by the entries `a₀` of the factors. -/
def cubeVec {α : Type*} {m₀ : ℕ} (a₀ : Fin m₀ → α) :
    ∀ c : ℕ, (Fin c → Bool → α) → (Fin c → Bool) → Fin (m₀ + c) → α
  | 0, _, _ => a₀
  | c + 1, A, t => Fin.cons (A 0 (t 0)) (cubeVec a₀ c (fun i => A i.succ) fun i => t i.succ)

/-- The sum at the vertex `t` of a cube of `c` complexes of two terms of the numbers of the
chosen terms, added to `s₀`. -/
def cubeShift (s₀ : ℤ) : ∀ c : ℕ, (Fin c → Bool → ℤ) → (Fin c → Bool) → ℤ
  | 0, _, _ => s₀
  | c + 1, Sh, t => Sh 0 (t 0) + cubeShift s₀ c (fun i => Sh i.succ) fun i => t i.succ

/-- The entries of `cubeVec` at the complexes. -/
theorem cubeVec_castLE {α : Type*} {m₀ : ℕ} (a₀ : Fin m₀ → α) (c : ℕ) (A : Fin c → Bool → α)
    (t : Fin c → Bool) (i : Fin c) :
    cubeVec a₀ c A t (Fin.castLE (Nat.le_add_left c m₀) i) = A i (t i) := by
  induction c with
  | zero => exact i.elim0
  | succ c ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (fun i => A i.succ) (fun i => t i.succ) j

/-- The entries of `cubeVec` at the factors. -/
theorem cubeVec_add {α : Type*} {m₀ : ℕ} (a₀ : Fin m₀ → α) (c : ℕ) (A : Fin c → Bool → α)
    (t : Fin c → Bool) (q : Fin m₀) :
    cubeVec a₀ c A t ⟨c + q, by have := q.isLt; omega⟩ = a₀ q := by
  induction c with
  | zero => exact congrArg a₀ (Fin.ext (Nat.zero_add q))
  | succ c ih =>
    have h : (⟨c + 1 + q, by have := q.isLt; omega⟩ : Fin (m₀ + (c + 1))) =
        (⟨c + q, by have := q.isLt; omega⟩ : Fin (m₀ + c)).succ :=
      Fin.ext (by simp only [Fin.succ_mk]; omega)
    rw [h]
    exact ih (fun i => A i.succ) (fun i => t i.succ)

/-- The sum `cubeShift` in closed form. -/
theorem cubeShift_eq (s₀ : ℤ) (c : ℕ) (Sh : Fin c → Bool → ℤ) (t : Fin c → Bool) :
    cubeShift s₀ c Sh t = s₀ + ∑ i, Sh i (t i) := by
  induction c with
  | zero => simp [cubeShift]
  | succ c ih =>
    rw [Fin.sum_univ_succ]
    show Sh 0 (t 0) + cubeShift s₀ c (fun i => Sh i.succ) (fun i => t i.succ) = _
    rw [ih]
    ring

/-- The sum over the indices before `j.succ` is the term of `0` plus the sum over the indices
before `j` of the terms of their successors. -/
theorem sum_filter_lt_succ {c : ℕ} (g : Fin (c + 1) → ℤ) (j : Fin c) :
    ∑ l ∈ Finset.univ.filter (· < j.succ), g l =
      g 0 + ∑ l ∈ Finset.univ.filter (· < j), g l.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, if_pos (Fin.succ_pos j)]
  simp only [Fin.succ_lt_succ_iff]

/-- **The cube of resolutions in coordinates.**  Let `c` complexes be split into two summands
that have coordinates of rank one, with only the matrix entry from the first to the second
possibly nonzero, this entry being diagonal with the entries `u i`, `v i`; and let the tensor
product of the list `L₀` be split with one summand in degree zero that has exterior coordinates.
Then the tensor product of the complexes and `L₀` is split over the cube; the summand of a
vertex has exterior coordinates for the pairs of its summands followed by those of `L₀`; its
degree is the sum of the degrees of its summands; the matrix of the differential vanishes away
from the edges; and on the edge in direction `i` it multiplies the coefficient at a set `I` by
`v i` if `I` contains the index of `i` and by `u i` otherwise, and by the sign `(-1)` to the
sum of the degrees of the summands before `i`. -/
theorem exists_splitting_cube_coord {m₀ : ℕ} (L₀ : List (Piece ι n))
    (S₀ : Splitting (Piece.tensorList L₀).2 (Fin 0 → Bool)) (hdeg₀ : ∀ t, S₀.deg t = 0)
    {a₀ b₀ : Fin m₀ → MvPolynomial ι ℚ} {c₀ : Fin m₀ → ℤ} {s₀ : ℤ}
    (C₀ : ∀ t, ExteriorCoord (S₀.obj t) a₀ b₀ c₀ s₀) :
    ∀ (c : ℕ) (f : Fin c → Σ P : Piece ι n, Splitting P.2 Bool)
      (A B : Fin c → Bool → MvPolynomial ι ℚ) (K Sh : Fin c → Bool → ℤ)
      (R : ∀ i b, RankOneCoord ((f i).2.obj b) (A i b) (B i b) (K i b) (Sh i b))
      (u v : Fin c → MvPolynomial ι ℚ),
      (∀ i, ∀ b b' : Bool, ¬(b = false ∧ b' = true) → (f i).2.mat b b' = 0) →
      (∀ i x, (R i true).toLin (((f i).2.mat false true).1 x) =
        Matrix.toLin' !![u i, 0; 0, v i] ((R i false).toLin x)) →
      (c = 0 ∨ L₀ ≠ []) →
      ∀ L : List (Piece ι n), L = List.ofFn (fun i => (f i).1) ++ L₀ →
        ∃ (S : Splitting (Piece.tensorList L).2 (Fin c → Bool))
          (C : ∀ t, ExteriorCoord (S.obj t) (cubeVec a₀ c A t) (cubeVec b₀ c B t)
            (cubeVec c₀ c K t) (cubeShift s₀ c Sh t)),
          (∀ t, S.deg t = ∑ i, (f i).2.deg (t i)) ∧
          (∀ t t', (∀ i, t i = false → t' ≠ Function.update t i true) → S.mat t t' = 0) ∧
          ∀ t i, t i = false → ∀ x I,
            (C (Function.update t i true)).toLin ((S.mat t (Function.update t i true)).1 x) I =
              (((∑ l ∈ Finset.univ.filter (· < i), (f l).2.deg (t l)).negOnePow : ℤ) :
                  MvPolynomial ι ℚ) *
                (if Fin.castLE (Nat.le_add_left c m₀) i ∈ I then v i else u i) *
                (C t).toLin x I := by
  intro c
  induction c with
  | zero =>
    intro f A B K Sh R u v _ _ _ L hL
    rw [List.ofFn_zero, List.nil_append] at hL
    subst hL
    refine ⟨S₀, C₀, fun t => ?_, fun t t' _ => ?_, fun t i => i.elim0⟩
    · rw [hdeg₀]
      rfl
    · exact S₀.mat_eq_zero (by rw [hdeg₀, hdeg₀]; norm_num)
  | succ c ih =>
    intro f A B K Sh R u v hf hE h0 L hL
    have hL₀ : L₀ ≠ [] := h0.resolve_left (Nat.succ_ne_zero c)
    have hp : ∀ b b' : Bool, ¬(b = false ∧ b' = true) → (f 0).2.mat b b' = 0 := hf 0
    obtain ⟨L', hL'⟩ : ∃ L', L' = List.ofFn (fun i : Fin c => (f i.succ).1) ++ L₀ := ⟨_, rfl⟩
    have hL2 : L = (f 0).1 :: L' := by rw [hL, hL', List.ofFn_succ]; rfl
    subst hL2
    obtain ⟨S', C', hdeg, hzero, hedge⟩ := ih (fun i => f i.succ) (fun i => A i.succ)
      (fun i => B i.succ) (fun i => K i.succ) (fun i => Sh i.succ) (fun i b => R i.succ b)
      (fun i => u i.succ) (fun i => v i.succ) (fun i => hf i.succ) (fun i => hE i.succ)
      (Or.inr hL₀) L' hL'
    rcases L' with _ | ⟨q, L''⟩
    · exact absurd (List.append_eq_nil_iff.1 hL'.symm).2 hL₀
    · have hcons : ∀ t : Fin (c + 1) → Bool, ∃ b t₁, t = Fin.cons b t₁ :=
        fun t => ⟨t 0, Fin.tail t, (Fin.cons_self_tail t).symm⟩
      refine ⟨(f 0).2.cons S', fun t => (R 0 (t 0)).cons (C' (Fin.tail t)), fun t => ?_,
        fun t t' H => ?_, fun t i hti x I => ?_⟩
      · obtain ⟨b, t₁, rfl⟩ := hcons t
        show (f 0).2.deg b + S'.deg t₁ = _
        rw [hdeg]
        exact (Fin.sum_univ_succ (fun i : Fin (c + 1) =>
          (f i).2.deg (Fin.cons (α := fun _ => Bool) b t₁ i))).symm
      · obtain ⟨b, t₁, rfl⟩ := hcons t
        obtain ⟨b', t₁', rfl⟩ := hcons t'
        refine (Splitting.cons_mat (f 0).2 S' b b' t₁ t₁').trans ?_
        have h1 : GradedFactorization.tensorMap ((f 0).2.mat b b') (S'.delta t₁ t₁') = 0 := by
          by_cases hb : b = false ∧ b' = true
          · obtain ⟨rfl, rfl⟩ := hb
            have hne' : t₁ ≠ t₁' := by
              rintro rfl
              exact H 0 rfl (by rw [Fin.update_cons_zero])
            rw [S'.delta_of_ne hne', GradedFactorization.tensorMap_zero_right]
          · rw [hp b b' hb, GradedFactorization.tensorMap_zero_left]
        have h2 : GradedFactorization.tensorMap ((f 0).2.delta b b') (S'.mat t₁ t₁') = 0 := by
          by_cases hb : b = b'
          · subst hb
            rw [hzero t₁ t₁' ?_, GradedFactorization.tensorMap_zero_right]
            intro j hj e
            exact H j.succ hj (by rw [e, ← Fin.cons_update])
          · rw [(f 0).2.delta_of_ne hb, GradedFactorization.tensorMap_zero_left]
        rw [h1, h2, smul_zero, add_zero]
        rfl
      · obtain ⟨b, t₁, rfl⟩ := hcons t
        induction i using Fin.cases with
        | zero =>
          have hb : b = false := hti
          subst hb
          rw [Fin.update_cons_zero]
          have e : (((f 0).2.cons S').mat (Fin.cons false t₁) (Fin.cons true t₁)).1
              = TensorProduct.map ((f 0).2.mat false true).1 LinearMap.id := by
            rw [Splitting.cons_mat_of_ne (f 0).2 S' Bool.false_ne_true t₁]
            rfl
          have key := RankOneCoord.cons_toLin_map_left (R 0 false) (R 0 true) (C' t₁)
            ((f 0).2.mat false true).1 (u 0) (v 0) (hE 0) x I
          refine Eq.trans (congrArg (fun y => ((R 0 true).cons (C' t₁)).toLin y I)
            (LinearMap.congr_fun e x)) (key.trans ?_)
          have hs : (Finset.univ.filter fun l : Fin (c + 1) => l < 0) = ∅ :=
            Finset.filter_false_of_mem fun l _ => Fin.not_lt_zero l
          rw [hs, Finset.sum_empty, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul]
          rfl
        | succ j =>
          have htj : t₁ j = false := hti
          have hm : (f 0).2.mat b b = 0 :=
            hp b b fun h => Bool.false_ne_true (h.1.symm.trans h.2)
          rw [← Fin.cons_update]
          have e : (((f 0).2.cons S').mat (Fin.cons b t₁)
                (Fin.cons b (Function.update t₁ j true))).1
              = (((f 0).2.deg b).negOnePow : ℤ) • TensorProduct.map LinearMap.id
                  (S'.mat t₁ (Function.update t₁ j true)).1 := by
            rw [Splitting.cons_mat_of_eq (f 0).2 S' hm]
            rfl
          have key := RankOneCoord.cons_toLin_map_right (R 0 b) (C' t₁)
            (C' (Function.update t₁ j true)) (S'.mat t₁ (Function.update t₁ j true)).1
            (fun J => (((∑ l ∈ Finset.univ.filter (· < j),
                (f l.succ).2.deg (t₁ l)).negOnePow : ℤ) : MvPolynomial ι ℚ) *
              (if Fin.castLE (Nat.le_add_left c m₀) j ∈ J then v j.succ else u j.succ))
            (fun y J => hedge t₁ j htj y J) x I
          have e' : (((f 0).2.cons S').mat (Fin.cons b t₁)
                (Fin.cons b (Function.update t₁ j true))).1 x
              = (((f 0).2.deg b).negOnePow : ℤ) • TensorProduct.map LinearMap.id
                  (S'.mat t₁ (Function.update t₁ j true)).1 x :=
            LinearMap.congr_fun e x
          have h3 : ((R 0 b).cons (C' (Function.update t₁ j true))).toLin
              ((((f 0).2.deg b).negOnePow : ℤ) • TensorProduct.map LinearMap.id
                  (S'.mat t₁ (Function.update t₁ j true)).1 x) I =
              ((((f 0).2.deg b).negOnePow : ℤ) : MvPolynomial ι ℚ) *
                ((R 0 b).cons (C' (Function.update t₁ j true))).toLin
                  (TensorProduct.map LinearMap.id
                    (S'.mat t₁ (Function.update t₁ j true)).1 x) I :=
            (congrFun (map_zsmul ((R 0 b).cons (C' (Function.update t₁ j true))).toLin
              (((f 0).2.deg b).negOnePow : ℤ) (TensorProduct.map LinearMap.id
                (S'.mat t₁ (Function.update t₁ j true)).1 x)) I).trans
              (zsmul_eq_mul _ _)
          refine Eq.trans (congrArg (fun y => ((R 0 b).cons
            (C' (Function.update t₁ j true))).toLin y I) e') (h3.trans ?_)
          show _ = (((∑ l ∈ Finset.univ.filter (· < j.succ),
              (f l).2.deg ((Fin.cons b t₁ : Fin (c + 1) → Bool) l)).negOnePow : ℤ) :
                MvPolynomial ι ℚ) *
              (if Fin.castLE (Nat.le_add_left (c + 1) m₀) j.succ ∈ I then v j.succ
                else u j.succ) * ((R 0 b).cons (C' t₁)).toLin x I
          rw [key, sum_filter_lt_succ, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hmem : Fin.castLE (Nat.le_add_left c m₀) j ∈ tail I ↔
              Fin.castLE (Nat.le_add_left (c + 1) m₀) j.succ ∈ I := by
            rw [tail, Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
          simp only [hmem]
          ring

end complex

end KhovanovRozansky
