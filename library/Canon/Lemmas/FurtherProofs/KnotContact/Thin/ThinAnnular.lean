/-
Thin knots are annular.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OtherShortChords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Passage

/-!
# Thin knots are annular

A change of the short and the long chords at wide slices makes the words of a thin knot those of its
passages.

## Main results

* `KnotContact.Thin.IsThin.exists_isAnnular`
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows

variable {n m : ℕ} {R : Type*} [CommRing R]

variable {D : StepCounts n} {τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)} {q : ℕ} {β : Blocks n}
  {l : Rˣ} {s : ZMod (2 * m)} {M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}

/-- The cords as chords after the step `s`, in the numbers of the strands before it. -/
private def value (β : Blocks n) (q : ℕ) (s : ZMod (2 * m)) :
    CordAlg ℤ (Fin n) →ₐ[ℤ] FreeAlgebra R (SlicedChord n m) :=
  FreeAlgebra.lift ℤ fun p => FreeAlgebra.ι R (β.short q s (p, true))

private theorem cords_permTwist (x : CordAlg ℤ (Fin n)) :
    cords R (s + 1) ((permTwist R (β.renumber q s)).φ (FreeAlgebra.lift ℤ (FreeAlgebra.ι R) x)) =
      value β q s x := by
  have h : (((cords R (s + 1)).comp (permTwist R (β.renumber q s)).φ).restrictScalars ℤ).comp
      (FreeAlgebra.lift ℤ (FreeAlgebra.ι R)) = value β q s := by
    refine FreeAlgebra.hom_ext (funext fun p => ?_)
    simp [value, permTwist, cords, Blocks.short]
  exact DFunLike.congr_fun h x

private theorem cords_passage {g : Fin (n - 1) × Bool} (hg : β.letter q s = some g)
    (p : OffDiag (Fin n)) : cords R (s + 1) ((β.passage τ q l s).φ (FreeAlgebra.ι R p)) =
      value β q s ((τ s.val g).φ (FreeAlgebra.ι ℤ p)) := by
  rw [← cords_permTwist]
  simp [Blocks.passage, hg, Twist.baseChange]

private theorem passage_L_mul {g : Fin (n - 1) × Bool} (hg : β.letter q s = some g)
    {z : CordAlg ℤ (Fin n)} (hz : (τ s.val g).L = 1 - Matrix.single (outer g) (inner g) z) :
    (β.passage τ q l s).L.map (cords R (s + 1)) * N = Matrix.of fun i j =>
      N (β.renumber q s i) j - if i = outer g then
        value β q s z * N (β.renumber q s (inner g)) j else 0 := by
  have h1 : (β.passage τ q l s).L.map (cords R (s + 1)) * N =
      (τ s.val g).L.map (value β q s) * N.submatrix (β.renumber q s) id := by
    have h2 : (permTwist R (β.renumber q s)).L.map (cords R (s + 1)) * N =
        N.submatrix (β.renumber q s) id := by
      ext i j
      simp [permTwist, Matrix.mul_apply, apply_ite (cords R (s + 1))]
    have h3 : ((Twist.baseChange R (τ s.val g)).L.map (permTwist R (β.renumber q s)).φ).map
        (cords R (s + 1)) = (τ s.val g).L.map (value β q s) := by
      ext i j
      exact cords_permTwist _
    rw [Blocks.passage, hg, Option.elim_some, Twist.mul_L, Matrix.map_mul, Matrix.mul_assoc, h2, h3]
  rw [h1, hz]
  ext i j
  rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mul]
  by_cases hi : i = outer g
  · subst hi
    simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, hi, Ne.symm hi]

private theorem mul_passage_R' {g : Fin (n - 1) × Bool} (hg : β.letter q s = some g)
    {z : CordAlg ℤ (Fin n)} (hz : (τ s.val g).R' = 1 - Matrix.single (inner g) (outer g) z) :
    N * (β.passage τ q l s).R'.map (cords R (s + 1)) = Matrix.of fun i j =>
      N i (β.renumber q s j) - if j = outer g then
        N i (β.renumber q s (inner g)) * value β q s z else 0 := by
  have h1 : N * (β.passage τ q l s).R'.map (cords R (s + 1)) =
      N.submatrix id (β.renumber q s) * (τ s.val g).R'.map (value β q s) := by
    have h2 : N * (permTwist R (β.renumber q s)).R'.map (cords R (s + 1)) =
        N.submatrix id (β.renumber q s) := by
      ext i j
      simp [permTwist, Matrix.mul_apply, apply_ite (cords R (s + 1))]
    have h3 : ((Twist.baseChange R (τ s.val g)).R'.map (permTwist R (β.renumber q s)).φ).map
        (cords R (s + 1)) = (τ s.val g).R'.map (value β q s) := by
      ext i j
      exact cords_permTwist _
    rw [Blocks.passage, hg, Option.elim_some, Twist.mul_R', Matrix.map_mul, ← Matrix.mul_assoc, h2,
      h3]
  rw [h1, hz]
  ext i j
  rw [Matrix.map_sub _ (map_sub _), Matrix.mul_sub]
  by_cases hj : j = outer g
  · subst hj
    simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, hj, Ne.symm hj]

/-- Words for the long chords after the step `s`, in the numbers of the strands before it. -/
private def after (q : ℕ) (β : Blocks n) (l : Rˣ) (s : ZMod (2 * m))
    (N : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) :
    Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)) := fun i j =>
  (((if opposite s = 1 then firstScale l i else 1) *
    (if s = 1 then firstScale l j else 1)⁻¹ : Rˣ) : R) •
      N (β.renumber q (opposite s) i) (β.renumber q s j)

private theorem passage_of_none (h : β.letter q s = none) :
    β.passage τ q l s = if s = 1 then scaleTwist (firstScale l) else 1 := by
  rw [Blocks.passage, h, Option.elim_none]

private theorem passage_L_mul_of_none (h : β.letter q s = none) :
    (β.passage τ q l s).L.map (cords R (s + 1)) * N =
      Matrix.of fun i j => ((if s = 1 then firstScale l i else 1 : Rˣ) : R) • N i j := by
  rw [passage_of_none h]
  ext i j
  split_ifs
  · simp [scaleTwist, Matrix.mul_apply, Matrix.diagonal_apply, Algebra.smul_def]
  · simp [Matrix.map_one]

private theorem mul_passage_R'_of_none (h : β.letter q s = none) :
    N * (β.passage τ q l s).R'.map (cords R (s + 1)) =
      Matrix.of fun i j => (((if s = 1 then firstScale l j else 1)⁻¹ : Rˣ) : R) • N i j := by
  rw [passage_of_none h]
  ext i j
  split_ifs
  · simp [scaleTwist, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [← Algebra.commutes, ← Algebra.smul_def]
  · simp [Matrix.map_one]

private theorem moved_of_none (hr : β.letter q (opposite s) = none) (hs : β.letter q s = none) :
    moved (β.passage τ q l) s N = after q β l s N := by
  rw [moved, passage_L_mul_of_none hr, mul_passage_R'_of_none hs]
  ext i j
  simp only [Matrix.of_apply, after, Blocks.renumber_of_none hr, Blocks.renumber_of_none hs,
    smul_smul, Units.val_mul, Equiv.Perm.one_apply, mul_comm]

private theorem moved_of_left {g : Fin (n - 1) × Bool} (hr : β.letter q (opposite s) = some g)
    (hs : β.letter q s = none) (h1 : opposite s ≠ 1) {z : CordAlg ℤ (Fin n)}
    (hz : (τ (opposite s).val g).L = 1 - Matrix.single (outer g) (inner g) z) (i j : Fin n) :
    moved (β.passage τ q l) s N i j = after q β l s N i j -
      if i = outer g then value β q (opposite s) z * after q β l s N (inner g) j else 0 := by
  rw [moved, passage_L_mul hr hz, mul_passage_R'_of_none hs]
  simp only [Matrix.of_apply, after, if_neg h1, Blocks.renumber_of_none hs, one_mul, smul_sub,
    Equiv.Perm.one_apply, smul_ite, smul_zero, mul_smul_comm]

private theorem moved_of_right {g : Fin (n - 1) × Bool} (hr : β.letter q (opposite s) = none)
    (hs : β.letter q s = some g) (h1 : s ≠ 1) {z : CordAlg ℤ (Fin n)}
    (hz : (τ s.val g).R' = 1 - Matrix.single (inner g) (outer g) z) (i j : Fin n) :
    moved (β.passage τ q l) s N i j = after q β l s N i j -
      if j = outer g then after q β l s N i (inner g) * value β q s z else 0 := by
  rw [moved, Matrix.mul_assoc, mul_passage_R' hs hz, passage_L_mul_of_none hr]
  simp only [Matrix.of_apply, after, if_neg h1, Blocks.renumber_of_none hr, inv_one, mul_one,
    smul_sub, Equiv.Perm.one_apply, smul_ite, smul_zero, smul_mul_assoc]

/-- The long chords `Z` of the step `s` with straight boundaries, if `N` are those after it. -/
private def straighten (D : StepCounts n) (q : ℕ) (β : Blocks n) (l : Rˣ) (s : ZMod (2 * m)) (σ : R)
    (Z N : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) :
    Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)) := fun i j =>
  Z i j - ((β.letter q (opposite s)).elim 0 fun g => if i = outer g then
    ∑ u, (D.finish (opposite s).val g j u false : R) •
      (FreeAlgebra.ι R (β.short q (opposite s) (outward g, u)) * Z (inner g) j) +
    (σ * ∑ v, (D.finish (opposite s).val g j false v : R)) •
      (FreeAlgebra.ι R (.b (opposite s) (outward g)) * after q β l s N (inner g) j) else 0) -
  (β.letter q s).elim 0 fun g => if j = outer g then
    ∑ v, (D.start s.val g i false v : R) •
      (Z i (inner g) * FreeAlgebra.ι R (β.short q s (inward g, v))) -
    (∑ u, (D.start s.val g i u false : R)) •
      (after q β l s N i (inner g) * FreeAlgebra.ι R (.b s (inward g))) else 0

/-- The boundary of the long chords with straight boundaries. -/
private theorem map_signedDer_straighten {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    (hτ : ∀ k g, D.IsPassage k g (τ k g)) (h1 : β.letter q (1 : ZMod (2 * m)) = none)
    (h2 : β.letter q s = none ∨ β.letter q (opposite s) = none)
    (ha : ∀ s p, d (.a s p) = 0) (hb : ∀ s p g, β.letter q s = some g → d (.b s p) =
      FreeAlgebra.ι R (.a s p) - value β q s ((τ s.val g).φ (FreeAlgebra.ι ℤ p)))
    {σ : R} {Z Ξ K : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (hZ : ∀ i j, signedDer SlicedChord.degree d (Z i j) = σ • D.long q β l s M N i j + Ξ i j)
    (hN : ∀ i j, signedDer SlicedChord.degree d (N i j) = K i j)
    (hp : ∀ i j, parity R SlicedChord.degree (N i j) = -(σ • N i j)) (i j : Fin n) :
    signedDer SlicedChord.degree d (straighten D q β l s σ Z N i j) =
      σ • (M i j - moved (β.passage τ q l) s N i j) + straighten D q β l s (-σ) Ξ K i j := by
  have h3 (r : ZMod (2 * m)) (p) (x : FreeAlgebra R (SlicedChord n m)) :
      signedDer SlicedChord.degree d (FreeAlgebra.ι R (.a r p) * x) =
          FreeAlgebra.ι R (.a r p) * signedDer SlicedChord.degree d x ∧
        signedDer SlicedChord.degree d (x * FreeAlgebra.ι R (.a r p)) =
          signedDer SlicedChord.degree d x * FreeAlgebra.ι R (.a r p) := by
    simp [signedDer_mul, signedDer_ι, ha, parity_ι, SlicedChord.degree]
  have h4 (r : ZMod (2 * m)) (p) (x : FreeAlgebra R (SlicedChord n m)) :
      signedDer SlicedChord.degree d (FreeAlgebra.ι R (.b r p) * x) =
          d (.b r p) * x - FreeAlgebra.ι R (.b r p) * signedDer SlicedChord.degree d x ∧
        signedDer SlicedChord.degree d (x * FreeAlgebra.ι R (.b r p)) =
          signedDer SlicedChord.degree d x * FreeAlgebra.ι R (.b r p) +
            parity R SlicedChord.degree x * d (.b r p) := by
    constructor
    · rw [signedDer_mul, signedDer_ι, parity_ι]
      simp [SlicedChord.degree, sub_eq_neg_add]
    · rw [signedDer_mul, signedDer_ι, add_comm]
  have h5 (r : ZMod (2 * m)) (p) (u) (x : FreeAlgebra R (SlicedChord n m)) :
      signedDer SlicedChord.degree d (FreeAlgebra.ι R (β.short q r (p, u)) * x) =
          FreeAlgebra.ι R (β.short q r (p, u)) * signedDer SlicedChord.degree d x ∧
        signedDer SlicedChord.degree d (x * FreeAlgebra.ι R (β.short q r (p, u))) =
          signedDer SlicedChord.degree d x * FreeAlgebra.ι R (β.short q r (p, u)) := by
    cases u
    · exact h3 _ _ _
    · exact h3 _ _ _
  rcases hr : β.letter q (opposite s) with _ | g
  · rcases hs : β.letter q s with _ | g
    · rw [moved_of_none hr hs]
      simp [straighten, hr, hs, hZ, StepCounts.long, after]
    · have h6 : s ≠ 1 := fun h => by simp [h, h1] at hs
      rw [moved_of_right hr hs h6 ((hτ _ g).R' i)]
      by_cases hj : j = outer g
      · subst hj
        have h7 : signedDer SlicedChord.degree d (after q β l s N i (inner g)) =
            after q β l s K i (inner g) ∧
              parity R SlicedChord.degree (after q β l s N i (inner g)) =
                -(σ • after q β l s N i (inner g)) := by simp [after, hN, hp, smul_comm σ]
        have h8 : (value β q s (∑ u, ∑ v, D.start s.val g i u v •
            if v then FreeAlgebra.ι ℤ (inward g) else (τ s.val g).φ (FreeAlgebra.ι ℤ (inward g))) :
              FreeAlgebra R (SlicedChord n m)) = ∑ u, ∑ v, (D.start s.val g i u v : R) •
            if v then FreeAlgebra.ι R (β.short q s (inward g, true)) else
              value β q s ((τ s.val g).φ (FreeAlgebra.ι ℤ (inward g))) := by
          have h9 : value β q s (FreeAlgebra.ι ℤ (inward g)) =
              FreeAlgebra.ι R (β.short q s (inward g, true)) := by simp [value]
          simp only [map_sum, map_zsmul, apply_ite (value β q s), h9, Int.cast_smul_eq_zsmul]
        have h9 : D.long q β l s M N i (outer g) = M i (outer g) - after q β l s N i (outer g) +
            ∑ u, ∑ v, (D.start s.val g i u v : R) •
              ((if u then after q β l s N i (inner g) else M i (inner g)) *
                FreeAlgebra.ι R (β.short q s (inward g, v))) := by
          simp [StepCounts.long, hr, hs, after]
        have h10 : D.long q β l s M N i (inner g) =
            M i (inner g) - after q β l s N i (inner g) := by
          simp [StepCounts.long, hr, hs, after, (outer_ne_inner g).symm]
        have h11 : FreeAlgebra.ι R (.a s (inward g)) =
          FreeAlgebra.ι R (β.short q s (inward g, false)) := rfl
        rw [h8]
        simp only [straighten, hr, hs, if_true, Option.elim_some, Option.elim_none, sub_zero,
          map_sub, map_smul, map_sum, (h5 _ _ _ _).2, (h4 _ _ _).2, h7.1, h7.2, hZ, hb _ _ _ hs]
        rw [h9, h10, h11]
        simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, mul_sub, mul_add,
          add_mul, sub_mul, neg_mul, smul_mul_assoc, mul_smul_comm]
        module
      · simp [straighten, hr, hs, hZ, hj, StepCounts.long, after]
  · have hs := h2.resolve_right (by simp [hr])
    have h6 : opposite s ≠ 1 := fun h => by simp [h, h1] at hr
    rw [moved_of_left hr hs h6 ((hτ _ g).L j)]
    by_cases hi : i = outer g
    · subst hi
      have h7 : signedDer SlicedChord.degree d (after q β l s N (inner g) j) =
          after q β l s K (inner g) j := by simp [after, hN]
      have h8 : (value β q (opposite s) (∑ u, ∑ v, D.finish (opposite s).val g j u v •
          if u then FreeAlgebra.ι ℤ (outward g) else
            (τ (opposite s).val g).φ (FreeAlgebra.ι ℤ (outward g))) :
              FreeAlgebra R (SlicedChord n m)) = ∑ u, ∑ v, (D.finish (opposite s).val g j u v : R) •
          if u then FreeAlgebra.ι R (β.short q (opposite s) (outward g, true)) else
            value β q (opposite s) ((τ (opposite s).val g).φ (FreeAlgebra.ι ℤ (outward g))) := by
        have h9 : value β q (opposite s) (FreeAlgebra.ι ℤ (outward g)) =
            FreeAlgebra.ι R (β.short q (opposite s) (outward g, true)) := by simp [value]
        simp only [map_sum, map_zsmul, apply_ite (value β q (opposite s)), h9,
          Int.cast_smul_eq_zsmul]
      rw [h8]
      simp only [straighten, hr, hs, if_true, Option.elim_some, Option.elim_none, sub_zero, map_sub,
        map_add, map_smul, map_sum, (h5 _ _ _ _).1, (h4 _ _ _).1, h7, hZ, hb _ _ _ hr]
      have h9 : D.long q β l s M N (outer g) j = M (outer g) j - after q β l s N (outer g) j +
          ∑ u, ∑ v, (D.finish (opposite s).val g j u v : R) •
            (FreeAlgebra.ι R (β.short q (opposite s) (outward g, u)) *
              (if v then after q β l s N (inner g) j else M (inner g) j)) := by
        simp [StepCounts.long, hr, hs, after]
      have h10 : D.long q β l s M N (inner g) j = M (inner g) j - after q β l s N (inner g) j := by
        simp [StepCounts.long, hr, hs, after, (outer_ne_inner g).symm]
      have h11 : FreeAlgebra.ι R (.a (opposite s) (outward g)) =
        FreeAlgebra.ι R (β.short q (opposite s) (outward g, false)) := rfl
      rw [h9, h10, h11]
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, mul_sub, mul_add, add_mul,
        sub_mul, smul_mul_assoc, mul_smul_comm]
      module
    · simp [straighten, hr, hs, hZ, hi, StepCounts.long, after]

private theorem straighten_sub_mem {S : Submodule R (FreeAlgebra R (SlicedChord n m))} {σ : R}
    {Z : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))} {i j : Fin n}
    (h1 : ∀ g, β.letter q (opposite s) = some g → i = outer g → ∀ u,
      FreeAlgebra.ι R (β.short q (opposite s) (outward g, u)) * Z (inner g) j ∈ S)
    (h2 : ∀ p i j, FreeAlgebra.ι R (.b (opposite s) p) * N i j ∈ S)
    (h3 : ∀ g, β.letter q s = some g → j = outer g → ∀ v,
      Z i (inner g) * FreeAlgebra.ι R (β.short q s (inward g, v)) ∈ S)
    (h4 : ∀ p i j, N i j * FreeAlgebra.ι R (.b s p) ∈ S) :
    straighten D q β l s σ Z N i j - Z i j ∈ S := by
  have h5 (x y z : FreeAlgebra R (SlicedChord n m)) : x - y - z - x = -(y + z) := by abel
  rw [straighten, h5, neg_mem_iff]
  refine add_mem ?_ ?_
  · rcases hr : β.letter q (opposite s) with _ | g
    · exact zero_mem _
    · rw [Option.elim_some]
      split_ifs with hi
      · refine add_mem (sum_mem fun u _ => S.smul_mem _ (h1 g hr hi u)) (S.smul_mem _ ?_)
        rw [after, mul_smul_comm]
        exact S.smul_mem _ (h2 _ _ _)
      · exact zero_mem _
  · rcases hs : β.letter q s with _ | g
    · exact zero_mem _
    · rw [Option.elim_some]
      split_ifs with hj
      · refine sub_mem (sum_mem fun v _ => S.smul_mem _ (h3 g hs hj v)) (S.smul_mem _ ?_)
        rw [after, smul_mul_assoc]
        exact S.smul_mem _ (h4 _ _ _)
      · exact zero_mem _

/-- The long chords at the wide slice after `s`. -/
private def wideChords (R : Type*) [CommRing R] (s : ZMod (2 * m)) :
    Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)) :=
  fun i j => FreeAlgebra.ι R (.e s i j)

/-- The change of the generators. -/
private def wideChange (D : StepCounts n) (q : ℕ) (β : Blocks n) (l : Rˣ) :
    FreeAlgebra R (SlicedChord n m) →ₐ[R] FreeAlgebra R (SlicedChord n m) :=
  FreeAlgebra.lift R fun
    | .e s i j => straighten D q β l s 1 (wideChords R s) (longChords R (s + 1)) i j
    | x => FreeAlgebra.ι R x

/-- The rank of a chord in the change of the generators. -/
private def wideRank (q : ℕ) (β : Blocks n) : SlicedChord n m → ℕ
  | .e s i j => 1 + ((β.letter q (opposite s)).elim 0 fun g => if i = outer g then 1 else 0) +
      (β.letter q s).elim 0 fun g => if j = outer g then 1 else 0
  | _ => 0

private theorem mem_homog {x y : SlicedChord n m} {j k i : ℕ} (hx : x.degree = j)
    (hy : y.degree = k) (hi : j + k = i) :
    FreeAlgebra.ι R x * FreeAlgebra.ι R y ∈ homog R SlicedChord.degree i := by
  subst hx hy hi
  exact mul_mem_homog (ι_mem_homog _ _) (ι_mem_homog _ _)

private theorem degree_short (p : OffDiag (Fin n) × Bool) : (β.short q s p).degree = 0 := by
  rcases p with ⟨p, _ | _⟩ <;> rfl

private theorem wideChange_mem_tame [NeZero m]
    (h2 : ∀ s : ZMod (2 * m), β.letter q s = none ∨ β.letter q (opposite s) = none) :
    wideChange D q β l ∈ tame R (SlicedChord.degree (n := n) (m := m)) := by
  have hF (x : SlicedChord n m) : wideChange D q β l (FreeAlgebra.ι R x) - FreeAlgebra.ι R x ∈
      homog R SlicedChord.degree x.degree ∧ wideChange D q β l (FreeAlgebra.ι R x) -
        FreeAlgebra.ι R x ∈ Subalgebra.toSubmodule (below R (wideRank q β) (wideRank q β x)) := by
    rcases x with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
    · simp [wideChange]
    · simp [wideChange]
    · simp [wideChange]
    · have h3 : wideChange D q β l (FreeAlgebra.ι R (.e s i j)) - FreeAlgebra.ι R (.e s i j) =
          straighten D q β l s 1 (wideChords R s) (longChords R (s + 1)) i j -
            wideChords R s i j := by
        simp [wideChange, wideChords]
      have h5 : 0 < wideRank q β (.e s i j) := by simp only [wideRank]; omega
      have h6 (p) : FreeAlgebra.ι R (β.short q s p) ∈ below R (wideRank q β)
          (wideRank q β (.e s i j)) ∧ FreeAlgebra.ι R (β.short q (opposite s) p) ∈
            below R (wideRank q β) (wideRank q β (.e s i j)) := by
        rcases p with ⟨p, _ | _⟩ <;> exact ⟨ι_mem_below h5, ι_mem_below h5⟩
      rw [h3]
      refine ⟨straighten_sub_mem (fun g _ _ u => mem_homog (degree_short _) rfl rfl)
        (fun p i j => mem_homog rfl rfl rfl) (fun g _ _ u => mem_homog rfl (degree_short _) rfl)
        fun p i j => mem_homog rfl rfl rfl, straighten_sub_mem (fun g hg hi u => ?_)
          (fun p i j => Subalgebra.mul_mem _ (ι_mem_below h5) (ι_mem_below h5))
          (fun g hg hj u => ?_) fun p i j => Subalgebra.mul_mem _ (ι_mem_below h5) (ι_mem_below h5)⟩
      · refine Subalgebra.mul_mem _ (h6 _).2 (ι_mem_below ?_)
        simp [wideRank, hg, hi, (h2 s).resolve_right (by simp [hg]), (outer_ne_inner g).symm]
      · refine Subalgebra.mul_mem _ (ι_mem_below ?_) (h6 _).1
        simp [wideRank, hg, hj, (h2 s).resolve_left (by simp [hg]), (outer_ne_inner g).symm]
  refine mem_tame_of_triangular (wideRank q β) (fun x => ?_) fun x => ⟨1, ?_⟩
  · simpa using add_mem (hF x).1 (ι_mem_homog SlicedChord.degree x)
  · simpa using (hF x).2

/-- Two differentials that agree on the short chords agree on their words. -/
private theorem signedDer_eq_of_mem_arc {d d' : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    (ha : ∀ s p, d' (.a s p) = d (.a s p)) (hb : ∀ s p, d' (.b s p) = d (.b s p)) {k : ℕ}
    {p : FreeAlgebra R (SlicedChord n m)} (hp : p ∈ arc R s k) :
    signedDer SlicedChord.degree d' p = signedDer SlicedChord.degree d p := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, -, p, rfl⟩ | ⟨k, -, p, rfl⟩
    · rw [signedDer_ι, signedDer_ι, ha]
    · rw [signedDer_ι, signedDer_ι, hb]
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [signedDer_mul, signedDer_mul, hx, hy]

private theorem straighten_add {σ : R}
    {Z Z' N' : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))} (i j : Fin n) :
    straighten D q β l s σ (Z + Z') (N + N') i j =
      straighten D q β l s σ Z N i j + straighten D q β l s σ Z' N' i j := by
  have h1 (i j) : after q β l s (N + N') i j = after q β l s N i j + after q β l s N' i j := by
    simp [after]
  rw [straighten, straighten, straighten]
  rcases β.letter q (opposite s) with _ | g <;> rcases β.letter q s with _ | g' <;>
    simp only [Option.elim_none, Option.elim_some, Matrix.add_apply, h1, mul_add, add_mul, smul_add,
      Finset.sum_add_distrib] <;> (try split_ifs) <;> abel

private theorem straighten_zero {σ : R} (i j : Fin n) : straighten D q β l s σ 0
    (0 : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) i j = 0 := by
  have h1 (i j) : after q β l s (0 : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) i j =
      0 := by simp [after]
  rw [straighten]
  rcases β.letter q (opposite s) with _ | g <;> rcases β.letter q s with _ | g' <;> simp [h1]

private theorem straighten_mem_arc [NeZero m] {r : ZMod (2 * m)} (hr : r = s ∨ r = opposite s)
    {σ : R} {Z : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (hZ : ∀ i j, Z i j ∈ arc R (r - 1) (m + 3)) (hN : ∀ i j, N i j ∈ arc R r (m + 2))
    (i j : Fin n) : straighten D q β l s σ Z N i j ∈ arc R (r - 1) (m + 3) := by
  have h1 {k : ℕ} (hk : k < m + 3) (p : OffDiag (Fin n)) :
      FreeAlgebra.ι R (.a (r - 1 + (k : ZMod (2 * m))) p) ∈ arc R (r - 1) (m + 3) ∧
        FreeAlgebra.ι R (.a (r - 1 + (k : ZMod (2 * m)) + 1) p) ∈ arc R (r - 1) (m + 3) ∧
          FreeAlgebra.ι R (.b (r - 1 + (k : ZMod (2 * m))) p) ∈ arc R (r - 1) (m + 3) :=
    ⟨Algebra.subset_adjoin (.inl ⟨k, hk.le, p, rfl⟩),
      Algebra.subset_adjoin (.inl ⟨k + 1, hk, p, by rw [Nat.cast_succ, add_assoc]⟩),
        Algebra.subset_adjoin (.inr ⟨k, hk, p, rfl⟩)⟩
  have h2 {r' : ZMod (2 * m)} (hr' : r' = r ∨ r' = opposite r) (p : OffDiag (Fin n)) :
      (∀ u, FreeAlgebra.ι R (β.short q r' (p, u)) ∈ arc R (r - 1) (m + 3)) ∧
        FreeAlgebra.ι R (.b r' p) ∈ arc R (r - 1) (m + 3) := by
    obtain ⟨k, hk, h3⟩ : ∃ k : ℕ, k < m + 3 ∧ r - 1 + (k : ZMod (2 * m)) = r' := by
      rcases hr' with rfl | rfl
      · exact ⟨1, by omega, by simp⟩
      · exact ⟨m + 1, by omega, by rw [opposite]; push_cast; ring⟩
    subst h3
    exact ⟨fun u => by cases u; exacts [(h1 hk _).1, (h1 hk _).2.1], (h1 hk _).2.2⟩
  have h3 (i j) : N i j ∈ arc R (r - 1) (m + 3) := by
    have h4 := arc_le (R := R) (n := n) (s := r - 1) (k := 1) (l := m + 2) (l' := m + 3) (by omega)
    rw [Nat.cast_one, sub_add_cancel] at h4
    exact h4 (hN i j)
  have h4 : (s = r ∨ s = opposite r) ∧ (opposite s = r ∨ opposite s = opposite r) := by
    rcases hr with rfl | rfl
    · exact ⟨.inl rfl, .inr rfl⟩
    · exact ⟨.inr (opposite_opposite s).symm, .inl rfl⟩
  have h5 := straighten_sub_mem (D := D) (β := β) (q := q) (l := l) (s := s) (N := N) (Z := Z)
    (σ := σ) (i := i) (j := j) (S := Subalgebra.toSubmodule (arc R (r - 1) (m + 3)))
    (fun g _ _ u => Subalgebra.mul_mem _ ((h2 h4.2 _).1 u) (hZ _ _))
    (fun p i j => Subalgebra.mul_mem _ (h2 h4.2 p).2 (h3 i j))
    (fun g _ _ u => Subalgebra.mul_mem _ (hZ _ _) ((h2 h4.1 _).1 u))
    fun p i j => Subalgebra.mul_mem _ (h3 i j) (h2 h4.1 p).2
  simpa using add_mem h5 (hZ i j)

private theorem matHomog_straighten {σ : R}
    {Z : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (hZ : MatHomog SlicedChord.degree 1 Z) (hN : MatHomog SlicedChord.degree 0 N) :
    MatHomog SlicedChord.degree 1 (straighten D q β l s σ Z N) := fun i j => by
  have h1 (r : ZMod (2 * m)) (p) : FreeAlgebra.ι R (β.short q r p) ∈ homog R SlicedChord.degree 0 :=
    degree_short (β := β) (q := q) (s := r) p ▸ ι_mem_homog _ _
  have h2 (r : ZMod (2 * m)) (p : OffDiag (Fin n)) :
      FreeAlgebra.ι R (.b r p) ∈ homog R SlicedChord.degree 1 :=
    ι_mem_homog SlicedChord.degree (.b r p)
  have h5 := straighten_sub_mem (D := D) (β := β) (q := q) (l := l) (s := s) (N := N) (Z := Z)
    (σ := σ) (i := i) (j := j) (S := homog R SlicedChord.degree 1)
    (fun g _ _ u => by simpa using mul_mem_homog (h1 _ _) (hZ _ _))
    (fun p i j => by simpa using mul_mem_homog (h2 _ _) (hN i j))
    (fun g _ _ u => by simpa using mul_mem_homog (hZ _ _) (h1 _ _))
    fun p i j => by simpa using mul_mem_homog (hN i j) (h2 _ _)
  simpa using add_mem h5 (hZ i j)

private theorem exists_isAnnular_of_straight (hτ : ∀ k g, D.IsPassage k g (τ k g)) [NeZero m]
    (h1 : β.letter q (1 : ZMod (2 * m)) = none)
    (h2 : ∀ s : ZMod (2 * m), β.letter q s = none ∨ β.letter q (opposite s) = none)
    {U μ : Rˣ} {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (h : IsThin (D.straight τ) q β U μ l d X Y ξ η) :
    ∃ d' ξ' η', IsAnnular (β.passage τ q l) d' X Y ξ' η' ∧
      ChainEquiv SlicedChord.degree d SlicedChord.degree d' := by
  set F := wideChange (R := R) (m := m) D q β l with hF
  have hFt : F ∈ tame R SlicedChord.degree := wideChange_mem_tame h2
  obtain ⟨G, hG, hFG, hGF⟩ := exists_tame_inverse hFt
  obtain ⟨hd, hc⟩ := h.isSemifree.change hFt hG hFG hGF
  have hFx {x : SlicedChord n m} (hx : x.degree ≤ 1) :
      F (FreeAlgebra.ι R x) = FreeAlgebra.ι R x := by
    rcases x with _ | _ | _ | _
    · simp [hF, wideChange]
    · simp [hF, wideChange]
    · simp [hF, wideChange]
    · simp [SlicedChord.degree] at hx
  have hGx {x : SlicedChord n m} (hx : x.degree ≤ 1) :
      G (FreeAlgebra.ι R x) = FreeAlgebra.ι R x := by
    conv_lhs => rw [← hFx hx]
    exact DFunLike.congr_fun hGF _
  have hGm {s : ZMod (2 * m)} {k p} (hp : p ∈ arc R s k) : G p = p :=
    map_eq_of_mem_arc (fun s p => hGx zero_le_one) (fun s p => hGx le_rfl) hp
  set d' := conjugate SlicedChord.degree d F G with hd'
  have hb (s : ZMod (2 * m)) (p) : d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((β.passage τ q l s).φ (FreeAlgebra.ι R p)) := by
    rcases hs : β.letter q s with _ | g
    · rw [h.b_rest s p hs, passage_of_none hs]
      split_ifs <;> simp [scaleTwist, cords]
    · have h3 : (FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ β.short q s)).comp
          (FreeAlgebra.lift ℤ fun p => FreeAlgebra.ι ℤ (p, true)) = value β q s :=
        FreeAlgebra.hom_ext (funext fun p => by simp [value])
      rw [cords_passage hs, h.b s p g hs, ← h3]
      simp [StepCounts.straight, Blocks.short]
  have hGc (s : ZMod (2 * m)) (x) : G (cords R s x) = cords R s x :=
    hGm (s := s) (k := 0) (by simpa using cords_mem_arc (R := R) (s := s) (Nat.zero_le 0) x)
  have hd's (s : ZMod (2 * m)) (p) : d' (.b s p) = d (.b s p) := by
    rw [hd', conjugate, hFx le_rfl, signedDer_ι, hb, map_sub, hGx zero_le_one, hGc]
  have hd'a (s : ZMod (2 * m)) (p) : d' (.a s p) = d (.a s p) := by
    rw [hd.eq_zero _ rfl, h.isSemifree.eq_zero _ rfl]
  have hbv (s : ZMod (2 * m)) (p) (g) (hg : β.letter q s = some g) : d (.b s p) =
      FreeAlgebra.ι R (.a s p) - value β q s ((τ s.val g).φ (FreeAlgebra.ι ℤ p)) := by
    rw [hb, cords_passage hg]
  have flat {W ζ : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
      (h3 : ∀ s, D.long q β l s (W s) (W (s + 1)) + (ζ s).map (signedDer SlicedChord.degree d) = 0)
      (hW : ∀ s, MatHomog SlicedChord.degree 0 (W s)) (s) (i j : Fin n) :
      W s i j - moved (β.passage τ q l) s (W (s + 1)) i j + signedDer SlicedChord.degree d
        (straighten D q β l s (-1) (ζ s) (W (s + 1)) i j) = 0 := by
    have h4 (i j) : signedDer SlicedChord.degree d (ζ s i j) =
        (-1 : R) • D.long q β l s (W s) (W (s + 1)) i j + (0 : Matrix (Fin n) (Fin n) _) i j := by
      have := congrFun₂ (h3 s) i j
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
      rw [eq_neg_of_add_eq_zero_right this, neg_one_smul, add_zero]
    rw [map_signedDer_straighten hτ h1 (h2 s) (fun s p => h.isSemifree.eq_zero _ rfl) hbv h4
      (K := 0) (fun i j => signedDer_eq_zero_of_mem_homog_zero h.isSemifree.eq_zero (hW _ i j))
      fun i j => by simp [parity_of_mem_homog (hW (s + 1) i j)], straighten_zero, add_zero,
        neg_one_smul, add_neg_cancel]
  have hξ (s : ZMod (2 * m)) (i j) :
      straighten D q β l s (-1) (ξ s) (X (s + 1)) i j ∈ arc R (s - 1) (m + 3) :=
    straighten_mem_arc (.inl rfl) (h.ξ_mem s) (fun i j => by simpa using h.X_mem (s + 1) i j) i j
  have hη (s : ZMod (2 * m)) (i j) :
      straighten D q β l s (-1) (η s) (Y (s + 1)) i j ∈ arc R (opposite s - 1) (m + 3) :=
    straighten_mem_arc (.inr rfl) (h.η_mem s)
      (fun i j => by simpa [opposite_add_one] using h.Y_mem (s + 1) i j) i j
  refine ⟨d', fun s => straighten D q β l s (-1) (ξ s) (X (s + 1)),
    fun s => straighten D q β l s (-1) (η s) (Y (s + 1)),
    { isSemifree := hd
      isUnit := fun s => ?_
      b := fun s p => (hd's s p).trans (hb s p)
      c := fun s i j => ?_
      e := fun s i j => ?_
      X_mem := h.X_mem
      Y_mem := h.Y_mem
      ξ_mem := hξ
      η_mem := hη
      X_homog := h.X_homog
      Y_homog := h.Y_homog
      ξ_homog := ?_
      η_homog := ?_
      flat_X := fun s => ?_
      flat_Y := fun s => ?_ }, hc⟩
  · rcases hs : β.letter q s with _ | g
    · rw [passage_of_none hs]
      split_ifs
      · have h3 (v : Fin n → Rˣ) : scaleTwist v * scaleTwist v⁻¹ = 1 := by
          rw [scaleTwist_mul, mul_inv_cancel]
          refine Twist.ext (FreeAlgebra.hom_ext (funext fun p => ?_)) ?_ ?_ <;> simp [scaleTwist]
        exact isUnit_iff_exists.2 ⟨_, h3 _, by simpa using h3 (firstScale l)⁻¹⟩
      · exact isUnit_one
    · rw [Blocks.passage, hs, Option.elim_some]
      exact ((Group.isUnit _).map (permTwist R)).mul ((hτ _ g).isUnit.map (Twist.baseChange R))
  · rw [hd', conjugate, hFx le_rfl, signedDer_ι, h.c, map_add, hGm (h.X_mem s i j),
      hGm (h.Y_mem s i j)]
  · have h3 : (moved (β.passage τ q l) s (longChords R (s + 1))).map G =
        moved (β.passage τ q l) s (longChords R (s + 1)) := by
      have h4 (r : ZMod (2 * m)) (A : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))) :
          (A.map (cords R r)).map G = A.map (cords R r) := by
        ext i j
        exact hGc _ _
      have h5 : (longChords R (s + 1)).map G = longChords R (s + 1) := by
        ext i j
        exact hGx le_rfl
      rw [moved, Matrix.map_mul, Matrix.map_mul, h4, h4, h5]
    have h4 : F (FreeAlgebra.ι R (.e s i j)) =
        straighten D q β l s 1 (wideChords R s) (longChords R (s + 1)) i j := by
      simp [hF, wideChange]
    rw [hd', conjugate, h4, map_signedDer_straighten hτ h1 (h2 s)
      (fun s p => h.isSemifree.eq_zero _ rfl) hbv (M := longChords R s) (Ξ := ξ s + η s)
      (K := X (s + 1) + Y (s + 1)) (fun i j => ?_) (fun i j => ?_) fun i j => ?_,
      one_smul, straighten_add, map_add, map_add, map_sub, hGm (hξ s i j), hGm (hη s i j),
      ← add_assoc]
    · congr 3
      · exact hGx le_rfl
      · exact congrFun₂ h3 i j
    · rw [wideChords, signedDer_ι, h.e, one_smul, add_assoc]
      rfl
    · rw [longChords, signedDer_ι, h.c]
      rfl
    · rw [longChords, parity_ι]
      simp [SlicedChord.degree]
  · exact fun s => matHomog_straighten (h.ξ_homog s) (h.X_homog _)
  · exact fun s => matHomog_straighten (h.η_homog s) (h.Y_homog _)
  · ext i j
    rw [Matrix.add_apply, Matrix.map_apply, signedDer_eq_of_mem_arc hd'a hd's (hξ s i j)]
    exact flat h.flat_X h.X_homog s i j
  · ext i j
    rw [Matrix.add_apply, Matrix.map_apply, signedDer_eq_of_mem_arc hd'a hd's (hη s i j)]
    exact flat h.flat_Y h.Y_homog s i j

/-- **Thin knots are annular.**  A change of the short and the long chords at wide slices makes the
words of a thin knot those of its passages. -/
theorem IsThin.exists_isAnnular {N : ℤ} (hD : D.IsTriangular N)
    (hτ : ∀ k g, D.IsPassage k g (τ k g)) (hq : 2 ≤ q) (hβ : β ≠ []) (hm : m = β.length * q)
    (h0 : β.getD 0 none = none) {U μ : Rˣ} {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (h : IsThin D q β U μ l d X Y ξ η) :
    ∃ d' ξ' η', IsAnnular (β.passage τ q l) d' X Y ξ' η' ∧
      ChainEquiv SlicedChord.degree d SlicedChord.degree d' := by
  have := List.length_pos_of_ne_nil hβ
  have : NeZero m := ⟨by rw [hm]; positivity⟩
  obtain ⟨d₁, ξ₁, η₁, h1, hc₁⟩ := h.exists_straight hD hτ
  obtain ⟨d', ξ', η', h', hc⟩ := exists_isAnnular_of_straight hτ (Blocks.letter_one hq hβ hm h0)
    (Blocks.letter_or_opposite (by omega) hm) h1
  exact ⟨d', ξ', η', h', hc₁.trans hc⟩

end KnotContact.Thin
