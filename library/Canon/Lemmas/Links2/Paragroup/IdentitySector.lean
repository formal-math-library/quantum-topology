import Canon.Lemmas.Links2.Paragroup.SectorAmplitude

/-!
# The sector of the identity connection

The entries of the sector of the identity connection at a string `x` are the cut-downs of `x` to the
strings that start and end at two given vertices.

## Main results

* `Published2.Paragroup.BiunitaryConnection.sector_one`
-/

open Matrix
open scoped Kronecker

namespace Published2.Paragroup.BiunitaryConnection

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (K : WeightedGraph V)

/-- A path followed by a vertical edge of the identity connection. -/
private def trivialEquiv (n : ℕ) (d : V) : (Σ b, (K.strings K.even).Path n b × PLift (b = d)) ≃
    (K.strings K.even).Path n d where
  toFun | ⟨_, p, ⟨rfl⟩⟩ => p
  invFun p := ⟨d, p, ⟨rfl⟩⟩
  left_inv | ⟨_, _, ⟨rfl⟩⟩ => rfl
  right_inv _ := rfl

private theorem startProj_apply (n : ℕ) (v d : V) (η p : (K.strings K.even).Path n d) :
    (K.strings K.even).startProj n v d η p = if η = p ∧ η.entry = v then 1 else 0 := by
  classical
  rw [StringGraph.startProj, diagonal_apply, ite_and]
  congr

private theorem rowAmp_one_apply (s : (one K).SectorIndex) {n : ℕ} {d : V}
    (η p : (K.strings K.even).Path n d) :
    (one K).rowAmp s n d η ⟨d, p, ⟨rfl⟩⟩ = (K.strings K.even).startProj n s.1 d η p := by
  rw [startProj_apply]
  induction n generalizing d with
  | zero =>
    classical
    cases η with | start h
    cases p with | start h'
    refine (rowAmp_zero (one K) s h d h' ⟨rfl⟩).trans
      (if_congr ⟨fun h1 => ?_, fun h1 => ?_⟩ rfl rfl)
    · subst h1
      exact ⟨congrArg _ (Subsingleton.elim _ _), rfl⟩
    · obtain ⟨c, a, ha, ⟨rfl⟩⟩ := s
      obtain ⟨-, h2⟩ := h1
      cases h2
      obtain rfl := Subsingleton.elim ha h'
      rfl
  | succ n ih =>
    cases η with | snoc l q
    cases p with | snoc k p
    refine (rowAmp_succ (one K) s l q k p ⟨rfl⟩).trans ?_
    obtain ⟨a, i⟩ := k
    obtain ⟨c, j⟩ := l
    by_cases h : a = c
    · subst h
      have : Subsingleton ((one K).Edge a a) := inferInstanceAs (Subsingleton (PLift (a = a)))
      refine (Fintype.sum_subsingleton _ (⟨rfl⟩ : PLift (a = a))).trans ?_
      have h1 : (one K).value i (⟨rfl⟩ : PLift (a = a)) (⟨rfl⟩ : PLift (d = d)) j =
          if i = j then 1 else 0 := rfl
      rw [h1]
      refine (congrArg (· * _) (ih q p)).trans ?_
      rw [ite_zero_mul_ite_zero, one_mul]
      refine if_congr ⟨fun ⟨⟨h2, h3⟩, h4⟩ => ⟨?_, h3⟩, fun ⟨h2, h3⟩ => ?_⟩ rfl rfl
      · rw [h2, h4]
      · cases h2
        exact ⟨⟨rfl, h3⟩, rfl⟩
    · rw [if_neg fun h1 => h (congrArg EdgeTo.source (StringGraph.Path.snoc.inj h1.1).1).symm]
      exact Finset.sum_eq_zero fun m' _ => absurd m'.down h

private theorem rowAmp_one (s : (one K).SectorIndex) (n : ℕ) (d : V) :
    (one K).rowAmp s n d =
      ((K.strings K.even).startProj n s.1 d).submatrix id (trivialEquiv K n d) := by
  refine Matrix.ext fun η x => ?_
  obtain ⟨_, p, ⟨rfl⟩⟩ := x
  exact rowAmp_one_apply K s η p

private theorem extend_one (n : ℕ) (x : (K.strings K.even).Level n) (d : V) :
    extend (K := K.strings K.even) (one K) x d =
      (x d).submatrix (trivialEquiv K n d) (trivialEquiv K n d) := by
  refine Matrix.ext fun y z => ?_
  obtain ⟨_, p, ⟨rfl⟩⟩ := y
  obtain ⟨_, q, ⟨rfl⟩⟩ := z
  refine (blockDiagonal'_apply_eq _ _ _ _).trans ?_
  rw [kroneckerMap_apply]
  exact (congrArg _ (one_apply_eq _)).trans (mul_one _)

private theorem conj_reindex {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (A B C : Matrix Y Y ℂ) :
    A.submatrix id e * B.submatrix e e * (C.submatrix id e)ᴴ = A * B * Cᴴ := by
  rw [submatrix_mul_equiv, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]

omit [DecidableEq V] in
/-- The projection onto the strings from a vertex, among the strings of any length. -/
theorem ofLevel_startProj (v : V) (n : ℕ) :
    (K.strings K.even).ofLevel n ((K.strings K.even).startProj n v) =
      (K.strings K.even).ofLevel 0 ((K.strings K.even).startProj 0 v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih, ← (K.strings K.even).incl_startProj, (K.strings K.even).ofLevel_incl]

/-- **The sector of the identity connection** cuts a string down to the lower ends of the vertical
edges. -/
theorem sector_one (x : (K.strings K.even).Alg) (s t : (one K).SectorIndex) :
    (one K).sector x s t = (K.strings K.even).ofLevel 0 ((K.strings K.even).startProj 0 s.1) * x *
      (K.strings K.even).ofLevel 0 ((K.strings K.even).startProj 0 t.1) := by
  obtain ⟨n, x, rfl⟩ := (K.strings K.even).exists_ofLevel x
  rw [sector_ofLevel_eq, ← ofLevel_startProj K s.1 n, ← ofLevel_startProj K t.1 n, ← map_mul,
    ← map_mul]
  refine congrArg _ (funext fun d => ?_)
  rw [rowAmp_one, rowAmp_one, extend_one]
  exact (conj_reindex _ _ _ _).trans
    (congrArg (_ * ·) (congrFun ((K.strings K.even).star_startProj n t.1) d))

/-- The projections onto the strings from the vertices add up to one. -/
theorem sum_startProj :
    ∑ s : (one K).SectorIndex,
      (K.strings K.even).ofLevel 0 ((K.strings K.even).startProj 0 s.1) = 1 := by
  rw [← map_sum, ← map_one ((K.strings K.even).ofLevel 0)]
  refine congrArg _ (funext fun d => Matrix.ext fun η p => ?_)
  cases η with | start h
  cases p with | start h'
  obtain rfl := Subsingleton.elim h h'
  rw [Finset.sum_apply, Matrix.sum_apply, Pi.one_apply, one_apply_eq,
    Finset.sum_eq_single ⟨d, d, h, ⟨rfl⟩⟩]
  · exact (startProj_apply K 0 d d _ _).trans (if_pos ⟨rfl, rfl⟩)
  · rintro ⟨c, a, ha, ⟨rfl⟩⟩ - hs
    refine (startProj_apply K 0 a d _ _).trans (if_neg fun h1 => hs ?_)
    obtain rfl : d = a := h1.2
    obtain rfl := Subsingleton.elim ha h
    rfl
  · exact fun h => absurd (Finset.mem_univ _) h

end Published2.Paragroup.BiunitaryConnection
