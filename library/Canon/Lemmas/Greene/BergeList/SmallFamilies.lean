import Canon.Lemmas.Greene.BergeList
import Canon.Lemmas.Greene.ContinuedFraction

/-!
# The small families without a tight vector on the Berge list

These are the families of all vectors just right and of a gappy but no tight vector.
For each family the norm string of a vertex basis is given together with the sum, over the basis
vectors that meet `e₀`, of the numerators of the strings in front of them weighted by the pairing
with `e₀`.  The parameters start at zero.
-/

namespace Greene

/-- The family of Proposition 6.2(1): type X, with `s = a + 2`. -/
theorem isBergeParameter_justRight_triangle_fst (a : ℕ) :
    IsBergeParameter (num (((a : ℤ) + 3) :: 3 :: 5 :: (List.replicate (a + 1) (2 : ℤ) ++ [3])))
      (-1 + num (((a : ℤ) + 3) :: 3 :: 5 :: List.replicate a (2 : ℤ)) - num (((a : ℤ) + 3) :: 3 :: 5 :: List.replicate (a + 1) (2 : ℤ))) := by
  have hk : -1 + num (((a : ℤ) + 3) :: 3 :: 5 :: List.replicate a (2 : ℤ)) - num (((a : ℤ) + 3) :: 3 :: 5 :: List.replicate (a + 1) (2 : ℤ)) =
      -11 * ((a : ℤ) + 3) + 3 := by
    simp [num_cons, den_cons, num_replicate_two,
      den_replicate_two]
    try ring
  rw [hk]
  refine IsBergeX.isBergeParameter ⟨?_, -((a : ℤ) + 3), by ring⟩
  simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      ]
  ring

/-- The family of Proposition 6.2(2): type IX, with `s = a + 2`. -/
theorem isBergeParameter_justRight_triangle_snd (a : ℕ) :
    IsBergeParameter (num (((a : ℤ) + 3) :: 4 :: 4 :: (List.replicate (a + 1) (2 : ℤ) ++ [3])))
      (-1 + num (((a : ℤ) + 3) :: 4 :: 4 :: List.replicate a (2 : ℤ)) - num (((a : ℤ) + 3) :: 4 :: 4 :: List.replicate (a + 1) (2 : ℤ))) := by
  have hk : -1 + num (((a : ℤ) + 3) :: 4 :: 4 :: List.replicate a (2 : ℤ)) - num (((a : ℤ) + 3) :: 4 :: 4 :: List.replicate (a + 1) (2 : ℤ)) =
      -11 * ((a : ℤ) + 3) + 2 := by
    simp [num_cons, den_cons, num_replicate_two,
      den_replicate_two]
    try ring
  rw [hk]
  refine IsBergeIX.isBergeParameter ⟨?_, -((a : ℤ) + 3), by ring⟩
  simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      ]
  ring

/-- Proposition 6.3(1): type X. -/
theorem isBergeParameter_justRight_path_fst :
    IsBergeParameter (num (([2, 3, 5, 3] : List ℤ)))
      (-1 + num ([2, 3] : List ℤ) - num ([2, 3, 5] : List ℤ)) := by
  have hk : -1 + num ([2, 3] : List ℤ) - num ([2, 3, 5] : List ℤ) =
      -19 := by
    simp [num_cons, den_cons, 
      ]
    try ring
  have hp : num (([2, 3, 5, 3] : List ℤ)) =
      64 := by
    simp [num_cons, den_cons, 
      ]
    try ring
  rw [hk, hp]
  exact IsBergeX.isBergeParameter ⟨by norm_num, -2, by norm_num⟩

/-- Proposition 6.3(2): type IX. -/
theorem isBergeParameter_justRight_path_snd :
    IsBergeParameter (num (([2, 4, 4, 3] : List ℤ)))
      (-1 + num ([2, 4] : List ℤ) - num ([2, 4, 4] : List ℤ)) := by
  have hk : -1 + num ([2, 4] : List ℤ) - num ([2, 4, 4] : List ℤ) =
      -20 := by
    simp [num_cons, den_cons, 
      ]
    try ring
  have hp : num (([2, 4, 4, 3] : List ℤ)) =
      71 := by
    simp [num_cons, den_cons, 
      ]
    try ring
  rw [hk, hp]
  exact IsBergeIX.isBergeParameter ⟨by norm_num, -2, by norm_num⟩

/-- Proposition 6.3(3): type IX, with `s = a + 2`. -/
theorem isBergeParameter_justRight_path_thd (a : ℕ) :
    IsBergeParameter (num (List.replicate (a + 1) (2 : ℤ) ++ [5, 3, (a : ℤ) + 3, 2]))
      (-1 + num (List.replicate (a + 1) (2 : ℤ) ++ [5, 3])) := by
  have hk : -1 + num (List.replicate (a + 1) (2 : ℤ) ++ [5, 3]) =
      11 * ((a : ℤ) + 2) + 2 := by
    simp [num_cons, den_cons, num_replicate_two_append, 
      ]
    try ring
  rw [hk]
  refine IsBergeIX.isBergeParameter ⟨?_, (a : ℤ) + 2, by ring⟩
  simp [num_cons, den_cons, num_replicate_two_append, 
      ]
  ring

/-- Proposition 6.3(4): type X, with `s = a + 2`. -/
theorem isBergeParameter_justRight_path_fourth (a : ℕ) :
    IsBergeParameter (num (List.replicate (a + 1) (2 : ℤ) ++ [4, 4, (a : ℤ) + 3, 2]))
      (-1 + num (List.replicate (a + 1) (2 : ℤ) ++ [4, 4])) := by
  have hk : -1 + num (List.replicate (a + 1) (2 : ℤ) ++ [4, 4]) =
      11 * ((a : ℤ) + 2) + 3 := by
    simp [num_cons, den_cons, num_replicate_two_append, 
      ]
    try ring
  rw [hk]
  refine IsBergeX.isBergeParameter ⟨?_, (a : ℤ) + 2, by ring⟩
  simp [num_cons, den_cons, num_replicate_two_append, 
      ]
  ring

/-- Proposition 6.3(5): type V, with `m = a + 4` and `n = m + b`. -/
theorem isBergeParameter_justRight_path_fifth (a b : ℕ) :
    IsBergeParameter (num (2 :: 2 :: ((a : ℤ) + 4) :: 4 :: (List.replicate a (2 : ℤ) ++ tailTwos 3 b)))
      (-num ([2] : List ℤ) + num ([2, 2, (a : ℤ) + 4] : List ℤ)) := by
  have hk : -num ([2] : List ℤ) + num ([2, 2, (a : ℤ) + 4] : List ℤ) =
      3 * (a : ℤ) + 8 := by
    simp [num_cons, den_cons, 
      ]
    try ring
  have hp : num (2 :: 2 :: ((a : ℤ) + 4) :: 4 :: (List.replicate a (2 : ℤ) ++ tailTwos 3 b)) =
      ((b : ℤ) + 1) * (3 * (a : ℤ) + 8) ^ 2 - 3 * ((3 * (a : ℤ) + 8) + 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeV.isBergeParameter
    ⟨3, (a : ℤ) + 3, by positivity, by positivity, ⟨1, by ring⟩,
      Or.inl ⟨by ring, Or.inr ⟨(b : ℤ) + 1, by ring⟩⟩⟩

/-- Proposition 6.4(1): type I with `k = 1`, for `n = a + 1`. -/
theorem isBergeParameter_justRight_path_twos (a : ℕ) :
    IsBergeParameter (num (List.replicate (a + 1) (2 : ℤ)))
      (1) := by
  have hk : 1 =
      1 := by
    simp [
      ]
    try ring
  have hp : num (List.replicate (a + 1) (2 : ℤ)) =
      (a : ℤ) + 2 := by
    simp [num_replicate_two,
      ]
    try ring
  rw [hk, hp]
  exact IsBergeI.isBergeParameter
    ⟨(a : ℤ) + 1, by positivity, one_pos, isCoprime_one_right, Or.inl (by ring)⟩

/-- Proposition 6.4(2): type III, with `n = a + 4`. -/
theorem isBergeParameter_justRight_path_short (a : ℕ) :
    IsBergeParameter (num (2 :: 2 :: 3 :: 5 :: List.replicate a (2 : ℤ)))
      (-num ([2] : List ℤ) + num ([2, 2, 3] : List ℤ)) := by
  have hk : -num ([2] : List ℤ) + num ([2, 2, 3] : List ℤ) =
      5 := by
    simp [num_cons, den_cons, 
      ]
    try ring
  have hp : num (2 :: 2 :: 3 :: 5 :: List.replicate a (2 : ℤ)) =
      25 * (a : ℤ) + 32 := by
    simp [num_cons, den_cons, num_replicate_two,
      den_replicate_two]
    try ring
  rw [hk, hp]
  exact IsBergeIII.isBergeParameter
    ⟨2, 3, by positivity, by positivity, ⟨1, by ring⟩,
      Or.inl ⟨by ring, Or.inr ⟨(a : ℤ) + 2, by ring⟩⟩⟩

/-- Lemma 7.2(1): type IV, with `s = a + 2`, `g = s + b + 3`, `n = g + c`. -/
theorem isBergeParameter_gappy_nothing_fst (a b c : ℕ) :
    IsBergeParameter (num (((a : ℤ) + 3) :: 2 :: ((b : ℤ) + 4) :: (List.replicate (a + 1) (2 : ℤ) ++ 4 :: (List.replicate b (2 : ℤ) ++ tailTwos 3 c))))
      (1 - num ([(a : ℤ) + 3, 2] : List ℤ) + num ([(a : ℤ) + 3, 2, (b : ℤ) + 4] : List ℤ)) := by
  have hk : 1 - num ([(a : ℤ) + 3, 2] : List ℤ) + num ([(a : ℤ) + 3, 2, (b : ℤ) + 4] : List ℤ) =
      2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + ((b : ℤ) + 1) + 2 := by
    simp [num_cons, den_cons, 
      ]
    try ring
  have hp : num (((a : ℤ) + 3) :: 2 :: ((b : ℤ) + 4) :: (List.replicate (a + 1) (2 : ℤ) ++ 4 :: (List.replicate b (2 : ℤ) ++ tailTwos 3 c))) =
      ((c : ℤ) + 1) * (2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + ((b : ℤ) + 1) + 2) ^ 2 - (2 * ((a : ℤ) + 2) + 1) * ((2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + ((b : ℤ) + 1) + 2) + 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIV.isBergeParameter
    ⟨2 * ((a : ℤ) + 2) + 1, 2 * ((b : ℤ) + 1) + 3, by positivity, by positivity,
      Or.inr ⟨by ring, Or.inr ⟨(c : ℤ) + 1, by ring⟩⟩⟩

/-- Lemma 7.2(3): type IV, with `s = a + 2`, `g = s + b + 3`, `n = g + c`. -/
theorem isBergeParameter_gappy_nothing_thd (a b c : ℕ) :
    IsBergeParameter (num (List.replicate (a + 1) (2 : ℤ) ++ 3 :: ((b : ℤ) + 3) :: ((a : ℤ) + 3) :: 3 :: (List.replicate b (2 : ℤ) ++ tailTwos 3 c)))
      (-1 + num (List.replicate (a + 1) (2 : ℤ) ++ [3, (b : ℤ) + 3])) := by
  have hk : -1 + num (List.replicate (a + 1) (2 : ℤ) ++ [3, (b : ℤ) + 3]) =
      2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + ((b : ℤ) + 1) + 1 := by
    simp [num_cons, den_cons, num_replicate_two_append, 
      ]
    try ring
  have hp : num (List.replicate (a + 1) (2 : ℤ) ++ 3 :: ((b : ℤ) + 3) :: ((a : ℤ) + 3) :: 3 :: (List.replicate b (2 : ℤ) ++ tailTwos 3 c)) =
      ((c : ℤ) + 1) * (2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + ((b : ℤ) + 1) + 1) ^ 2 - (2 * ((a : ℤ) + 2) + 1) * ((2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + ((b : ℤ) + 1) + 1) - 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIV.isBergeParameter
    ⟨2 * ((a : ℤ) + 2) + 1, 2 * ((b : ℤ) + 1) + 3, by positivity, by positivity,
      Or.inl ⟨by ring, Or.inr ⟨(c : ℤ) + 1, by ring⟩⟩⟩

/-- Lemma 7.2(4): type V, with `j = a + 3`, `g = j + b + 2`, `n = g + c`. -/
theorem isBergeParameter_gappy_nothing_fourth (a b c : ℕ) :
    IsBergeParameter (num (((a : ℤ) + 3) :: 2 :: ((b : ℤ) + 4) :: 3 :: (List.replicate a (2 : ℤ) ++ 3 :: (List.replicate b (2 : ℤ) ++ tailTwos 3 c))))
      (-num ([(a : ℤ) + 3] : List ℤ) + num ([(a : ℤ) + 3, 2, (b : ℤ) + 4] : List ℤ)) := by
  have hk : -num ([(a : ℤ) + 3] : List ℤ) + num ([(a : ℤ) + 3, 2, (b : ℤ) + 4] : List ℤ) =
      2 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 4 * ((a : ℤ) + 1) + 3 * ((b : ℤ) + 1) + 5 := by
    simp [num_cons, den_cons, 
      ]
    try ring
  have hp : num (((a : ℤ) + 3) :: 2 :: ((b : ℤ) + 4) :: 3 :: (List.replicate a (2 : ℤ) ++ 3 :: (List.replicate b (2 : ℤ) ++ tailTwos 3 c))) =
      ((c : ℤ) + 1) * (2 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 4 * ((a : ℤ) + 1) + 3 * ((b : ℤ) + 1) + 5) ^ 2 - (2 * ((a : ℤ) + 1) + 3) * ((2 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 4 * ((a : ℤ) + 1) + 3 * ((b : ℤ) + 1) + 5) + 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeV.isBergeParameter
    ⟨2 * ((a : ℤ) + 1) + 3, ((b : ℤ) + 1) + 2, by positivity, by positivity, ⟨((a : ℤ) + 1) + 1, by ring⟩,
      Or.inl ⟨by ring, Or.inr ⟨(c : ℤ) + 1, by ring⟩⟩⟩

/-- Lemma 7.2(5): type V, with `j = a + 3`, `g = j + b + 1`, `n = g + c`. -/
theorem isBergeParameter_gappy_nothing_fifth (a b c : ℕ) :
    IsBergeParameter (num (List.replicate a (2 : ℤ) ++ 3 :: ((b : ℤ) + 3) :: 2 :: ((a : ℤ) + 3) :: (List.replicate b (2 : ℤ) ++ tailTwos 3 c)))
      (-num (List.replicate a (2 : ℤ)) + num (List.replicate a (2 : ℤ) ++ [3, (b : ℤ) + 3])) := by
  have hk : -num (List.replicate a (2 : ℤ)) + num (List.replicate a (2 : ℤ) ++ [3, (b : ℤ) + 3]) =
      2 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 2 * ((a : ℤ) + 1) + ((b : ℤ) + 1) + 2 := by
    simp [num_cons, den_cons, num_replicate_two_append, num_replicate_two,
      ]
    try ring
  have hp : num (List.replicate a (2 : ℤ) ++ 3 :: ((b : ℤ) + 3) :: 2 :: ((a : ℤ) + 3) :: (List.replicate b (2 : ℤ) ++ tailTwos 3 c)) =
      ((c : ℤ) + 1) * (2 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 2 * ((a : ℤ) + 1) + ((b : ℤ) + 1) + 2) ^ 2 - (2 * ((a : ℤ) + 1) + 1) * ((2 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 2 * ((a : ℤ) + 1) + ((b : ℤ) + 1) + 2) - 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeV.isBergeParameter
    ⟨2 * ((a : ℤ) + 1) + 1, ((b : ℤ) + 1) + 1, by positivity, by positivity, ⟨((a : ℤ) + 1), by ring⟩,
      Or.inr ⟨by ring, Or.inr ⟨(c : ℤ) + 1, by ring⟩⟩⟩

/-- Lemma 7.3(1): type III, with `s = a + 2`, `g = s + b + 3`, `n = g + c`. -/
theorem isBergeParameter_gappy_expanded_fst (a b c : ℕ) :
    IsBergeParameter (num (((a : ℤ) + 3) :: ((b : ℤ) + 3) :: 3 :: (List.replicate (a + 1) (2 : ℤ) ++ 4 :: (List.replicate b (2 : ℤ) ++ tailTwos 3 c))))
      (1 - num (((a : ℤ) + 3) :: ((b : ℤ) + 3) :: 3 :: List.replicate a (2 : ℤ)) + num (((a : ℤ) + 3) :: ((b : ℤ) + 3) :: 3 :: List.replicate (a + 1) (2 : ℤ))) := by
  have hk : 1 - num (((a : ℤ) + 3) :: ((b : ℤ) + 3) :: 3 :: List.replicate a (2 : ℤ)) + num (((a : ℤ) + 3) :: ((b : ℤ) + 3) :: 3 :: List.replicate (a + 1) (2 : ℤ)) =
      2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + 2 * ((b : ℤ) + 1) + 2 := by
    simp [num_cons, den_cons, num_replicate_two,
      den_replicate_two]
    try ring
  have hp : num (((a : ℤ) + 3) :: ((b : ℤ) + 3) :: 3 :: (List.replicate (a + 1) (2 : ℤ) ++ 4 :: (List.replicate b (2 : ℤ) ++ tailTwos 3 c))) =
      ((c : ℤ) + 1) * (2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + 2 * ((b : ℤ) + 1) + 2) ^ 2 - (((a : ℤ) + 2) + 1) * (2 * (2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + 2 * ((b : ℤ) + 1) + 2) - 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIII.isBergeParameter
    ⟨((a : ℤ) + 2) + 1, 2 * ((b : ℤ) + 1) + 3, by positivity, by positivity, ⟨((b : ℤ) + 1) + 1, by ring⟩,
      Or.inl ⟨by ring, Or.inr ⟨(c : ℤ) + 1, by ring⟩⟩⟩

/-- Lemma 7.3(2): type III, with `g = a + 4`, `n = g + b`. -/
theorem isBergeParameter_gappy_expanded_snd (a b : ℕ) :
    IsBergeParameter (num (2 :: ((a : ℤ) + 3) :: 3 :: 4 :: (List.replicate a (2 : ℤ) ++ tailTwos 3 b)))
      (1 - num ([2, (a : ℤ) + 3] : List ℤ) + num ([2, (a : ℤ) + 3, 3] : List ℤ)) := by
  have hk : 1 - num ([2, (a : ℤ) + 3] : List ℤ) + num ([2, (a : ℤ) + 3, 3] : List ℤ) =
      4 * ((a : ℤ) + 1) + 5 := by
    simp [num_cons, den_cons, 
      ]
    try ring
  have hp : num (2 :: ((a : ℤ) + 3) :: 3 :: 4 :: (List.replicate a (2 : ℤ) ++ tailTwos 3 b)) =
      ((b : ℤ) + 1) * (4 * ((a : ℤ) + 1) + 5) ^ 2 - 2 * (2 * (4 * ((a : ℤ) + 1) + 5) - 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIII.isBergeParameter
    ⟨2, 2 * ((a : ℤ) + 1) + 3, by positivity, by positivity, ⟨((a : ℤ) + 1) + 1, by ring⟩,
      Or.inl ⟨by ring, Or.inr ⟨(b : ℤ) + 1, by ring⟩⟩⟩

/-- Lemma 7.3(3): type III, with `s = a + 2`, `g = s + b + 3`, `n = g + c`. -/
theorem isBergeParameter_gappy_expanded_thd (a b c : ℕ) :
    IsBergeParameter (num (List.replicate (a + 1) (2 : ℤ) ++ ((b : ℤ) + 4) :: 2 :: ((a : ℤ) + 3) :: 3 :: (List.replicate b (2 : ℤ) ++ tailTwos 3 c)))
      (-1 + num (List.replicate (a + 1) (2 : ℤ) ++ [(b : ℤ) + 4, 2])) := by
  have hk : -1 + num (List.replicate (a + 1) (2 : ℤ) ++ [(b : ℤ) + 4, 2]) =
      2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + 1 := by
    simp [num_cons, den_cons, num_replicate_two_append, 
      ]
    try ring
  have hp : num (List.replicate (a + 1) (2 : ℤ) ++ ((b : ℤ) + 4) :: 2 :: ((a : ℤ) + 3) :: 3 :: (List.replicate b (2 : ℤ) ++ tailTwos 3 c)) =
      ((c : ℤ) + 1) * (2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + 1) ^ 2 - ((a : ℤ) + 2) * (2 * (2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + 1) + 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIII.isBergeParameter
    ⟨((a : ℤ) + 2), 2 * ((b : ℤ) + 1) + 3, by positivity, by positivity, ⟨((b : ℤ) + 1) + 1, by ring⟩,
      Or.inr ⟨by ring, Or.inr ⟨(c : ℤ) + 1, by ring⟩⟩⟩

/-- Proposition 7.5(3): type III, with `s = a + 2`, `n = s + 2 + b`. -/
theorem isBergeParameter_gappy_triangle (a b : ℕ) :
    IsBergeParameter (num (((a : ℤ) + 3) :: 2 :: 3 :: (List.replicate (a + 1) (2 : ℤ) ++ tailTwos 5 b)))
      (1 - num ([(a : ℤ) + 3, 2] : List ℤ) + num ([(a : ℤ) + 3, 2, 3] : List ℤ)) := by
  have hk : 1 - num ([(a : ℤ) + 3, 2] : List ℤ) + num ([(a : ℤ) + 3, 2, 3] : List ℤ) =
      3 * ((a : ℤ) + 2) + 2 := by
    simp [num_cons, den_cons, 
      ]
    try ring
  have hp : num (((a : ℤ) + 3) :: 2 :: 3 :: (List.replicate (a + 1) (2 : ℤ) ++ tailTwos 5 b)) =
      ((b : ℤ) + 1) * (3 * ((a : ℤ) + 2) + 2) ^ 2 - (((a : ℤ) + 2) + 1) * (2 * (3 * ((a : ℤ) + 2) + 2) - 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIII.isBergeParameter
    ⟨((a : ℤ) + 2) + 1, 3, by positivity, by positivity, ⟨1, by ring⟩,
      Or.inl ⟨by ring, Or.inr ⟨(b : ℤ) + 1, by ring⟩⟩⟩

/-- A gappy family missing from Proposition 7.5, extending Lemma 7.2(5): type V, with
`j = a + 3` and `c` final entries of norm two. -/
theorem isBergeParameter_gappy_extra_fst (a c : ℕ) :
    IsBergeParameter (num (((a : ℤ) + 3) :: 2 :: 3 :: 3 :: (List.replicate a (2 : ℤ) ++ tailTwos 4 (c + 1))))
      (-1 + num ([(a : ℤ) + 3] : List ℤ) - num ([(a : ℤ) + 3, 2] : List ℤ) + num ([(a : ℤ) + 3, 2, 3] : List ℤ)) := by
  have hk : -1 + num ([(a : ℤ) + 3] : List ℤ) - num ([(a : ℤ) + 3, 2] : List ℤ) + num ([(a : ℤ) + 3, 2, 3] : List ℤ) =
      4 * (a : ℤ) + 9 := by
    simp [num_cons, den_cons]
    ring
  have hp : num (((a : ℤ) + 3) :: 2 :: 3 :: 3 :: (List.replicate a (2 : ℤ) ++ tailTwos 4 (c + 1))) =
      ((c : ℤ) + 2) * (4 * (a : ℤ) + 9) ^ 2 - (2 * (a : ℤ) + 5) * ((4 * (a : ℤ) + 9) + 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append,
      num_tailTwos, den_tailTwos]
    ring
  rw [hk, hp]
  exact IsBergeV.isBergeParameter
    ⟨2 * (a : ℤ) + 5, 2, by positivity, by positivity, ⟨(a : ℤ) + 2, by ring⟩,
      Or.inl ⟨by ring, Or.inr ⟨(c : ℤ) + 2, by ring⟩⟩⟩

/-- A gappy family missing from Proposition 7.5, extending Lemma 7.2(2): type III, with
`s = a + 2` and `c` final entries of norm two. -/
theorem isBergeParameter_gappy_extra_snd (a c : ℕ) :
    IsBergeParameter (num (List.replicate (a + 1) (2 : ℤ) ++ 3 :: 2 :: ((a : ℤ) + 3) :: tailTwos 4 (c + 1)))
      (-1 + num (List.replicate (a + 1) (2 : ℤ) ++ [3, 2])) := by
  have hk : -1 + num (List.replicate (a + 1) (2 : ℤ) ++ [3, 2]) =
      3 * (a : ℤ) + 7 := by
    simp [num_cons, den_cons, num_replicate_two_append]
    ring
  have hp : num (List.replicate (a + 1) (2 : ℤ) ++ 3 :: 2 :: ((a : ℤ) + 3) :: tailTwos 4 (c + 1)) =
      ((c : ℤ) + 2) * (3 * (a : ℤ) + 7) ^ 2 - ((a : ℤ) + 2) * (2 * (3 * (a : ℤ) + 7) + 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, num_tailTwos, den_tailTwos]
    ring
  rw [hk, hp]
  exact IsBergeIII.isBergeParameter
    ⟨(a : ℤ) + 2, 3, by positivity, by positivity, ⟨1, by ring⟩,
      Or.inr ⟨by ring, Or.inr ⟨(c : ℤ) + 2, by ring⟩⟩⟩

end Greene
