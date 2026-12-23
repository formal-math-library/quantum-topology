import Canon.Lemmas.Greene.BergeList
import Canon.Lemmas.Greene.ContinuedFraction

/-!
# The small families with a tight vector on the Berge list

These are the families with a breakable tight vector.
For each family the norm string of a vertex basis is given together with the sum, over the basis
vectors that meet `e₀`, of the numerators of the strings in front of them weighted by the pairing
with `e₀`.  The parameters start at zero.
-/

namespace Greene

/-- Proposition 8.6(1): type III, with `m = a + 4`, `n = m + b - 1`. -/
theorem isBergeParameter_tight_first_fst (a b : ℕ) :
    IsBergeParameter (num (3 :: (List.replicate a (2 : ℤ) ++ 4 :: 3 :: tailTwos ((a : ℤ) + 3) b)))
      (-1 - num (3 :: List.replicate a (2 : ℤ)) + num (3 :: (List.replicate a (2 : ℤ) ++ [4]))) := by
  have hk : -1 - num (3 :: List.replicate a (2 : ℤ)) + num (3 :: (List.replicate a (2 : ℤ) ++ [4])) =
      4 * ((a : ℤ) + 1) + 3 := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, num_replicate_two,
      den_replicate_two]
    try ring
  have hp : num (3 :: (List.replicate a (2 : ℤ) ++ 4 :: 3 :: tailTwos ((a : ℤ) + 3) b)) =
      (b : ℤ) * (4 * ((a : ℤ) + 1) + 3) ^ 2 + 2 * (2 * (4 * ((a : ℤ) + 1) + 3) + 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIII.isBergeParameter
    ⟨2, 2 * ((a : ℤ) + 1) + 1, by positivity, by positivity, ⟨((a : ℤ) + 1), by ring⟩,
      Or.inr ⟨by ring, Or.inl ⟨(b : ℤ), by ring⟩⟩⟩

/-- Proposition 8.6(2): type IV, with `m = a + 5`, `n = m + b - 1`. -/
theorem isBergeParameter_tight_first_snd (a b : ℕ) :
    IsBergeParameter (num (3 :: 3 :: (List.replicate a (2 : ℤ) ++ 3 :: 3 :: tailTwos ((a : ℤ) + 4) b)))
      (-1 - num (3 :: 3 :: List.replicate a (2 : ℤ)) + num (3 :: 3 :: (List.replicate a (2 : ℤ) ++ [3]))) := by
  have hk : -1 - num (3 :: 3 :: List.replicate a (2 : ℤ)) + num (3 :: 3 :: (List.replicate a (2 : ℤ) ++ [3])) =
      5 * ((a : ℤ) + 1) + 7 := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, num_replicate_two,
      den_replicate_two]
    try ring
  have hp : num (3 :: 3 :: (List.replicate a (2 : ℤ) ++ 3 :: 3 :: tailTwos ((a : ℤ) + 4) b)) =
      (b : ℤ) * (5 * ((a : ℤ) + 1) + 7) ^ 2 + 5 * ((5 * ((a : ℤ) + 1) + 7) - 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIV.isBergeParameter
    ⟨5, 2 * ((a : ℤ) + 1) + 3, by positivity, by positivity,
      Or.inl ⟨by ring, Or.inl ⟨(b : ℤ), by ring⟩⟩⟩

/-- Proposition 8.7(1): type III, with `m = a + 5`, `n = m + b - 1`. -/
theorem isBergeParameter_tight_second_fst (a b : ℕ) :
    IsBergeParameter (num (3 :: (List.replicate a (2 : ℤ) ++ 3 :: 3 :: 2 :: tailTwos ((a : ℤ) + 4) b)))
      (1 + num (3 :: (List.replicate a (2 : ℤ) ++ [3]))) := by
  have hk : 1 + num (3 :: (List.replicate a (2 : ℤ) ++ [3])) =
      4 * ((a : ℤ) + 1) + 5 := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      ]
    try ring
  have hp : num (3 :: (List.replicate a (2 : ℤ) ++ 3 :: 3 :: 2 :: tailTwos ((a : ℤ) + 4) b)) =
      (b : ℤ) * (4 * ((a : ℤ) + 1) + 5) ^ 2 + 2 * (2 * (4 * ((a : ℤ) + 1) + 5) - 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIII.isBergeParameter
    ⟨2, 2 * ((a : ℤ) + 1) + 3, by positivity, by positivity, ⟨((a : ℤ) + 1) + 1, by ring⟩,
      Or.inl ⟨by ring, Or.inl ⟨(b : ℤ), by ring⟩⟩⟩

/-- Proposition 8.7(2): type V, with `s = a + 2`, `m = s + b + 2`, `n = m + c - 1`. -/
theorem isBergeParameter_tight_second_snd (a b c : ℕ) :
    IsBergeParameter (num (List.replicate a (2 : ℤ) ++ 4 :: (List.replicate b (2 : ℤ) ++ 3 :: ((a : ℤ) + 2) :: tailTwos ((b : ℤ) + 3) c)))
      (num (List.replicate a (2 : ℤ)) + num (List.replicate a (2 : ℤ) ++ 4 :: List.replicate b (2 : ℤ))) := by
  have hk : num (List.replicate a (2 : ℤ)) + num (List.replicate a (2 : ℤ) ++ 4 :: List.replicate b (2 : ℤ)) =
      2 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 2 * ((a : ℤ) + 1) + ((b : ℤ) + 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, num_replicate_two,
      den_replicate_two]
    try ring
  have hp : num (List.replicate a (2 : ℤ) ++ 4 :: (List.replicate b (2 : ℤ) ++ 3 :: ((a : ℤ) + 2) :: tailTwos ((b : ℤ) + 3) c)) =
      (c : ℤ) * (2 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 2 * ((a : ℤ) + 1) + ((b : ℤ) + 1)) ^ 2 + (2 * ((a : ℤ) + 1) + 1) * ((2 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 2 * ((a : ℤ) + 1) + ((b : ℤ) + 1)) + 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeV.isBergeParameter
    ⟨2 * ((a : ℤ) + 1) + 1, ((b : ℤ) + 1) + 1, by positivity, by positivity, ⟨((a : ℤ) + 1), by ring⟩,
      Or.inl ⟨by ring, Or.inl ⟨(c : ℤ), by ring⟩⟩⟩

/-- Proposition 8.7(3): type V, with `s = a + 2`, `m = s + b + 2`, `n = m + c - 1`. -/
theorem isBergeParameter_tight_second_thd (a b c : ℕ) :
    IsBergeParameter (num (((a : ℤ) + 2) :: 3 :: (List.replicate b (2 : ℤ) ++ 4 :: (List.replicate a (2 : ℤ) ++ tailTwos ((b : ℤ) + 4) c))))
      (num ([(a : ℤ) + 2] : List ℤ) + num (((a : ℤ) + 2) :: 3 :: List.replicate b (2 : ℤ))) := by
  have hk : num ([(a : ℤ) + 2] : List ℤ) + num (((a : ℤ) + 2) :: 3 :: List.replicate b (2 : ℤ)) =
      2 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 2 * ((a : ℤ) + 1) + ((b : ℤ) + 1) + 2 := by
    simp [num_cons, den_cons, num_replicate_two,
      den_replicate_two]
    try ring
  have hp : num (((a : ℤ) + 2) :: 3 :: (List.replicate b (2 : ℤ) ++ 4 :: (List.replicate a (2 : ℤ) ++ tailTwos ((b : ℤ) + 4) c))) =
      (c : ℤ) * (2 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 2 * ((a : ℤ) + 1) + ((b : ℤ) + 1) + 2) ^ 2 + (2 * ((a : ℤ) + 1) + 1) * ((2 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + 2 * ((a : ℤ) + 1) + ((b : ℤ) + 1) + 2) - 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeV.isBergeParameter
    ⟨2 * ((a : ℤ) + 1) + 1, ((b : ℤ) + 1) + 1, by positivity, by positivity, ⟨((a : ℤ) + 1), by ring⟩,
      Or.inr ⟨by ring, Or.inl ⟨(c : ℤ), by ring⟩⟩⟩

/-- Proposition 8.8(1): type III, with `t = a + 2`, `m = t + b + 4`, `n = m + c - 1`. -/
theorem isBergeParameter_tight_third_fst (a b c : ℕ) :
    IsBergeParameter (num (List.replicate (a + 1) (2 : ℤ) ++ 3 :: (List.replicate b (2 : ℤ) ++ 3 :: ((a : ℤ) + 4) :: 2 :: tailTwos ((b : ℤ) + 4) c)))
      (1 + num (List.replicate (a + 1) (2 : ℤ) ++ 3 :: (List.replicate b (2 : ℤ) ++ [3]))) := by
  have hk : 1 + num (List.replicate (a + 1) (2 : ℤ) ++ 3 :: (List.replicate b (2 : ℤ) ++ [3])) =
      2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + 2 * ((b : ℤ) + 1) + 2 := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      ]
    try ring
  have hp : num (List.replicate (a + 1) (2 : ℤ) ++ 3 :: (List.replicate b (2 : ℤ) ++ 3 :: ((a : ℤ) + 4) :: 2 :: tailTwos ((b : ℤ) + 4) c)) =
      (c : ℤ) * (2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + 2 * ((b : ℤ) + 1) + 2) ^ 2 + (((a : ℤ) + 2) + 1) * (2 * (2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + 2 * ((b : ℤ) + 1) + 2) - 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIII.isBergeParameter
    ⟨((a : ℤ) + 2) + 1, 2 * ((b : ℤ) + 1) + 3, by positivity, by positivity, ⟨((b : ℤ) + 1) + 1, by ring⟩,
      Or.inl ⟨by ring, Or.inl ⟨(c : ℤ), by ring⟩⟩⟩

/-- Proposition 8.8(2): type IV, with `t = a + 2`, `m = t + b + 4`, `n = m + c - 1`. -/
theorem isBergeParameter_tight_third_snd (a b c : ℕ) :
    IsBergeParameter (num (((a : ℤ) + 4) :: 3 :: (List.replicate b (2 : ℤ) ++ 3 :: (List.replicate (a + 1) (2 : ℤ) ++ 3 :: tailTwos ((b : ℤ) + 4) c))))
      (-1 - num (((a : ℤ) + 4) :: 3 :: List.replicate b (2 : ℤ)) + num (((a : ℤ) + 4) :: 3 :: (List.replicate b (2 : ℤ) ++ [3]))) := by
  have hk : -1 - num (((a : ℤ) + 4) :: 3 :: List.replicate b (2 : ℤ)) + num (((a : ℤ) + 4) :: 3 :: (List.replicate b (2 : ℤ) ++ [3])) =
      2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + 3 * ((b : ℤ) + 1) + 4 := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, num_replicate_two,
      den_replicate_two]
    try ring
  have hp : num (((a : ℤ) + 4) :: 3 :: (List.replicate b (2 : ℤ) ++ 3 :: (List.replicate (a + 1) (2 : ℤ) ++ 3 :: tailTwos ((b : ℤ) + 4) c))) =
      (c : ℤ) * (2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + 3 * ((b : ℤ) + 1) + 4) ^ 2 + (2 * ((a : ℤ) + 2) + 3) * ((2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + 3 * ((a : ℤ) + 2) + 3 * ((b : ℤ) + 1) + 4) - 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIV.isBergeParameter
    ⟨2 * ((a : ℤ) + 2) + 3, 2 * ((b : ℤ) + 1) + 3, by positivity, by positivity,
      Or.inl ⟨by ring, Or.inl ⟨(c : ℤ), by ring⟩⟩⟩

/-- Proposition 8.8(3): type IV, with `t = a + 2`, `m = t + b + 3`, `n = m + c - 1`. -/
theorem isBergeParameter_tight_third_thd (a b c : ℕ) :
    IsBergeParameter (num (List.replicate (a + 1) (2 : ℤ) ++ 4 :: (List.replicate b (2 : ℤ) ++ ((a : ℤ) + 4) :: 2 :: tailTwos ((b : ℤ) + 3) c)))
      (-num (List.replicate a (2 : ℤ)) + num (List.replicate (a + 1) (2 : ℤ)) + num (List.replicate (a + 1) (2 : ℤ) ++ 4 :: List.replicate b (2 : ℤ))) := by
  have hk : -num (List.replicate a (2 : ℤ)) + num (List.replicate (a + 1) (2 : ℤ)) + num (List.replicate (a + 1) (2 : ℤ) ++ 4 :: List.replicate b (2 : ℤ)) =
      2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + ((a : ℤ) + 2) + ((b : ℤ) + 1) + 1 := by
    simp [num_cons, den_cons, num_replicate_two_append, num_replicate_two,
      den_replicate_two]
    try ring
  have hp : num (List.replicate (a + 1) (2 : ℤ) ++ 4 :: (List.replicate b (2 : ℤ) ++ ((a : ℤ) + 4) :: 2 :: tailTwos ((b : ℤ) + 3) c)) =
      (c : ℤ) * (2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + ((a : ℤ) + 2) + ((b : ℤ) + 1) + 1) ^ 2 + (2 * ((a : ℤ) + 2) + 1) * ((2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + ((a : ℤ) + 2) + ((b : ℤ) + 1) + 1) + 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIV.isBergeParameter
    ⟨2 * ((a : ℤ) + 2) + 1, 2 * ((b : ℤ) + 1) + 1, by positivity, by positivity,
      Or.inr ⟨by ring, Or.inl ⟨(c : ℤ), by ring⟩⟩⟩

/-- Proposition 8.8(4): type III, with `t = a + 2`, `m = t + b + 3`, `n = m + c - 1`. -/
theorem isBergeParameter_tight_third_fourth (a b c : ℕ) :
    IsBergeParameter (num (((a : ℤ) + 4) :: (List.replicate b (2 : ℤ) ++ 4 :: (List.replicate (a + 1) (2 : ℤ) ++ 3 :: tailTwos ((b : ℤ) + 3) c))))
      (-1 - num (((a : ℤ) + 4) :: List.replicate b (2 : ℤ)) + num (((a : ℤ) + 4) :: (List.replicate b (2 : ℤ) ++ [4]))) := by
  have hk : -1 - num (((a : ℤ) + 4) :: List.replicate b (2 : ℤ)) + num (((a : ℤ) + 4) :: (List.replicate b (2 : ℤ) ++ [4])) =
      2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + ((a : ℤ) + 2) + 2 * ((b : ℤ) + 1) + 2 := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, num_replicate_two,
      den_replicate_two]
    try ring
  have hp : num (((a : ℤ) + 4) :: (List.replicate b (2 : ℤ) ++ 4 :: (List.replicate (a + 1) (2 : ℤ) ++ 3 :: tailTwos ((b : ℤ) + 3) c))) =
      (c : ℤ) * (2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + ((a : ℤ) + 2) + 2 * ((b : ℤ) + 1) + 2) ^ 2 + (((a : ℤ) + 2) + 1) * (2 * (2 * ((a : ℤ) + 2) * ((b : ℤ) + 1) + ((a : ℤ) + 2) + 2 * ((b : ℤ) + 1) + 2) + 1) := by
    simp [num_cons, den_cons, num_replicate_two_append, den_replicate_two_append, 
      num_tailTwos, den_tailTwos]
    try ring
  rw [hk, hp]
  exact IsBergeIII.isBergeParameter
    ⟨((a : ℤ) + 2) + 1, 2 * ((b : ℤ) + 1) + 1, by positivity, by positivity, ⟨((b : ℤ) + 1), by ring⟩,
      Or.inr ⟨by ring, Or.inl ⟨(c : ℤ), by ring⟩⟩⟩

end Greene
