/-
The signs of the pairs of vertices of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.OfMaps

/-!
# The signs of the pairs of vertices of a cube

Kronheimer and Mrowka put a sign on each pair of vertices of the cube `{0, 1}^n`, and the space of
times of a pair has an orientation.  Around a square the product of both signs is `-1`.

## Main definition

* `FurtherProofs.SingularCube.pairSign v u`: the product of both signs.

## Main results

* `FurtherProofs.SingularCube.isMetricOrientation_sum`,
  `FurtherProofs.SingularCube.isMetricOrientation_iff`: the orientations of the spaces of times.
* `FurtherProofs.SingularCube.pairSign_update`: the sign of an edge.
* `FurtherProofs.SingularCube.pairSign_square`: the signs of a square.
* `FurtherProofs.SingularCube.signedMap_pairSign`: the maps of a cube without their signs.
-/

open SingularInstanton Function Finset GaugeAnalysis

namespace FurtherProofs.SingularCube

variable {n : ℕ}

/-- Sums over the coordinates in which two vertices differ. -/
theorem sum_differing {v u : Fin n → Fin 2} (h : u ≤ v) (F : Fin n → ℤ) :
    ∑ i ∈ differing v u, F i = ∑ i, ((v i : ℕ) - (u i : ℕ) : ℤ) * F i := by
  rw [differing, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have key : ∀ a b : Fin 2, b ≤ a → ((a : ℕ) - (b : ℕ) : ℤ) = if a ≠ b then 1 else 0 := by decide
  rw [key _ _ (h i)]
  split_ifs <;> simp

/-- The signs of the spaces of times. -/
theorem isMetricOrientation_sum : IsMetricOrientation fun v u : Fin n → Fin 2 =>
    (-1) ^ (∑ i ∈ differing v u, ∑ l ∈ Iio i, (u l : ℕ)) := by
  refine ⟨fun u i hi => congrArg _ ?_, fun w v u hv hu => ?_⟩
  · have hd : differing (update u i 1) u = {i} := by
      ext k
      rcases eq_or_ne k i with rfl | hk <;> simp [differing, *]
    rw [hd, sum_singleton]
    exact sum_congr rfl fun l hl => by rw [update_of_ne (mem_Iio.1 hl).ne]
  · have h1 : ((∑ i ∈ differing w v, ∑ l ∈ Iio i, (v l : ℕ)) +
        ∑ i ∈ differing v u, ∑ l ∈ Iio i, (u l : ℕ) : ℕ) =
        ∑ i ∈ differing w u, ∑ l ∈ Iio i, (u l : ℕ) +
          ∑ i ∈ differing w v, ((Iio i).filter fun j => j ∈ differing v u).card := by
      zify
      have h2 (i : Fin n) : (((Iio i).filter fun j => j ∈ differing v u).card : ℤ) =
          ∑ l ∈ Iio i, (v l : ℤ) - ∑ l ∈ Iio i, (u l : ℤ) := by
        rw [card_filter, Nat.cast_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun l _ => ?_
        have key : ∀ a b : Fin 2, b ≤ a → (if a ≠ b then 1 else 0 : ℤ) = (a : ℕ) - (b : ℕ) := by
          decide
        simpa [differing] using key _ _ (hu.le l)
      simp only [h2, sum_differing hv.le, sum_differing hu.le, sum_differing (hu.trans hv).le,
        ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    show (-1 : ℤ) ^ _ = (-1) ^ _ * (-1) ^ _ * _
    rw [← pow_add, h1, pow_add, mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, mul_one]

/-- **The orientations of the spaces of times** are given by one formula. -/
theorem isMetricOrientation_iff {ε : (Fin n → Fin 2) → (Fin n → Fin 2) → ℤ} :
    IsMetricOrientation ε ↔ ∀ v u, u < v →
      ε v u = (-1) ^ (∑ i ∈ differing v u, ∑ l ∈ Iio i, (u l : ℕ)) := by
  have h0 := isMetricOrientation_sum (n := n)
  refine ⟨fun h v => ?_, fun h => ⟨fun u i hi => ?_, fun w v u hv hu => ?_⟩⟩
  · -- one coordinate of the larger vertex after the other is lowered
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro u hu
      obtain ⟨i, hi⟩ := (Pi.lt_def.1 hu).2
      have h1 : u i = 0 ∧ v i = 1 := by
        revert hi
        generalize u i = a
        generalize v i = b
        revert a b
        decide
      have h2 : update (update v i 0) i 1 = v := by rw [update_idem, ← h1.2, update_eq_self]
      have h3 : update v i 0 < v := update_lt_self_iff.2 (h1.2 ▸ Fin.zero_lt_one)
      have h4 := (h.1 _ i (update_self i 0 v)).trans (h0.1 _ i (update_self i 0 v)).symm
      rw [h2] at h4
      have h5 : u ≤ update v i 0 := le_update_iff.2 ⟨h1.1.le, fun k _ => hu.le k⟩
      rcases h5.eq_or_lt with h5 | h5
      · rw [h5, h4]
      · rw [h.2 v _ u h3 h5, h4, ih _ h3 u h5]
        exact (h0.2 v _ u h3 h5).symm
  · rw [h _ _ (lt_update_self_iff.2 (hi ▸ Fin.zero_lt_one))]
    exact h0.1 u i hi
  · rw [h _ _ (hu.trans hv), h _ _ hv, h _ _ hu]
    exact h0.2 w v u hv hu

/-- The sign of a pair of vertices: that of the cube and the orientation of the times. -/
def pairSign (v u : Fin n → Fin 2) : ℤˣ :=
  (-1) ^ (∑ i ∈ differing v u, ∑ l ∈ Iio i, (u l : ℕ)) * (-1) ^ cubeExponent v u

theorem sum_Ici_update {u : Fin n → Fin 2} {i : Fin n} (hi : u i = 0) (j : Fin n) :
    ∑ k ∈ Ici j, (update u i 1 k : ℕ) = (∑ k ∈ Ici j, (u k : ℕ)) + if j ≤ i then 1 else 0 := by
  have h (k : Fin n) : (update u i 1 k : ℕ) = (u k : ℕ) + if k = i then 1 else 0 := by
    rcases eq_or_ne k i with rfl | hk
    · simp [hi]
    · simp [hk]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_Ici]

/-- The sign of an edge. -/
theorem pairSign_update {u : Fin n → Fin 2} {i : Fin n} (hi : u i = 0) :
    pairSign (update u i 1) u = (-1) ^ (∑ k ∈ Ici i, (update u i 1 k : ℕ)) := by
  have hd : differing (update u i 1) u = {i} := by
    ext k
    rcases eq_or_ne k i with rfl | hk <;> simp [differing, *]
  have h1 : ∑ k ∈ Iio i, (update u i 1 k : ℕ) = ∑ k ∈ Iio i, (u k : ℕ) :=
    sum_congr rfl fun k hk => by rw [update_of_ne (mem_Iio.1 hk).ne]
  have h2 : ∑ k, (update u i 1 k : ℕ) = (∑ k ∈ Iio i, (update u i 1 k : ℕ)) +
      ∑ k ∈ Ici i, (update u i 1 k : ℕ) := by
    rw [← sum_union (disjoint_left.2 fun a ha hb =>
      absurd (mem_Ici.1 hb) (not_le.2 (mem_Iio.1 ha)))]
    exact sum_congr (Finset.ext fun a => by simpa using lt_or_ge a i) fun _ _ => rfl
  rw [pairSign, CubePages.cubeExponent_update hi, hd, sum_singleton, h2, h1, pow_add, ← mul_assoc,
    Int.units_mul_self, one_mul]

/-- The signs of the edges of a square. -/
theorem pairSign_square {u : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j) (hi : u i = 0)
    (hj : u j = 0) {w : Fin n → Fin 2} (hw : w = update (update u i 1) j 1) :
    pairSign (update u i 1) u * pairSign w (update u i 1) =
      -(pairSign (update u j 1) u * pairSign w (update u j 1)) := by
  have hj' : update u i 1 j = 0 := (update_of_ne hij.symm ..).trans hj
  have hi' : update u j 1 i = 0 := (update_of_ne hij ..).trans hi
  have h1 : pairSign w (update u i 1) =
      (-1) ^ ((∑ k ∈ Ici j, (u k : ℕ)) + (if j ≤ i then 1 else 0) + if j ≤ j then 1 else 0) := by
    rw [hw, pairSign_update hj', sum_Ici_update hj', sum_Ici_update hi]
  have h2 : pairSign w (update u j 1) =
      (-1) ^ ((∑ k ∈ Ici i, (u k : ℕ)) + (if i ≤ j then 1 else 0) + if i ≤ i then 1 else 0) := by
    rw [hw, update_comm hij, pairSign_update hi', sum_Ici_update hi', sum_Ici_update hj]
  rw [h1, h2, pairSign_update hi, pairSign_update hj, sum_Ici_update hi, sum_Ici_update hj]
  rcases lt_or_gt_of_ne hij with h | h <;>
    simp [h.not_ge, h.le, pow_add, mul_comm]

/-- Every cube of maps that go down comes from maps without signs. -/
theorem signedMap_pairSign {M : (Fin n → Fin 2) → Type} [∀ v, AddCommGroup (M v)]
    {D : ∀ v, M v →+ M v} {f : ∀ v w, M v →+ M w}
    (hD : ∀ v, f v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • D v) (hf : ∀ v w, ¬w ≤ v → f v w = 0) :
    signedMap D (fun v u _ => (-1 : ℤ) ^ (∑ i ∈ differing v u, ∑ l ∈ Iio i, (u l : ℕ)) •
      (pairSign v u : ℤ) • f v u) = f := by
  funext v u
  by_cases h : u < v
  · rw [signedMap_of_lt h, smul_smul, smul_smul, pairSign, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rcases neg_one_pow_eq_or ℤ (∑ i ∈ differing v u, ∑ l ∈ Iio i, (u l : ℕ)) with h1 | h1 <;>
      rcases neg_one_pow_eq_or ℤ (cubeExponent v u) with h2 | h2 <;> simp [h1, h2]
  · by_cases h' : u ≤ v
    · obtain rfl := h'.eq_or_lt.resolve_right h
      rw [signedMap_self, hD]
    · rw [signedMap_eq_zero h', hf _ _ h']

end FurtherProofs.SingularCube
