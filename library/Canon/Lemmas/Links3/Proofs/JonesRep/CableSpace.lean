import Canon.Lemmas.JonesRep.Cable.Basic
import Canon.Published3.JonesApproximation.CabledPathModel

/-!
# The space of the cables in the path model, twice

The vectors of the path model that are symmetric in each of `n` cables of `m` strands form a space
in the proofs, on `m * n` strands, and officially, on `m + ⋯ + m` strands. The two are the same
space.

## Main results

* `Published3.Links.CableSpace.cableSpace_eq_comap`
-/

open Matrix

namespace Published3.Links.CableSpace

/-- The strands `i` and `i + 1` lie in one cable of `m` strands exactly when `i + 1` is no multiple
of `m`. -/
theorem mod_ne_iff {m : ℕ} (hm : 0 < m) (i : ℕ) : i % m ≠ m - 1 ↔ ¬ m ∣ i + 1 := by
  have h : m ∣ i + 1 ↔ m ∣ i % m + 1 := by
    conv_lhs => rw [← Nat.div_add_mod i m, add_assoc]
    exact Nat.dvd_add_right (dvd_mul_right m _)
  have hlt := Nat.mod_lt i hm
  rw [h]
  refine not_congr ⟨fun h' => ?_, fun h' => ?_⟩
  · rw [h', Nat.sub_add_cancel hm]
  · have := Nat.le_of_dvd (Nat.succ_pos _) h'
    omega

/-- On any multiple of `m` strands, a vector is killed by the Temperley–Lieb matrices inside the
cables of `m` strands in the form of the proofs, where these matrices are indexed by all natural
numbers, exactly when it is so in the official form. -/
theorem forall_fineTL_iff {m N : ℕ} (hN : m ∣ N) {r ℓ : ℕ} (v : JonesRep.Path r N ℓ → ℂ) :
    (∀ i, i % m ≠ m - 1 → JonesRep.Cable.fineTL r N ℓ i *ᵥ v = 0) ↔
      ∀ i : {i : Fin (N - 1) // ¬ m ∣ i + 1},
        (JonesRep.tl r N ℓ i).map Complex.ofReal *ᵥ v = 0 := by
  have hm {i : ℕ} (hi : i < N - 1) : 0 < m :=
    Nat.pos_of_dvd_of_pos hN (by omega)
  refine ⟨fun H i => ?_, fun H i hi => ?_⟩
  · rw [← JonesRep.Cable.fineTL_of_lt i.1.2]
    exact H i ((mod_ne_iff (hm i.1.2) i).2 i.2)
  · by_cases hi' : i < N - 1
    · rw [JonesRep.Cable.fineTL_of_lt hi']
      exact H ⟨⟨i, hi'⟩, (mod_ne_iff (hm hi') i).1 hi⟩
    · rw [JonesRep.Cable.fineTL_of_le (not_lt.1 hi'), zero_mulVec]

/-- Among the inner places of `n` cables of `m` strands, the multiples of `m` are those where a
cable starts. -/
theorem forall_sum_Iio_ne_iff {m n i : ℕ} (hi : i + 1 < n * m) :
    (∀ j : Fin n, ∑ _k ∈ Finset.Iio j, m ≠ i + 1) ↔ ¬ m ∣ i + 1 := by
  simp only [Finset.sum_const, Fin.card_Iio, smul_eq_mul]
  refine ⟨fun h ⟨j, hj⟩ => ?_, fun h j hj => h ⟨j, by rw [← hj, mul_comm]⟩⟩
  have hj' : j < n := lt_of_mul_lt_mul_right (by rwa [mul_comm, ← hj]) (Nat.zero_le m)
  exact h ⟨j, hj'⟩ (by rw [hj, mul_comm])

/-- The vectors that are symmetric in each cable are those killed by the Temperley–Lieb matrices of
two neighbouring strands of one cable. -/
theorem mem_cableSpace_iff {r ℓ n : ℕ} {c : Fin n → ℕ} (v : JonesRep.Path r (∑ k, c k) ℓ → ℂ) :
    v ∈ PathModel.cableSpace r ℓ c ↔
      ∀ i : Fin ((∑ k, c k) - 1), (∀ j, ∑ k ∈ Finset.Iio j, c k ≠ i + 1) →
        (JonesRep.tl r (∑ k, c k) ℓ i).map Complex.ofReal *ᵥ v = 0 := by
  simp [PathModel.cableSpace, Submodule.mem_iInf, Matrix.toLin'_apply]

/-- **The space of the cables**: the space of the proofs, on walks of `m * n` steps, is the official
one for `n` cables of `m` strands. -/
theorem cableSpace_eq_comap (r m n ℓ : ℕ) :
    JonesRep.Cable.cableSpace r m n ℓ = (PathModel.cableSpace r ℓ fun _ : Fin n => m).comap
      (LinearMap.funLeft ℂ ℂ (Equiv.cast (congrArg (JonesRep.Path r · ℓ)
        (by simp [mul_comm] : ∑ _k : Fin n, m = m * n)))) := by
  ext v
  have hN : ∑ _k : Fin n, m = n * m := by simp
  have key : ∀ {N : ℕ} (h : ∑ _k : Fin n, m = N) (v : JonesRep.Path r N ℓ → ℂ),
      (∀ i, i % m ≠ m - 1 → JonesRep.Cable.fineTL r N ℓ i *ᵥ v = 0) ↔
        LinearMap.funLeft ℂ ℂ (Equiv.cast (congrArg (JonesRep.Path r · ℓ) h)) v ∈
          PathModel.cableSpace r ℓ fun _ : Fin n => m := by
    rintro _ rfl v
    rw [forall_fineTL_iff (hN ▸ dvd_mul_left m n), mem_cableSpace_iff, Subtype.forall]
    refine forall_congr' fun i => ?_
    rw [forall_sum_Iio_ne_iff (by omega)]
    rfl
  rw [JonesRep.Cable.mem_cableSpace, Submodule.mem_comap]
  exact key (by simp [mul_comm]) v

end Published3.Links.CableSpace
