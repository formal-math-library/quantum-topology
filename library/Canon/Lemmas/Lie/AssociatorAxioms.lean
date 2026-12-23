import Canon.Lemmas.Lie.Cabling.Pull
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.PowerSeries.EqBelow

/-!
# Relations between the axioms of an associator in the tensor powers of `U(g)`

For a series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` and a symmetric tensor `t` of a Lie algebra `g`:

* if `Φ` is invertible, satisfies the pentagon relation, and the counit in the middle factor
  sends it to `1`, then the counits in the two other factors send it to `1`;
* the hexagon relation `Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` for `Φ`, with
  `R = exp(ℏ t / 2)`, gives the relation `Ψ^{312} · (Δ ⊗ id)(R) · Ψ = R₁₃ · Ψ^{132} · R₂₃` for
  `Ψ = Φ^{321}`;
* conversely, if `Φ` has constant term `1` and inverse `Ψ`, and the two relations hold for `Φ`
  and for `Ψ`, then `Ψ = Φ^{321}`.

All the maps between tensor powers in these relations are cabling maps
`UniversalEnvelopingAlgebra.pull`, which compose like the partial maps of the index types, so
that an identity between composites is an identity between functions on `Fin n`. The last
statement is proved degree by degree: the difference `δ` of the coefficients of degree `n` of
two solutions satisfies `δ^{231} + δ = δ^{213}` and `δ^{321} = δ`, which forces `2 δ^{231} = 0`.

## Main results

* `LieAlgebra.map_counitAt_zero_of_pentagon`, `LieAlgebra.map_counitAt_two_of_pentagon`
* `LieAlgebra.hexagon_reverse_of_hexagon`
* `LieAlgebra.eq_of_hexagon_of_mul_eq_one`, `LieAlgebra.eq_map_swap_of_hexagons`
-/

open scoped TensorProduct

namespace PowerSeries

variable {A : Type*} [Ring A]

/-- The coefficient of degree `n` of a product, for two pairs of series that agree below degree
`n`: the difference of the coefficients of the two products. -/
theorem coeff_mul_sub_coeff_mul {n : ℕ} {P P' Q Q' : PowerSeries A} (hP : EqBelow n P P')
    (hQ : EqBelow n Q Q') :
    coeff n (P * Q) - coeff n (P' * Q') =
      (coeff n P - coeff n P') * coeff 0 Q + coeff 0 P' * (coeff n Q - coeff n Q') := by
  have h1 : coeff n ((P - P') * Q) = (coeff n P - coeff n P') * coeff 0 Q := by
    rw [coeff_mul, Finset.sum_eq_single (n, 0)]
    · rw [map_sub]
    · intro p hp hne
      have h := Finset.mem_antidiagonal.mp hp
      have hlt : p.1 < n := by
        rcases Nat.lt_or_ge p.1 n with h' | h'
        · exact h'
        · exact absurd (Prod.ext (by simp; omega) (by simp; omega)) hne
      rw [map_sub, hP p.1 hlt, sub_self, zero_mul]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) h
  have h2 : coeff n (P' * (Q - Q')) = coeff 0 P' * (coeff n Q - coeff n Q') := by
    rw [coeff_mul, Finset.sum_eq_single (0, n)]
    · rw [map_sub]
    · intro p hp hne
      have h := Finset.mem_antidiagonal.mp hp
      have hlt : p.2 < n := by
        rcases Nat.lt_or_ge p.2 n with h' | h'
        · exact h'
        · exact absurd (Prod.ext (by simp; omega) (by simp; omega)) hne
      rw [map_sub, hQ p.2 hlt, sub_self, mul_zero]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h
  rw [← h1, ← h2, ← map_sub, ← map_add]
  congr 1
  rw [sub_mul, mul_sub]
  abel

/-- The coefficient of degree `n` of a product, for two pairs of series with constant term `1`
that agree below degree `n`: the difference of the coefficients of the two products is the sum
of the differences of the coefficients of the factors. -/
theorem coeff_mul_sub_coeff_mul_of_coeff_zero {n : ℕ} {P P' Q Q' : PowerSeries A}
    (hP : EqBelow n P P') (hQ : EqBelow n Q Q') (hP' : coeff 0 P' = 1) (hQ0 : coeff 0 Q = 1) :
    coeff n (P * Q) - coeff n (P' * Q') = (coeff n P - coeff n P') + (coeff n Q - coeff n Q') := by
  rw [coeff_mul_sub_coeff_mul hP hQ, hP', hQ0, mul_one, one_mul]

end PowerSeries

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

section Series

variable {ι κ κ' μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ'] [Fintype μ] [DecidableEq μ]

/-- Two composites of cabling maps that are attached to the same composite partial map agree. -/
theorem pull_pull_eq (f : κ → Option ι) (e : μ → Option κ) (f' : κ' → Option ι)
    (e' : μ → Option κ') (h : ∀ c, (e c).bind f = (e' c).bind f')
    (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    pull k g e (pull k g f x) = pull k g e' (pull k g f' x) := by
  rw [pull_pull, pull_pull]
  exact congrArg (fun φ => pull k g φ x) (funext h)

/-- A composite of cabling maps attached to partial maps whose composite is the identity is the
identity. -/
theorem pull_pull_eq_self (f : κ → Option ι) (e : ι → Option κ) (h : ∀ c, (e c).bind f = some c)
    (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    pull k g e (pull k g f x) = x := by
  have h' : (fun c => (e c).bind f) = some := funext h
  rw [pull_pull, h', pull_some]

/-- Two composites of cabling maps that are attached to the same composite partial map agree on
series. -/
theorem map_pull_map_pull_eq (f : κ → Option ι) (e : μ → Option κ) (f' : κ' → Option ι)
    (e' : μ → Option κ') (h : ∀ c, (e c).bind f = (e' c).bind f')
    (P : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (pull k g e).toRingHom (PowerSeries.map (pull k g f).toRingHom P) =
      PowerSeries.map (pull k g e').toRingHom (PowerSeries.map (pull k g f').toRingHom P) := by
  ext n
  simp only [PowerSeries.coeff_map]
  exact pull_pull_eq k g f e f' e' h _

/-- A composite of cabling maps attached to partial maps whose composite is the identity is the
identity on series. -/
theorem map_pull_map_pull_eq_self (f : κ → Option ι) (e : ι → Option κ)
    (h : ∀ c, (e c).bind f = some c)
    (P : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (pull k g e).toRingHom (PowerSeries.map (pull k g f).toRingHom P) = P := by
  ext n
  simp only [PowerSeries.coeff_map]
  exact pull_pull_eq_self k g f e h _

end Series

section Flip

/-- Exchanging the two factors in which a two-tensor is placed amounts to exchanging the two
factors of the tensor. -/
theorem legPair_comm (n : ℕ) {i j : Fin n} (hij : i ≠ j) (t : g ⊗[k] g) :
    legPair k g n j i t = legPair k g n i j (TensorProduct.comm k g g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.comm_tmul, legPair_tmul, legPair_tmul]
    exact ((legι_commute k g n hij b a).eq).symm
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

/-- The exchange of the two factors of the tensor square fixes `t₁₂` for a symmetric tensor
`t`. -/
theorem pull_swap_legPair {t : g ⊗[k] g} (ht : TensorProduct.comm k g g t = t) :
    pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) (legPair k g 2 0 1 t) =
      legPair k g 2 0 1 t := by
  have h : legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding =
      pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) :=
    legs_eq_pull k g _ _ (by decide)
  rw [← h, legs_apply_legPair]
  have h2 := legPair_comm k g 2 (i := 0) (j := 1) (by decide) t
  rw [ht] at h2
  exact h2

/-- The exchange of the two factors of the tensor square fixes the series `exp(ℏ t / 2)` of a
symmetric tensor `t`. -/
theorem map_pull_swap_expHalf [Algebra ℚ k] {t : g ⊗[k] g}
    (ht : TensorProduct.comm k g g t = t) :
    PowerSeries.map (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      (expHalf k g t) = expHalf k g t := by
  rw [expHalf_eq_halfExp, PowerSeries.map_halfExp, pull_swap_legPair k g ht]

end Flip

end UniversalEnvelopingAlgebra

namespace LieAlgebra

universe u v

open UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- An invertible series that satisfies the pentagon relation and that the counit in the middle
factor sends to `1` is sent to `1` by the counit in the first factor. -/
theorem map_counitAt_zero_of_pentagon
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} (hu : IsUnit Φ)
    (hc : PowerSeries.map (counitAt k g 1).toRingHom Φ = 1)
    (hp : PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (comulAt k g 2).toRingHom Φ * PowerSeries.map (comulAt k g 0).toRingHom Φ) :
    PowerSeries.map (counitAt k g 0).toRingHom Φ = 1 := by
  rw [legs_succEmb_three, comulAt_one_three, legs_castSuccEmb_three, comulAt_two_three,
    comulAt_zero_three] at hp
  rw [counitAt_eq_pull] at hc ⊢
  have h := congrArg
    (PowerSeries.map (pull k g (![some 0, some 2, some 3] : Fin 3 → Option (Fin 4))).toRingHom) hp
  rw [map_mul, map_mul, map_mul] at h
  -- the five terms
  have e1 := map_pull_map_pull_eq k g (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3))
    (![some 0, some 2, some 3] : Fin 3 → Option (Fin 4))
    (fun a : Fin 2 => some ((0 : Fin 3).succAbove a))
    (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) (by decide) Φ
  have e2 := map_pull_map_pull_eq_self k g
    (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3))
    (![some 0, some 2, some 3] : Fin 3 → Option (Fin 4)) (by decide) Φ
  have e3 := map_pull_map_pull_eq k g (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3))
    (![some 0, some 2, some 3] : Fin 3 → Option (Fin 4))
    (fun a : Fin 2 => some ((1 : Fin 3).succAbove a))
    (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) (by decide) Φ
  have e4 := map_pull_map_pull_eq k g (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3))
    (![some 0, some 2, some 3] : Fin 3 → Option (Fin 4))
    (fun a : Fin 2 => some ((1 : Fin 3).succAbove a))
    (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) (by decide) Φ
  have e5 := map_pull_map_pull_eq_self k g
    (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3))
    (![some 0, some 2, some 3] : Fin 3 → Option (Fin 4)) (by decide) Φ
  rw [e1, e2, e3, e4, e5, hc, map_one, map_one, mul_one, one_mul] at h
  have h' := hu.mul_left_injective (h.trans (one_mul Φ).symm)
  have h2 := congrArg
    (PowerSeries.map (pull k g (fun a : Fin 2 => some ((0 : Fin 3).succAbove a))).toRingHom) h'
  rw [map_one] at h2
  rw [← h2]
  exact (map_pull_map_pull_eq_self k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))
    (fun a : Fin 2 => some ((0 : Fin 3).succAbove a)) (by decide) _).symm

/-- An invertible series that satisfies the pentagon relation and that the counit in the middle
factor sends to `1` is sent to `1` by the counit in the last factor. -/
theorem map_counitAt_two_of_pentagon
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} (hu : IsUnit Φ)
    (hc : PowerSeries.map (counitAt k g 1).toRingHom Φ = 1)
    (hp : PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (comulAt k g 2).toRingHom Φ * PowerSeries.map (comulAt k g 0).toRingHom Φ) :
    PowerSeries.map (counitAt k g 2).toRingHom Φ = 1 := by
  rw [legs_succEmb_three, comulAt_one_three, legs_castSuccEmb_three, comulAt_two_three,
    comulAt_zero_three] at hp
  rw [counitAt_eq_pull] at hc ⊢
  have h := congrArg
    (PowerSeries.map (pull k g (![some 0, some 1, some 3] : Fin 3 → Option (Fin 4))).toRingHom) hp
  rw [map_mul, map_mul, map_mul] at h
  have e1 := map_pull_map_pull_eq k g (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3))
    (![some 0, some 1, some 3] : Fin 3 → Option (Fin 4))
    (fun a : Fin 2 => some ((1 : Fin 3).succAbove a))
    (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) (by decide) Φ
  have e2 := map_pull_map_pull_eq_self k g
    (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3))
    (![some 0, some 1, some 3] : Fin 3 → Option (Fin 4)) (by decide) Φ
  have e3 := map_pull_map_pull_eq k g (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3))
    (![some 0, some 1, some 3] : Fin 3 → Option (Fin 4))
    (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))
    (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) (by decide) Φ
  have e4 := map_pull_map_pull_eq_self k g
    (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3))
    (![some 0, some 1, some 3] : Fin 3 → Option (Fin 4)) (by decide) Φ
  have e5 := map_pull_map_pull_eq k g (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3))
    (![some 0, some 1, some 3] : Fin 3 → Option (Fin 4))
    (fun a : Fin 2 => some ((1 : Fin 3).succAbove a))
    (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) (by decide) Φ
  rw [e1, e2, e3, e4, e5, hc, map_one, map_one, mul_one, one_mul] at h
  have h' := hu.mul_right_injective (h.trans (mul_one Φ).symm)
  have h2 := congrArg
    (PowerSeries.map (pull k g (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))).toRingHom) h'
  rw [map_one] at h2
  rw [← h2]
  exact (map_pull_map_pull_eq_self k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))
    (fun a : Fin 2 => some ((2 : Fin 3).succAbove a)) (by decide) _).symm

variable [Algebra ℚ k]

/-- For a symmetric tensor `t`, the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` for `Φ` gives the relation
`Ψ^{312} · (Δ ⊗ id)(R) · Ψ = R₁₃ · Ψ^{132} · R₂₃` for `Ψ = Φ^{321}`. -/
theorem hexagon_reverse_of_hexagon {t : g ⊗[k] g} (ht : TensorProduct.comm k g g t = t)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hf : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t)) :
    PowerSeries.map
          (tensorPowerMap k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom
          (PowerSeries.map
            (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
            Φ) *
        PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) *
        PowerSeries.map
          (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map
          (tensorPowerMap k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (PowerSeries.map
            (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
            Φ) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t) := by
  rw [comulAt_one_two, legs_succAboveEmb_one_two, legs_castSuccEmb_two] at hf
  rw [comulAt_zero_two, legs_succAboveEmb_one_two, legs_succEmb_two]
  simp only [← pull_fin k g] at hf ⊢
  have h := congrArg
    (PowerSeries.map (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom) hf
  rw [map_mul, map_mul, map_mul, map_mul] at h
  have e1 := map_pull_map_pull_eq k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
    (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
    (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
    (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3)) (by decide) Φ
  have e2 := map_pull_map_pull_eq k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))
    (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
    (![some 1, some 0] : Fin 2 → Option (Fin 2))
    (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) (by decide) (expHalf k g t)
  have e4 := map_pull_map_pull_eq k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))
    (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
    (![some 1, some 0] : Fin 2 → Option (Fin 2))
    (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) (by decide) (expHalf k g t)
  have e5 := map_pull_map_pull_eq k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))
    (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
    (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
    (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3)) (by decide) Φ
  have e6 := map_pull_map_pull_eq k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))
    (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
    (![some 1, some 0] : Fin 2 → Option (Fin 2))
    (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) (by decide) (expHalf k g t)
  rw [e1, e2, e4, e5, e6, map_pull_swap_expHalf k g ht] at h
  exact h

/-- Two series with constant term `1` that satisfy the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` for the same series `R` with constant term
`1`, and such that each is inverse to the image of the other under the reversal of the three
factors, are equal. -/
theorem eq_of_hexagon_of_mul_eq_one
    {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    {Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hR : PowerSeries.coeff 0 R = 1)
    (h0 : PowerSeries.coeff 0 Φ = 1) (h0' : PowerSeries.coeff 0 Φ' = 1)
    (hf : PowerSeries.map
          (pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          R * Φ =
      PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          R *
        PowerSeries.map
          (pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
          R)
    (hf' : PowerSeries.map
          (pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ' *
        PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          R * Φ' =
      PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          R *
        PowerSeries.map
          (pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ' *
        PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
          R)
    (h1 : PowerSeries.map
        (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ * Φ' = 1)
    (h2 : PowerSeries.map
        (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ' * Φ = 1) :
    Φ' = Φ := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hE : PowerSeries.EqBelow n Φ' Φ := ih
    have hrefl : ∀ P : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g),
        PowerSeries.EqBelow n P P := fun P d _ => rfl
    have hone : ∀ {m : ℕ} (F : (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g) →ₐ[k]
        ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
        (P : PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)),
        PowerSeries.coeff 0 P = 1 → PowerSeries.coeff 0 (PowerSeries.map F.toRingHom P) = 1 := by
      intro m F P hP
      rw [PowerSeries.coeff_map, hP]
      exact map_one F
    have hmul : ∀ {P Q : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)},
        PowerSeries.coeff 0 P = 1 → PowerSeries.coeff 0 Q = 1 →
          PowerSeries.coeff 0 (P * Q) = 1 := by
      intro P Q hP hQ
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hP hQ ⊢
      rw [map_mul, hP, hQ, one_mul]
    set δ := PowerSeries.coeff n Φ' - PowerSeries.coeff n Φ with hδ
    -- the hexagon relation in degree `n`
    have hL : PowerSeries.coeff n (PowerSeries.map
          (pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ' *
        PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          R * Φ') -
        PowerSeries.coeff n (PowerSeries.map
          (pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          R * Φ) =
        pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) δ + δ := by
      rw [PowerSeries.coeff_mul_sub_coeff_mul_of_coeff_zero ((hE.map _).mul (hrefl _)) hE
        (hmul (hone _ _ h0) (hone _ _ hR)) h0',
        PowerSeries.coeff_mul_sub_coeff_mul_of_coeff_zero (hE.map _) (hrefl _) (hone _ _ h0)
          (hone _ _ hR), sub_self, add_zero, PowerSeries.coeff_map, PowerSeries.coeff_map,
        ← map_sub]
      rfl
    have hRr : PowerSeries.coeff n
        (PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          R *
        PowerSeries.map
          (pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ' *
        PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
          R) -
        PowerSeries.coeff n
        (PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          R *
        PowerSeries.map
          (pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
          R) =
        pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) δ := by
      rw [PowerSeries.coeff_mul_sub_coeff_mul_of_coeff_zero ((hrefl _).mul (hE.map _)) (hrefl _)
        (hmul (hone _ _ hR) (hone _ _ h0)) (hone _ _ hR),
        PowerSeries.coeff_mul_sub_coeff_mul_of_coeff_zero (hrefl _) (hE.map _) (hone _ _ hR)
          (hone _ _ h0'), sub_self, sub_self, zero_add, add_zero, PowerSeries.coeff_map,
        PowerSeries.coeff_map, ← map_sub]
      rfl
    have hE1 : pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) δ + δ =
        pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) δ := by
      rw [← hL, ← hRr, hf, hf']
    -- the inverse relations in degree `n`
    have hI1 : PowerSeries.coeff n (PowerSeries.map
          (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ * Φ') -
        PowerSeries.coeff n (PowerSeries.map
          (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ * Φ) =
        δ := by
      rw [PowerSeries.coeff_mul_sub_coeff_mul_of_coeff_zero (hrefl _) hE (hone _ _ h0) h0',
        sub_self, zero_add]
    have hI2 : PowerSeries.coeff n (PowerSeries.map
          (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ' * Φ) -
        PowerSeries.coeff n (PowerSeries.map
          (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ * Φ) =
        pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) δ := by
      rw [PowerSeries.coeff_mul_sub_coeff_mul_of_coeff_zero (hE.map _) (hrefl _) (hone _ _ h0)
        h0, sub_self, add_zero, PowerSeries.coeff_map, PowerSeries.coeff_map, ← map_sub]
      rfl
    have hE2 : pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) δ = δ := by
      rw [← hI2, ← hI1, h1, h2]
    -- the two relations give `δ = 0`
    have hE3 : pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) δ +
        pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) δ = δ := by
      have h := congrArg (pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))) hE1
      rw [map_add,
        pull_pull_eq_self k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))
          (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) (by decide),
        pull_pull_eq k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
          (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))
          (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
          (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) (by decide), hE2] at h
      exact h
    have hB : pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) δ = 0 := by
      have h4 : (2 : k) • pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) δ = 0 := by
        rw [two_smul]
        have h6 : pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) δ +
            pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) δ +
            (δ + pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) δ) =
            δ + pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) δ := by
          calc pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) δ +
              pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) δ +
              (δ + pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) δ)
              = (pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) δ + δ) +
                (pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) δ +
                  pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) δ) := by abel
            _ = pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) δ + δ := by
                rw [hE1, hE3]
            _ = δ + pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) δ :=
                add_comm _ _
        exact add_eq_right.mp h6
      have h7 := congrArg (fun x => algebraMap ℚ k (1 / 2) • x) h4
      simp only [smul_zero, smul_smul] at h7
      have h8 : algebraMap ℚ k (1 / 2) * 2 = 1 := by
        rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
        norm_num
      rwa [h8, one_smul] at h7
    have hδ0 : δ = 0 := by
      have h := congrArg (pull k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))) hB
      rwa [pull_pull_eq_self k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
        (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3)) (by decide), map_zero] at h
    exact sub_eq_zero.mp hδ0

/-- For a symmetric tensor `t`, a series `Φ` with constant term `1` and inverse `Ψ` such that
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` and
`Ψ^{312} · (Δ ⊗ id)(R) · Ψ = R₁₃ · Ψ^{132} · R₂₃` satisfies `Ψ = Φ^{321}`. -/
theorem eq_map_swap_of_hexagons {t : g ⊗[k] g} (ht : TensorProduct.comm k g g t = t)
    {Φ Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h0 : PowerSeries.coeff 0 Φ = 1) (hΦΨ : Φ * Ψ = 1) (hΨΦ : Ψ * Φ = 1)
    (hf : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t))
    (hr : PowerSeries.map
          (tensorPowerMap k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ *
        PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) * Ψ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map
          (tensorPowerMap k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom Ψ *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t)) :
    Ψ = PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ := by
  rw [comulAt_one_two, legs_succAboveEmb_one_two, legs_castSuccEmb_two] at hf
  rw [comulAt_zero_two, legs_succAboveEmb_one_two, legs_succEmb_two] at hr
  simp only [← pull_fin k g] at hf hr ⊢
  have hSS : ∀ P : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g),
      PowerSeries.map (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
        (PowerSeries.map
          (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom P) = P :=
    fun P => map_pull_map_pull_eq_self k g _ _ (by decide) P
  have h0Ψ : PowerSeries.coeff 0 Ψ = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hΦΨ
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, one_mul] at h
    rw [h, PowerSeries.coeff_one, if_pos rfl]
  have h0' : PowerSeries.coeff 0 (PowerSeries.map
      (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ) = 1 := by
    rw [PowerSeries.coeff_map, h0Ψ]
    exact map_one _
  have hf' : PowerSeries.map
          (pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (PowerSeries.map
            (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ) *
        PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          (expHalf k g t) *
        PowerSeries.map
          (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ =
      PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          (expHalf k g t) *
        PowerSeries.map
          (pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (PowerSeries.map
            (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ) *
        PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
          (expHalf k g t) := by
    have h := congrArg (PowerSeries.map
      (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom) hr
    rw [map_mul, map_mul, map_mul, map_mul] at h
    have e1 := map_pull_map_pull_eq k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))
      (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) (by decide) Ψ
    have e2 := map_pull_map_pull_eq k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))
      (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (![some 1, some 0] : Fin 2 → Option (Fin 2))
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) (by decide) (expHalf k g t)
    have e4 := map_pull_map_pull_eq k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))
      (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (![some 1, some 0] : Fin 2 → Option (Fin 2))
      (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) (by decide) (expHalf k g t)
    have e5 := map_pull_map_pull_eq k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))
      (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) (by decide) Ψ
    have e6 := map_pull_map_pull_eq k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))
      (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (![some 1, some 0] : Fin 2 → Option (Fin 2))
      (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) (by decide) (expHalf k g t)
    rw [e1, e2, e4, e5, e6, map_pull_swap_expHalf k g ht] at h
    exact h
  have h1 : PowerSeries.map
      (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ *
      PowerSeries.map
        (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ = 1 := by
    rw [← map_mul, hΦΨ, map_one]
  have h2 : PowerSeries.map
      (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
      (PowerSeries.map
        (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ) * Φ = 1 := by
    rw [hSS, hΨΦ]
  have key := eq_of_hexagon_of_mul_eq_one (coeff_zero_expHalf k g t) h0 h0' hf hf' h1 h2
  rw [← key, hSS]

end LieAlgebra
