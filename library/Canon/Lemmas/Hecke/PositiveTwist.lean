/-
The coefficient of the identity in a positive braid that contains the full twist.
-/
import Canon.Hecke.BraidHom
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.ShuffleTwist
import Canon.Lemmas.Hecke.PositiveWord
import Canon.Lemmas.Hecke.SkeinDescent

/-!
# Positive braids that contain the full twist

In the Hecke algebra with `T ^ 2 = T + 1` over the integers a square of a generator inside a
positive word may be deleted, or replaced by the generator, without increasing the trace with
parameter `0`.  The full twist reduces in this way to the empty word and absorbs every generator,
so this trace is at least `1` on the braid `Δ² γ` for a positive braid `γ`.  The trace with
parameter `1` is positive on every positive braid.

## Main results

* `HeckeAlgebraB.Induced.trGen_one_pos_of_positive`: the value at `τ = 1` on a positive braid.
* `HeckeAlgebraB.Induced.one_le_trGen_zero_halfTwist_sq_mul`: the value at `τ = 0`.
-/

namespace HeckeAlgebraB

namespace Induced

open Braid Garside

variable {m : ℕ}

/-- The product of the generators listed by a word. -/
def wordProd (m : ℕ) (l : List ℕ) : HeckeAlgebraB ℤ 1 1 (m + 1) := (l.map (gen m)).prod

/-- The product of a concatenated word. -/
theorem wordProd_append (l l' : List ℕ) :
    wordProd m (l ++ l') = wordProd m l * wordProd m l' := by
  rw [wordProd, List.map_append, List.prod_append]
  rfl

/-- The product of a word with a first letter. -/
theorem wordProd_cons (g : ℕ) (l : List ℕ) : wordProd m (g :: l) = gen m g * wordProd m l := rfl

/-- The product of a word with one letter. -/
theorem wordProd_singleton (g : ℕ) : wordProd m [g] = gen m g := mul_one _

/-- The product of the empty word. -/
theorem wordProd_nil : wordProd m [] = 1 := rfl

/-- A product of generators is positive. -/
theorem isPositive_wordProd (l : List ℕ) (hl : ∀ i ∈ l, i < m) :
    IsPositive m (wordProd m l) := by
  simpa [wordProd] using IsPositive.prod_mul zero_le_one zero_le_one l hl (isPositive_one m)

variable [Invertible (1 : ℤ)]

/-- The image of a generator of the braid group on `m + 1` strands. -/
theorem braidHom_one_σNat {i : ℕ} (h : i < m) :
    braidHom (1 : ℤ) 1 (m + 1) (BraidGroup.σNat (m + 1) i) = gen m i := by
  rw [BraidGroup.σNat_of_lt (show i < m + 1 - 1 by omega), braidHom_σ, gen_of_lt h]

/-- A positive braid goes to a product of generators. -/
theorem exists_list_of_mem_genSubmonoid {x : BraidGroup (m + 1)}
    (hx : x ∈ genSubmonoid (BraidGroup.σNat (m + 1)) m) :
    ∃ l : List ℕ, (∀ i ∈ l, i < m) ∧ braidHom (1 : ℤ) 1 (m + 1) x = wordProd m l := by
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact ⟨[i], by simpa using hi, by rw [braidHom_one_σNat hi, wordProd_singleton]⟩
  | one => exact ⟨[], by simp, by rw [map_one, wordProd_nil]⟩
  | mul y y' _ _ hy hy' =>
    obtain ⟨l, hl, e⟩ := hy
    obtain ⟨l', hl', e'⟩ := hy'
    exact ⟨l ++ l', fun i hi => (List.mem_append.1 hi).elim (hl i) (hl' i),
      by rw [map_mul, e, e', wordProd_append]⟩

/-- The trace with parameter `1` is positive on a positive braid. -/
theorem trGen_one_pos_of_positive {x : BraidGroup (m + 1)}
    (hx : x ∈ genSubmonoid (BraidGroup.σNat (m + 1)) m) :
    0 < trGen 1 m (braidHom (1 : ℤ) 1 (m + 1) x) := by
  obtain ⟨l, hl, e⟩ := exists_list_of_mem_genSubmonoid hx
  rw [e]
  refine trGen_pos zero_le_one zero_le_one rfl zero_lt_one (isPositive_wordProd l hl) ?_
  have h1 : (1 : HeckeAlgebraB ℤ 1 1 (m + 1)) ≠ 0 := fun h => by
    have := congrArg (trGen (1 : ℤ) m) h
    rw [trGen_one, map_zero] at this
    exact one_ne_zero this
  simpa [wordProd] using prod_mul_ne_zero rfl l hl h1

omit [Invertible (1 : ℤ)] in
/-- Deleting a square of a generator, or keeping one of its two letters, does not increase the
trace with parameter `0`. -/
theorem trGen_zero_sq_le {u v : List ℕ} (hu : ∀ i ∈ u, i < m) (hv : ∀ i ∈ v, i < m) {g : ℕ}
    (hg : g < m) :
    trGen (0 : ℤ) m (wordProd m (u ++ v)) ≤
        trGen (0 : ℤ) m
          (wordProd m u * (gen m g * gen m g) * wordProd m v) ∧
      trGen (0 : ℤ) m (wordProd m (u ++ g :: v)) ≤
        trGen (0 : ℤ) m
          (wordProd m u * (gen m g * gen m g) * wordProd m v) := by
  have h : (wordProd m u * (gen m g * gen m g) * wordProd m v) =
      (wordProd m (u ++ g :: v)) + (wordProd m (u ++ v)) := by
    rw [gen_sq hg]
    erw [one_smul, one_smul]
    rw [wordProd_append, wordProd_append, wordProd_cons, mul_add,
      add_mul, mul_one, mul_assoc]
  have h1 := trGen_nonneg zero_le_one zero_le_one (le_refl (0 : ℤ))
    (isPositive_wordProd (u ++ g :: v) (fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact hu i hi
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact hg
        · exact hv i hi))
  have h2 := trGen_nonneg zero_le_one zero_le_one (le_refl (0 : ℤ))
    (isPositive_wordProd (u ++ v) (fun i hi => (List.mem_append.1 hi).elim (hu i) (hv i)))
  rw [h, map_add]
  omega

/-- A Young–Jucys–Murphy element may be deleted from a positive word. -/
theorem trGen_zero_le_mul_jucysMurphy : ∀ {k : ℕ} (_ : k ≤ m) (u v : List ℕ)
    (_ : ∀ i ∈ u, i < m) (_ : ∀ i ∈ v, i < m),
    trGen (0 : ℤ) m (wordProd m (u ++ v)) ≤
      trGen (0 : ℤ) m (wordProd m u *
        braidHom 1 1 (m + 1) (jucysMurphy (BraidGroup.σNat (m + 1)) 0 k) *
          wordProd m v)
  | 0, _, u, v, _, _ => by
    simp [jucysMurphy, wordProd_append]
  | k + 1, hk, u, v, hu, hv => by
    have e : jucysMurphy (BraidGroup.σNat (m + 1)) 0 (k + 1) =
        BraidGroup.σNat (m + 1) k * jucysMurphy (BraidGroup.σNat (m + 1)) 0 k *
          BraidGroup.σNat (m + 1) k := by
      simp only [jucysMurphy, descRun_succ, ascRun_succ, Nat.zero_add, mul_assoc]
    have hku : ∀ i ∈ u ++ [k], i < m := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact hu i hi
      · rw [List.mem_singleton.1 hi]; omega
    have hkv : ∀ i ∈ k :: v, i < m := fun i hi => by
      rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · exact hv i hi
    have ih := trGen_zero_le_mul_jucysMurphy (k := k) (by omega) (u ++ [k]) (k :: v) hku hkv
    refine le_trans ((trGen_zero_sq_le hu hv (show k < m by omega)).1.trans (le_of_eq ?_))
      (ih.trans (le_of_eq ?_))
    · simp only [wordProd_append, wordProd_cons, wordProd_nil, mul_one, mul_assoc]
    · rw [e, map_mul (braidHom (1 : ℤ) 1 (m + 1)), map_mul (braidHom (1 : ℤ) 1 (m + 1)),
        braidHom_one_σNat (show k < m by omega)]
      simp only [wordProd_append, wordProd_cons, wordProd_nil, mul_one, mul_assoc]

/-- The full twist of the first `k + 1` strands may be deleted from a positive word. -/
theorem trGen_zero_le_halfTwist_sq_mul : ∀ {k : ℕ} (_ : k ≤ m) (v : List ℕ)
    (_ : ∀ i ∈ v, i < m),
    trGen (0 : ℤ) m (wordProd m v) ≤
      trGen (0 : ℤ) m (braidHom 1 1 (m + 1) (halfTwist (BraidGroup.σNat (m + 1)) k ^ 2) *
        wordProd m v)
  | 0, _, v, _ => by simp [Garside.halfTwist_zero]
  | k + 1, hk, v, hv => by
    have hs : halfTwist (BraidGroup.σNat (m + 1)) k ^ 2 ∈
        genSubmonoid (BraidGroup.σNat (m + 1)) m := pow_mem (halfTwist_mem _ (by omega)) 2
    obtain ⟨u, hu, eu⟩ := exists_list_of_mem_genSubmonoid hs
    rw [(artinFamily_σNat (m + 1)).halfTwist_succ_sq (by omega),
      map_mul (braidHom (1 : ℤ) 1 (m + 1)), eu]
    refine le_trans ?_ (trGen_zero_le_mul_jucysMurphy (by omega) u v hu hv)
    rw [wordProd_append, ← eu]
    exact trGen_zero_le_halfTwist_sq_mul (by omega) v hv

/-- **The trace with parameter `0` of `Δ² γ`**, for a positive braid `γ`, is at least `1`. -/
theorem one_le_trGen_zero_halfTwist_sq_mul {γ : BraidGroup (m + 1)}
    (hγ : γ ∈ genSubmonoid (BraidGroup.σNat (m + 1)) m) :
    1 ≤ trGen (0 : ℤ) m
      (braidHom 1 1 (m + 1) (halfTwist (BraidGroup.σNat (m + 1)) m ^ 2 * γ)) := by
  obtain ⟨l, hl, el⟩ := exists_list_of_mem_genSubmonoid hγ
  rw [map_mul, el]
  clear el hγ
  induction l with
  | nil =>
    have h := trGen_zero_le_halfTwist_sq_mul (le_refl m) ([] : List ℕ) (by simp)
    simpa [trGen_one, wordProd_nil] using h
  | cons g l ih =>
    have hg : g < m := hl g List.mem_cons_self
    have hl' : ∀ i ∈ l, i < m := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    obtain ⟨w, hw, e⟩ :=
      (artinFamily_σNat (m + 1)).halfTwist_eq_mul' (i := g) (k := m) hg (by omega)
    obtain ⟨u, hu, eu⟩ := exists_list_of_mem_genSubmonoid
      ((genSubmonoid _ m).mul_mem (halfTwist_mem _ le_rfl) hw)
    have e2 : braidHom (1 : ℤ) 1 (m + 1) (halfTwist (BraidGroup.σNat (m + 1)) m ^ 2) =
        wordProd m u * gen m g := by
      rw [pow_two]
      nth_rewrite 2 [e]
      rw [← mul_assoc, map_mul, eu, braidHom_one_σNat hg]
    refine (ih hl').trans ?_
    rw [e2, wordProd_cons]
    refine le_trans (le_of_eq ?_) ((trGen_zero_sq_le hu hl' hg).2.trans (le_of_eq ?_))
    · rw [wordProd_append, wordProd_cons, mul_assoc]
    · simp only [mul_assoc]

end Induced

end HeckeAlgebraB
