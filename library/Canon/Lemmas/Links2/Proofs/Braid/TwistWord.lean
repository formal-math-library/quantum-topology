/-
Words of full twists: the notion of the proofs and the official Garside element.
-/
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.HalfTwist

/-!
# Words of full twists

The proofs write `N` full twists of the first `n` of `m` strands as a word in the Artin generators,
`FloerLinks.GrigsbyNi.Twisting.twistWord n m N`.  The official half twist of `n` strands is the
Garside element `Braid.garside n`, whose square is one full twist.

## Main results

* `Published2.Links.TwistWord.mk_twistWord`: the word represents the power `2 N` of the Garside
  element of `n` strands, read on the first of `m` strands.
* `Published2.Links.TwistWord.mk_twistWord_self`: the same for the full twists of all strands.
-/

open Braid FloerLinks.GrigsbyNi.Twisting

namespace Published2.Links.TwistWord

variable {m n : ℕ}

/-- A run of letters represents an ascending product of Artin generators or of their inverses. -/
theorem mk_runWord (b : Bool) {j : ℕ} (hj : j ≤ m - 1) :
    BraidGroup.mk m (FreeGroup.mk (runWord m b j)) =
      Garside.ascProd (fun i => if b then BraidGroup.σNat m i else (BraidGroup.σNat m i)⁻¹) j := by
  induction j with
  | zero => exact map_one _
  | succ j ih =>
    rw [runWord_succ b hj, ← FreeGroup.mul_mk, map_mul, ih (by omega), Garside.ascProd_succ,
      BraidGroup.σNat_of_lt hj]
    congr 1
    cases b
    · exact map_inv (BraidGroup.mk m) (FreeGroup.of _)
    · rfl

/-- The word of a half twist represents the half twist of Artin generators or of their inverses. -/
theorem mk_halfTwistWord (b : Bool) {k : ℕ} (hk : k ≤ m - 1) :
    BraidGroup.mk m (FreeGroup.mk (halfTwistWord m b (k + 1))) =
      Garside.halfTwist (fun i => if b then BraidGroup.σNat m i else (BraidGroup.σNat m i)⁻¹) k := by
  induction k with
  | zero => exact map_one _
  | succ k ih =>
    rw [halfTwistWord, ← FreeGroup.mul_mk, map_mul, ih (by omega), mk_runWord b hk,
      Garside.halfTwist_succ]

/-- In a group the ascending product of the inverses is the inverse of the descending product. -/
theorem ascProd_inv {G : Type*} [Group G] (s : ℕ → G) (k : ℕ) :
    Garside.ascProd (fun i => (s i)⁻¹) k = (Garside.descProd s k)⁻¹ := by
  induction k with
  | zero => exact inv_one.symm
  | succ k ih => rw [Garside.ascProd_succ, ih, Garside.descProd_succ, mul_inv_rev]

/-- In a group the half twist of the inverses is the inverse of the half twist. -/
theorem halfTwist_inv {G : Type*} [Group G] {s : ℕ → G} {k : ℕ} (h : Garside.ArtinFamily s k) :
    Garside.halfTwist (fun i => (s i)⁻¹) k = (Garside.halfTwist s k)⁻¹ := by
  induction k with
  | zero => exact inv_one.symm
  | succ k ih => rw [Garside.halfTwist_succ, ih (h.mono (Nat.le_succ k)), ascProd_inv,
      h.halfTwist_succ_eq_mul_descProd le_rfl, mul_inv_rev]

/-- A homomorphism takes the half twist of a family to that of the image family. -/
theorem map_halfTwist {M M' : Type*} [Monoid M] [Monoid M'] (φ : M →* M') {s : ℕ → M} {t : ℕ → M'}
    {k : ℕ} (h : ∀ i < k, φ (s i) = t i) : φ (Garside.halfTwist s k) = Garside.halfTwist t k := by
  have hasc : ∀ j ≤ k, φ (Garside.ascProd s j) = Garside.ascProd t j := fun j => by
    induction j with
    | zero => exact fun _ => map_one φ
    | succ j ih =>
      exact fun hj => by
        rw [Garside.ascProd_succ, map_mul, ih (by omega), h j hj, Garside.ascProd_succ]
  induction k with
  | zero => exact map_one φ
  | succ k ih =>
    rw [Garside.halfTwist_succ, map_mul, hasc _ le_rfl, ih (fun i hi => h i (by omega))
      fun j hj => hasc j (by omega), Garside.halfTwist_succ]

/-- **The words of full twists represent powers of the Garside element.**  For `n ≤ m` and every
integer `N` the word `twistWord n m N` represents the image of `Braid.garside n ^ (2 * N)` under the
homomorphism from the braids on `n` strands to those on `m` strands that keeps the generators, that
is, adds strands on the right. -/
theorem mk_twistWord (h : n ≤ m) (φ : BraidGroup n →* BraidGroup m)
    (hφ : ∀ i : Fin (n - 1), φ (BraidGroup.σ i) = BraidGroup.σ ⟨i, by omega⟩) (N : ℤ) :
    BraidGroup.mk m (FreeGroup.mk (twistWord n m N)) = φ (garside n ^ (2 * N)) := by
  have hpow : ∀ (k : ℕ) (u : List (Fin (m - 1) × Bool)),
      BraidGroup.mk m (FreeGroup.mk (List.replicate k u).flatten) =
        BraidGroup.mk m (FreeGroup.mk u) ^ k := fun k u => by
    induction k with
    | zero => exact map_one _
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, map_mul, ih, pow_succ']
  have hhalf : ∀ b, BraidGroup.mk m (FreeGroup.mk (halfTwistWord m b n)) =
      if b then φ (garside n) else (φ (garside n))⁻¹ := fun b => by
    rcases n with - | n
    · have h0 : garside 0 = 1 := rfl
      rw [h0, map_one, inv_one, ite_self]
      exact map_one _
    · have hs : ∀ i < n, φ (BraidGroup.σNat (n + 1) i) = BraidGroup.σNat m i := fun i hi => by
        rw [BraidGroup.σNat_of_lt (show i < n + 1 - 1 from hi),
          BraidGroup.σNat_of_lt (show i < m - 1 by omega)]
        exact hφ ⟨i, hi⟩
      rw [mk_halfTwistWord b (by omega), garside_eq_halfTwist]
      change _ = if b then φ (Garside.halfTwist _ n) else (φ (Garside.halfTwist _ n))⁻¹
      rw [map_halfTwist φ hs]
      cases b
      · exact halfTwist_inv ((artinFamily_σNat m).mono (by omega))
      · rfl
  rw [twistWord, hpow, hhalf, map_zpow]
  rcases lt_or_ge 0 N with hN | hN
  · rw [if_pos (by simpa using hN), ← zpow_natCast]
    congr 1
    push_cast
    rw [abs_of_pos hN]
  · rw [if_neg (by simpa using hN), inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    push_cast
    rw [abs_of_nonpos hN]
    ring

/-- The word of `N` full twists of all `n` strands represents the power `2 N` of the Garside element
of `n` strands, for all `n` and `N`. -/
theorem mk_twistWord_self (n : ℕ) (N : ℤ) :
    BraidGroup.mk n (FreeGroup.mk (twistWord n n N)) = garside n ^ (2 * N) :=
  mk_twistWord le_rfl (MonoidHom.id _) (fun _ => rfl) N

end Published2.Links.TwistWord
