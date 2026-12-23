import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.ShuffleFullTwist
import Canon.Published.Braid.FullTwist

/-!
# Full twists of families with the braid relations

`Published.Braid.fullTwist` is the full twist of the strands `a, …, a + j` in a braid group.
`Garside.fullTwist` is the same expression in the members of a family `s` of elements of any monoid,
where `s i` plays the role of the crossing of the strands `i` and `i + 1`. So one positive word
represents the full twist, and its value at the family is `Garside.fullTwist`, for every family in
every monoid. For the family of Artin generators this is the full twist itself. For every family
that satisfies the braid relations in a group it is the image of the full twist under the
homomorphism that takes the generators to the members of the family.

## Main results

* `Published.Links.FullTwist.exists_word`: the value of one word for the full twist at any family.
* `Published.Links.FullTwist.fullTwist_σNat`: the two agree in the braid group.
* `Published.Links.FullTwist.fullTwist_eq_lift`: families with the braid relations.
-/

namespace Published.Links.FullTwist

open _root_.Braid

/-- A homomorphism takes the half twist of a family to that of every family with the same first
members as the image. -/
theorem map_halfTwist {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N) {s : ℕ → M} {t : ℕ → N}
    {k : ℕ} (h : ∀ i < k, φ (s i) = t i) : φ (Garside.halfTwist s k) = Garside.halfTwist t k := by
  have hasc : ∀ l ≤ k, φ (Garside.ascProd s l) = Garside.ascProd t l := by
    intro l hl
    induction l with
    | zero => exact map_one φ
    | succ l ih => rw [Garside.ascProd_succ, map_mul, ih (by omega), h l hl, Garside.ascProd_succ]
  have key : ∀ l ≤ k, φ (Garside.halfTwist s l) = Garside.halfTwist t l := by
    intro l hl
    induction l with
    | zero => exact map_one φ
    | succ l ih =>
      rw [Garside.halfTwist_succ, map_mul, hasc _ hl, ih (by omega), Garside.halfTwist_succ]
  exact key k le_rfl

/-- A homomorphism `φ` from a braid group takes `Published.Braid.fullTwist` to `Garside.fullTwist`
of every family whose members `s a, …, s (a + j - 1)` are the images of the generators. -/
theorem fullTwist_eq_map {M : Type*} [Monoid M] {n a j : ℕ} (h : a + j < n) (φ : BraidGroup n →* M)
    {s : ℕ → M} (hs : ∀ i (hi : i < j), s (i + a) = φ (BraidGroup.σ ⟨a + i, by omega⟩)) :
    Garside.fullTwist s a j = φ (Braid.fullTwist a j h) := by
  rw [Garside.fullTwist, Braid.fullTwist, map_pow, garside_eq_halfTwist]
  refine congrArg (· ^ 2) (map_halfTwist (φ.comp (BraidGroup.shiftHom a (by omega)))
    fun i hi => ?_).symm
  have hi' : i < j := hi
  rw [hs i hi', BraidGroup.σNat_of_lt hi, MonoidHom.comp_apply, BraidGroup.shiftHom_σ]

/-- `Garside.fullTwist` agrees with `Published.Braid.fullTwist`: for the Artin generators of the
braid group it is the full twist of the strands `a, …, a + j`. -/
theorem fullTwist_σNat {n a j : ℕ} (h : a + j < n) :
    Garside.fullTwist (BraidGroup.σNat n) a j = Braid.fullTwist a j h :=
  fullTwist_eq_map h (MonoidHom.id _) fun i hi => by
    rw [MonoidHom.id_apply, ← BraidGroup.σNat_val, add_comm]

/-- The full twist of a family is the value at the family of the full twist of the letters, which is
a word. -/
theorem fullTwist_eq_lift_word {M : Type*} [Monoid M] (s : ℕ → M) (a j : ℕ) :
    Garside.fullTwist s a j = FreeMonoid.lift s (Garside.fullTwist FreeMonoid.of a j) := by
  rw [Garside.fullTwist, Garside.fullTwist, map_pow, map_halfTwist (FreeMonoid.lift s)
    (t := fun i => s (i + a)) fun i _ => FreeMonoid.lift_eval_of s (i + a)]

/-- **The two full twists in all monoids.** A word in the generators represents the full twist
`Published.Braid.fullTwist` of the strands `a, …, a + j` in every braid group that has them, and
`Garside.fullTwist` is the value of this word at a family, for every family in every monoid. -/
theorem exists_word (a j : ℕ) : ∃ w : FreeMonoid ℕ,
    (∀ {n : ℕ} (h : a + j < n), FreeMonoid.lift (BraidGroup.σNat n) w = Braid.fullTwist a j h) ∧
      ∀ {M : Type*} [Monoid M] (s : ℕ → M), Garside.fullTwist s a j = FreeMonoid.lift s w :=
  ⟨_, fun h => (fullTwist_eq_lift_word _ a j).symm.trans (fullTwist_σNat h),
    fun s => fullTwist_eq_lift_word s a j⟩

/-- In a group, `Garside.fullTwist` of a family whose first `n - 1` members satisfy the braid
relations is the image of `Published.Braid.fullTwist` under the homomorphism from the braid group on
`n` strands that takes each generator to the member with its index. -/
theorem fullTwist_eq_lift {G : Type*} [Group G] {s : ℕ → G} {n a j : ℕ}
    (hs : Garside.ArtinFamily s (n - 1)) (h : a + j < n) :
    Garside.fullTwist s a j =
      BraidGroup.lift (fun i : Fin (n - 1) => s i) (fun i k hik => hs.comm i k hik k.isLt)
        (fun i k hik => by
          have hk := k.isLt
          rw [← hik] at hk ⊢
          exact hs.braid i hk) (Braid.fullTwist a j h) :=
  fullTwist_eq_map h _ fun i hi => by rw [BraidGroup.lift_σ, add_comm]

end Published.Links.FullTwist
