import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.Garside
import Canon.Other.Proofs.Lemmas.Braid.Traced.ClosureValue
import Canon.Other.Proofs.Lemmas.Braid.Traced.FullTwist

/-!
# The half twist of all strands

The half twist `Canon.TracedBraid.halfTwist n` is built strand by strand, `Braid.garside n` run by
run.  The isomorphism of the two presentations of the braid group sends one to the other.

## Main results

* `Published3.Links.HalfTwist.groupEquiv_garside`
-/

open Canon Canon.TracedBraid

namespace Published3.Links.HalfTwist

variable {n N : ℕ}

/-- A homomorphism that matches the first members of two families matches their half twists. -/
theorem map_halfTwist {M M' : Type*} [Monoid M] [Monoid M'] (φ : M →* M') {s : ℕ → M} {t : ℕ → M'}
    {k : ℕ} (h : ∀ i < k, φ (s i) = t i) :
    φ (Garside.halfTwist s k) = Garside.halfTwist t k := by
  have hasc : ∀ j ≤ k, φ (Garside.ascProd s j) = Garside.ascProd t j := by
    intro j
    induction j with
    | zero => exact fun _ => map_one φ
    | succ j ih =>
      intro hj
      rw [Garside.ascProd_succ, Garside.ascProd_succ, map_mul, ih (by omega), h j hj]
  suffices ∀ j ≤ k, φ (Garside.halfTwist s j) = Garside.halfTwist t j from this k le_rfl
  intro j
  induction j with
  | zero => exact fun _ => map_one φ
  | succ j ih =>
    intro hj
    rw [Garside.halfTwist_succ, Garside.halfTwist_succ, map_mul, ih (by omega), hasc _ hj]

/-- A path from the first position is a descending run of generators. -/
theorem path_zero_eq_descProd (k : ℕ) : path N 0 k = Garside.descProd (gen N) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path_succ (Nat.zero_le k), ih, Garside.descProd_succ]

/-- The generators satisfy the braid relations. -/
theorem artinFamily_gen (N : ℕ) : Garside.ArtinFamily (gen N) (N - 1) where
  comm i j hij hj := by
    rw [gen_of_lt (by omega), gen_of_lt (by omega)]
    exact BraidGroup.σ_comm hij
  braid i hi := by
    rw [gen_of_lt (by omega), gen_of_lt (by omega)]
    exact BraidGroup.σ_braid rfl

/-- The half twist built strand by strand, on the first strands of a braid. -/
theorem inclusion_halfTwist (h : n ≤ N) :
    BraidGroup.inclusion h (halfTwist n) = Garside.halfTwist (gen N) (n - 1) := by
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    rw [halfTwist, map_mul, inclusion_widen h (by omega), ih (by omega),
      inclusion_path h (Or.inl n.lt_succ_self), path_zero_eq_descProd]
    cases n with
    | zero => exact one_mul _
    | succ n => exact ((artinFamily_gen N).halfTwist_succ_eq_mul_descProd (by omega)).symm

/-- **The half twist.** The isomorphism of the presentations sends the Garside element to the half
twist built strand by strand. -/
theorem groupEquiv_garside (n : ℕ) :
    Bridge.Braid.groupEquiv n (Braid.garside n) = halfTwist n := by
  rw [← BraidGroup.inclusion_le_refl le_rfl (halfTwist n), inclusion_halfTwist, Braid.garside_eq_halfTwist]
  refine map_halfTwist (Bridge.Braid.groupEquiv n).toMonoidHom fun i hi => ?_
  rw [Braid.BraidGroup.σNat_of_lt hi, gen_of_lt (by omega)]
  exact Bridge.Braid.groupEquiv_σ _

end Published3.Links.HalfTwist
