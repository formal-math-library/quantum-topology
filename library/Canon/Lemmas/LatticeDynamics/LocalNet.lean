/-
Nets of local subalgebras and their conditional expectations.
-/
import Canon.Lemmas.LatticeDynamics.Propagator
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Data.Finset.NoncommProd

/-!
# Nets of local algebras with site averages

The observables of a quantum lattice system form a C⋆-algebra with a star subalgebra for each
finite set of sites; those of disjoint sets commute, and at each site there is a finite family of
local unitaries whose average conjugation removes the site from the support.  Composing these
averages over a set `T` of sites gives the normalised partial trace over `T`, which is close to the
identity on elements that almost commute with the observables of `T`.

* `LatticeDynamics.IsLocalNet`: the axioms of such a net.
* `LatticeDynamics.IsLocalNet.expect`: the average over a finite set of sites.
* `LatticeDynamics.IsLocalNet.norm_expect_sub_le`: its distance to the identity.
-/

open Set

namespace LatticeDynamics

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A]

/-- Local star subalgebras of the finite sets of sites: monotone, closed, commuting for disjoint
sets, and with a finite unitary average at each site that removes it from the support. -/
structure IsLocalNet (P : Finset V → StarSubalgebra ℂ A) : Prop where
  mono : Monotone P
  commute : ∀ ⦃S T : Finset V⦄, Disjoint S T → ∀ a ∈ P S, ∀ b ∈ P T, Commute a b
  isClosed : ∀ S, IsClosed (P S : Set A)
  exists_twirl : ∀ x, ∃ G : Finset A, G.Nonempty ∧ (∀ u ∈ G, u ∈ unitary A ∧ u ∈ P {x}) ∧
    ∀ S, ∀ a ∈ P S, (G.card : ℂ)⁻¹ • ∑ u ∈ G, star u * a * u ∈ P (S.erase x)

namespace IsLocalNet

variable {P : Finset V → StarSubalgebra ℂ A} (hP : IsLocalNet P)

/-- The unitaries averaged over at a site. -/
noncomputable def twirlSet (x : V) : Finset A := (hP.exists_twirl x).choose

/-- The family at a site is nonempty. -/
theorem twirlSet_nonempty (x : V) : (hP.twirlSet x).Nonempty :=
  (hP.exists_twirl x).choose_spec.1

/-- The family at a site consists of local unitaries. -/
theorem mem_twirlSet {x : V} {u : A} (hu : u ∈ hP.twirlSet x) :
    u ∈ unitary A ∧ u ∈ P {x} :=
  (hP.exists_twirl x).choose_spec.2.1 u hu

/-- The average conjugation at a site. -/
noncomputable def siteTwirl (x : V) : A →L[ℂ] A :=
  ((hP.twirlSet x).card : ℂ)⁻¹ • ∑ u ∈ hP.twirlSet x,
    (ContinuousLinearMap.mul ℂ A (star u)).comp ((ContinuousLinearMap.mul ℂ A).flip u)

/-- The average conjugation, applied. -/
theorem siteTwirl_apply (x : V) (a : A) :
    hP.siteTwirl x a
      = ((hP.twirlSet x).card : ℂ)⁻¹ • ∑ u ∈ hP.twirlSet x, star u * a * u := by
  simp [siteTwirl, mul_assoc]

/-- The average at a site removes it from the support. -/
theorem siteTwirl_mem {x : V} {S : Finset V} {a : A} (ha : a ∈ P S) :
    hP.siteTwirl x a ∈ P (S.erase x) := by
  rw [siteTwirl_apply]
  exact (hP.exists_twirl x).choose_spec.2.2 S a ha

/-- The average at a site fixes what commutes with the observables of the site. -/
theorem siteTwirl_eq_self {x : V} {a : A} (ha : ∀ u ∈ P {x}, Commute a u) :
    hP.siteTwirl x a = a := by
  rw [siteTwirl_apply]
  have h : ∀ u ∈ hP.twirlSet x, star u * a * u = a := fun u hu => by
    rw [mul_assoc, (ha u (hP.mem_twirlSet hu).2).eq, ← mul_assoc,
      Unitary.star_mul_self_of_mem (hP.mem_twirlSet hu).1, one_mul]
  rw [Finset.sum_congr rfl h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast (hP.twirlSet_nonempty x).card_pos.ne'), one_smul]

/-- The averages at two sites commute. -/
theorem siteTwirl_comm (x y : V) : Commute (hP.siteTwirl x) (hP.siteTwirl y) := by
  rcases eq_or_ne x y with rfl | hxy
  · exact Commute.refl _
  refine ContinuousLinearMap.ext fun a => ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, siteTwirl_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u hu => ?_
  have hc : Commute u v := hP.commute (Finset.disjoint_singleton.2 hxy) u (hP.mem_twirlSet hu).2 v
    (hP.mem_twirlSet hv).2
  rw [mul_comm (((hP.twirlSet x).card : ℂ)⁻¹)]
  congr 1
  calc star u * (star v * a * v) * u = star (v * u) * a * (v * u) := by
        simp [star_mul, mul_assoc]
    _ = star (u * v) * a * (u * v) := by rw [hc.eq]
    _ = star v * (star u * a * u) * v := by simp [star_mul, mul_assoc]

/-- The average conjugation over a finite set of sites, the normalised partial trace over it. -/
noncomputable def expect (T : Finset V) : A →L[ℂ] A :=
  T.noncommProd hP.siteTwirl fun x _ y _ _ => hP.siteTwirl_comm x y

/-- The average over no site is the identity. -/
@[simp]
theorem expect_empty : hP.expect ∅ = 1 := Finset.noncommProd_empty _ _

/-- Splitting off a site, averaged first. -/
theorem expect_insert {x : V} {T : Finset V} (hx : x ∉ T) (a : A) :
    hP.expect (insert x T) a = hP.expect T (hP.siteTwirl x a) := by
  exact congrArg (fun L : A →L[ℂ] A => L a)
    (Finset.noncommProd_insert_of_notMem' T x hP.siteTwirl _ hx)

/-- The average over a set of sites removes it from the support. -/
theorem expect_mem {T S : Finset V} {a : A} (ha : a ∈ P S) : hP.expect T a ∈ P (S \ T) := by
  induction T using Finset.induction_on generalizing S a with
  | empty => simpa using ha
  | insert x T hx ih =>
    rw [expect_insert hP hx, Finset.sdiff_insert, ← Finset.erase_sdiff_comm]
    exact ih (hP.siteTwirl_mem ha)

/-- Sites with whose observables the element commutes can be left out of the average. -/
theorem expect_eq_of_commute {T T' : Finset V} (hsub : T' ⊆ T) {a : A}
    (ha : ∀ x ∈ T \ T', ∀ u ∈ P {x}, Commute a u) : hP.expect T a = hP.expect T' a := by
  induction T using Finset.induction_on generalizing T' a with
  | empty => rw [Finset.subset_empty.1 hsub]
  | insert x T hx ih =>
    rw [expect_insert hP hx]
    by_cases hx' : x ∈ T'
    · rw [ih (T' := T'.erase x) ?_ ?_]
      · conv_rhs => rw [← Finset.insert_erase hx']
        rw [expect_insert hP (Finset.notMem_erase x T')]
      · intro y hy
        exact Finset.mem_of_mem_insert_of_ne (hsub (Finset.mem_of_mem_erase hy))
          (Finset.ne_of_mem_erase hy)
      · intro y hy u hu
        simp only [Finset.mem_sdiff, Finset.mem_erase] at hy
        have hne : y ≠ x := fun h => hx (h ▸ hy.1)
        have hau := ha y (Finset.mem_sdiff.2
          ⟨Finset.mem_insert_of_mem hy.1, fun h => hy.2 ⟨hne, h⟩⟩) u hu
        rw [siteTwirl_apply]
        refine (Commute.sum_left _ _ _ fun v hv => ?_).smul_left _
        have hvu : Commute v u :=
          hP.commute (Finset.disjoint_singleton.2 hne.symm) v (hP.mem_twirlSet hv).2 u hu
        have hvu' : Commute (star v) u :=
          hP.commute (Finset.disjoint_singleton.2 hne.symm) _ (star_mem (hP.mem_twirlSet hv).2) u hu
        exact (hvu'.mul_left hau).mul_left hvu
    · rw [hP.siteTwirl_eq_self (ha x (by simp [hx']))]
      exact ih ((Finset.subset_insert_iff_of_notMem hx').1 hsub)
        fun y hy => ha y (Finset.sdiff_subset_sdiff (Finset.subset_insert x T) le_rfl hy)

/-- The average of `a` is in every closed ball that contains all conjugates of `a` by unitaries
of the averaged sites. -/
theorem norm_expect_sub_le_of_conj {T : Finset V} {a c : A} {ε : ℝ}
    (h : ∀ u ∈ unitary A, u ∈ P T → ‖star u * a * u - c‖ ≤ ε) : ‖hP.expect T a - c‖ ≤ ε := by
  induction T using Finset.induction_on generalizing a with
  | empty => simpa using h 1 (one_mem _) (one_mem _)
  | insert x T hx ih =>
    rw [expect_insert hP hx, siteTwirl_apply, map_smul, map_sum]
    set G := hP.twirlSet x
    have hn : (0 : ℝ) < G.card := by exact_mod_cast (hP.twirlSet_nonempty x).card_pos
    rw [show (G.card : ℂ)⁻¹ • ∑ u ∈ G, hP.expect T (star u * a * u) - c
        = (G.card : ℂ)⁻¹ • ∑ u ∈ G, (hP.expect T (star u * a * u) - c) by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]]
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn]
    refine (norm_sum_le_of_le _ (fun u hu => ih fun v hv hvT => ?_)).trans (by simp [mul_comm])
    rw [show star v * (star u * a * u) * v = star (u * v) * a * (u * v) by
      simp [star_mul, mul_assoc]]
    refine h _ (mul_mem (hP.mem_twirlSet hu).1 hv) (mul_mem (hP.mono ?_ (hP.mem_twirlSet hu).2)
      (hP.mono (Finset.subset_insert x T) hvT))
    simp

/-- The average is within `ε` of the identity on elements whose commutators with the unitaries
of the averaged sites have norm at most `ε`. -/
theorem norm_expect_sub_le {T : Finset V} {a : A} {ε : ℝ}
    (h : ∀ u ∈ unitary A, u ∈ P T → ‖a * u - u * a‖ ≤ ε) : ‖hP.expect T a - a‖ ≤ ε := by
  refine hP.norm_expect_sub_le_of_conj fun u hu huT => ?_
  rw [show star u * a * u - a = star u * (a * u - u * a) by
    rw [mul_sub, ← mul_assoc (star u) u, Unitary.star_mul_self_of_mem hu, one_mul, mul_assoc]]
  exact (CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)).trans_le (h u hu huT)

/-- The average does not increase the norm. -/
theorem norm_expect_le (T : Finset V) (a : A) : ‖hP.expect T a‖ ≤ ‖a‖ := by
  have h := hP.norm_expect_sub_le_of_conj (T := T) (a := a) (c := 0) (ε := ‖a‖)
    fun u hu _ => by simpa using norm_star_mul_mul_le hu a
  simpa using h

/-- The average commutes with the involution. -/
theorem star_expect (T : Finset V) (a : A) : star (hP.expect T a) = hP.expect T (star a) := by
  induction T using Finset.induction_on generalizing a with
  | empty => simp
  | insert x T hx ih =>
    rw [expect_insert hP hx, expect_insert hP hx, ih]
    congr 1
    simp [siteTwirl_apply, star_smul, star_sum, mul_assoc]

/-- The average of a self-adjoint element is self-adjoint. -/
theorem isSelfAdjoint_expect (T : Finset V) {a : A} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (hP.expect T a) := by
  rw [isSelfAdjoint_iff, star_expect, ha.star_eq]

end IsLocalNet

end LatticeDynamics
