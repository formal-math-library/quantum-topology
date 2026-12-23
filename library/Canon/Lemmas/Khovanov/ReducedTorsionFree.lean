/-
Reduced Khovanov homology on one diagonal over every prime field is free over the integers.
-/
import Canon.Lemmas.Khovanov.ReducedDiagonal
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Reduced homology on one diagonal has no torsion

If the reduced Khovanov homology of a diagram lives on one diagonal `j - 2 * i = a` over the
integers and over every ring `ZMod q` with `q` prime, then every reduced group over the integers is
free and finitely generated.  This is the universal coefficient argument on the level of chains: if
`q • x` is the boundary of `y`, the reduction of `y` modulo `q` is a cycle one height lower, hence
off the diagonal and a boundary, so that `y` is a boundary up to a multiple of `q` and `x` is a
boundary.

## Main results

* `KhovanovB.isTorsionFree_reducedBracketHomology`: no torsion, before the shifts;
* `KhovanovB.free_reducedHomology_int`: the reduced homology over the integers of an oriented
  diagram is free and finitely generated.
-/

namespace KhovanovB

open Diagram

variable {D : PD} (p : D.Edge)

/-- The reduced differential commutes with a change of coefficients from the integers. -/
theorem reducedDifferential_intCast (R : Type*) [CommRing R] (f : ReducedState D p → ℤ) :
    reducedDifferential R D p (fun z => (f z : R)) =
      fun z => (reducedDifferential ℤ D p f z : R) := by
  funext z
  rw [reducedDifferential_apply, reducedDifferential_apply]
  push_cast
  rfl

/-- A chain with coefficients in `ZMod q` is the reduction of an integral chain of the same height
and degree. -/
theorem exists_intCast_eq_of_mem_reducedPiece {q : ℕ} [NeZero q] {g : ReducedState D p → ZMod q}
    {i j : ℤ} (hg : g ∈ reducedPiece (ZMod q) D p i j) :
    ∃ f ∈ reducedPiece ℤ D p i j, (fun z => (f z : ZMod q)) = g := by
  refine ⟨fun z => ((g z).val : ℤ), fun z hz => hg z fun h => hz ?_, funext fun z => ?_⟩
  · simp [h]
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- An integral chain divisible by `q` is `q` times a chain of the same height and degree. -/
theorem exists_smul_eq_of_intCast_eq_zero {q : ℕ} {f : ReducedState D p → ℤ} {i j : ℤ}
    (hf : f ∈ reducedPiece ℤ D p i j) (h0 : ∀ z, (f z : ZMod q) = 0) :
    ∃ w ∈ reducedPiece ℤ D p i j, (q : ℤ) • w = f := by
  refine ⟨fun z => f z / q, fun z hz => hf z fun h => hz (by simp [h]), ?_⟩
  funext z
  exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (h0 z))

/-- Multiplication by a prime `q` is injective on the reduced homology over the integers in a
bidegree whose lower neighbour has no homology modulo `q`. -/
theorem eq_zero_of_prime_smul_eq_zero (hD : D.IsPlanar) {q : ℕ} (hq : q.Prime) {i j : ℤ}
    (h : Subsingleton (reducedBracketHomology (ZMod q) D p (i - 1) j))
    {c : reducedBracketHomology ℤ D p i j} (hc : (q : ℤ) • c = 0) : c = 0 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hc' : (q : ℤ) • x ∈ (reducedPiece ℤ D p (i - 1) j).map (reducedDifferential ℤ D p) :=
    (Submodule.Quotient.mk_eq_zero _ (x := (q : ℤ) • (⟨x, hx⟩ :
      ↥(LinearMap.ker (reducedDifferential ℤ D p) ⊓ reducedPiece ℤ D p i j)))).1 hc
  obtain ⟨y, hy, hy'⟩ := hc'
  have hy0 : (fun z => (y z : ZMod q)) ∈ reducedPiece (ZMod q) D p (i - 1) j :=
    fun z hz => hy z fun h0 => hz (by simp [h0])
  obtain ⟨g, hg, hg'⟩ := (subsingleton_reducedBracketHomology_iff (ZMod q) p (i - 1) j).1 h _ hy0
    (by
      rw [reducedDifferential_intCast, hy']
      funext z
      simp)
  obtain ⟨k, hk, rfl⟩ := exists_intCast_eq_of_mem_reducedPiece p hg
  have hdk : reducedDifferential ℤ D p k ∈ reducedPiece ℤ D p (i - 1) j := by
    simpa using reducedDifferential_mem_reducedPiece ℤ p hD hk
  obtain ⟨w, hw, hw'⟩ := exists_smul_eq_of_intCast_eq_zero (q := q) p (sub_mem hy hdk) (fun z => by
    rw [reducedDifferential_intCast] at hg'
    rw [Pi.sub_apply, Int.cast_sub, ← congrFun hg' z, sub_self])
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨w, hw, ?_⟩
  have h1 : (q : ℤ) • reducedDifferential ℤ D p w = (q : ℤ) • x := by
    rw [← map_smul, hw', map_sub, hy', reducedDifferential_reducedDifferential ℤ p hD, sub_zero]
  exact smul_right_injective _ (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0) h1

/-- **No torsion.**  A reduced group over the integers is torsion-free if, for every prime `q`,
the group one height below vanishes modulo `q`. -/
theorem isTorsionFree_reducedBracketHomology (hD : D.IsPlanar) {i j : ℤ}
    (h : ∀ q : ℕ, q.Prime → Subsingleton (reducedBracketHomology (ZMod q) D p (i - 1) j)) :
    Module.IsTorsionFree ℤ (reducedBracketHomology ℤ D p i j) := by
  have key : ∀ n : ℕ, n ≠ 0 → ∀ c : reducedBracketHomology ℤ D p i j, (n : ℤ) • c = 0 → c = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn c hc
      by_cases h1 : n = 1
      · simpa [h1] using hc
      · obtain ⟨m, hm⟩ := n.minFac_dvd
        have hq := Nat.minFac_prime h1
        have hm0 : m ≠ 0 := fun h0 => hn (by rw [hm, h0, mul_zero])
        have hlt : m < n := by
          calc m = 1 * m := (one_mul m).symm
            _ < n.minFac * m := mul_lt_mul_of_pos_right hq.one_lt (Nat.pos_of_ne_zero hm0)
            _ = n := hm.symm
        refine ih m hlt hm0 c (eq_zero_of_prime_smul_eq_zero p hD hq (h _ hq) ?_)
        rw [smul_smul, ← Nat.cast_mul, ← hm]
        exact hc
  refine Module.IsTorsionFree.of_smul_eq_zero fun r c hc => ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  · refine Or.inr (key r.natAbs (Int.natAbs_ne_zero.2 hr) c ?_)
    rcases Int.natAbs_eq r with e | e
    · rw [← e, hc]
    · rw [eq_neg_iff_add_eq_zero, add_eq_zero_iff_eq_neg'] at e
      rw [e, neg_smul, hc, neg_zero]

/-- The reduced homology over a Noetherian ring is finitely generated. -/
theorem finite_reducedBracketHomology (R : Type*) [CommRing R] [IsNoetherianRing R] (D : PD)
    (p : D.Edge) (i j : ℤ) : Module.Finite R (reducedBracketHomology R D p i j) :=
  Module.Finite.quotient R _

/-- **Free reduced homology.**  If the reduced homology of an oriented planar diagram lives on the
diagonal `j - 2 * i = a` over the integers and modulo every prime, each of its groups over the
integers is free and finitely generated. -/
theorem free_reducedHomology_int (hD : D.IsPlanar) (o : D.Orientation) {a : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ a → Subsingleton (reducedHomology ℤ D o p i j))
    (hq : ∀ q : ℕ, q.Prime → ∀ i j : ℤ, j - 2 * i ≠ a →
      Subsingleton (reducedHomology (ZMod q) D o p i j)) (i j : ℤ) :
    Module.Free ℤ (reducedHomology ℤ D o p i j) ∧
      Module.Finite ℤ (reducedHomology ℤ D o p i j) := by
  have hfin : Module.Finite ℤ (reducedHomology ℤ D o p i j) :=
    finite_reducedBracketHomology ℤ D p _ _
  refine ⟨?_, hfin⟩
  by_cases hij : j - 2 * i = a
  · have : Module.IsTorsionFree ℤ (reducedHomology ℤ D o p i j) :=
      isTorsionFree_reducedBracketHomology p hD fun q hp => by
        have h' := hq q hp (i - 1) j (by omega)
        unfold reducedHomology at h'
        rwa [sub_add_eq_add_sub] at h'
    exact Module.free_of_finite_type_torsion_free'
  · have := h i j hij
    exact Module.Free.of_subsingleton ℤ _

end KhovanovB
