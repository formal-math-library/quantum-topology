/-
Every class of the cabled homology comes from one cable.
-/
import Canon.Lasagna.CabledHomology

/-!
# The cabled homology as a colimit

The cabled homology of a framed link is a direct sum over all cables modulo relations. Where the
lasagna algebra has a class of `N - 1` dots, the dotted annuli lead from every cable of the link to
all greater ones, so that finitely many classes come from one common cable. That the tube has dotted
annuli, as every tube does, is a hypothesis here.

## Main results

* `FurtherNotions.CabledColimit.exists_mem_cableClasses`: every class comes from one cable.
-/

open Lasagna
open scoped Manifold

noncomputable section

namespace FurtherNotions.CabledColimit

universe v w

variable {R : Type w} [CommRing R] {N m : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  (A : Theory.{v} R N) (T : Knot.Tube L) (α : Fin m → ℤ)

/-- The classes in the cabled homology that come from one cable. -/
def cableClasses (k : Multiplicity α) : Submodule R (CabledHomology A T α) :=
  Submodule.span R {y | ∃ d v, y = CabledHomology.mk k.1 k.2 d v}

/-- The tube has dotted annuli along every component of every cable. -/
def HasDottedAnnuli : Prop :=
  ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m), ∃ E, Diagram.IsDottedAnnulus T (k := k) i E

variable {A α T}

/-- The classes of a cable come from the cable with one more pair of parallels as well. -/
theorem cableClasses_le_addPair (hT : HasDottedAnnuli T) (hA : ∃ x, A.IsDot x)
    (k : Multiplicity α) (i : Fin m) :
    cableClasses A T α k ≤ cableClasses A T α (k.addPair i) := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨E, hE⟩ := hT k.1 i
  refine Submodule.span_le.2 ?_
  rintro _ ⟨d, v, rfl⟩
  refine Submodule.subset_span ⟨_, _, (Submodule.Quotient.eq _).2 (Submodule.subset_span
    (Or.inr (Or.inl ⟨k, i, E, x, d, v, hx, hE, rfl⟩)))⟩

/-- The cable with `r` pairs of opposite parallels more than there must be. -/
def withPairs (α : Fin m → ℤ) (r : Fin m → ℕ) : Multiplicity α :=
  ⟨(fun i => (α i).toNat + r i, fun i => (-α i).toNat + r i), fun i => by push_cast; omega⟩

/-- Every cable has some number of pairs of opposite parallels more than it must have. -/
theorem exists_eq_withPairs (k : Multiplicity α) : ∃ r, k = withPairs α r := by
  refine ⟨fun i => min (k.1.1 i) (k.1.2 i), Subtype.ext (Prod.ext (funext fun i => ?_)
    (funext fun i => ?_))⟩ <;>
  · have h := k.2 i
    simp only [withPairs]
    omega

/-- One more pair of parallels of the component `i` raises the number of its additional pairs by
one. -/
theorem addPair_withPairs (r : Fin m → ℕ) (i : Fin m) :
    (withPairs α r).addPair i = withPairs α (r + Pi.single i 1) :=
  Subtype.ext (Prod.ext (add_assoc _ _ _) (add_assoc _ _ _))

/-- Where there are dotted annuli and a class of dots, the classes that come from a cable also come
from the cables with more pairs of parallels. -/
theorem monotone_cableClasses (hT : HasDottedAnnuli T) (hA : ∃ x, A.IsDot x) :
    Monotone fun r => cableClasses A T α (withPairs α r) := by
  intro r r' h
  obtain ⟨s, rfl⟩ := exists_add_of_le h
  clear h
  induction hn : ∑ i, s i generalizing s with
  | zero =>
    obtain rfl : s = 0 := funext fun i => (Finset.sum_eq_zero_iff.1 hn) i (Finset.mem_univ i)
    rw [add_zero]
  | succ n ih =>
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn.trans_ne n.succ_ne_zero)
    have h₁ : Pi.single i 1 ≤ s := fun j => by
      obtain rfl | hj := eq_or_ne j i
      · simpa using Nat.one_le_iff_ne_zero.2 hi
      · simp [hj]
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + Pi.single i 1 :=
      (exists_add_of_le h₁).imp fun s' h => h.trans (add_comm _ _)
    refine (ih s ?_).trans ?_
    · rw [Finset.sum_congr rfl fun j _ => Pi.add_apply s _ j, Finset.sum_add_distrib,
        Finset.sum_pi_single', if_pos (Finset.mem_univ i)] at hn
      exact Nat.succ_injective hn
    · beta_reduce
      rw [← add_assoc, ← addPair_withPairs]
      exact cableClasses_le_addPair hT hA _ i

/-- **Every class of the cabled homology comes from one cable.** -/
theorem exists_mem_cableClasses (hT : HasDottedAnnuli T) (hA : ∃ x, A.IsDot x)
    (y : CabledHomology A T α) :
    ∃ k, y ∈ cableClasses A T α k := by
  suffices h : y ∈ ⨆ r, cableClasses A T α (withPairs α r) by
    obtain ⟨r, hr⟩ := (Submodule.mem_iSup_of_directed _
      (monotone_cableClasses hT hA).directed_le).1 h
    exact ⟨_, hr⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  induction z using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of q v =>
    obtain ⟨k, d⟩ := q
    obtain ⟨r, rfl⟩ := exists_eq_withPairs k
    exact Submodule.mem_iSup_of_mem r (Submodule.subset_span ⟨d, v, rfl⟩)
  | add a b ha hb => exact Submodule.add_mem _ ha hb

end FurtherNotions.CabledColimit
