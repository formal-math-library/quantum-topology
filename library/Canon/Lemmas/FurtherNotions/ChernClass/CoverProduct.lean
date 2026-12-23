/-
Powers of classes that vanish on open sets.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.RelativeCohomology.RelativeCupProduct

/-!
# Powers of classes that vanish on open sets

A class of some degree that vanishes on each of `k` open sets which cover the space has the `k`-th
power zero.

## Main results

* `FurtherNotions.ChernClass.pow_eq_zero_of_iUnion_eq_univ`.
-/

open Set AlgebraicTopology

noncomputable section

namespace FurtherNotions.ChernClass

variable {X : Type} [TopologicalSpace X]

/-- Every class relative to the whole space is zero. -/
theorem eq_zero_of_eq_univ {S : Set X} (hS : S = univ) {n : ℕ}
    (c : relativeCohomology ℂ X ℂ S n) : c = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [show φ = 0 from Subtype.ext (funext fun σ =>
    mem_relativeCochains_iff_forall.1 φ.2.1 σ fun t => hS ▸ mem_univ _)]
  rfl

/-- The product of two classes relative to open sets is relative to their union. -/
theorem exists_forget_mul {S T : Set X} (hS : IsOpen S) (hT : IsOpen T) {p q : ℕ}
    (a : relativeCohomology ℂ X ℂ S p) (b : relativeCohomology ℂ X ℂ T q) :
    ∃ c : relativeCohomology ℂ X ℂ (S ∪ T) (p + q),
      ComplexCohomology.of p (relativeCohomology.forget ℂ X ℂ S p a) *
          ComplexCohomology.of q (relativeCohomology.forget ℂ X ℂ T q b) =
        ComplexCohomology.of (p + q) (relativeCohomology.forget ℂ X ℂ (S ∪ T) (p + q) c) :=
  ⟨triadCupProduct (LinearMap.mul ℂ ℂ) (isOpen_preimage_val_of_isOpen hS _)
    (isOpen_preimage_val_of_isOpen hT _) a b, by
    rw [forget_triadCupProduct]
    exact DirectSum.of_mul_of _ _⟩

/-- A power of a class that vanishes on each of some open sets vanishes on their union. -/
theorem exists_pow_eq_forget {p : ℕ} (z : singularCohomologyB ℂ X ℂ p) :
    ∀ (k : ℕ) (S : Fin k → Set X), (∀ i, IsOpen (S i)) →
      (∀ i, ∃ c, relativeCohomology.forget ℂ X ℂ (S i) p c = z) →
        ∃ (n : ℕ) (c : relativeCohomology ℂ X ℂ (⋃ i, S i) n), ComplexCohomology.of p z ^ k =
          ComplexCohomology.of n (relativeCohomology.forget ℂ X ℂ _ n c) := by
  intro k
  induction k with
  | zero =>
    intro S _ _
    obtain ⟨c, hc⟩ := (relativeCohomology.forget_empty_bijective (R := ℂ) (A := ℂ)
      (S := ⋃ i, S i) (iUnion_of_empty S) 0).2
        (GradedMonoid.GOne.one (A := fun n => singularCohomologyB ℂ X ℂ n))
    exact ⟨0, c, by rw [hc]; exact pow_zero _⟩
  | succ k ih =>
    intro S hS h
    obtain ⟨n, c, hc⟩ := ih (fun i => S i.castSucc) (fun i => hS _) fun i => h _
    obtain ⟨d, hd⟩ := h (Fin.last k)
    obtain ⟨e, he⟩ := exists_forget_mul (isOpen_iUnion fun i => hS (Fin.castSucc i))
      (hS (Fin.last k)) c d
    have hU : (⋃ i, S i) = (⋃ i : Fin k, S i.castSucc) ∪ S (Fin.last k) := by
      ext x
      simp [Fin.exists_fin_succ']
    rw [hU, pow_succ, hc]
    exact ⟨_, e, by rw [← he, hd]⟩

/-- **A class that vanishes on each of `k` open sets which cover the space** has the `k`-th power
zero. -/
theorem pow_eq_zero_of_iUnion_eq_univ {p k : ℕ} {z : singularCohomologyB ℂ X ℂ p}
    {S : Fin k → Set X} (hS : ∀ i, IsOpen (S i)) (hU : ⋃ i, S i = univ)
    (h : ∀ i, ∃ c, relativeCohomology.forget ℂ X ℂ (S i) p c = z) :
    ComplexCohomology.of p z ^ k = 0 := by
  obtain ⟨n, c, hc⟩ := exists_pow_eq_forget z k S hS h
  rw [hc, eq_zero_of_eq_univ hU c, map_zero, map_zero]

end FurtherNotions.ChernClass
