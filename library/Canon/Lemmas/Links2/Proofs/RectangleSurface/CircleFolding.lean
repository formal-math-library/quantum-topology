import Canon.Lemmas.Links2.Proofs.CodedTree.Contour
import Canon.Published2.RectangleSurface

/-!
# Foldings of circles

A permutation of arcs with lengths gives circles. The proofs fold these circles by a contour,
officially they are folded by contour functions. A contour gives an official folding with the same
heights, and it identifies two points of arcs exactly if the official folding folds one of them to
the other.

* `Published2.Links.RectangleSurface.circleFolding`: the official folding.
* `Published2.Links.RectangleSurface.rel_iff_folds`: the identified points.
-/

open Function Set Surface

namespace Published2.Links.RectangleSurface

variable {D : Type} {π : Equiv.Perm D} {ℓ : D → ℝ}

/-- A contour whose arcs get other names. -/
def rename {D' : Type} {π' : Equiv.Perm D'} {ℓ' : D' → ℝ} (e : D' ≃ D)
    (he : ∀ d, e (π' d) = π (e d)) (hℓ : ∀ d, ℓ (e d) = ℓ' d) (c : Contour π ℓ) :
    Contour π' ℓ' where
  height d := c.height (e d)
  height_shift d t := by rw [he, c.height_shift, hℓ]
  height_nonneg d := c.height_nonneg (e d)
  exists_height_eq_zero d := c.exists_height_eq_zero (e d)
  breaks d := c.breaks (e d)
  slope d a b ha hab hb := c.slope (e d) a b ha hab ((hℓ d).symm ▸ hb)

/-- A contour whose arcs get other names identifies the same points. -/
theorem rename_rel {D' : Type} {π' : Equiv.Perm D'} {ℓ' : D' → ℝ} (e : D' ≃ D)
    (he : ∀ d, e (π' d) = π (e d)) (hℓ : ∀ d, ℓ (e d) = ℓ' d) (c : Contour π ℓ) (p q : D' × ℝ) :
    (rename e he hℓ c).Rel p q ↔ c.Rel (e p.1, p.2) (e q.1, q.2) := by
  have hpow (d : D') (n : ℕ) : e ((π' ^ n) d) = (π ^ n) (e d) := by
    simpa [Equiv.Perm.coe_pow] using Semiconj.iterate_right (f := e) he n d
  have hstep (p q : D' × ℝ) :
      (rename e he hℓ c).Step p q ↔ c.Step (e p.1, p.2) (e q.1, q.2) := by
    refine exists_congr fun n => and_congr (by rw [← hpow, e.apply_eq_iff_eq]) ?_
    rw [show arcSum π' ℓ' p.1 n = arcSum π ℓ (e p.1) n from
      Finset.sum_congr rfl fun i _ => (hℓ _).symm.trans (congrArg ℓ (hpow p.1 i))]
    rfl
  exact or_congr (hstep p q) (hstep q p)

variable [Finite D]

/-- The length of a circle is the sum over its arcs, in any order. -/
theorem circleLength_eq (π : Equiv.Perm D) (ℓ : D → ℝ) (d : D) :
    RectangleSurface.circleLength π ℓ d = CodedTree.perimeter π ℓ d := by
  have h : BijOn (fun i : ℕ => (π ^ i) d) (Finset.range (minimalPeriod π d))
      {e | π.SameCycle d e} := by
    simp only [Finset.coe_range, Equiv.Perm.coe_pow]
    refine ⟨fun i _ => ⟨i, by simp [Equiv.Perm.coe_pow]⟩, iterate_injOn_Iio_minimalPeriod,
      fun e he => ?_⟩
    obtain ⟨i, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq he
    exact ⟨i % minimalPeriod π d, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts
      (π.injective.mem_periodicPts d)), by simp [iterate_mod_minimalPeriod_eq, Equiv.Perm.coe_pow]⟩
  rw [CodedTree.perimeter, arcSum, ← finsum_mem_coe_finset]
  exact (finsum_mem_eq_of_bijOn _ h fun _ _ => rfl).symm

variable (hℓ : ∀ d, 0 < ℓ d) (c : Contour π ℓ)

/-- **The official folding** given by a contour. -/
def circleFolding : RectangleSurface.CircleFolding π ℓ where
  height := c.height
  height_perm d t := (c.height_shift d t).trans (by rw [add_comm])
  isContour d := circleLength_eq π ℓ d ▸ ((CodedTree.exists_height_eq_iff hℓ).1 ⟨c, rfl⟩).2 d

/-- **The identified points.** Two points of arcs are identified by a contour exactly if one of them
is folded to the other by the official folding. -/
theorem rel_iff_folds {p q : D} {s t : ℝ} (hs : s ∈ Icc 0 (ℓ p)) (ht : t ∈ Icc 0 (ℓ q)) :
    c.Rel (p, s) (q, t) ↔
      (circleFolding hℓ c).Folds p s q t ∨ (circleFolding hℓ c).Folds q t p s := by
  have h1 {p q : D} {s t : ℝ} (h : c.Step (p, s) (q, t)) :
      (circleFolding hℓ c).Folds p s q t := by
    obtain ⟨n, rfl, hle, he, hmin⟩ := h
    refine ⟨n, rfl, he.symm.trans (c.height_pow p n t), fun r hr => ?_⟩
    obtain ⟨h1, h2⟩ := (uIcc_of_le hle).subset hr
    exact hmin r h1 h2
  have h2 {p q : D} {s t : ℝ} (hs : s ∈ Icc 0 (ℓ p)) (ht : t ∈ Icc 0 (ℓ q))
      (h : (circleFolding hℓ c).Folds p s q t) : c.Rel (p, s) (q, t) := by
    obtain ⟨n, rfl, h⟩ := h
    refine (c.rel_iff hℓ hs ht).2 ⟨n, 0, rfl, ?_⟩
    rw [Int.cast_zero, zero_mul, add_zero]
    exact h
  exact ⟨Or.imp h1 h1, fun h => h.elim (h2 hs ht) fun h => (h2 ht hs h).symm⟩

end Published2.Links.RectangleSurface
