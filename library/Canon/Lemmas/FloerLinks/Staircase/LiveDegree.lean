/-
The Maslov gradings along a staircase, determined by its signed counts.
-/
import Canon.Lemmas.FloerAnalysis.ALG.StaircaseCount
import Canon.Lemmas.FloerLinks.Staircase.DegreeClasses

/-!
# Gradings along a staircase

In a staircase exactly one of `C{i = 0, j ≤ m}` and `C{i < 0, j = m}` has homology, of dimension
one; call its degree the live degree at `m`.  The signed counts decide which of the two it is and
how the live degree changes from `m` to `m - 1`, and the live degrees and the signed counts give
the degrees of the homology of each point `(0, m)`.

## Main results

* `FloerLinks.Staircase.Hyps.step`: the change of the live degree.
* `FloerLinks.Staircase.Hyps.hasClass_point_iff`: the degrees at a point.
-/

namespace FloerLinks.Staircase

open Finsupp Module FloerAnalysis HeegaardFloer KnotFloer

variable {G : Type*} [Fintype G]

/-- A differential with gradings whose hooks all have rank one and whose signed count is one. -/
structure Hyps (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (A M : G → ℤ) : Prop where
  /-- The differential squares to zero. -/
  sq : D ∘ₗ D = 0
  /-- The differential lowers both levels. -/
  fil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1
  /-- The differential commutes with the translation. -/
  shift : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b)
  /-- The differential has degree `-1`. -/
  deg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1
  /-- All hooks have rank one. -/
  hook : ∀ s, regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1
  /-- The signed count of the generators is one. -/
  count : ∑ x : G, ((M x).negOnePow : ℤ) = 1

/-- The live degree at `m`: that of the class of the column `i = 0`, `j ≤ m` when the signed count
up to `m` is one, and of the row `i < 0`, `j = m` otherwise. -/
def IsLive (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (A M : G → ℤ) (m d : ℤ) :
    Prop :=
  levelSum M A (· ≤ m) = 1 ∧ HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 < m + 1}) d ∨
    levelSum M A (· ≤ m) = 0 ∧ HasClass D M (regionBasis A {p | p.1 < 0 ∧ p.2 = m}) d

variable {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A M : G → ℤ}

/-- A block with one basis element for each generator of some levels, and without homology, has
signed count zero on these levels. -/
theorem levelSum_eq_zero_of_regionRank (hD : D ∘ₗ D = 0)
    (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
    (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1)
    (S : Set (ℤ × ℤ)) (a : G → ℤ) (P : ℤ → Prop) [DecidablePred P]
    (hS : ∀ x b, ((b, b + A x) ∈ S ↔ P (A x) ∧ b = a x))
    (hconv : ∀ p ∈ S, ∀ q ∈ S, ∀ t : ℤ × ℤ, q.1 ≤ t.1 → q.2 ≤ t.2 → t.1 ≤ p.1 → t.2 ≤ p.2 → t ∈ S)
    (h0 : regionRank D A S = 0) : levelSum M A P = 0 := by
  classical
  let e : {x // P (A x)} ≃ (regionBasis A S : Set (G × ℤ)) :=
    { toFun := fun x => ⟨(x, a x), (hS _ _).2 ⟨x.2, rfl⟩⟩
      invFun := fun p => ⟨(p : G × ℤ).1, ((hS (p : G × ℤ).1 (p : G × ℤ).2).1 p.2).1⟩
      left_inv := fun x => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl
        ((hS (p : G × ℤ).1 (p : G × ℤ).2).1 p.2).2.symm) }
  let _ : Fintype (regionBasis A S : Set (G × ℤ)) := Fintype.ofEquiv _ e
  have h := sum_negOnePow_eq_zero (M := M) (P := regionBasis A S)
    (projection_comp_self hD fun p hp r hr y h1 h2 =>
      hconv _ hp _ hr (y.2, y.2 + A y.1) (hfil _ _ h2).1 (hfil _ _ h2).2 (hfil _ _ h1).1
        (hfil _ _ h1).2) hdeg h0
  rw [← Equiv.sum_comp e] at h
  rw [levelSum, Finset.sum_subtype (p := fun x => P (A x)) _ (fun x => by simp)]
  exact h

namespace Hyps

variable (h : Hyps D A M)

include h

/-- The signed count up to a level is zero or one. -/
theorem count_le (m : ℤ) : levelSum M A (· ≤ m) = 0 ∨ levelSum M A (· ≤ m) = 1 :=
  levelSum_le_eq_zero_or_one h.sq h.fil h.shift h.deg h.hook h.count m

/-- The column up to `m` has homology exactly if the signed count up to `m` is one. -/
theorem ranks (m : ℤ) :
    (levelSum M A (· ≤ m) = 1 → regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} = 1 ∧
        regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m} = 0) ∧
      (levelSum M A (· ≤ m) = 0 → regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} = 0 ∧
        regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m} = 1) := by
  classical
  have htot : levelSum M A (· ≤ m) + levelSum M A (fun i => ¬i ≤ m) = 1 := by
    rw [levelSum, levelSum, Finset.sum_filter_add_sum_filter_not]
    exact h.count
  have hcol : regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} = 0 →
      levelSum M A (· ≤ m) = 0 :=
    levelSum_eq_zero_of_regionRank h.sq h.fil h.deg _ (fun _ => 0) (· ≤ m)
      (fun x b => by simp only [Set.mem_ofPred_eq]; omega)
      (fun p hp q hq t _ _ _ _ => by simp only [Set.mem_ofPred_eq] at hp hq ⊢; omega)
  have hrow : regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m} = 0 →
      levelSum M A (· ≤ m) = 1 := fun h0 => by
    have h1 : levelSum M A (fun i => ¬i ≤ m) = 0 :=
      levelSum_eq_zero_of_regionRank h.sq h.fil h.deg _ (fun x => m - A x) (fun i => ¬i ≤ m)
        (fun x b => by simp only [Set.mem_ofPred_eq]; omega)
        (fun p hp q hq t _ _ _ _ => by simp only [Set.mem_ofPred_eq] at hp hq ⊢; omega) h0
    omega
  rcases Nat.add_eq_one_iff.1 (regionRank_row_add_column_eq_one h.sq h.fil h.shift h.hook m) with
    ⟨hr, hc⟩ | ⟨hr, hc⟩
  · exact ⟨fun _ => ⟨hc, hr⟩, fun h0 => by have := hrow hr; omega⟩
  · exact ⟨fun h0 => by have := hcol hc; omega, fun _ => ⟨hc, hr⟩⟩

/-- There is a live degree. -/
theorem exists_isLive (m : ℤ) : ∃ d, IsLive D A M m d := by
  have := finite_column (A := A) (G := G) 0 (m + 1)
  have := finite_row (A := A) (G := G) m
  rcases h.count_le m with h0 | h1
  · obtain ⟨d, hd⟩ := exists_hasClass (P := regionBasis A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m}) h.deg
      (fun hz => one_ne_zero (((h.ranks m).2 h0).2.symm.trans hz))
    exact ⟨d, Or.inr ⟨h0, hd⟩⟩
  · obtain ⟨d, hd⟩ := exists_hasClass
      (P := regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1}) h.deg
      (fun hz => one_ne_zero (((h.ranks m).1 h1).1.symm.trans hz))
    exact ⟨d, Or.inl ⟨h1, hd⟩⟩

/-- The live degree is unique. -/
theorem isLive_unique {m d d' : ℤ} (hd : IsLive D A M m d) (hd' : IsLive D A M m d') : d = d' := by
  have := finite_column (A := A) (G := G) 0 (m + 1)
  have := finite_row (A := A) (G := G) m
  rcases hd with ⟨h1, hc⟩ | ⟨h1, hc⟩ <;> rcases hd' with ⟨h2, hc'⟩ | ⟨h2, hc'⟩
  · exact hc.unique h.deg ((h.ranks m).1 h1).1 hc'
  · exact absurd (h1.symm.trans h2) one_ne_zero
  · exact absurd (h1.symm.trans h2) zero_ne_one
  · exact hc.unique h.deg ((h.ranks m).2 h1).2 hc'

omit h [Fintype G] in
/-- Between two regions that the line segments of a convex union join, the differential passes
only through the union. -/
theorem conv_region
    (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
    {S Q : Set (ℤ × ℤ)}
    (hc : ∀ p ∈ S ∪ Q, ∀ r ∈ S ∪ Q, ∀ t : ℤ × ℤ, r.1 ≤ t.1 → r.2 ≤ t.2 → t.1 ≤ p.1 → t.2 ≤ p.2 →
      t ∈ S ∪ Q) :
    ∀ p ∈ regionBasis A S ∪ regionBasis A Q, ∀ r ∈ regionBasis A S ∪ regionBasis A Q, ∀ y,
      D (single p 1) y ≠ 0 → D (single y 1) r ≠ 0 →
        y ∈ (regionBasis A S ∪ regionBasis A Q : Set (G × ℤ)) :=
  fun _ hp _ hr y h1 h2 => hc _ hp _ hr (y.2, y.2 + A y.1) (hfil _ _ h2).1 (hfil _ _ h2).2
    (hfil _ _ h1).1 (hfil _ _ h1).2

/-- The column up to `m` is the column up to `m - 1` and the point, and the row up to the axis is
the row and the point; with the transfers of classes between them. -/
theorem transfers (m d : ℤ) :
    (regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} = 0 →
        (HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 < m + 1}) d →
          HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 < m}) d) ∧
        (HasClass D M (regionBasis A {p | p.1 ≤ 0 ∧ p.2 = m}) d →
          HasClass D M (regionBasis A {p | p.1 < 0 ∧ p.2 = m}) d)) ∧
    (regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} = 0 →
        HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 < m + 1}) d →
          HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 = m}) d) ∧
    (regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m} = 0 →
        HasClass D M (regionBasis A {p | p.1 ≤ 0 ∧ p.2 = m}) d →
          HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 = m}) d) ∧
    (HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 = m}) d →
        (regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} = 0 →
          HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 < m}) (d - 1)) ∧
        (regionRank D A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} = 0 →
          HasClass D M (regionBasis A {p | p.1 < 0 ∧ p.2 = m}) (d - 1))) := by
  have := finite_closedRow (A := A) (G := G) m
  have := finite_row (A := A) (G := G) m
  have := finite_column (A := A) (G := G) 0 m
  have := finite_column (A := A) (G := G) 0 (m + 1)
  have := finite_point (A := A) (G := G) 0 m
  have eC : (regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} : Set (G × ℤ)) =
      regionBasis A {p | p.1 = 0 ∧ p.2 < m} ∪ regionBasis A {p | p.1 = 0 ∧ p.2 = m} := by
    ext x
    simp only [regionBasis, Set.mem_union, Set.mem_ofPred_eq]
    omega
  have eR : (regionBasis A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} : Set (G × ℤ)) =
      regionBasis A {p | p.1 < 0 ∧ p.2 = m} ∪ regionBasis A {p | p.1 = 0 ∧ p.2 = m} := by
    ext x
    simp only [regionBasis, Set.mem_union, Set.mem_ofPred_eq]
    omega
  have lC : ∀ s ∈ regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m},
      ∀ q ∈ regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m}, D (single s 1) q = 0 :=
    fun s hs q hq => by
      by_contra hne
      have h1 := h.fil _ _ hne
      simp only [regionBasis, Set.mem_ofPred_eq] at hs hq
      omega
  have lR : ∀ s ∈ regionBasis A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m},
      ∀ q ∈ regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m}, D (single s 1) q = 0 :=
    fun s hs q hq => by
      by_contra hne
      have h1 := h.fil _ _ hne
      simp only [regionBasis, Set.mem_ofPred_eq] at hs hq
      omega
  have cC := conv_region (D := D) (A := A) h.fil
    (S := {p | p.1 = 0 ∧ p.2 < m}) (Q := {p | p.1 = 0 ∧ p.2 = m})
    fun p hp r hr t _ _ _ _ => by simp only [Set.mem_union, Set.mem_ofPred_eq] at hp hr ⊢; omega
  have cR := conv_region (D := D) (A := A) h.fil
    (S := {p | p.1 < 0 ∧ p.2 = m}) (Q := {p | p.1 = 0 ∧ p.2 = m})
    fun p hp r hr t _ _ _ _ => by simp only [Set.mem_union, Set.mem_ofPred_eq] at hp hr ⊢; omega
  refine ⟨fun h0 => ⟨fun hc => ?_, fun hc => ?_⟩, fun h0 hc => ?_, fun h0 hc => ?_,
    fun hc => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · exact (eC ▸ hc).to_sub h.deg h.sq lC cC (isAcyclic_of_finrank_eq_zero h0)
  · exact (eR ▸ hc).to_sub h.deg h.sq lR cR (isAcyclic_of_finrank_eq_zero h0)
  · exact (eC ▸ hc).to_quotient h.sq lC cC (isAcyclic_of_finrank_eq_zero h0)
  · exact (eR ▸ hc).to_quotient h.sq lR cR (isAcyclic_of_finrank_eq_zero h0)
  · exact hc.connecting h.deg h.sq lC cC
      (Set.disjoint_left.2 fun x h1 h2 => by
        simp only [regionBasis, Set.mem_ofPred_eq] at h1 h2; omega)
      (eC ▸ isAcyclic_of_finrank_eq_zero h0)
  · exact hc.connecting h.deg h.sq lR cR
      (Set.disjoint_left.2 fun x h1 h2 => by
        simp only [regionBasis, Set.mem_ofPred_eq] at h1 h2; omega)
      (eR ▸ isAcyclic_of_finrank_eq_zero h0)

/-- The rank at the point `(0, m)` is one exactly if the signed count changes there. -/
theorem rank_point (m : ℤ) :
    (levelSum M A (· ≤ m) = levelSum M A (· ≤ m - 1) →
        regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} = 0) ∧
      (levelSum M A (· ≤ m) ≠ levelSum M A (· ≤ m - 1) →
        regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} = 1) := by
  have := finite_closedRow (A := A) (G := G) m
  have := finite_row (A := A) (G := G) m
  have := finite_column (A := A) (G := G) 0 m
  have := finite_point (A := A) (G := G) 0 m
  have hP := finrank_homology_point_le_one h.sq h.fil h.shift h.hook m
  obtain ⟨c₁, e₁⟩ := regionRank_union h.sq h.fil (U := {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m})
    (S := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m}) (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m})
    (by ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
    (fun q hq s hs t _ _ _ _ => by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hs hq ⊢; omega)
  have hx : regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} =
      regionRank D A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} := by
    rw [← regionRank_translate h.shift {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m}]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    omega
  have r := h.ranks m
  have r' := h.ranks (m - 1)
  simp only [regionRank] at *
  rcases h.count_le m with s | s <;> rcases h.count_le (m - 1) with t | t
  · have := (r.2 s).2; have := (r'.2 t).2
    exact ⟨fun _ => by omega, fun hne => absurd (s.trans t.symm) hne⟩
  · have := (r.2 s).2; have := (r'.1 t).2
    exact ⟨fun he => by omega, fun _ => by omega⟩
  · have := (r.1 s).2; have := (r'.2 t).2
    exact ⟨fun he => by omega, fun _ => by omega⟩
  · have := (r.1 s).2; have := (r'.1 t).2
    exact ⟨fun _ => by omega, fun hne => absurd (s.trans t.symm) hne⟩

/-- **The live degree below a level**, and the class at the point. -/
theorem step {m d : ℤ} (hd : IsLive D A M m d) :
    (levelSum M A (· ≤ m - 1) = 1 → IsLive D A M (m - 1) d) ∧
      (levelSum M A (· ≤ m - 1) = 0 → IsLive D A M (m - 1) (d - 2)) ∧
      ∀ e, (HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 = m}) e ↔
        levelSum M A (· ≤ m) = 1 ∧ levelSum M A (· ≤ m - 1) = 0 ∧ e = d ∨
          levelSum M A (· ≤ m) = 0 ∧ levelSum M A (· ≤ m - 1) = 1 ∧ e = d + 1) := by
  have := finite_closedRow (A := A) (G := G) m
  have := finite_row (A := A) (G := G) (m - 1)
  have := finite_column (A := A) (G := G) 0 m
  have := finite_point (A := A) (G := G) 0 m
  have hcol : ({p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} : Set (ℤ × ℤ)) =
      {p | p.1 = 0 ∧ p.2 < m - 1 + 1} := by simp
  have htr : translated (regionBasis A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m}) =
      (regionBasis A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} : Set (G × ℤ)) := by
    ext x
    simp only [translated, regionBasis, Set.mem_ofPred_eq]
    omega
  have hx : regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} =
      regionRank D A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} := by
    rw [← regionRank_translate h.shift {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m}]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    omega
  obtain ⟨d', hd'⟩ := h.exists_isLive (m - 1)
  have r := h.ranks m
  have r' := h.ranks (m - 1)
  have p₀ := h.rank_point m
  rcases hd with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rcases hd' with ⟨t, ht⟩ | ⟨t, ht⟩
  · have P0 := p₀.1 (s.trans t.symm)
    refine ⟨fun _ => Or.inl ⟨t, hcol ▸ ((h.transfers m d).1 P0).1 hs⟩,
      fun t' => absurd (t.symm.trans t') one_ne_zero, fun e => ⟨fun he => ?_, fun he => ?_⟩⟩
    · exact absurd (isAcyclic_of_finrank_eq_zero P0) he.not_isAcyclic
    · omega
  · have hR := (h.transfers m (d' + 2)).2.2.1 (r.1 s).2
      (HasClass.translate h.shift (P := regionBasis A {p | p.1 ≤ 0 ∧ p.2 = m}) (htr ▸ ht))
    have hP := (h.transfers m d).2.1 (hcol ▸ (r'.2 t).1) hs
    have P1 := p₀.2 (by omega)
    have e : d = d' + 2 := hP.unique h.deg P1 hR
    refine ⟨fun t' => absurd (t.symm.trans t') zero_ne_one, fun _ => Or.inr ⟨t, ?_⟩,
      fun c => ⟨fun hc => Or.inl ⟨s, t, hc.unique h.deg P1 hP⟩, fun hc => ?_⟩⟩
    · rwa [e, add_sub_cancel_right]
    · rcases hc with ⟨-, -, rfl⟩ | ⟨s', -⟩
      · exact hP
      · omega
  · have P1 := p₀.2 (by omega)
    obtain ⟨c₀, hc₀⟩ := exists_hasClass (P := regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m}) h.deg
      (fun hz => one_ne_zero (P1.symm.trans hz))
    have hC := ((h.transfers m c₀).2.2.2 hc₀).1 (r.2 s).1
    have hR := ((h.transfers m c₀).2.2.2 hc₀).2 (hx ▸ (r'.1 t).2)
    have e1 : d = c₀ - 1 := h.isLive_unique (Or.inr ⟨s, hs⟩) (Or.inr ⟨s, hR⟩)
    refine ⟨fun _ => Or.inl ⟨t, ?_⟩, fun t' => absurd (t.symm.trans t') one_ne_zero,
      fun c => ⟨fun hc => Or.inr ⟨s, t, ?_⟩, fun hc => ?_⟩⟩
    · rw [e1]
      exact hcol ▸ hC
    · have := hc.unique h.deg P1 hc₀
      omega
    · rcases hc with ⟨s', -⟩ | ⟨-, -, rfl⟩
      · omega
      · rwa [e1, sub_add_cancel]
  · have P0 := p₀.1 (s.trans t.symm)
    have hR := ((h.transfers m (d' + 2)).1 P0).2
      (HasClass.translate h.shift (P := regionBasis A {p | p.1 ≤ 0 ∧ p.2 = m}) (htr ▸ ht))
    have e : d = d' + 2 := h.isLive_unique (Or.inr ⟨s, hs⟩) (Or.inr ⟨s, hR⟩)
    refine ⟨fun t' => absurd (t.symm.trans t') zero_ne_one, fun _ => Or.inr ⟨t, ?_⟩,
      fun c => ⟨fun he => ?_, fun he => ?_⟩⟩
    · rwa [e, add_sub_cancel_right]
    · exact absurd (isAcyclic_of_finrank_eq_zero P0) he.not_isAcyclic
    · omega

/-- **The degrees at a point** in terms of the live degree. -/
theorem hasClass_point_iff {m d : ℤ} (hd : IsLive D A M m d) (e : ℤ) :
    HasClass D M (regionBasis A {p | p.1 = 0 ∧ p.2 = m}) e ↔
      levelSum M A (· ≤ m) = 1 ∧ levelSum M A (· ≤ m - 1) = 0 ∧ e = d ∨
        levelSum M A (· ≤ m) = 0 ∧ levelSum M A (· ≤ m - 1) = 1 ∧ e = d + 1 :=
  (h.step hd).2.2 e

end Hyps

end FloerLinks.Staircase
