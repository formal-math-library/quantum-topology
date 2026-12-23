/-
Hooks beyond the levels of the homology of the associated graded complex.
-/
import Canon.Lemmas.KnotFloer.HatCone.HatThresholds
import Canon.Lemmas.KnotFloer.HatCone.HookRank

/-!
# The hook beyond the last level

When the points `(0, a)` of a full knot complex are acyclic for `|a| > g`, the hooks of `s` and
`s + 1` have the homology of one piece of the column for `g ≤ s`, and those of `s` and `s - 1`
that of one piece of the row for `s ≤ -g`.  Far out the hooks are lines, so they are lines for
every `s` with `g ≤ |s|`: knot Floer homology that vanishes beyond the genus leaves no class of
`Âₛ` outside its tower there.

## Main results

* `FloerAnalysis.regionRank_union_eq_add`: a union with an acyclic part.
* `KnotFloer.HatCone.finrank_hatSpace_eq_one_of_point_eq_zero`: the hooks are lines.
-/

open HeegaardFloer KnotFloer Finsupp Module

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

variable {G : Type*} {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A : G → ℤ}
  (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
  (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))

/-- A region without basis elements is acyclic. -/
theorem regionRank_eq_zero_of_isEmpty {S : Set (ℤ × ℤ)}
    (h : ∀ x a, (a, a + A x) ∉ S) : regionRank D A S = 0 := by
  have : IsEmpty (regionBasis A S : Set (G × ℤ)) := ⟨fun p => h _ _ p.2⟩
  have : Subsingleton (differentialHomology (projection D (regionBasis A S) (regionBasis A S))) :=
    Function.Surjective.subsingleton (homologyMk_surjective _)
  exact Module.finrank_zero_of_subsingleton

variable [Finite G]

omit [Finite G] in
include hD hfil in
/-- When one of two parts is acyclic, the homology of their union has the sum of the dimensions. -/
theorem regionRank_union_eq_add {U S Q : Set (ℤ × ℤ)} (hUSQ : U = S ∪ Q)
    [Finite (regionBasis A S : Set (G × ℤ))] [Finite (regionBasis A Q : Set (G × ℤ))]
    (hdis : Disjoint S Q) (hlow : ∀ s ∈ S, ∀ q ∈ Q, ¬(q.1 ≤ s.1 ∧ q.2 ≤ s.2))
    (hconv : ∀ q ∈ Q, ∀ s ∈ S, ∀ t : ℤ × ℤ, s.1 ≤ t.1 → s.2 ≤ t.2 → t.1 ≤ q.1 → t.2 ≤ q.2 →
      t ∈ S ∪ Q) (h0 : regionRank D A S = 0 ∨ regionRank D A Q = 0) :
    regionRank D A U = regionRank D A S + regionRank D A Q := by
  obtain ⟨h, hsum⟩ := regionRank_union hD hfil hUSQ hdis hlow hconv
  have hS := finite_differentialHomology (projection D (regionBasis A S) (regionBasis A S))
  have hQ := finite_differentialHomology (projection D (regionBasis A Q) (regionBasis A Q))
  have hr : finrank (ZMod 2) (LinearMap.range
      (homologyMap (projection D (regionBasis A Q) (regionBasis A S)) h)) = 0 := by
    rcases h0 with h0 | h0
    · exact Nat.le_zero.1 ((Submodule.finrank_le _).trans_eq h0)
    · exact Nat.le_zero.1 ((LinearMap.finrank_range_le _).trans_eq h0)
  omega

include hU in
/-- The points of one level `j - i = a` have equal ranks. -/
theorem regionRank_point_translate (i a : ℤ) :
    regionRank D A {p : ℤ × ℤ | p.1 = i ∧ p.2 = i + a} =
      regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} := by
  have hstep : ∀ k : ℤ, regionRank D A {p : ℤ × ℤ | p.1 = k ∧ p.2 = k + a} =
      regionRank D A {p : ℤ × ℤ | p.1 = k + 1 ∧ p.2 = k + 1 + a} := fun k => by
    have := finite_point (A := A) (G := G) (k + 1) (k + 1 + a)
    rw [← regionRank_translate hU {p : ℤ × ℤ | p.1 = k + 1 ∧ p.2 = k + 1 + a}]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    omega
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih => exact (hstep n).symm.trans ih
  | pred n ih => exact ((hstep (-n - 1)).trans (by simp)).trans ih

variable {g : ℤ} (hpt : ∀ a, g < |a| → regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} = 0)

include hD hfil hU hpt in
/-- The row `j = m` left of `i = c` is acyclic when all its levels are above `g`. -/
theorem regionRank_row_eq_zero {c m : ℤ} (h : g ≤ m - c) :
    regionRank D A {p : ℤ × ℤ | p.1 < c ∧ p.2 = m} = 0 := by
  have hfin : ∀ P : ℤ → Prop, Finite (regionBasis A {p : ℤ × ℤ | P p.1 ∧ p.2 = m} :
      Set (G × ℤ)) := fun P => finite_region fun x a b h1 h2 => by
    have h1' : a + A x = m := h1.2
    have h2' : b + A x = m := h2.2
    omega
  have key : ∀ n : ℕ, regionRank D A {p : ℤ × ℤ | (c - n ≤ p.1 ∧ p.1 < c) ∧ p.2 = m} = 0 := by
    intro n
    induction n with
    | zero =>
      refine regionRank_eq_zero_of_isEmpty fun x a ha => ?_
      simp only [Set.mem_ofPred_eq] at ha
      omega
    | succ n ih =>
      have := hfin fun i => c - n ≤ i ∧ i < c
      have := hfin fun i => i = c - (n + 1 : ℕ)
      have hp : regionRank D A {p : ℤ × ℤ | p.1 = c - (n + 1 : ℕ) ∧ p.2 = m} = 0 := by
        have := regionRank_point_translate (A := A) hU (c - (n + 1 : ℕ)) (m - c + (n + 1 : ℕ))
        rw [show c - ((n + 1 : ℕ) : ℤ) + (m - c + ((n + 1 : ℕ) : ℤ)) = m by omega] at this
        exact this.trans (hpt _ (lt_of_lt_of_le (by omega) (le_abs_self _)))
      rw [regionRank_union_eq_add hD hfil
        (S := {p : ℤ × ℤ | p.1 = c - (n + 1 : ℕ) ∧ p.2 = m})
        (Q := {p : ℤ × ℤ | (c - n ≤ p.1 ∧ p.1 < c) ∧ p.2 = m}) ?_ ?_ ?_ ?_ (Or.inl hp), hp, ih]
      · ext p
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        omega
      · exact Set.disjoint_left.2 fun p h1 h2 => by
          simp only [Set.mem_ofPred_eq] at h1 h2
          omega
      · intro s hs q hq
        simp only [Set.mem_ofPred_eq] at hs hq
        omega
      · intro q hq s hs t h1 h2 h3 h4
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hs hq ⊢
        omega
  have := Fintype.ofFinite G
  obtain ⟨B, hB⟩ := (Set.finite_range fun x => A x).bddAbove
  refine Eq.trans ?_ (key (c - m + B).toNat)
  have e : regionBasis A {p : ℤ × ℤ | p.1 < c ∧ p.2 = m} =
      (regionBasis A {p : ℤ × ℤ | (c - (c - m + B).toNat ≤ p.1 ∧ p.1 < c) ∧ p.2 = m} :
        Set (G × ℤ)) := by
    ext ⟨x, a⟩
    have := hB (Set.mem_range_self x)
    simp only [regionBasis, Set.mem_ofPred_eq]
    omega
  rw [regionRank, regionRank, e]

include hD hfil hpt in
/-- The column `i = 0` below `j = m` is acyclic when all its levels are below `-g`. -/
theorem regionRank_column_eq_zero {m : ℤ} (h : m ≤ -g) :
    regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} = 0 := by
  have hfin : ∀ P : ℤ → Prop, Finite (regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ P p.2} :
      Set (G × ℤ)) := fun P => finite_region fun x a b h1 h2 => h1.1.trans h2.1.symm
  have key : ∀ n : ℕ, regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ m - n ≤ p.2 ∧ p.2 < m} = 0 := by
    intro n
    induction n with
    | zero =>
      refine regionRank_eq_zero_of_isEmpty fun x a ha => ?_
      simp only [Set.mem_ofPred_eq] at ha
      omega
    | succ n ih =>
      have := hfin fun j => m - n ≤ j ∧ j < m
      have := hfin fun j => j = m - (n + 1 : ℕ)
      have hp : regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m - (n + 1 : ℕ)} = 0 :=
        hpt _ (lt_of_lt_of_le (by omega) (neg_le_abs _))
      rw [regionRank_union_eq_add hD hfil
        (S := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m - (n + 1 : ℕ)})
        (Q := {p : ℤ × ℤ | p.1 = 0 ∧ m - n ≤ p.2 ∧ p.2 < m}) ?_ ?_ ?_ ?_ (Or.inl hp), hp, ih]
      · ext p
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        omega
      · exact Set.disjoint_left.2 fun p h1 h2 => by
          simp only [Set.mem_ofPred_eq] at h1 h2
          omega
      · intro s hs q hq
        simp only [Set.mem_ofPred_eq] at hs hq
        omega
      · intro q hq s hs t h1 h2 h3 h4
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hs hq ⊢
        omega
  have := Fintype.ofFinite G
  obtain ⟨B, hB⟩ := (Set.finite_range fun x => -A x).bddAbove
  refine Eq.trans ?_ (key (m + B).toNat)
  have e : regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} =
      (regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ m - (m + B).toNat ≤ p.2 ∧ p.2 < m} :
        Set (G × ℤ)) := by
    ext ⟨x, a⟩
    have : -A x ≤ B := hB (Set.mem_range_self x)
    simp only [regionBasis, Set.mem_ofPred_eq]
    omega
  rw [regionRank, regionRank, e]

include hD hfil hU hpt in
/-- From `g` upwards consecutive hooks have equal ranks. -/
theorem regionRank_hook_succ {s : ℤ} (hs : g ≤ s) :
    regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - (s + 1)) = 0} =
      regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} := by
  have := fun m => finite_row (A := A) (G := G) m
  have := fun m => finite_column (A := A) (G := G) 0 m
  have := finite_point (A := A) (G := G) 0 (s + 1)
  have hhook : ∀ t : ℤ, g ≤ t → regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} =
      regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < t + 1} := by
    intro t ht
    have h0 := regionRank_row_eq_zero hD hfil hU hpt (c := 0) (m := t) (by omega)
    rw [regionRank_union_eq_add hD hfil (S := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = t})
      (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < t + 1}) ?_ ?_ ?_ ?_ (Or.inl h0), h0, zero_add]
    · ext p
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      omega
    · exact Set.disjoint_left.2 fun p h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2
        omega
    · intro a ha q hq
      simp only [Set.mem_ofPred_eq] at ha hq
      omega
    · intro q hq a ha t' h1 h2 h3 h4
      simp only [Set.mem_union, Set.mem_ofPred_eq] at ha hq ⊢
      omega
  rw [hhook s hs, hhook (s + 1) (by omega)]
  have h0 := hpt (s + 1) (lt_of_lt_of_le (by omega) (le_abs_self _))
  rw [regionRank_union_eq_add hD hfil (S := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < s + 1})
    (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = s + 1}) ?_ ?_ ?_ ?_ (Or.inr h0), h0, add_zero]
  · ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    omega
  · exact Set.disjoint_left.2 fun p h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2
      omega
  · intro a ha q hq
    simp only [Set.mem_ofPred_eq] at ha hq
    omega
  · intro q hq a ha t h1 h2 h3 h4
    simp only [Set.mem_union, Set.mem_ofPred_eq] at ha hq ⊢
    omega

include hD hfil hU hpt in
/-- Up to `-g` consecutive hooks have equal ranks. -/
theorem regionRank_hook_pred {s : ℤ} (hs : s ≤ -g) :
    regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - (s - 1)) = 0} =
      regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} := by
  have := fun m => finite_column (A := A) (G := G) 0 m
  have := fun m => finite_row (A := A) (G := G) m
  have := fun m => finite_closedRow (A := A) (G := G) m
  have h0 := regionRank_column_eq_zero hD hfil hpt hs
  have h1 : regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - (s - 1)) = 0} =
      regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = s - 1} := by
    rw [regionRank_union_eq_add hD hfil (S := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = s - 1})
      (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < s}) ?_ ?_ ?_ ?_ (Or.inr h0), h0, add_zero]
    · ext p
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      omega
    · exact Set.disjoint_left.2 fun p h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2
        omega
    · intro a ha q hq
      simp only [Set.mem_ofPred_eq] at ha hq
      omega
    · intro q hq a ha t h1 h2 h3 h4
      simp only [Set.mem_union, Set.mem_ofPred_eq] at ha hq ⊢
      omega
  have h2 : regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
      regionRank D A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = s} := by
    rw [regionRank_union_eq_add hD hfil (S := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < s})
      (Q := {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = s}) ?_ ?_ ?_ ?_ (Or.inl h0), h0, zero_add]
    · ext p
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      omega
    · exact Set.disjoint_left.2 fun p h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2
        omega
    · intro a ha q hq
      simp only [Set.mem_ofPred_eq] at ha hq
      omega
    · intro q hq a ha t h1 h2 h3 h4
      simp only [Set.mem_union, Set.mem_ofPred_eq] at ha hq ⊢
      omega
  rw [h1, h2, ← regionRank_translate hU {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = s}]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq]
  omega

end FurtherProofs.RationalSurgery.FloerAnalysis

namespace FurtherProofs.RationalSurgery.KnotFloer.HatCone

open _root_.KnotFloer.HatCone
open SurgeryFormula _root_.FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis

variable {G : Type*} {C : KnotComplex G} (hcol : HasSphereColumn C) (hC : HasFlipEquivalence C)

include hcol hC in
/-- **The hooks beyond the last level are lines.** -/
theorem finrank_hatSpace_eq_one_of_point_eq_zero {g : ℤ}
    (hpt : ∀ a, g < |a| → regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} = 0) {s : ℤ} (hs : g ≤ |s|) :
    finrank (ZMod 2) (hatSpace C s) = 1 := by
  have := C.finite_generator
  obtain ⟨B, hB⟩ := exists_finrank_eq_one hcol hC
  set R : ℤ → ℕ := fun t =>
    regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} with hR
  have hRh : ∀ t, finrank (ZMod 2) (hatSpace C t) = R t := fun t =>
    (regionRank_hook_eq_finrank t).symm
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    have key : ∀ n : ℕ, R (s + n) = R s := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih, Nat.cast_succ, ← add_assoc]
        exact regionRank_hook_succ C.infinityDifferential_sq (infinityDifferential_le C)
          (infinityDifferential_translate C) hpt (by omega)
    rw [hRh, ← key B.toNat, ← hRh, hB _ (le_trans (by omega) (le_abs_self _))]
  · rw [abs_of_neg h] at hs
    have key : ∀ n : ℕ, R (s - n) = R s := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih, Nat.cast_succ, ← sub_sub]
        exact regionRank_hook_pred C.infinityDifferential_sq (infinityDifferential_le C)
          (infinityDifferential_translate C) hpt (by omega)
    rw [hRh, ← key B.toNat, ← hRh, hB _ (le_trans (by omega) (neg_le_abs _))]

end FurtherProofs.RationalSurgery.KnotFloer.HatCone

end
