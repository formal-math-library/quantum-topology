/-
Two kinds of curves whose pairs splice to bounded classes have levels.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Configurations

/-!
# Curves that are finitely many up to each bound

Discs, triangles and rectangles of a diagram wind about its marked points, never negatively, and
finitely many of the rigid ones are bounded by a given number at all of them.  When the pairs of two
kinds of curves splice to classes that are bounded in terms of their winding about the basepoint,
each kind has finitely many curves of each winding there, once the other kind is not empty.

## Main definitions

* `Associativity.HasWindings`: curves with non-negative windings.
* `Associativity.IsFiniteUpTo`: finitely many of them up to each bound.

## Main results

* `Associativity.HasWindings.le_splice`: a splice winds more than its parts.
* `Associativity.IsFiniteUpTo.isLevelledPair`: the pairs sorted by their winding.
-/

open FloerTheory.SignedRectangles (IsLevelledPair)

namespace FurtherTheory.FloerNaturality.Associativity

/-- Each curve has one winding about each point of `A`, which is not negative. -/
structure HasWindings {T X : Type*} (A : Set X) (P : T → X → ℤ → Prop) : Prop where
  /-- The winding is unique. -/
  unique : ∀ t, ∀ q ∈ A, ∃! r, P t q r
  /-- It is not negative. -/
  nonneg : ∀ t, ∀ q ∈ A, ∀ r, P t q r → 0 ≤ r

/-- Moreover finitely many curves wind at most `β` times about each point of `A`. -/
structure IsFiniteUpTo {T X : Type*} (A : Set X) (P : T → X → ℤ → Prop) : Prop
    extends HasWindings A P where
  /-- Finitely many are bounded. -/
  finite : ∀ β : ℕ, {t | ∀ q ∈ A, ∀ r, P t q r → r ≤ (β : ℤ)}.Finite

variable {T U K X : Type*} {A : Set X} {w : X} {P : T → X → ℤ → Prop} {Q : U → X → ℤ → Prop}
  {R : K → X → ℤ → Prop} {glue : T × U → K}

/-- A splice winds about each point at least as often as its first part, and as its second. -/
theorem HasWindings.le_splice (hP : HasWindings A P) (hQ : HasWindings A Q)
    (hR : ∀ k, ∀ q ∈ A, ∃! r, R k q r)
    (hadd : ∀ t, ∀ q ∈ A, ∀ r s, P t.1 q r → Q t.2 q s → R (glue t) q (r + s))
    (t : T × U) {q : X} (hq : q ∈ A) {n : ℤ} (hn : R (glue t) q n) :
    0 ≤ n ∧ (∀ r, P t.1 q r → r ≤ n) ∧ ∀ s, Q t.2 q s → s ≤ n := by
  obtain ⟨r, hr, hr'⟩ := hP.unique t.1 q hq
  obtain ⟨s, hs, hs'⟩ := hQ.unique t.2 q hq
  have h := (hR _ q hq).unique hn (hadd t q hq r s hr hs)
  have h₁ := hP.nonneg t.1 q hq r hr
  have h₂ := hQ.nonneg t.2 q hq s hs
  refine ⟨by omega, fun r₀ h₀ => ?_, fun s₀ h₀ => ?_⟩
  · have := hr' r₀ h₀
    omega
  · have := hs' s₀ h₀
    omega

/-- **Pairs that splice to bounded classes are levelled.** -/
theorem IsFiniteUpTo.isLevelledPair (hP : IsFiniteUpTo A P) (hQ : IsFiniteUpTo A Q)
    (hR : ∀ k, ∀ q ∈ A, ∃! r, R k q r)
    (hadd : ∀ t, ∀ q ∈ A, ∀ r s, P t.1 q r → Q t.2 q s → R (glue t) q (r + s)) (hw : w ∈ A)
    (hM : ∀ n, ∃ M : ℕ, ∀ t, (∀ q ∈ A, ∀ r, R (glue t) q r → 0 ≤ r) → R (glue t) w n →
      ∀ q ∈ A, ∀ r, R (glue t) q r → r ≤ (M : ℤ)) :
    IsLevelledPair (fun t => P t w) (fun u => Q u w) fun t => R (glue t) w := by
  have hle := fun t q (hq : q ∈ A) n => hP.toHasWindings.le_splice hQ.toHasWindings hR hadd t hq
    (n := n)
  refine ⟨fun t => hP.unique t w hw, fun u => hQ.unique u w hw, fun t => hP.nonneg t w hw,
    fun u => hQ.nonneg u w hw, fun ⟨u⟩ k => ?_, fun ⟨t⟩ k => ?_, fun t u k m n hk hm => ?_⟩
  · obtain ⟨s, hs, -⟩ := hQ.unique u w hw
    obtain ⟨M, hM⟩ := hM (k + s)
    refine (hP.finite M).subset fun t ht q hq r hr => ?_
    obtain ⟨n, hn, -⟩ := hR (glue (t, u)) q hq
    exact ((hle (t, u) q hq n hn).2.1 r hr).trans
      (hM _ (fun q hq n hn => (hle _ q hq n hn).1) (hadd (t, u) w hw k s ht hs) q hq n hn)
  · obtain ⟨s, hs, -⟩ := hP.unique t w hw
    obtain ⟨M, hM⟩ := hM (s + k)
    refine (hQ.finite M).subset fun u hu q hq r hr => ?_
    obtain ⟨n, hn, -⟩ := hR (glue (t, u)) q hq
    exact ((hle (t, u) q hq n hn).2.2 r hr).trans
      (hM _ (fun q hq n hn => (hle _ q hq n hn).1) (hadd (t, u) w hw s k hs hu) q hq n hn)
  · have h := hadd (t, u) w hw k m hk hm
    exact ⟨fun h' => (hR _ w hw).unique h h', fun e => e ▸ h⟩

end FurtherTheory.FloerNaturality.Associativity
