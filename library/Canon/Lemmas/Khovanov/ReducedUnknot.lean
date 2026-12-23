/-
The reduced Khovanov homology of every diagram of the unknot is infinite cyclic.
-/
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.Odd.ChainOfDiagrams
import Canon.Lemmas.Khovanov.ReducedDiagonal
import Canon.Lemmas.Knot.PositiveDiagrams
import Mathlib.Algebra.DirectSum.Basic

/-!
# Reduced Khovanov homology of the unknot

Khovanov homology is invariant under the Reidemeister moves over any commutative ring, so a diagram
of the unknot has the homology of the round circle: `R` in the bidegrees `(0, 1)` and `(0, -1)`.
The Khovanov complex of a marked diagram is an extension of two copies of the reduced complex, one
degree below and one degree above.  Following the long exact sequence up from the lowest height and
down from the highest one, the reduced homology is `R` in the bidegree `(0, 0)` and zero elsewhere.

## Main results

* `KhovanovB.nonempty_reducedHomology_linearEquiv_homology`: reduced homology on a single bidegree
  is a Khovanov group;
* `KhovanovB.nonempty_directSum_reducedHomology_addEquiv_of_isotopic_unknot`: the reduced homology
  of every diagram of the unknot, summed over all bidegrees, is `R`.
-/

open scoped Manifold

namespace KhovanovB

open Diagram

universe u

variable (R : Type u) [CommRing R] {D : PD}

/-- If the differential of a diagram vanishes, its homology in height `i` and degree `j` is free
on the enhanced states of this height and degree. -/
theorem nonempty_bracketHomology_linearEquiv_of_differential_eq_zero
    (h : differential R D = 0) (i j : ℤ) :
    Nonempty (bracketHomology R D i j ≃ₗ[R]
      ({x : EnhancedState D // x.height = i ∧ x.qDegree = j} → R)) := by
  classical
  have hb : ((bracketPiece R D (i - 1) j).map (differential R D)).comap
      (LinearMap.ker (differential R D) ⊓ bracketPiece R D i j).subtype = ⊥ := by
    rw [h, Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype]
  refine ⟨(Submodule.quotEquivOfEqBot _ hb).trans
    (LinearEquiv.ofBijective ((LinearMap.funLeft R R Subtype.val).comp
      (LinearMap.ker (differential R D) ⊓ bracketPiece R D i j).subtype) ⟨?_, ?_⟩)⟩
  · intro f g hfg
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x.height = i ∧ x.qDegree = j
    · exact congrFun hfg ⟨x, hx⟩
    · have hf : f.1 x = 0 := by_contra fun h0 => hx (f.2.2 x h0)
      have hg : g.1 x = 0 := by_contra fun h0 => hx (g.2.2 x h0)
      rw [hf, hg]
  · intro g
    refine ⟨⟨fun x => if hx : x.height = i ∧ x.qDegree = j then g ⟨x, hx⟩ else 0,
      by simp [h], fun x hx => by_contra fun h0 => hx (dif_neg h0)⟩, ?_⟩
    funext x
    exact dif_pos x.2

/-- The differential of a diagram without crossings vanishes, over any ring. -/
theorem differential_eq_zero_of_crossingless (h : D.numCrossings = 0) :
    differential R D = 0 := by
  have hempty := isEmpty_crossing h
  refine LinearMap.ext fun f => funext fun y => ?_
  rw [differential_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have : incidence D x y = 0 := by
    unfold incidence cubeIncidence
    exact Finset.sum_eq_zero fun c _ => (hempty.false c).elim
  simp [this]

/-- The enhanced state of the round circle of height `0` and degree `1` is unique, and so is that
of degree `-1`; there are no other enhanced states. -/
theorem height_qDegree_of_crossingless_loop (h0 : D.numCrossings = 0) (h1 : D.loops = 1)
    (i j : ℤ) :
    Nat.card {x : EnhancedState D // x.height = i ∧ x.qDegree = j} =
      if i = 0 ∧ (j = 1 ∨ j = -1) then 1 else 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [Nat.card_congr ((enhancedStateEquivOfCrossingless h0).subtypeEquiv
        (q := fun ℓ => ∑ l, (if ℓ l then (-1 : ℤ) else 1) = j) fun x => by
          rw [height_of_numCrossings_eq_zero h0, qDegree_of_numCrossings_eq_zero h0]; simp),
      card_labellings_one D.loops h1 j]
    simp
  · have : IsEmpty {x : EnhancedState D // x.height = i ∧ x.qDegree = j} :=
      ⟨fun x => hi (by rw [← x.2.1, height_of_numCrossings_eq_zero h0])⟩
    simp [hi]

/-- The Khovanov homology of the round circle is trivial outside the bidegrees `(0, 1)` and
`(0, -1)`, and is free of rank one in these. -/
theorem homology_of_crossingless_loop (h0 : D.numCrossings = 0) (h1 : D.loops = 1)
    (o : D.Orientation) (i j : ℤ) :
    (¬(i = 0 ∧ (j = 1 ∨ j = -1)) → Subsingleton (homology R D o i j)) ∧
      (i = 0 ∧ (j = 1 ∨ j = -1) → Nonempty (homology R D o i j ≃ₗ[R] R)) := by
  have hempty := isEmpty_crossing h0
  have hfil : ∀ (s : Finset D.Crossing), s.card = 0 := fun s =>
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c _ => (hempty.false c).elim)
  have key : ∀ i' j' : ℤ, i' = i → j' = j →
      (¬(i = 0 ∧ (j = 1 ∨ j = -1)) → Subsingleton (bracketHomology R D i' j')) ∧
        (i = 0 ∧ (j = 1 ∨ j = -1) → Nonempty (bracketHomology R D i' j' ≃ₗ[R] R)) := by
    rintro i' j' rfl rfl
    obtain ⟨e⟩ := nonempty_bracketHomology_linearEquiv_of_differential_eq_zero R
      (differential_eq_zero_of_crossingless R h0) i' j'
    have hc := height_qDegree_of_crossingless_loop h0 h1 i' j'
    constructor
    · intro h
      rw [if_neg h, Nat.card_eq_zero] at hc
      have := hc.resolve_right (not_infinite_iff_finite.2 inferInstance)
      exact e.toEquiv.subsingleton
    · intro h
      rw [if_pos h, Nat.card_eq_one_iff_unique] at hc
      obtain ⟨_, ⟨x⟩⟩ := hc
      have := uniqueOfSubsingleton x
      exact ⟨e.trans (LinearEquiv.funUnique _ R R)⟩
  exact key _ _ (by simp [hfil]) (by simp [hfil])

variable (p : D.Edge)

/-- Restriction to the states whose marked circle is labelled `1`, on homology: a linear map from
the Khovanov bracket in degree `j + 1` to the reduced complex in degree `j`, which is bijective
when the reduced homology vanishes in degree `j + 2` at the heights `i` and `i + 1`. -/
theorem nonempty_reducedBracketHomology_linearEquiv (hD : D.IsPlanar) (i j : ℤ)
    (hsub : Subsingleton (reducedBracketHomology R D p i (j + 2)))
    (hnext : Subsingleton (reducedBracketHomology R D p (i + 1) (j + 2))) :
    Nonempty (bracketHomology R D i (j + 1) ≃ₗ[R] reducedBracketHomology R D p i j) := by
  let r : (EnhancedState D → R) →ₗ[R] (ReducedState D p → R) := LinearMap.funLeft R R Subtype.val
  have hr : ∀ f, reducedDifferential R D p (r f) = r (differential R D f) := fun f =>
    funext (reducedDifferential_restrict R p hD f)
  have hcyc : ∀ f ∈ LinearMap.ker (differential R D) ⊓ bracketPiece R D i (j + 1),
      r f ∈ LinearMap.ker (reducedDifferential R D p) ⊓ reducedPiece R D p i j := fun f hf => by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, hr, LinearMap.mem_ker.1 hf.1, map_zero]
    · have := restrict_mem_reducedPiece R p hf.2
      rwa [add_sub_cancel_right] at this
  let φ : bracketHomology R D i (j + 1) →ₗ[R] reducedBracketHomology R D p i j :=
    Submodule.mapQ _ _ (r.restrict hcyc) fun f hf => by
      obtain ⟨y, hy, hy'⟩ := hf
      refine ⟨r y, ?_, ?_⟩
      · have := restrict_mem_reducedPiece R p hy
        rwa [add_sub_cancel_right] at this
      · rw [hr, hy']
        rfl
  refine ⟨LinearEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    obtain ⟨⟨x, hdx, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨y, hy, hy'⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    obtain ⟨f, hf, rfl⟩ := exists_restrict_eq R p hy
    have hdf : differential R D f ∈ bracketPiece R D i (j + 1) := by
      simpa using differential_mem_bracketPiece R hD hf
    obtain ⟨g, hg, hg'⟩ := exists_markedLift_eq R p (sub_mem hx hdf) fun z => by
      rw [Pi.sub_apply, ← reducedDifferential_restrict R p hD f z, congrFun hy' z]
      exact sub_self (x z.1)
    rw [show j + 1 + 1 = j + 2 by ring] at hg
    obtain ⟨k, hk, hk'⟩ := (subsingleton_reducedBracketHomology_iff R p i (j + 2)).1 hsub g hg
      (markedLift_injective R p (by
        rw [markedLift_reduced_zero, ← differential_markedLift_reduced R p hD, hg', map_sub,
          LinearMap.mem_ker.1 hdx, ← LinearMap.comp_apply, differential_comp_differential R hD,
          LinearMap.zero_apply, sub_zero]))
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨f + markedLift R D p k, add_mem hf ?_, ?_⟩
    · simpa [show j + 2 - 1 = j + 1 by ring] using markedLift_mem_bracketPiece R p hk
    · rw [map_add, differential_markedLift_reduced R p hD, hk', hg', add_sub_cancel]
      rfl
  · intro c
    obtain ⟨⟨x, hdx, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨f, hf, rfl⟩ := exists_restrict_eq R p hx
    obtain ⟨g, hg, hg'⟩ := exists_markedLift_eq R p (differential_mem_bracketPiece R hD hf)
      fun z => by
        rw [← reducedDifferential_restrict R p hD f z, LinearMap.mem_ker.1 hdx]
        rfl
    rw [show j + 1 + 1 = j + 2 by ring] at hg
    obtain ⟨k, hk, hk'⟩ :=
      (subsingleton_reducedBracketHomology_iff R p (i + 1) (j + 2)).1 hnext g hg
        (markedLift_injective R p (by
          rw [markedLift_reduced_zero, ← differential_markedLift_reduced R p hD, hg',
            ← LinearMap.comp_apply, differential_comp_differential R hD, LinearMap.zero_apply]))
    rw [add_sub_cancel_right] at hk
    have hk0 : markedLift R D p k ∈ bracketPiece R D i (j + 1) := by
      simpa [show j + 2 - 1 = j + 1 by ring] using markedLift_mem_bracketPiece R p hk
    refine ⟨Submodule.Quotient.mk ⟨f - markedLift R D p k, ?_, sub_mem hf hk0⟩, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, differential_markedLift_reduced R p hD,
        hk', hg', sub_self]
    · refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun z => ?_))
      show f z.1 - markedLift R D p k z.1 = f z.1
      rw [markedLift_reduced_apply_val, sub_zero]

/-- If the Khovanov bracket of a planar diagram has homology only in the bidegrees `(a, b + 1)` and
`(a, b - 1)`, its reduced complex has homology only in the bidegree `(a, b)`, where it is the
Khovanov group in the bidegree `(a, b + 1)`. -/
theorem reducedBracketHomology_of_concentrated (hD : D.IsPlanar) {a b : ℤ}
    (h : ∀ i j, ¬(i = a ∧ (j = b + 1 ∨ j = b - 1)) → Subsingleton (bracketHomology R D i j)) :
    (∀ i j, ¬(i = a ∧ j = b) → Subsingleton (reducedBracketHomology R D p i j)) ∧
      Nonempty (bracketHomology R D a (b + 1) ≃ₗ[R] reducedBracketHomology R D p a b) := by
  have hdiag := (bracketHomology_twoDiagonals_iff R p hD (b - 2 * a)).1
    fun i j h₁ h₂ => h i j fun hh => by rcases hh with ⟨rfl, rfl | rfl⟩ <;> omega
  have hlow : ∀ (n : ℕ) (i j : ℤ), i < n → i < a →
      Subsingleton (reducedBracketHomology R D p i j) := by
    intro n
    induction n with
    | zero =>
      intro i j hi _
      rw [subsingleton_reducedBracketHomology_iff, reducedPiece_eq_bot_of_neg R p j (by omega)]
      exact fun x hx _ => ⟨0, zero_mem _, by rw [map_zero, (Submodule.mem_bot R).1 hx]⟩
    | succ n ih =>
      intro i j hi hia
      exact subsingleton_reducedBracketHomology_of_below R p hD (h _ _ fun hh => by omega)
        (ih (i - 1) (j - 2) (by push_cast at hi; omega) (by omega))
  have hhigh : ∀ (n : ℕ) (i j : ℤ), (D.numCrossings : ℤ) < i + n → a < i →
      Subsingleton (reducedBracketHomology R D p i j) := by
    intro n
    induction n with
    | zero =>
      intro i j hi _
      rw [subsingleton_reducedBracketHomology_iff, reducedPiece_eq_bot_of_gt R p j (by omega)]
      exact fun x hx _ => ⟨0, zero_mem _, by rw [map_zero, (Submodule.mem_bot R).1 hx]⟩
    | succ n ih =>
      intro i j hi hia
      exact subsingleton_reducedBracketHomology_of_above R p hD (h _ _ fun hh => by omega)
        (ih (i + 1) (j + 2) (by push_cast at hi; omega) (by omega))
  have hzero : ∀ i j, ¬(i = a ∧ j = b) → Subsingleton (reducedBracketHomology R D p i j) := by
    intro i j hij
    by_cases hd : j - 2 * i = b - 2 * a
    · rcases lt_trichotomy i a with hlt | heq | hgt
      · exact hlow (i.toNat + 1) i j (by omega) hlt
      · exact absurd ⟨heq, by omega⟩ hij
      · exact hhigh ((D.numCrossings : ℤ) - i + 1).toNat i j (by omega) hgt
    · exact hdiag i j hd
  exact ⟨hzero, nonempty_reducedBracketHomology_linearEquiv R p hD a b
    (hzero _ _ fun hh => by omega) (hzero _ _ fun hh => by omega)⟩

/-- **Reduced homology on a single bidegree.**  If the Khovanov homology of an oriented planar
diagram lives only in the bidegrees `(0, 1)` and `(0, -1)`, its reduced homology lives only in
the bidegree `(0, 0)`, where it is the Khovanov group in the bidegree `(0, 1)`. -/
theorem nonempty_reducedHomology_linearEquiv_homology (hD : D.IsPlanar) (o : D.Orientation)
    (h : ∀ i j, ¬(i = 0 ∧ (j = 1 ∨ j = -1)) → Subsingleton (homology R D o i j)) :
    (∀ i j, ¬(i = 0 ∧ j = 0) → Subsingleton (reducedHomology R D o p i j)) ∧
      Nonempty (homology R D o 0 1 ≃ₗ[R] reducedHomology R D o p 0 0) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ,
      n = (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      m = (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card := ⟨_, rfl⟩
  obtain ⟨h₁, ⟨e⟩⟩ := reducedBracketHomology_of_concentrated R p hD (a := n) (b := -m + 2 * n)
    fun i j hij => by
      have : Subsingleton (bracketHomology R D (i - n + n) (j + m - 2 * n - m + 2 * n)) := by
        rw [hn, hm]
        exact h _ _ fun hh => hij (by omega)
      rwa [sub_add_cancel, show j + m - 2 * n - m + 2 * n = j by ring] at this
  have key : (∀ i j, ¬(i = 0 ∧ j = 0) →
        Subsingleton (reducedBracketHomology R D p (i + n) (j - m + 2 * n))) ∧
      Nonempty (bracketHomology R D (0 + n) (1 - m + 2 * n) ≃ₗ[R]
        reducedBracketHomology R D p (0 + n) (0 - m + 2 * n)) := by
    refine ⟨fun i j hij => h₁ _ _ fun hh => hij (by omega), ?_⟩
    rw [show (0 : ℤ) + n = n by ring, show 1 - m + 2 * n = -m + 2 * n + 1 by ring,
      show 0 - m + 2 * n = -m + 2 * n by ring]
    exact ⟨e⟩
  rw [hn, hm] at key
  exact key

/-- A direct sum with a single summand that may be nonzero is that summand. -/
theorem nonempty_directSum_addEquiv_of_subsingleton {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] (k : ι) (h : ∀ i, i ≠ k → Subsingleton (M i)) :
    Nonempty (DirectSum ι M ≃+ M k) := by
  refine ⟨(AddEquiv.ofBijective (DirectSum.of M k) ⟨DirectSum.of_injective k, fun x =>
    ⟨x k, DFinsupp.ext fun i => ?_⟩⟩).symm⟩
  by_cases hi : i = k
  · subst hi
    exact DirectSum.of_eq_same i (x i)
  · have := h i hi
    exact Subsingleton.elim _ _

/-- **The reduced Khovanov homology of the unknot.**  For every diagram of a knot isotopic to
the standard unknot and every marked arc, the reduced Khovanov homology, summed over all
bidegrees, is the ring of coefficients. -/
theorem nonempty_directSum_reducedHomology_addEquiv_of_isotopic_unknot
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.unknot.toSphere) {o : D.Orientation} (hdia : D.IsDiagramOfSphere o K) :
    Nonempty ((DirectSum (ℤ × ℤ) fun ij => reducedHomology R D o p ij.1 ij.2) ≃+ R) := by
  obtain ⟨U, hU, hc⟩ := Knot.exists_isDiagramOf_unknot_crossingNumber_eq_zero
  obtain ⟨P, q, hP, hl⟩ := PD.exists_numCrossings_eq_zero 1
  have hPU : P.IsDiagramOfSphere q Knot.unknot.toSphere :=
    PD.IsDiagramOf.toSphere ⟨U, PD.presents_of_numCrossings_eq_zero P q U hP hl
      (U.crossingNumber_eq_zero_iff.1 hc), hU⟩
  have hchain := hdia.planarChain_of_isotopic hK hPU
  have hE : ∀ i j, Nonempty (homology R D o i j ≃ₗ[R] homology R P q i j) := fun i j =>
    nonempty_homologyEquiv_of_planarChain R hchain i j
  obtain ⟨h₁, ⟨e⟩⟩ := nonempty_reducedHomology_linearEquiv_homology R p D.isPlanar o fun i j hij =>
    have := (homology_of_crossingless_loop R hP hl q i j).1 hij
    (hE i j).some.toEquiv.subsingleton
  obtain ⟨e'⟩ := (homology_of_crossingless_loop R hP hl q 0 1).2 ⟨rfl, Or.inl rfl⟩
  obtain ⟨s⟩ := nonempty_directSum_addEquiv_of_subsingleton
    (M := fun ij : ℤ × ℤ => reducedHomology R D o p ij.1 ij.2) (0, 0)
    fun ij hij => h₁ _ _ fun hh => hij (Prod.ext hh.1 hh.2)
  exact ⟨s.trans ((e.symm.trans ((hE 0 1).some.trans e')).toAddEquiv)⟩

end KhovanovB
