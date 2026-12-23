/-
The Gauss linking integral of two components of a link in Euclidean 3-space: isotopy invariance,
behaviour under the operations on links, values on the standard links.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.GaussLinking

/-!
# The Gauss linking integral of two components of a link in `ℝ³`

For a link `L` in `ℝ³ = EuclideanSpace ℝ (Fin 3)` and two of its components `i`, `j`, the real
number `Knot.linkingIntegral (L i) (L j)` is the Gauss linking integral of the two parametrized
circles (`4π` times their linking number when `i ≠ j`).  This file transports the facts on plain
curves to links:

* `Knot.Link.IsotopicB.linkingIntegral_eq`: for `i ≠ j` the integral is an isotopy invariant;
* `Knot.Link.exists_int_linkingIntegral`: for `i ≠ j` the integral is an integer multiple of `4π`;
* `Knot.Link.linkingIntegral_symm`, `Knot.Link.linkingIntegral_reindex`,
  `Knot.Link.linkingIntegral_sublink`, `Knot.Link.linkingIntegral_reorient`,
  `Knot.Link.linkingIntegral_reverse`, `Knot.Link.linkingIntegral_mirror`: exchange of the two
  components, relabelling, sublinks, reversal of components, mirror image;
* `Knot.Link.Equivalent.exists_perm_linkingIntegral_eq`,
  `Knot.Link.UnorientedEquivalent.exists_perm_abs_linkingIntegral_eq`: what equivalence of oriented
  and of unoriented links preserves;
* `Knot.linkingIntegral_hopfLink`, `Knot.linkingIntegral_unlink`: the values `-4π` on the Hopf
  link and `0` on the trivial links, and with them `Knot.not_isotopic_hopfLink_unlink`,
  `Knot.not_unorientedEquivalent_hopfLink_unlink`, `Knot.not_equivalent_hopfLink_mirror` and
  `Knot.not_equivalent_reorient_hopfLink`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Link

variable {n : ℕ}

/-! ### Isotopy invariance -/

/-- The Gauss linking integral of two distinct components of a link in `ℝ³` is an isotopy
invariant. -/
theorem IsotopicB.linkingIntegral_eq
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') {i j : Fin n} (hij : i ≠ j) :
    linkingIntegral (L i) (L j) = linkingIntegral (L' i) (L' j) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact linkingIntegral_eq_of_contMDiff_family (F := fun u i t => F u i t) hF
    (fun u i => (F u).periodic i) (fun u i j s t h => ((F u).injective h).1) hij 0 1

/-! ### Integrality -/

/-- The Gauss linking integral of two distinct components of a link in `ℝ³` is an integer
multiple of `4π`. -/
theorem exists_int_linkingIntegral
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    (hij : i ≠ j) : ∃ k : ℤ, linkingIntegral (L i) (L j) = 4 * Real.pi * k :=
  Knot.exists_int_linkingIntegral ((L.contDiff i).of_le ENat.LEInfty.out)
    ((L.contDiff j).of_le ENat.LEInfty.out) (L.periodic i) (L.periodic j)
    fun _ _ h => hij (L.injective h).1

/-! ### Exchange of the components, relabelling, sublinks -/

/-- The Gauss linking integral of two distinct components of a link in `ℝ³` does not depend on
their order. -/
theorem linkingIntegral_symm
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    (hij : i ≠ j) : linkingIntegral (L i) (L j) = linkingIntegral (L j) (L i) :=
  Knot.linkingIntegral_symm ((L.contDiff i).of_le ENat.LEInfty.out)
    ((L.contDiff j).of_le ENat.LEInfty.out) fun _ _ h => hij (L.injective h).1

/-- The Gauss linking integrals of a sublink are those of the chosen components. -/
theorem linkingIntegral_sublink {m : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (f : Fin m ↪ Fin n)
    (i j : Fin m) :
    linkingIntegral (L.sublink f i) (L.sublink f j) = linkingIntegral (L (f i)) (L (f j)) := rfl

/-- The Gauss linking integrals of a relabelled link are those of the link, read through the
relabelling. -/
theorem linkingIntegral_reindex
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    linkingIntegral (L.reindex σ i) (L.reindex σ j) = linkingIntegral (L (σ i)) (L (σ j)) := rfl

/-! ### Reversal of components -/

/-- Reversing the orientation of some components of a link in `ℝ³` multiplies the Gauss linking
integral of two components by `-1` for each of the two that is reversed. -/
theorem linkingIntegral_reorient
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (ε : Fin n → Bool)
    (i j : Fin n) :
    linkingIntegral (L.reorient ε i) (L.reorient ε j) =
      (bif ε i then -1 else 1) * (bif ε j then -1 else 1) * linkingIntegral (L i) (L j) :=
  linkingIntegral_comp_cond (L.periodic i) (L.periodic j) (ε i) (ε j)

/-- Reversing the orientation of some components of a link in `ℝ³` does not change the absolute
value of the Gauss linking integral of two components. -/
theorem abs_linkingIntegral_reorient
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (ε : Fin n → Bool)
    (i j : Fin n) :
    |linkingIntegral (L.reorient ε i) (L.reorient ε j)| = |linkingIntegral (L i) (L j)| :=
  abs_linkingIntegral_comp_cond (L.periodic i) (L.periodic j) (ε i) (ε j)

/-- Reversing the orientation of exactly one of two components of a link in `ℝ³` changes the
sign of their Gauss linking integral. -/
theorem linkingIntegral_reorient_of_ne
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {ε : Fin n → Bool}
    {i j : Fin n} (h : ε i ≠ ε j) :
    linkingIntegral (L.reorient ε i) (L.reorient ε j) = -linkingIntegral (L i) (L j) := by
  rw [linkingIntegral_reorient]
  cases hi : ε i <;> cases hj : ε j <;> simp_all

/-- Reversing the orientation of all components of a link in `ℝ³` does not change its Gauss
linking integrals. -/
theorem linkingIntegral_reverse
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) :
    linkingIntegral (L.reverse i) (L.reverse j) = linkingIntegral (L i) (L j) := by
  have h := L.linkingIntegral_reorient (fun _ => true) i j
  simp only [cond_true, mul_neg, mul_one, neg_neg, one_mul] at h
  exact h

/-! ### Mirror image -/

/-- The Gauss linking integrals of the mirror image of a link in `ℝ³` are the opposites of those
of the link. -/
theorem linkingIntegral_mirror
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) :
    linkingIntegral (L.mirror i) (L.mirror j) = -linkingIntegral (L i) (L j) :=
  Knot.linkingIntegral_mirror (L i) (L j)

/-! ### Equivalence of oriented and of unoriented links -/

/-- Links of `ℝ³` that are equivalent as oriented links have the same Gauss linking integrals,
up to the relabelling of the components. -/
theorem Equivalent.exists_perm_linkingIntegral_eq
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.Equivalent L') :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, i ≠ j →
      linkingIntegral (L (σ i)) (L (σ j)) = linkingIntegral (L' i) (L' j) := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, fun i j hij => hσ.linkingIntegral_eq hij⟩

/-- Links of `ℝ³` that are equivalent as unoriented links have the same Gauss linking integrals
up to sign and up to the relabelling of the components. -/
theorem UnorientedEquivalent.exists_perm_abs_linkingIntegral_eq
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.UnorientedEquivalent L') :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, i ≠ j →
      |linkingIntegral (L (σ i)) (L (σ j))| = |linkingIntegral (L' i) (L' j)| := by
  obtain ⟨σ, ε, hσ⟩ := h
  refine ⟨σ, fun i j hij => ?_⟩
  rw [← hσ.linkingIntegral_eq hij, abs_linkingIntegral_reorient, linkingIntegral_reindex]

/-- Two distinct elements of `Fin 2` are `0, 1` or `1, 0`. -/
theorem eq_zero_one_or_eq_one_zero_of_ne :
    ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  decide

/-- For links of `ℝ³` with two components that are equivalent as oriented links, the Gauss
linking integral of the two components is the same. -/
theorem Equivalent.linkingIntegral_zero_one_eq
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : L.Equivalent L') : linkingIntegral (L 0) (L 1) = linkingIntegral (L' 0) (L' 1) := by
  obtain ⟨σ, hσ⟩ := h.exists_perm_linkingIntegral_eq
  have h01 := hσ 0 1 (by decide)
  have hne : σ 0 ≠ σ 1 := fun e => absurd (σ.injective e) (by decide)
  rcases eq_zero_one_or_eq_one_zero_of_ne _ _ hne with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1] at h01
    exact h01
  · rw [h0, h1] at h01
    rw [← h01]
    exact L.linkingIntegral_symm (by decide)

/-- For links of `ℝ³` with two components that are equivalent as unoriented links, the Gauss
linking integral of the two components is the same up to sign. -/
theorem UnorientedEquivalent.abs_linkingIntegral_zero_one_eq
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : L.UnorientedEquivalent L') :
    |linkingIntegral (L 0) (L 1)| = |linkingIntegral (L' 0) (L' 1)| := by
  obtain ⟨σ, hσ⟩ := h.exists_perm_abs_linkingIntegral_eq
  have h01 := hσ 0 1 (by decide)
  have hne : σ 0 ≠ σ 1 := fun e => absurd (σ.injective e) (by decide)
  rcases eq_zero_one_or_eq_one_zero_of_ne _ _ hne with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1] at h01
    exact h01
  · rw [h0, h1] at h01
    rw [← h01, L.linkingIntegral_symm (by decide : (0 : Fin 2) ≠ 1)]

end Link

/-! ### Values on the standard links -/

/-- The Gauss linking integral of two different components of the Hopf link is `-4π`. -/
theorem linkingIntegral_hopfLink {i j : Fin 2} (hij : i ≠ j) :
    linkingIntegral (hopfLink i) (hopfLink j) = -(4 * Real.pi) :=
  linkingIntegral_hopfCurve hij

/-- The Gauss linking integral of two different components of the Hopf link is negative. -/
theorem linkingIntegral_hopfLink_neg {i j : Fin 2} (hij : i ≠ j) :
    linkingIntegral (hopfLink i) (hopfLink j) < 0 :=
  linkingIntegral_hopfCurve_neg hij

/-- All Gauss linking integrals of the trivial link vanish. -/
theorem linkingIntegral_unlink (n : ℕ) (i j : Fin n) :
    linkingIntegral (unlink n i) (unlink n j) = 0 :=
  linkingIntegral_unlinkCurve i j

/-- The Gauss linking integrals of distinct components of a link of `ℝ³` isotopic to a trivial
link vanish. -/
theorem Link.IsotopicB.linkingIntegral_eq_zero {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB (unlink n)) {i j : Fin n} (hij : i ≠ j) :
    linkingIntegral (L i) (L j) = 0 := by
  rw [h.linkingIntegral_eq hij, linkingIntegral_unlink]

/-- The Hopf link is not trivial: it is not isotopic to the trivial link with two components. -/
theorem not_isotopic_hopfLink_unlink : ¬ hopfLink.IsotopicB (unlink 2) := fun h =>
  (linkingIntegral_hopfLink_neg (by decide)).ne
    (h.linkingIntegral_eq_zero (i := 0) (j := 1) (by decide))

/-- The Hopf link is not equivalent, as an oriented link, to the trivial link. -/
theorem not_equivalent_hopfLink_unlink : ¬ hopfLink.Equivalent (unlink 2) := fun h => by
  have h1 := h.linkingIntegral_zero_one_eq
  rw [linkingIntegral_unlink] at h1
  exact (linkingIntegral_hopfLink_neg (by decide)).ne h1

/-- The Hopf link is not equivalent, even as an unoriented link, to the trivial link. -/
theorem not_unorientedEquivalent_hopfLink_unlink :
    ¬ hopfLink.UnorientedEquivalent (unlink 2) := fun h => by
  have h1 := h.abs_linkingIntegral_zero_one_eq
  rw [linkingIntegral_unlink, abs_zero, abs_eq_zero] at h1
  exact (linkingIntegral_hopfLink_neg (by decide)).ne h1

/-- The Hopf link is not equivalent, as an oriented link, to its mirror image. -/
theorem not_equivalent_hopfLink_mirror : ¬ hopfLink.Equivalent hopfLink.mirror := fun h => by
  have h1 := h.linkingIntegral_zero_one_eq
  rw [Link.linkingIntegral_mirror] at h1
  have h2 := linkingIntegral_hopfLink_neg (i := 0) (j := 1) (by decide)
  linarith

/-- Reversing one component of the Hopf link gives a link that is not equivalent to it as an
oriented link, although the two are equivalent as unoriented links. -/
theorem not_equivalent_reorient_hopfLink :
    ¬ (hopfLink.reorient ![true, false]).Equivalent hopfLink := fun h => by
  have h1 := h.linkingIntegral_zero_one_eq
  rw [Link.linkingIntegral_reorient_of_ne _ (by decide)] at h1
  have h2 := linkingIntegral_hopfLink_neg (i := 0) (j := 1) (by decide)
  linarith

end Knot

end
