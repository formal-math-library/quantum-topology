/-
Orbits of critical connections which two automorphisms keep.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Squares

/-!
# Orbits which two automorphisms keep

The squares of the automorphisms of a bundle of quaternion algebras are gauge transformations.  So
the automorphisms which commute with the term of a slice act as commuting involutions on the orbits
of critical connections under a group of symmetries.  The number of orbits has the parity of the
number of those which two of them keep.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsSymmetryGroup.conj_mem`: groups of symmetries are normal.
* `FurtherProofs.Orbifold.SliceDatum.IsSymmetryGroup.natCard_orbit_modEq`: **the parity of the
  number of orbits**.
-/

open scoped Quaternion
open Function

noncomputable section

namespace FurtherProofs.Orbifold

section Group

/-- A map which is its own inverse keeps as many points as there are, modulo two. -/
theorem natCard_modEq_fixedPoints {X : Type*} [Finite X] {f : X → X} (hf : Involutive f) :
    Nat.card X ≡ Nat.card (fixedPoints f) [MOD 2] := by
  classical
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Equiv.Perm.card_fixedPoints_modEq (f := (f : Function.End X)) (p := 2) (n := 1)
    (funext fun x => hf x)

/-- **Two commuting involutions** keep as many points as there are, modulo two. -/
theorem natCard_modEq_of_involutive {X : Type*} [Finite X] {f g : X → X} (hf : Involutive f)
    (hg : Involutive g) (hfg : ∀ x, f (g x) = g (f x)) :
    Nat.card X ≡ Nat.card {x // f x = x ∧ g x = x} [MOD 2] := by
  let g' (x : fixedPoints f) : fixedPoints f := ⟨g x, (hfg x).trans (congrArg g x.2)⟩
  refine (natCard_modEq_fixedPoints hf).trans ((natCard_modEq_fixedPoints (f := g') fun x =>
    Subtype.ext (hg x)).trans (congrArg (· % 2) (Nat.card_congr ?_)))
  exact {
    toFun := fun x => ⟨x.1, x.1.2, congrArg Subtype.val x.2⟩
    invFun := fun x => ⟨⟨x, x.2.1⟩, Subtype.ext x.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Let `r` give the orbits of the group `Q` of permutations, and let it contain the squares of the
permutations in the group `P`.  The number of orbits has the parity of the number of those which two
elements of `P` keep. -/
private theorem natCard_modEq_of_mul_self_mem {X O : Type*} [Finite O]
    {P Q : Subgroup (Equiv.Perm X)} (hQP : Q ≤ P) (hP : ∀ p ∈ P, p * p ∈ Q) {r : X → O}
    (hr : Surjective r) (hrQ : ∀ x y, r x = r y ↔ ∃ q ∈ Q, q x = y) {p p' : Equiv.Perm X}
    (hp : p ∈ P) (hp' : p' ∈ P) :
    Nat.card O ≡ Nat.card {s // ∃ x, r x = s ∧ r (p x) = s ∧ r (p' x) = s} [MOD 2] := by
  have h1 {q} (hq : q ∈ P) : ∃ f : O → O, ∀ x, f (r x) = r (q x) := by
    refine ⟨fun s => r (q (surjInv hr s)), fun x => (hrQ _ _).2 ?_⟩
    obtain ⟨u, hu, h1⟩ := (hrQ _ _).1 (surjInv_eq hr (r x))
    refine ⟨q * u * q⁻¹, ?_, by simp [h1]⟩
    have h2 := mul_mem (mul_mem (hP _ (mul_mem hq (hQP hu))) (inv_mem hu)) (hP _ (inv_mem hq))
    convert h2 using 1
    group
  obtain ⟨f, hf⟩ := h1 hp
  obtain ⟨g, hg⟩ := h1 hp'
  have h2 {q} (hq : q ∈ Q) (x) : r (q x) = r x := ((hrQ _ _).2 ⟨q, hq, rfl⟩).symm
  refine (natCard_modEq_of_involutive (f := f) (g := g) (fun s => ?_) (fun s => ?_)
    fun s => ?_).trans (congrArg (· % 2) (Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)))
  · obtain ⟨x, rfl⟩ := hr s
    rw [hf, hf]
    exact h2 (hP p hp) x
  · obtain ⟨x, rfl⟩ := hr s
    rw [hg, hg]
    exact h2 (hP p' hp') x
  · obtain ⟨x, rfl⟩ := hr s
    rw [hg, hf, hf, hg]
    have h3 := mul_mem (mul_mem (hP _ (mul_mem hp hp'))
      (hP _ (mul_mem (mul_mem (inv_mem hp') (inv_mem hp)) hp'))) (hP _ (inv_mem hp'))
    refine Eq.trans (congrArg r ?_) (h2 h3 (p' (p x)))
    simp
  · refine ⟨fun h => ?_, fun ⟨x, hx, h⟩ => ?_⟩
    · obtain ⟨x, rfl⟩ := hr s
      exact ⟨x, rfl, hf x ▸ h.1, hg x ▸ h.2⟩
    · rwa [← hx, hf, hg, hx]

end Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

namespace SliceDatum

variable {N : SliceDatum J} {G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {a b : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c d : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Groups of symmetries are normal.** -/
theorem IsSymmetryGroup.conj_mem (hG : N.IsSymmetryGroup G) (ha : a ∈ N.bundle.automorphisms)
    (hb : b ∈ G) : a * b * a⁻¹ ∈ G := by
  have h1 {u} (hu : u ∈ N.bundle.automorphisms) : u * u ∈ G :=
    hG.innerAutomorphisms_le (N.bundle.mul_self_mem_innerAutomorphisms hu)
  have h2 := mul_mem (mul_mem (h1 (mul_mem ha (hG.le_automorphisms hb))) (inv_mem hb))
    (h1 (inv_mem ha))
  convert h2 using 1
  group

/-- An automorphism carries the class of a connection into its orbit if one which differs from it by
an element of the group keeps the connection. -/
private theorem orbit_eq_iff_exists (hG : N.IsSymmetryGroup G) (h : N.bundle.IsTurn N.bundle a c)
    {x : N.CriticalClass} {B : {B // N.term.IsCritical B}} (hx : Carries h ⟦B⟧ x) :
    orbit G x = orbit G ⟦B⟧ ↔ ∃ u, a⁻¹ * u ∈ G ∧ ∃ e, ∃ h' : N.bundle.IsTurn N.bundle u e,
      h'.carry B.1 = B.1 := by
  obtain ⟨C, rfl, hC⟩ := hx.exists_eq rfl
  refine ⟨fun h1 => ?_, fun ⟨u, hu, e, h', hB⟩ => ?_⟩
  · obtain ⟨p, ⟨u, hu, e, h2, hp⟩, h3⟩ := hG.orbit_eq_iff.1 h1
    obtain ⟨D, hD, h4⟩ := (hp ⟦C⟧).exists_eq rfl
    obtain ⟨v, hv, h5⟩ : N.bundle.IsGaugeEquivalent D.1 B.1 := Quotient.exact (hD.trans h3)
    obtain ⟨w, hw, hwv⟩ := N.bundle.exists_mem_innerAutomorphisms hv
    obtain ⟨e', h6⟩ := N.bundle.exists_isTurn (N.bundle.innerAutomorphisms_le hw)
    obtain ⟨e₁, h7, h8⟩ := h.exists_mul h2
    obtain ⟨e₂, h9, h10⟩ := h7.exists_mul h6
    refine ⟨_, ?_, e₂, h9, ?_⟩
    · rw [mul_assoc, inv_mul_cancel_left]
      exact mul_mem hu (hG.innerAutomorphisms_le hw)
    · rw [h10, h8, hC, h4, ← h5]
      refine (h6.gaugeTransform_eq_carry hv (fun x q => ?_) D.2.1).symm
      have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hv x
      rw [LinearIsometryEquiv.symm_apply_eq, hwv]
      simp [mul_assoc, h0]
  · obtain ⟨v, rfl⟩ : ∃ v, u = a * v := ⟨_, (mul_inv_cancel_left a u).symm⟩
    rw [inv_mul_cancel_left] at hu
    obtain ⟨e', h1⟩ := N.bundle.exists_isTurn (hG.le_automorphisms hu)
    obtain ⟨e₁, h2, h3⟩ := h.exists_mul h1
    exact Quot.sound ⟨v, hu, e', h1, C, B, rfl, rfl,
      by rw [← hC, ← h3, h2.carry_eq h' B.2.1, hB]⟩

/-- **The parity of the number of orbits.**  Two automorphisms commute with the term of a slice.
The number of orbits of critical connections has the parity of the number of those which contain a
connection that automorphisms keep which differ from the two by elements of the group. -/
theorem IsSymmetryGroup.natCard_orbit_modEq (hG : N.IsSymmetryGroup G) [Finite N.CriticalClass]
    (h : N.bundle.IsTurn N.bundle a c) (hk : h.Keeps N.term.toFun)
    (h' : N.bundle.IsTurn N.bundle b d) (hk' : h'.Keeps N.term.toFun) :
    Nat.card (N.Orbit G) ≡ Nat.card {s : N.Orbit G // ∃ B : {B // N.term.IsCritical B},
      orbit G ⟦B⟧ = s ∧ (∃ u, a⁻¹ * u ∈ G ∧ ∃ e, ∃ h : N.bundle.IsTurn N.bundle u e,
        h.carry B.1 = B.1) ∧ ∃ u, b⁻¹ * u ∈ G ∧ ∃ e, ∃ h : N.bundle.IsTurn N.bundle u e,
          h.carry B.1 = B.1} [MOD 2] := by
  obtain ⟨p, hp⟩ := exists_perm hk
  obtain ⟨p', hp'⟩ := exists_perm hk'
  have : Finite (N.Orbit G) := Quot.finite _
  refine (natCard_modEq_of_mul_self_mem (P := N.permutations N.bundle.automorphisms)
    (Q := N.permutations G) (fun p ⟨u, hu, h⟩ => ⟨u, hG.le_automorphisms hu, h⟩)
    (fun p ⟨u, hu, c, h, hp⟩ => ?_) Quot.exists_rep (fun _ _ => hG.orbit_eq_iff)
    ⟨a, ⟨_, h.isBundleMap⟩, c, h, hp⟩ ⟨b, ⟨_, h'.isBundleMap⟩, d, h', hp'⟩).trans
      (congrArg (· % 2) (Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)))
  · obtain ⟨e, h1, h2⟩ := h.exists_mul h
    refine ⟨u * u, hG.innerAutomorphisms_le (N.bundle.mul_self_mem_innerAutomorphisms hu), e, h1,
      fun x => ?_⟩
    obtain ⟨A, B, hA, hB, h3⟩ := hp x
    obtain ⟨C, hC, h4⟩ := (hp (p x)).exists_eq hB
    exact ⟨A, C, hA, hC, by rw [h2, h3, h4]⟩
  · refine Quotient.exists.trans (exists_congr fun B => and_congr_right fun hB => ?_)
    subst hB
    exact and_congr (orbit_eq_iff_exists hG h (hp _)) (orbit_eq_iff_exists hG h' (hp' _))

end SliceDatum

end FurtherProofs.Orbifold
