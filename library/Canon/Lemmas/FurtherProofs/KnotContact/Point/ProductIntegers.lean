/-
The integers in the products of a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.BlockSteps

/-!
# The integers in the products

Where the products of a thin knot are short chords up to integers, these integers are signs as soon
as there are enough maps to fields.  An integer that is not zero in fields of all characteristics is
a sign.  For one strand there are two integers, those of `1` and of the meridian.  If they differ,
some product is not zero where the meridian is `-1`; then the chords from the point come back to
themselves along the knot, up to signs, so that the class of the way along the knot is a sign.

## Main results

* `KnotContact.Thin.IsAxisTriple.cast_ne_zero`: the integers in a field.
* `KnotContact.Thin.IsAxisTriple.exists_value_eq`: the way along the knot.
* `KnotContact.Thin.IsAxisTriple.isUnit_numbers`: the integers are signs.
-/

open Braid NgDGA Multiplicative

noncomputable section

namespace KnotContact.Thin

variable {n M q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n (M * q) A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n (M * q)} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}
  {F : Type} [Field F] {φ : ChordAlgebra A₀ →+* F}

/-- The two strands of a letter after it. -/
private theorem pairMap_outward (g : Fin (n - 1) × Bool) :
    pairMap (BraidGroup.adjSwap n g.1) (outward g) = inward g := by
  obtain ⟨a, _ | _⟩ := g
  exacts [Subtype.ext (Prod.ext (Equiv.swap_apply_right _ _) (Equiv.swap_apply_left _ _)),
    Subtype.ext (Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _))]

/-- The ends of the blocks. -/
private theorem dvd_val (k : ℕ) : q ∣ ((k * q : ℕ) : ZMod (2 * (M * q))).val := by
  rw [ZMod.val_natCast, ← mul_assoc, Nat.mul_mod_mul_right]
  exact dvd_mul_left _ _

private theorem pairMap_slot (hq : 0 < q) {j : ℕ} {g : Fin (n - 1) × Bool}
    (hg : β.getD j none = some g) :
    pairMap (β.slot ((j * q + q) / q)) (pairMap (β.slot j).symm (outward g)) = inward g := by
  rw [← pairMap_outward, ← Nat.succ_mul, Nat.mul_div_cancel _ hq]
  refine Subtype.ext (Prod.ext ?_ ?_)
  all_goals
    exact (β.slot_succ _ _).trans (by
      rw [hg]
      exact congrArg (BraidGroup.adjSwap n g.1) (Equiv.apply_symm_apply (β.slot j) _))

/-- Where the meridian is `-1`, its powers are signs. -/
private theorem exists_units_eq (hμ : φ (classElement (ofAdd (0, 1))) = -1) (d : ℤ) :
    ∃ σ : ℤˣ, φ (classElement (ofAdd (0, d))) = (σ : ℤ) := by
  have h1 (d : ℤ) : φ (classElement (ofAdd (0, d + 1))) = -φ (classElement (ofAdd (0, d))) := by
    rw [← mul_neg_one, ← hμ, ← map_classElement_mul]
    rfl
  induction d with
  | zero => exact ⟨1, map_classElement_one.trans (by simp)⟩
  | succ d ih =>
    obtain ⟨σ, hσ⟩ := ih
    exact ⟨-σ, by rw [h1, hσ]; simp⟩
  | pred d ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨-σ, ?_⟩
    have h2 := h1 (-d - 1)
    rw [sub_add_cancel, hσ] at h2
    simp [h2]

section Multiples

variable (h : IsAxisTriple N C β q T) {x y : ZMod (2 * (M * q)) → Fin n → ℤ}
  {z : ZMod (2 * (M * q)) → OffDiag (Fin n) → ℤ} (hT : T.HasShortMultiples N q x y z)
  (hφ : T.IsPoint φ) (hne : ∃ b c, φ (T.product b c) ≠ 0) (hβ : Blocks.IsClosed M β) (hM : 0 < M)
  (hq : 0 < q) {i₀ : Fin n} (hout : ∀ j g, β.getD j none = some g → outer g = β.slot j i₀)
include h hT hφ hne hβ hM hq hout

/-- **The numbers of the products are not zero in a field** where some product is not. -/
theorem IsAxisTriple.cast_ne_zero
    (hμ : ∀ a b : ℤ, (a : F) + b * φ (classElement (ofAdd (0, 1))) = 0 → (a : F) = 0 ∧ (b : F) = 0)
    (hlet : ∃ j g, β.getD j none = some g) {s : ZMod (2 * (M * q))} (hs : q ∣ s.val) :
    (∀ i, (x s i : F) ≠ 0 ∧ (y s i : F) ≠ 0) ∧ ∀ p, (z s p : F) ≠ 0 := by
  have hz {s : ZMod (2 * (M * q))} (hs : q ∣ s.val) :=
    h.short_ne_zero hT hφ hne hβ hM hq hout hs
  have hshort {s : ZMod (2 * (M * q))} (hs : q ∣ s.val) := hT.map_short (φ := φ) hs
  suffices h0 : ∃ s i, q ∣ s.val ∧ (x s i : F) ≠ 0 ∧ (y s i : F) ≠ 0 by
    obtain ⟨t, k, ht, h1, h2⟩ := h0
    obtain ⟨σ, h3, h4⟩ := h.exists_numbers_eq hT hβ hM hq hout ht k
    refine ⟨fun i => ?_, fun p => (hz hs p).1⟩
    obtain ⟨τ, h5, h6⟩ := h.exists_numbers_eq hT hβ hM hq hout hs i
    rw [h3, Int.cast_mul] at h1
    rw [h4, Int.cast_mul] at h2
    rw [h5, h6, Int.cast_mul, Int.cast_mul]
    exact ⟨mul_ne_zero (ne_zero_units τ) (right_ne_zero_of_mul h1),
      mul_ne_zero (ne_zero_units τ) (right_ne_zero_of_mul h2)⟩
  obtain ⟨j, g, hg⟩ := hlet
  have hj : j < M := by
    by_contra! hj
    rw [List.getD_eq_default _ _ (by rwa [hβ.length_eq])] at hg
    simp at hg
  obtain ⟨b, c, d, ν, h2, h3, h4⟩ := h.exists_steps hφ hq (by omega) hg le_rfl
  have hQ : way C φ j q (inner g) ≠ 0 := way_ne_zero j q _
  rw [pairMap_slot hq hg, ← Nat.succ_mul] at h2 h3 h4
  have hs₀ := dvd_val (M := M) (q := q) j
  have hs₁ := dvd_val (M := M) (q := q) j.succ
  generalize ((j * q : ℕ) : ZMod (2 * (M * q))) = s₀ at *
  generalize ((j.succ * q : ℕ) : ZMod (2 * (M * q))) = s₁ at *
  refine ⟨s₀, inner g, hs₀, ?_⟩
  obtain ⟨hz₀, hA⟩ := hz hs₀ (outward g)
  obtain ⟨hz₁, -⟩ := hz hs₁ (inward g)
  have h5 : (z s₀ (outward g) : F) * φ (wordElement (chordLetter (N.short (s₀, outward g)))) = _ :=
    (hshort hs₀ (outward g)).symm.trans ((evalProduct_left_right s₀ s₀ (outer g)
      (inner g)).symm.trans (h2 (N.right s₀ (inner g))))
  have h6 : _ = ((d : ℤ) : F) * (z s₁ (inward g) *
      φ (wordElement (chordLetter (N.short (s₁, inward g))))) :=
    (h4 (N.left s₁ (inner g))).trans (congrArg _ ((evalProduct_left_right s₁ s₁ _ _).trans
      (hshort hs₁ (inward g))))
  rw [evalProduct_left_right s₀ s₀, hT.map_self hs₀] at h5
  simp only [turned, h.down_eq _ _ hs₀, h.down_eq _ _ hs₁] at h3 h5
  have h9 : φ (classElement (ofAdd (0, -1))) * φ (classElement (ofAdd (0, 1))) = 1 := by
    rw [← map_classElement_mul, ← ofAdd_add]
    exact map_classElement_one
  have h10 : φ (classElement (ofAdd (0, 0))) = 1 := map_classElement_one
  have e1 : (outward g).1.1 = outer g := rfl
  have e2 : (outward g).1.2 = inner g := rfl
  have e3 : (inward g).1.1 = inner g := rfl
  have e4 : (inward g).1.2 = outer g := rfl
  simp only [e1, e2, e3, e4] at h3 h5
  generalize φ (wordElement (chordLetter (N.short (s₀, outward g)))) = A at *
  generalize φ (wordElement (chordLetter (N.short (s₁, inward g)))) = A₁ at *
  generalize evalProduct T.product φ (N.left s₁ (inner g)) (N.right s₀ (inner g)) = W at *
  generalize φ (classElement (ofAdd (0, 1))) = μ at *
  generalize way C φ j q (inner g) = Q at *
  generalize way C φ j q (outer g) = P at *
  have hc := cast_mul_self (F := F) c
  obtain h11 | h11 := lt_or_gt_of_ne (outer_ne_inner g)
  · rw [if_neg h11.not_gt, if_pos h11, neg_zero, h10] at h3
    rw [if_neg h11.not_gt, neg_zero, h10] at h5
    obtain ⟨h12, h13⟩ := hμ (z s₀ (outward g) - ν * x s₀ (inner g))
      (-(b * c * d * z s₁ (inward g)) - ν * y s₀ (inner g))
      (mul_left_cancel₀ (mul_ne_zero hA hQ) (by
        push_cast
        linear_combination Q * h5 + ((b : ℤ) : F) * P * h6 -
          ((b : ℤ) : F) * (d : ℤ) * (c : ℤ) * z s₁ (inward g) * μ * h3 -
          ((b : ℤ) : F) * (d : ℤ) * z s₁ (inward g) * P * A₁ *
            (φ (classElement (ofAdd (0, -1))) * μ * hc + h9)))
    push_cast at h12 h13
    constructor <;> intro h14
    · exact hz₀ (by linear_combination h12 + (ν : F) * h14)
    · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_units b) (ne_zero_units c))
        (ne_zero_units d)) hz₁ ?_
      linear_combination -h13 - (ν : F) * h14
  · rw [if_pos h11, if_neg h11.not_gt, neg_zero, h10] at h3
    rw [if_pos h11] at h5
    obtain ⟨h12, h13⟩ := hμ (-(b * c * d * z s₁ (inward g)) - ν * x s₀ (inner g))
      (z s₀ (outward g) - ν * y s₀ (inner g)) (mul_left_cancel₀ (mul_ne_zero hA hQ) (by
        push_cast
        linear_combination Q * μ * h5 + ((b : ℤ) : F) * P * μ * h6 -
          ((b : ℤ) : F) * (d : ℤ) * (c : ℤ) * z s₁ (inward g) * μ * h3 +
          (ν * A * Q * (x s₀ (inner g) + y s₀ (inner g) * μ) +
            (b : ℤ) * (c : ℤ) * (d : ℤ) * z s₁ (inward g) * A * Q) * h9 -
          ((b : ℤ) : F) * (d : ℤ) * z s₁ (inward g) * μ * P * A₁ * hc))
    push_cast at h12 h13
    constructor <;> intro h14
    · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_units b) (ne_zero_units c))
        (ne_zero_units d)) hz₁ ?_
      linear_combination -h12 - (ν : F) * h14
    · exact hz₀ (by linear_combination h13 + (ν : F) * h14)

variable (hz : ∀ s p, q ∣ s.val → IsUnit (z s p)) (hμ : φ (classElement (ofAdd (0, 1))) = -1)
include hz hμ

/-- Where the meridian is `-1`, the chords from the point to the strands at the ends of a block are
multiples of one another, as if there were no letter. -/
private theorem IsAxisTriple.exists_coefficient_eq {e : ZMod (2 * (M * q)) → Fin n → F}
    (he : ∀ s i y, evalProduct T.product φ (N.left s i) y =
      e s i * evalProduct T.product φ (N.left 0 i₀) y) {j : ℕ} (hj : j < 2 * M) (i : Fin n) :
    ∃ σ : ℤˣ, e (j * q : ℕ) i = (σ : ℤ) * way C φ j q i *
      e ((j + 1) * q : ℕ) (β.slot (j + 1) ((β.slot j).symm i)) := by
  have hprod (s : ZMod (2 * (M * q))) (hs : q ∣ s.val) (i k) :
      e s i * evalProduct T.product φ (N.left 0 i₀) (N.right s k) ≠ 0 := by
    rw [← he, evalProduct_left_right]
    exact h.product_ne_zero hT hφ hne hβ hM hq hout hs i k
  have hs₀ := dvd_val (M := M) (q := q) j
  have hs₁ := dvd_val (M := M) (q := q) (j + 1)
  by_cases hi : ∀ g, β.getD j none = some g → i ≠ outer g
  · obtain ⟨a, ha⟩ := h.exists_left_way hφ hj hi hq le_rfl
    have h1 := ha (N.right (j * q : ℕ) i)
    rw [← Nat.succ_mul, Nat.mul_div_cancel _ hq] at h1
    exact ⟨a, mul_right_cancel₀ (right_ne_zero_of_mul (hprod _ hs₀ i i)) (((he _ _ _).symm.trans
      h1).trans ((congrArg _ (he _ _ _)).trans (mul_assoc _ _ _).symm))⟩
  push Not at hi
  obtain ⟨g, hg, rfl⟩ := hi
  obtain ⟨-, c, d, -, -, h3, h4⟩ := h.exists_steps hφ hq hj hg le_rfl
  have hQ : way C φ j q (inner g) ≠ 0 := way_ne_zero j q _
  have hp := pairMap_slot hq hg
  rw [← Nat.succ_mul, Nat.mul_div_cancel _ hq] at hp
  rw [show β.slot (j + 1) ((β.slot j).symm (outer g)) = inner g from
    congrArg (fun p : OffDiag (Fin n) => p.1.1) hp]
  rw [← Nat.succ_mul, Nat.mul_div_cancel _ hq, hp] at h3 h4
  have h5 := (he _ _ _).symm.trans ((evalProduct_left_right _ _ _ _).trans
    (hT.map_short hs₀ (outward g)))
  have h6 := (h4 (N.left ((j + 1) * q : ℕ) (inner g))).trans
    (congrArg _ ((evalProduct_left_right _ _ _ _).trans
      (hT.map_short hs₁ (inward g))))
  rw [he] at h6
  have hG := right_ne_zero_of_mul (hprod _ hs₀ (outer g) (inner g))
  obtain ⟨z₀, hz₀⟩ := hz _ (outward g) hs₀
  obtain ⟨z₁, hz₁⟩ := hz _ (inward g) hs₁
  obtain ⟨τ₀, hτ₀⟩ := exists_units_eq hμ (-C.down (j * q : ℕ) (outward g))
  obtain ⟨τ₁, hτ₁⟩ := exists_units_eq hμ (-C.down ((j + 1) * q : ℕ) (inward g))
  rw [turned, turned, hτ₀, hτ₁] at h3
  rw [← hz₀] at h5
  rw [← hz₁] at h6
  refine ⟨d * z₁ * c * τ₁ * τ₀ * z₀, mul_right_cancel₀ hG (mul_right_cancel₀ hQ ?_)⟩
  have hsq (σ : ℤˣ) := cast_mul_self (F := F) σ
  simp only [Units.val_mul, Int.cast_mul]
  generalize φ (wordElement (chordLetter (N.short ((j * q : ℕ), outward g)))) = A at *
  generalize φ (wordElement (chordLetter (N.short (((j + 1) * q : ℕ), inward g)))) = A₁ at *
  generalize way C φ j q (inner g) = Q at *
  generalize way C φ j q (outer g) = P at *
  have h7 : e (j * q : ℕ) (outer g) *
      evalProduct T.product φ (N.left 0 i₀) (N.right (j * q : ℕ) (inner g)) = (z₀ : ℤ) * A := h5
  rw [h7]
  linear_combination -((d : ℤ) * (z₁ : ℤ) * (c : ℤ) * (τ₁ : ℤ) * (τ₀ : ℤ) * (z₀ : ℤ) : F) * P * h6 +
    ((τ₀ : ℤ) * (z₀ : ℤ) : F) * h3 - ((z₀ : ℤ) : F) * A * Q * hsq τ₀ -
    ((τ₀ : ℤ) * (z₀ : ℤ) * (c : ℤ) * (τ₁ : ℤ) : F) * P * A₁ * (((d : ℤ) : F) ^ 2 * hsq z₁ + hsq d)

/-- Where the meridian is `-1`, the class of the way along the knot is a sign. -/
theorem IsAxisTriple.exists_value_eq :
    ∃ σ : ℤˣ, φ (classElement (ofAdd (1, β.exponent))) = (σ : ℤ) := by
  choose e he using h.exists_left_eq_mul hφ hβ hM hq hout
  have he₀ : ∏ i, e 0 i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    have h1 := h.product_ne_zero hT hφ hne hβ hM hq hout (s := 0) (by simp) i i
    rw [← evalProduct_left_right, he] at h1
    exact left_ne_zero_of_mul h1
  let χ := classes φ
  have key {J : ℕ} (hJ : J ≤ 2 * M) : ∃ σ : ℤˣ, ∏ i, e 0 i =
      (σ : ℤ) * χ (∏ s ∈ Finset.range (J * q), ∏ i, C.passage s i) * ∏ i, e (J * q : ℕ) i := by
    induction J with
    | zero => exact ⟨1, by simp⟩
    | succ J ih =>
      obtain ⟨σ, hσ⟩ := ih (by omega)
      choose τ hτ using h.exists_coefficient_eq hT hφ hne hβ hM hq hout hz hμ he
        (Nat.lt_of_succ_le hJ)
      refine ⟨σ * ∏ i, τ i, ?_⟩
      have h1 : ∏ i, way C φ J q i =
          χ (∏ u ∈ Finset.range q, ∏ i, C.passage (J * q + u : ℕ) i) := by
        rw [Finset.prod_comm, map_prod]
        rfl
      have h2 : ∏ i, e ((J + 1) * q : ℕ) (β.slot (J + 1) ((β.slot J).symm i)) =
          ∏ i, e ((J + 1) * q : ℕ) i :=
        Equiv.prod_comp ((β.slot J).symm.trans (β.slot (J + 1))) _
      rw [hσ, Finset.prod_congr rfl fun i _ => hτ i, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, h1, h2, add_mul J 1 q, one_mul, Finset.prod_range_add, map_mul]
      push_cast
      ring
  obtain ⟨σ, hσ⟩ := key le_rfl
  rw [mul_assoc 2 M q, h.prod_passage, ZMod.natCast_self] at hσ
  refine ⟨σ, ?_⟩
  have h3 := mul_right_cancel₀ he₀ ((one_mul _).trans hσ)
  change χ (ofAdd (1, β.exponent)) = _
  linear_combination -((σ : ℤ) : F) * h3 - χ (ofAdd (1, β.exponent)) * cast_mul_self (F := F) σ

end Multiples

/-- **The integers are signs** if there are enough maps to fields. -/
theorem IsAxisTriple.isUnit_numbers (h : IsAxisTriple N C β q T)
    {x y : ZMod (2 * (M * q)) → Fin n → ℤ} {z : ZMod (2 * (M * q)) → OffDiag (Fin n) → ℤ}
    (hT : T.HasShortMultiples N q x y z) (hβ : Blocks.IsClosed M β) (hM : 0 < M) (hq : 0 < q)
    {i₀ : Fin n} (hout : ∀ j g, β.getD j none = some g → outer g = β.slot j i₀)
    (hlet : ∃ j g, β.getD j none = some g)
    (h₁ : ∀ p : ℕ, p.Prime → ∃ (F : Type) (_ : Field F) (_ : CharP F p) (φ : ChordAlgebra A₀ →+* F),
      T.IsPoint φ ∧ (∃ b c, φ (T.product b c) ≠ 0) ∧ ∀ a b : ℤ,
        (a : F) + b * φ (classElement (ofAdd (0, 1))) = 0 → (a : F) = 0 ∧ (b : F) = 0)
    (h₂ : ∃ (F : Type) (_ : Field F) (φ : ChordAlgebra A₀ →+* F), (2 : F) ≠ 0 ∧ T.IsPoint φ ∧
      φ (classElement (ofAdd (0, 1))) = -1 ∧
        ∀ σ : ℤˣ, φ (classElement (ofAdd (1, β.exponent))) ≠ (σ : ℤ))
    (s : ZMod (2 * (M * q))) (hs : q ∣ s.val) :
    (∀ i, IsUnit (x s i) ∧ y s i = x s i) ∧ ∀ p, IsUnit (z s p) := by
  have hunit {k : ℤ} (hk : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ k) : IsUnit k := by
    rw [Int.isUnit_iff_natAbs_eq]
    by_contra h0
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd h0
    exact hk p hp (Int.natCast_dvd.2 hpk)
  have hxyz {s : ZMod (2 * (M * q))} (hs : q ∣ s.val) :
      (∀ i, IsUnit (x s i) ∧ IsUnit (y s i)) ∧ ∀ p, IsUnit (z s p) := by
    have h3 (p : ℕ) (hp : p.Prime) : (∀ i, ¬ (p : ℤ) ∣ x s i ∧ ¬ (p : ℤ) ∣ y s i) ∧
        ∀ r, ¬ (p : ℤ) ∣ z s r := by
      obtain ⟨F, _, _, φ, hφ, hne, hμ⟩ := h₁ p hp
      simpa only [Ne, CharP.intCast_eq_zero_iff F p] using
        h.cast_ne_zero hT hφ hne hβ hM hq hout hμ hlet hs
    exact ⟨fun i => ⟨hunit fun p hp => ((h3 p hp).1 i).1, hunit fun p hp => ((h3 p hp).1 i).2⟩,
      fun r => hunit fun p hp => (h3 p hp).2 r⟩
  have h0 : x 0 i₀ = y 0 i₀ := by
    obtain ⟨F, _, φ, h2, hφ, hμ, hl⟩ := h₂
    by_contra h3
    have hne : φ (T.product (N.toNarrow (0, i₀)) (N.fromNarrow (0, i₀))) ≠ 0 := fun h5 => by
      have h4 := hT.map_self (φ := φ) (s := 0) (by simp) i₀
      rw [h5, hμ] at h4
      obtain ⟨hx, hy⟩ := (hxyz (s := 0) (by simp)).1 i₀
      rcases Int.isUnit_iff.1 hx with hx | hx <;> rcases Int.isUnit_iff.1 hy with hy | hy <;>
        rw [hx, hy] at h3 h4
      · exact h3 rfl
      · exact h2 (by push_cast at h4; linear_combination -h4)
      · exact h2 (by push_cast at h4; linear_combination h4)
      · exact h3 rfl
    obtain ⟨σ, hσ⟩ := h.exists_value_eq hT hφ ⟨_, _, hne⟩ hβ hM hq hout
      (fun s p hs => (hxyz hs).2 p) hμ
    exact hl σ hσ
  refine ⟨fun i => ⟨((hxyz hs).1 i).1, ?_⟩, (hxyz hs).2⟩
  obtain ⟨σ, h3, h4⟩ := h.exists_numbers_eq hT hβ hM hq hout hs i
  rw [h3, h4, h0]

end KnotContact.Thin

end
