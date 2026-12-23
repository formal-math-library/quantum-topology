import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Quotient

/-!
# Changes of the fermion layer that an involution passes

Let `c` be a central involution of a group. A cochain of degree two with values in the bits that `c`
passes, and whose coboundary is trivial at `c`, is one of the quotient up to a coboundary and a
universal cochain.

## Main definitions

* `FurtherProofs.EmergentFermions.IsCharge`: the cochains that the involution passes.
* `FurtherProofs.EmergentFermions.doublePair`: the universal cochain.

## Main statements

* `FurtherProofs.EmergentFermions.IsCharge.exists_eq`: the decomposition.
* `FurtherProofs.EmergentFermions.isCentralTriple_sum`: signs that the involution passes.
-/

namespace FurtherProofs.EmergentFermions

variable {G : Type*} [Group G] {c : CentralInvolution G} {b : G → ZMod 2} {q q' : G → G → ZMod 2}

/-- An involution passes a cochain of degree two with values in the bits, and the coboundary is
trivial at the involution. -/
structure IsCharge (c : CentralInvolution G) (q : G → G → ZMod 2) : Prop where
  comm (g : G) : q c.elt g = q g c.elt
  left (g h : G) : pairCoboundary q c.elt g h = 0
  middle (g h : G) : pairCoboundary q g c.elt h = 0
  right (g h : G) : pairCoboundary q g h c.elt = 0

theorem IsCharge.add (hq : IsCharge c q) (hq' : IsCharge c q') : IsCharge c (q + q') := by
  have h (g h k : G) :
      pairCoboundary (q + q') g h k = pairCoboundary q g h k + pairCoboundary q' g h k := by
    simp only [pairCoboundary, Pi.add_apply]
    ring
  exact ⟨fun g => congrArg₂ (· + ·) (hq.comm g) (hq'.comm g),
    fun g k => by rw [h, hq.left, hq'.left, add_zero],
    fun g k => by rw [h, hq.middle, hq'.middle, add_zero],
    fun g k => by rw [h, hq.right, hq'.right, add_zero]⟩

/-- The twist of a function of bits is closed. -/
theorem pairCoboundary_bitTwist (b : G → ZMod 2) (g h k : G) :
    pairCoboundary (bitTwist b) g h k = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp only [pairCoboundary, bitTwist, mul_assoc]
  linear_combination (b (h * k) - b (g * h)) * h2

theorem isCharge_bitTwist (b : G → ZMod 2) : IsCharge c (bitTwist b) :=
  ⟨fun g => by simp only [bitTwist, c.comm, add_comm (b g)],
    fun _ _ => pairCoboundary_bitTwist b _ _ _, fun _ _ => pairCoboundary_bitTwist b _ _ _,
    fun _ _ => pairCoboundary_bitTwist b _ _ _⟩

/-- A universal cochain of degree two made of bits. -/
def doublePair (b : G → ZMod 2) (g h : G) : ZMod 2 := b g * b h + bitTwist b g h * b (g * h)

variable (hb : ∀ e g, b (c.shift e g) = b g + e) (hb' : b 1 = 0)

include hb hb' in
theorem doublePair_involution (g : G) :
    doublePair b c.elt g = b g ∧ doublePair b g c.elt = b g := by
  obtain ⟨h1, h2, -⟩ := bit_involution hb
  have h5 : b c.elt = 1 := by simpa [hb'] using h1 1
  simp only [doublePair, bitTwist, h1, h2, h5]
  generalize b g = x
  revert x
  decide

include hb hb' in
theorem isCharge_doublePair : IsCharge c (doublePair b) := by
  obtain ⟨h1, h2, h3, h4⟩ := bit_involution hb
  have h5 : b c.elt = 1 := by simpa [hb'] using h1 1
  refine ⟨fun g => (doublePair_involution hb hb' g).1.trans (doublePair_involution hb hb' g).2.symm,
    fun g h => ?_, fun g h => ?_, fun g h => ?_⟩ <;>
  · simp only [pairCoboundary, doublePair, bitTwist, mul_assoc, h1, h2, h3, h4, h5]
    generalize b (g * h) = x1
    generalize b g = x2
    generalize b h = x3
    revert x1 x2 x3
    decide

include hb hb' in
/-- A cochain with the same value at the involution and at one. -/
theorem IsCharge.exists_eq_add (hq : IsCharge c q) (h : q c.elt c.elt = q 1 1) :
    ∃ (q₀ : G → G → ZMod 2) (p : G → ZMod 2),
      (∀ e e' g h, q₀ (c.shift e g) (c.shift e' h) = q₀ g h) ∧ (∀ g, q₀ 1 g = 0 ∧ q₀ g 1 = 0) ∧
        q = q₀ + bitTwist p := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h3 (g : G) : q 1 g = q 1 1 := by
    have h1 := hq.left 1 g
    have h1' := hq.left 1 1
    simp only [pairCoboundary, mul_one, one_mul] at h1 h1'
    linear_combination h1 - h1'
  have h4 (g : G) : q g 1 = q 1 1 := by
    have h1 := hq.right g 1
    simp only [pairCoboundary, mul_one, one_mul, h3] at h1
    linear_combination -h1
  have h5 (g : G) : q c.elt (c.elt * g) = q c.elt g := by
    have h1 := hq.left c.elt g
    simp only [pairCoboundary, c.mul_self, h3, h] at h1
    linear_combination h1 - (q c.elt g - q 1 1) * h2
  let p (g : G) : ZMod 2 := b g * q c.elt g + q 1 1
  have hp (g : G) : p (c.elt * g) = p g + q c.elt g := by
    simp only [p, h5, (bit_involution hb).1]
    ring
  let q₀ (g h : G) : ZMod 2 := q g h + bitTwist p g h
  have hl (g k : G) : q₀ (c.elt * g) k = q₀ g k := by
    have h1 := hq.left g k
    simp only [pairCoboundary] at h1
    simp only [q₀, bitTwist, mul_assoc, hp]
    linear_combination -h1 + (q c.elt (g * k)) * h2
  have hr (g k : G) : q₀ g (c.elt * k) = q₀ g k := by
    have h1 := hq.right g k
    simp only [pairCoboundary, ← hq.comm, c.comm] at h1
    simp only [q₀, bitTwist, ← mul_assoc, c.comm, hp]
    simp only [mul_assoc, hp]
    linear_combination h1 + (q c.elt (g * k)) * h2
  refine ⟨q₀, p, fun e e' g k => ?_, fun g => ⟨?_, ?_⟩, ?_⟩
  · obtain rfl | rfl := bit_cases e <;> obtain rfl | rfl := bit_cases e' <;> simp [hl, hr]
  · simp only [q₀, bitTwist, p, one_mul, hb', h3]
    linear_combination (q 1 1 + p g) * h2
  · simp only [q₀, bitTwist, p, mul_one, hb', h4]
    linear_combination (q 1 1 + p g) * h2
  · funext g k
    simp only [q₀, Pi.add_apply]
    linear_combination -bitTwist p g k * h2

include hb hb' in
/-- **A cochain of degree two that an involution passes is one of the quotient, up to a coboundary
and the universal cochain.** -/
theorem IsCharge.exists_eq (hq : IsCharge c q) :
    ∃ (q₀ : G → G → ZMod 2) (p : G → ZMod 2),
      (∀ e e' g h, q₀ (c.shift e g) (c.shift e' h) = q₀ g h) ∧ (∀ g, q₀ 1 g = 0 ∧ q₀ g 1 = 0) ∧
        (q = q₀ + bitTwist p ∨ q = q₀ + bitTwist p + doublePair b) := by
  by_cases h : q c.elt c.elt = q 1 1
  · obtain ⟨q₀, p, h1, h2, h3⟩ := hq.exists_eq_add hb hb' h
    exact ⟨q₀, p, h1, h2, .inl h3⟩
  · have h4 : ∀ x y : ZMod 2, x ≠ y → x + 1 = y := by decide
    obtain ⟨q₀, p, h1, h2, h3⟩ := (hq.add (isCharge_doublePair hb hb')).exists_eq_add hb hb' (by
      have h1 : b c.elt = 1 := by simpa [hb'] using (bit_involution hb).1 1
      have h5 : doublePair b 1 1 = 0 := by simp [doublePair, hb']
      rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, h5, add_zero,
        (doublePair_involution hb hb' _).1, h1, h4 _ _ h])
    refine ⟨q₀, p, h1, h2, .inr ?_⟩
    rw [← h3]
    funext g k
    exact (CharTwo.add_cancel_right (q g k) _).symm

/-! ### Signs -/

/-- Homomorphisms keep the law of central cochains. -/
theorem IsCentralTriple.map {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    {f : G → G → G → A} {κ : G → A} (h : IsCentralTriple c f κ) :
    IsCentralTriple c (fun g h k => φ (f g h k)) fun g => φ (κ g) := fun g g' => by
  simpa only [map_add, map_sub] using congrArg φ (h g g')

/-- An involution passes sums. -/
theorem IsCentralTriple.add {A : Type*} [AddCommGroup A] {f f' : G → G → G → A} {κ κ' : G → A}
    (h : IsCentralTriple c f κ) (h' : IsCentralTriple c f' κ') :
    IsCentralTriple c (f + f') (κ + κ') := fun g g' => by
  simp only [Pi.add_apply]
  linear_combination (norm := module) h g g' + h' g g'

/-- An involution passes the signs that separate two changes of the fermion layer. -/
theorem isCentralTriple_sum (hq : ∀ g, q c.elt g = q g c.elt) (hq' : IsCharge c q') :
    IsCentralTriple c (fun g h k => q g h * q' (g * h) k + q h k * q' g (h * k) +
      (q g (h * k) + q h k) * pairCoboundary q' g h k) 0 := fun g h => by
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp only [hq'.left, hq'.middle, hq'.right, hq, hq'.comm, c.comm, mul_zero, add_zero,
    Pi.zero_apply]
  linear_combination (q g h * q' (g * h) c.elt) * h2

/-- An involution passes the signs that a coboundary of degree two gives. -/
theorem isCentralTriple_bitTwist (hb : ∀ e g, b (c.shift e g) = b g + e) (hb' : b 1 = 0)
    (p : G → ZMod 2) : IsCentralTriple c (fun g h k => bitTwist b g h * p k + p g * bitTwist p h k)
      fun g => p c.elt * (p g + b g) := fun g h => by
  have h2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨h1, h3, -⟩ := bit_involution hb
  have h5 : b c.elt = 1 := by simpa [hb'] using h1 1
  have h6 := (isCharge_bitTwist (c := c) p).comm h
  have h7 (g : G) : bitTwist b c.elt g = 0 ∧ bitTwist b g c.elt = 0 := by
    simp only [bitTwist, h1, h3, h5]
    constructor <;> linear_combination (b g + 1) * h2
  simp only [h7, h6]
  simp only [bitTwist]
  linear_combination p c.elt * (p (g * h) + b (g * h)) * h2

/-- The coboundary of these signs. -/
theorem tripleCoboundary_bitTwist (b p : G → ZMod 2) (g h k l : G) :
    tripleCoboundary (fun g h k => bitTwist b g h * p k + p g * bitTwist p h k) g h k l =
      (bitTwist b g h + bitTwist p g h) * bitTwist p k l := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h3 := pairCoboundary_bitTwist b g h k
  have h4 := pairCoboundary_bitTwist p h k l
  have h5 (g h : G) : bitTwist p g h = p g + p h + p (g * h) := rfl
  simp only [tripleCoboundary]
  simp only [pairCoboundary] at h3 h4
  linear_combination p l * h3 - p g * h4 - bitTwist b g h * h5 k l - bitTwist p k l * h5 g h -
    (bitTwist b g h * p (k * l) + bitTwist p k l * p (g * h)) * h2

end FurtherProofs.EmergentFermions
