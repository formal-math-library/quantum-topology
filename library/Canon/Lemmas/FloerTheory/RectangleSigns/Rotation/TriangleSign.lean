/-
The sign of two rotations of the triangle on a system of signs.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSystem
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleIndex

/-!
# Two rotations of the triangle

A system of signs of the triangles read through two rotations differs from itself by a sign at
each three ends.  That sign depends on the middle end through its parity alone, and changes with
either outer end by the sign of the half turn of the strip between the old and the new end, next to
a sign of the parities that is one when the old and the new one agree.  So for a normalised system
on the strip whole turns of an end keep it.

## Main definitions

* `FloerTheory.RectangleSigns.IsRotatedTriangleSign`: the sign at three ends.

## Main results

* `FloerTheory.RectangleSigns.IsRotatedTriangleSign.eq_mul`: the sign from those at turned ends.
* `FloerTheory.RectangleSigns.triangleParity_eq`: the parity of the borders of a triangle.
* `FloerTheory.RectangleSigns.IsRotatedTriangleSign.middle_mul_eq`, `middle_eq`: the middle end.
* `FloerTheory.RectangleSigns.IsRotatedTriangleSign.first_mul_eq_pow`, `first_mul_eq`: the first end.
* `FloerTheory.RectangleSigns.IsRotatedTriangleSign.last_mul_eq_pow`, `last_mul_eq`: the last end.
* `FloerTheory.RectangleSigns.IsRotatedTriangleSign.shift`: **whole turns keep it**.
-/

open Set SingularInstanton FloerAnalysis.Orientation
open FarFloer.Signs

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- `ρ` is the factor of the orientations with the ends `b`, `-c`, `-a` read through two rotations
over those with the ends `a`, `b`, `c`. -/
def IsRotatedTriangleSign (t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d)
    (a b c : Fin d → ℝ) (ρ : ℤ) : Prop :=
  ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S →
    rotateSign (rotateSign (t b (-c) (-a))) S f = ρ * t a b c S f

variable {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {a a' b b' c c' : Fin d → ℝ} {ρ ρ' ρ'' : ℤ}

/-- The parity of a negated end. -/
theorem endParity_neg (ha : IsGeneric a) : endParity (-a) = endParity a + d := by
  have h := endParity_neg_add ha (isGeneric_halfPi (d := d))
  have h₀ : endParity (fun _ : Fin d => Real.pi / 2) = 0 := by
    have : ⌊Real.pi / 2 / Real.pi⌋ = 0 := by
      rw [Int.floor_eq_iff]
      have := Real.pi_pos
      constructor <;> field_simp <;> norm_num
    simp [endParity, this]
  have h₁ : endParity (-fun _ : Fin d => Real.pi / 2) = d := by
    have : ⌊-(Real.pi / 2) / Real.pi⌋ = -1 := by
      rw [Int.floor_eq_iff]
      have := Real.pi_pos
      constructor <;> field_simp <;> norm_num
    simp [endParity, this, CharTwo.neg_eq]
  rw [h₀, h₁, add_zero] at h
  rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **The parity of the borders of a triangle** is the sum of those of its ends and of `d`. -/
theorem triangleParity_eq (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : HeegaardFloer.StripBorder d}
    (hS : IsTrianglePotential a b c S) (hf : IsTriangleFraming f S) :
    ((f.m + f.n : ℕ) : ZMod 2) = endParity a + endParity b + endParity c + d := by
  have e := (triangleSpaces d).index_eq_of_isFraming (realises_triangleModelMap ha hb hc hS)
    (isFredholm_triangleModelMap hS ha hb hc) hf
  rw [index_triangleModelMap ha hb hc hS] at e
  have e' := congrArg (fun n : ℤ => (n : ZMod 2)) e
  push_cast at e'
  simp only [endParity, CharTwo.sub_eq_add] at e' ⊢
  push_cast
  rw [add_comm (f.m : ZMod 2), ← e']
  ring

/-- A border read after one rotation frames the rotated potential. -/
theorem isTriangleFraming_rotate {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {f : HeegaardFloer.StripBorder d} (hS : IsTrianglePotential a b c S)
    (hf : IsTriangleFraming f S) :
    IsTriangleFraming (f.transport (rotateChange d).out (rotateChange d).back)
      (rotatePotential S) :=
  (rotateChange d).isFraming (rotateChange_intertwines hS.isTriangleField) hf

/-- The orientations read through two rotations are orientations. -/
theorem isTriangleModelSign_rotateSign_twice (ht : IsTriangleModelSigns t) (ha : IsGeneric a)
    (hb : IsGeneric b) (hc : IsGeneric c) :
    IsTriangleModelSign a b c (rotateSign (rotateSign (t b (-c) (-a)))) := by
  have h₁ : IsTriangleModelSign (-c) a (-b) (rotateSign (t b (-c) (-a))) :=
    isTriangleModelSign_rotateSign (by
      simpa using ht b (-c) (-a) hb (isGeneric_neg hc) (isGeneric_neg ha))
  exact isTriangleModelSign_rotateSign h₁

/-- **There is a sign.** -/
theorem exists_isRotatedTriangleSign (ht : IsTriangleModelSigns t) (ha : IsGeneric a)
    (hb : IsGeneric b) (hc : IsGeneric c) :
    ∃ ρ : ℤ, (ρ = 1 ∨ ρ = -1) ∧ IsRotatedTriangleSign t a b c ρ :=
  (ht a b c ha hb hc).exists_eq_mul ha hb hc (isTriangleModelSign_rotateSign_twice ht ha hb hc)

namespace IsRotatedTriangleSign

/-- The sign is one or minus one. -/
theorem eq_one_or (h : IsRotatedTriangleSign t a b c ρ) (ht : IsTriangleModelSigns t)
    (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) : ρ = 1 ∨ ρ = -1 := by
  obtain ⟨R, S, hS, -⟩ := exists_static_trianglePotential a b c
  obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
  have e := h S f hS hf
  rcases (ht a b c ha hb hc).eq_one_or _ _ hS hf with u | u <;>
    rcases (isTriangleModelSign_rotateSign_twice ht ha hb hc).eq_one_or _ _ hS hf with v | v <;>
    rw [u, v] at e <;> omega

/-- One rotation has the sign of two at the turned ends. -/
theorem rotateSign_eq (h : IsRotatedTriangleSign t (-c) a (-b) ρ) (ht : IsTriangleModelSigns t)
    (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : HeegaardFloer.StripBorder d}
    (hS : IsTrianglePotential a b c S) (hf : IsTriangleFraming f S) :
    rotateSign (t (-c) a (-b)) S f = ρ * t a b c S f := by
  have hρ := h.eq_one_or ht (isGeneric_neg hc) ha (isGeneric_neg hb)
  have e := h _ _ hS.rotate (isTriangleFraming_rotate hS hf)
  simp only [neg_neg] at e
  change rotateSign (rotateSign (rotateSign (t a b c))) S f =
    ρ * rotateSign (t (-c) a (-b)) S f at e
  rw [rotateSign_three ha hb hc (ht a b c ha hb hc) hS hf] at e
  rcases hρ with rfl | rfl <;> linarith

/-- **Two rotations from one at a time.** -/
theorem eq_mul (h : IsRotatedTriangleSign t a b c ρ) (h' : IsRotatedTriangleSign t b (-c) (-a) ρ')
    (h'' : IsRotatedTriangleSign t (-c) a (-b) ρ'') (ht : IsTriangleModelSigns t)
    (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) : ρ = ρ' * ρ'' := by
  obtain ⟨R, S, hS, -⟩ := exists_static_trianglePotential a b c
  obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
  have e₁ : rotateSign (t b (-c) (-a)) (rotatePotential S)
      (f.transport (rotateChange d).out (rotateChange d).back) =
        ρ' * t (-c) a (-b) (rotatePotential S)
          (f.transport (rotateChange d).out (rotateChange d).back) := by
    have h₀ : IsRotatedTriangleSign t (-(-b)) (-c) (-a) ρ' := by simpa using h'
    simpa using h₀.rotateSign_eq ht (isGeneric_neg hc) ha (isGeneric_neg hb) hS.rotate
      (isTriangleFraming_rotate hS hf)
  have e₂ := h''.rotateSign_eq ht ha hb hc hS hf
  have e := h S f hS hf
  change rotateSign (t b (-c) (-a)) (rotatePotential S) _ = _ at e
  change t (-c) a (-b) (rotatePotential S) _ = _ at e₂
  rw [e₁, e₂] at e
  rcases (ht a b c ha hb hc).eq_one_or _ _ hS hf with u | u <;> rw [u] at e <;> linarith

/-- **The middle end**: at two ends the signs multiply to that of passing the first end. -/
theorem middle_mul_eq (h : IsRotatedTriangleSign t a b c ρ)
    (h' : IsRotatedTriangleSign t a b' c ρ') (hs : IsSignSystem s) (ht : IsTriangleSignSystem s t)
    (ha : IsGeneric a) (hb : IsGeneric b) (hb' : IsGeneric b') (hc : IsGeneric c) :
    ρ' * ρ = (-1) ^ ((endParity a).val * (endParity b' + endParity b).val) := by
  have hM : IsTriangleModelSigns t := ht.isModelSign
  have hn := isGeneric_neg hc
  have hn' := isGeneric_neg ha
  have h₁ : IsCornerSign b' b a c _ (rotateSign (rotateSign (t b (-c) (-a))))
      (rotateSign (rotateSign (t b' (-c) (-a)))) _ :=
    (ht.incoming b' b _ _ hb' hb hn hn').isCornerSign ha hb hb' hc
      (hM _ _ _ hb hn hn') (hM _ _ _ hb' hn hn')
  have hρ := h.eq_one_or hM ha hb hc
  have h₂ := (ht.corner b' b a c hb' hb ha hc).scale hρ
    (τ := rotateSign (rotateSign (t b (-c) (-a))))
    (τ' := rotateSign (rotateSign (t b' (-c) (-a)))) (μ' := ρ') h h'
  have e := h₁.unique h₂ hb' hb ha hc (hs.isModelSign b' b hb' hb)
    (isTriangleModelSign_rotateSign_twice hM ha hb hc)
  rw [one_mul, mul_one] at e
  exact e.symm

/-- **The middle end enters through its parity.** -/
theorem middle_eq (h : IsRotatedTriangleSign t a b c ρ) (h' : IsRotatedTriangleSign t a b' c ρ')
    (hs : IsSignSystem s) (ht : IsTriangleSignSystem s t) (ha : IsGeneric a) (hb : IsGeneric b)
    (hb' : IsGeneric b') (hc : IsGeneric c) (hp : endParity b' = endParity b) : ρ' = ρ := by
  have e := h.middle_mul_eq h' hs ht ha hb hb' hc
  rw [hp, CharTwo.add_self_eq_zero, ZMod.val_zero, mul_zero, pow_zero] at e
  rcases h.eq_one_or ht.isModelSign ha hb hc with rfl | rfl <;> linarith

/-- **The first end**: at two ends the signs multiply to that of the half turn of the strip between
them, next to a sign of the parities. -/
theorem first_mul_eq_pow (h : IsRotatedTriangleSign t a b c ρ)
    (h' : IsRotatedTriangleSign t a' b c ρ') (hs : IsSignSystem s)
    (ht : IsTriangleSignSystem s t) (ha : IsGeneric a) (ha' : IsGeneric a') (hb : IsGeneric b)
    (hc : IsGeneric c) {c₀ : ℤ}
    (hflip : ∀ S g, IsPotential a' a S → IsModelFraming g S →
      s (-a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) = c₀ * s a' a S g) :
    ρ' * ρ * (-1) ^ ((endParity a + endParity b + endParity c + d).val *
      (endParity a + endParity a').val) = c₀ := by
  have hM : IsTriangleModelSigns t := ht.isModelSign
  have hn := isGeneric_neg hc
  have hA := isGeneric_neg ha
  have hA' := isGeneric_neg ha'
  have hρ := h.eq_one_or hM ha hb hc
  have h₁ := (ht.incoming a' a b c ha' ha hb hc).scale hρ
    (τ := rotateSign (rotateSign (t b (-c) (-a))))
    (τ' := rotateSign (rotateSign (t b (-c) (-a')))) (μ' := ρ') h h'
  rw [mul_one] at h₁
  have h₂ : IsOutgoingSign b (-c) (-a) (-a')
      (rotateSign (rotateSign (rotateSign (t b (-c) (-a))))) (flipSign (s a' a))
      (rotateSign (rotateSign (rotateSign (t b (-c) (-a'))))) _ :=
    IsIncomingSign.rotate (τ₀ := rotateSign (rotateSign (t b (-c) (-a))))
      (τ₁ := rotateSign (rotateSign (t b (-c) (-a'))))
      (i := endParity a + endParity b + endParity c + d)
      (by simpa using h₁) hb hn hA hA'
      (by simpa using isTriangleModelSign_rotateSign_twice hM ha hb hc)
      (by simpa using isTriangleModelSign_rotateSign_twice hM ha' hb hc)
      (by simpa using fun S f hS hf => triangleParity_eq ha hb hc (S := S) (f := f) hS hf)
  have h₃ := h₂.scale (μ := 1) (μ' := 1) (Or.inl rfl)
    (τ := t b (-c) (-a)) (τ' := t b (-c) (-a'))
    (fun S f hS hf => by
      rw [rotateSign_three hb hn hA (hM _ _ _ hb hn hA) hS hf, one_mul])
    (fun S f hS hf => by
      rw [rotateSign_three hb hn hA' (hM _ _ _ hb hn hA') hS hf, one_mul])
  have hflip' : ∀ S g, IsPotential (-a) (-a') S → IsModelFraming g S →
      s (-a) (-a') S g = c₀ * flipSign (s a' a) S g := fun S g hS hg => by
    have hS' : IsPotential a' a (flipField S) := by simpa using isPotential_flip hS
    have hg' : IsModelFraming (g.transport (flipOut d) (flipBack d)) (flipField S) :=
      (flipChange d).isFraming ⟨((stripModel d).realises _ _ S hA hA' hS).isLinearMap,
        fun u hu => ((stripModel d).realises _ _ S hA hA' hS).mapsTo ⟨u, hu⟩,
        fun _ hu => modelOperator_flip hu⟩ hg
    have e := hflip _ _ hS' hg'
    rw [flipField_flipField, transport_flip_flip] at e
    exact e
  have h₄ : IsOutgoingSign b (-c) (-a) (-a') (t b (-c) (-a)) (flipSign (s a' a))
      (t b (-c) (-a')) c₀ := fun R S S' f f' hS hR hS' hR' hf hf' => by
    obtain ⟨T, hT⟩ := ht.outgoing b (-c) _ _ hb hn hA hA' R S S' f f' hS hR hS' hR' hf hf'
    exact ⟨T, fun x hx => ⟨(hT x hx).1, by rw [(hT x hx).2, hflip' S' f' hS' hf']; ring⟩⟩
  have e := h₃.unique h₄ hb hn hA hA'
    (isModelSign_flip hA hA' (by simpa using hs.isModelSign a' a ha' ha)) (hM _ _ _ hb hn hA)
  rw [endParity_neg_add ha ha'] at e
  simpa using e

/-- **The first end**: at two ends of one parity the signs multiply to that of the half turn of
the strip between them. -/
theorem first_mul_eq (h : IsRotatedTriangleSign t a b c ρ)
    (h' : IsRotatedTriangleSign t a' b c ρ') (hs : IsSignSystem s)
    (ht : IsTriangleSignSystem s t) (ha : IsGeneric a) (ha' : IsGeneric a') (hb : IsGeneric b)
    (hc : IsGeneric c) (hp : endParity a' = endParity a) {c₀ : ℤ}
    (hflip : ∀ S g, IsPotential a' a S → IsModelFraming g S →
      s (-a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) = c₀ * s a' a S g) :
    ρ' * ρ = c₀ := by
  have e := h.first_mul_eq_pow h' hs ht ha ha' hb hc hflip
  rwa [hp, CharTwo.add_self_eq_zero, ZMod.val_zero, mul_zero, pow_zero, mul_one] at e

/-- **The last end**: at two ends the signs multiply to that of the half turn of the strip between
their negatives, next to a sign of the parities. -/
theorem last_mul_eq_pow (h : IsRotatedTriangleSign t a b c ρ)
    (h' : IsRotatedTriangleSign t a b c' ρ') (hs : IsSignSystem s)
    (ht : IsTriangleSignSystem s t) (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hc' : IsGeneric c') {c₀ : ℤ}
    (hflip : ∀ S g, IsPotential (-c') (-c) S → IsModelFraming g S →
      s c c' (flipField S) (g.transport (flipOut d) (flipBack d)) = c₀ * s (-c') (-c) S g) :
    ρ' * ρ * (-1) ^ ((endParity a + endParity c + d).val * (endParity c + endParity c').val) =
      c₀ := by
  have hM : IsTriangleModelSigns t := ht.isModelSign
  have hn := isGeneric_neg hc
  have hn' := isGeneric_neg hc'
  have hA := isGeneric_neg ha
  have hB := isGeneric_neg hb
  obtain ⟨r₁, -, k₁⟩ := exists_isRotatedTriangleSign hM hb hn hA
  obtain ⟨r₁', -, k₁'⟩ := exists_isRotatedTriangleSign hM hb hn' hA
  obtain ⟨r₂, -, k₂⟩ := exists_isRotatedTriangleSign hM hn ha hB
  obtain ⟨r₂', -, k₂'⟩ := exists_isRotatedTriangleSign hM hn' ha hB
  have e₁ := k₁.middle_mul_eq k₁' hs ht hb hn hn' hA
  have e₂ : _ = c₀ := k₂.first_mul_eq_pow k₂' hs ht hn hn' ha hB (by simpa using hflip)
  rw [endParity_neg hc, endParity_neg hc'] at e₁ e₂
  rw [endParity_neg hb] at e₂
  have key : ∀ p q r r' u : ZMod 2, (-1 : ℤ) ^ (q.val * (r' + u + (r + u)).val) *
      (-1) ^ ((p + r + u).val * (r + r').val) =
        (-1) ^ ((r + u + p + (q + u) + u).val * (r + u + (r' + u)).val) := by decide
  rw [h.eq_mul k₁ k₂ hM ha hb hc, h'.eq_mul k₁' k₂' hM ha hb hc', ← e₂,
    ← key (endParity a) (endParity b), ← e₁]
  ring

/-- **The last end**: at two ends of one parity the signs multiply to that of the half turn of
the strip between their negatives. -/
theorem last_mul_eq (h : IsRotatedTriangleSign t a b c ρ)
    (h' : IsRotatedTriangleSign t a b c' ρ') (hs : IsSignSystem s)
    (ht : IsTriangleSignSystem s t) (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hc' : IsGeneric c') (hp : endParity c' = endParity c) {c₀ : ℤ}
    (hflip : ∀ S g, IsPotential (-c') (-c) S → IsModelFraming g S →
      s c c' (flipField S) (g.transport (flipOut d) (flipBack d)) = c₀ * s (-c') (-c) S g) :
    ρ' * ρ = c₀ := by
  have e := h.last_mul_eq_pow h' hs ht ha hb hc hc' hflip
  rwa [hp, CharTwo.add_self_eq_zero, ZMod.val_zero, mul_zero, pow_zero, mul_one] at e

/-- One whole turn of the first end keeps the sign. -/
theorem first_shift_one (h : IsRotatedTriangleSign t (shiftEnd 1 a) b c ρ)
    (h' : IsRotatedTriangleSign t a b c ρ') (hs : IsSignSystem s) (hins : IsNormalised s)
    (ht : IsTriangleSignSystem s t) (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) :
    ρ' = ρ := by
  have hρ := h.eq_one_or ht.isModelSign (ha.shiftEnd 1) hb hc
  have e : ρ' * ρ = 1 := h.first_mul_eq h' hs ht (ha.shiftEnd 1) ha hb hc
    (endParity_shiftEnd 1 a).symm fun S g hS hg => by
      rw [one_mul]
      have hS' : IsPotential (-shiftEnd 1 a) (-a) (flipField S) := isPotential_flip hS
      have hg' : IsModelFraming (g.transport (flipOut d) (flipBack d)) (flipField S) :=
        (flipChange d).isFraming
          ⟨((stripModel d).realises _ _ S ha (ha.shiftEnd 1) hS).isLinearMap,
            fun u hu => ((stripModel d).realises _ _ S ha (ha.shiftEnd 1) hS).mapsTo ⟨u, hu⟩,
            fun _ hu => modelOperator_flip hu⟩ hg
      rw [flipSign_shiftEnd_one hs hins ha hS' hg', flipSign, flipField_flipField,
        transport_flip_flip]
  rcases hρ with rfl | rfl <;> linarith

/-- One whole turn of the last end keeps the sign. -/
theorem last_shift_one (h : IsRotatedTriangleSign t a b c ρ)
    (h' : IsRotatedTriangleSign t a b (shiftEnd 1 c) ρ') (hs : IsSignSystem s)
    (hins : IsNormalised s) (ht : IsTriangleSignSystem s t) (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) : ρ' = ρ := by
  have hρ := h.eq_one_or ht.isModelSign ha hb hc
  have g := isGeneric_neg (hc.shiftEnd 1)
  have hx : -c = shiftEnd 1 (-shiftEnd 1 c) := by
    rw [neg_shiftEnd, shiftEnd_add, add_neg_cancel, shiftEnd_zero]
  have e : ρ' * ρ = 1 := h.last_mul_eq h' hs ht ha hb hc (hc.shiftEnd 1)
    (endParity_shiftEnd 1 c) fun S g' hS hg => by
      rw [one_mul]
      rw [hx] at hS ⊢
      have hc₁ : c = -shiftEnd 1 (-shiftEnd 1 c) := by rw [← hx, neg_neg]
      have hS' := isPotential_flip hS
      have hg' : IsModelFraming (g'.transport (flipOut d) (flipBack d)) (flipField S) :=
        (flipChange d).isFraming
          ⟨((stripModel d).realises _ _ S g (g.shiftEnd 1) hS).isLinearMap,
            fun u hu => ((stripModel d).realises _ _ S g (g.shiftEnd 1) hS).mapsTo ⟨u, hu⟩,
            fun _ hu => modelOperator_flip hu⟩ hg
      have e := flipSign_shiftEnd_one hs hins g hS' hg'
      rw [← hc₁, neg_neg, flipSign, flipField_flipField, transport_flip_flip] at e
      exact e
  rcases hρ with rfl | rfl <;> linarith

/-- **Whole turns of the ends keep the sign.** -/
theorem shift (h : IsRotatedTriangleSign t a b c ρ) (i j k : ℤ)
    (h' : IsRotatedTriangleSign t (shiftEnd i a) (shiftEnd j b) (shiftEnd k c) ρ')
    (hs : IsSignSystem s) (hins : IsNormalised s) (ht : IsTriangleSignSystem s t)
    (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) : ρ' = ρ := by
  have hM : IsTriangleModelSigns t := ht.isModelSign
  have key : ∀ {x : Fin d → ℝ}, IsGeneric x → ∀ (P : (Fin d → ℝ) → ℤ → Prop),
      (∀ y r r', IsGeneric y → P y r → P (shiftEnd 1 y) r' → r' = r) →
      (∀ y, IsGeneric y → ∃ r, P y r) → (∀ r r', P x r → P x r' → r' = r) →
      ∀ (n : ℤ) r r', P x r → P (shiftEnd n x) r' → r' = r := by
    intro x hx P hstep hex hu n
    induction n using Int.induction_on with
    | zero => intro r r' hr hr'; rw [shiftEnd_zero] at hr'; exact hu r r' hr hr'
    | succ n ih =>
      intro r r' hr hr'
      obtain ⟨q, hq⟩ := hex _ (hx.shiftEnd n)
      rw [add_comm, ← shiftEnd_add] at hr'
      rw [hstep _ q r' (hx.shiftEnd n) hq hr', ih r q hr hq]
    | pred n ih =>
      intro r r' hr hr'
      obtain ⟨q, hq⟩ := hex _ (hx.shiftEnd (-(n : ℤ)))
      have e : shiftEnd 1 (shiftEnd (-(n : ℤ) - 1) x) = shiftEnd (-(n : ℤ)) x := by
        rw [shiftEnd_add]; congr 1; ring
      rw [← hstep _ r' q (hx.shiftEnd _) hr' (e ▸ hq), ih r q hr hq]
  have hj := hb.shiftEnd j
  have hk := hc.shiftEnd k
  obtain ⟨r₁, -, k₁⟩ := exists_isRotatedTriangleSign hM ha hj hc
  obtain ⟨r₂, -, k₂⟩ := exists_isRotatedTriangleSign hM ha hj hk
  have e₁ : r₁ = ρ := h.middle_eq k₁ hs ht ha hb hj hc (endParity_shiftEnd j b)
  have e₂ : r₂ = r₁ := key hc (fun y r => IsRotatedTriangleSign t a (shiftEnd j b) y r)
    (fun y r r' hy h₀ h₁ => h₀.last_shift_one h₁ hs hins ht ha hj hy)
    (fun y hy => (exists_isRotatedTriangleSign hM ha hj hy).imp fun _ => And.right)
    (fun r r' h₀ h₁ => h₀.middle_eq h₁ hs ht ha hj hj hc rfl) k r₁ r₂ k₁ k₂
  rw [← e₁, ← e₂]
  exact key ha (fun y r => IsRotatedTriangleSign t y (shiftEnd j b) (shiftEnd k c) r)
    (fun y r r' hy h₀ h₁ => (h₁.first_shift_one h₀ hs hins ht hy hj hk).symm)
    (fun y hy => (exists_isRotatedTriangleSign hM hy hj hk).imp fun _ => And.right)
    (fun r r' h₀ h₁ => h₀.middle_eq h₁ hs ht ha hj hj hk rfl) i r₂ ρ' k₂ h'

end IsRotatedTriangleSign

end FloerTheory.RectangleSigns

end
