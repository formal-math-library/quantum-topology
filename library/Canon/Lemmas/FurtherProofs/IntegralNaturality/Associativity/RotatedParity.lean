/-
The sign of two rotations of the triangle at ends of any parities.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleIndex
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.TriangleSign

/-!
# Two rotations of the triangle and the parities of its ends

The sign by which two rotations of the triangle change a system of signs varies with each end.  At
the middle end it varies by the product of the parities of that end and of the first one.  At an
outer end it varies by the sign of the half turn of the strip between the two ends and by the parity
of the triangle.

## Main results

* `FurtherProofs.IntegralNaturality.triangleParity_eq`: the parity of a triangle.
* `FurtherProofs.IntegralNaturality.middle_mul_eq_pow`: the middle end.
* `FurtherProofs.IntegralNaturality.first_mul_eq_pow`: the first end.
* `FurtherProofs.IntegralNaturality.last_mul_eq_pow`: the last end.
-/

open Set SingularInstanton FloerAnalysis.Orientation FarFloer.Signs
open FloerTheory.RectangleSigns

noncomputable section

namespace FurtherProofs.IntegralNaturality

variable {d : ℕ} {a a' b b' c c' : Fin d → ℝ}

/-- The parity of the opposite vector. -/
theorem endParity_neg (ha : IsGeneric a) : endParity (-a) = endParity a + (d : ZMod 2) := by
  have hk : ∀ k, ⌊(-a) k / Real.pi⌋ = -⌊a k / Real.pi⌋ - 1 := fun k => by
    rw [Pi.neg_apply, neg_div, Int.floor_neg, (Int.ceil_eq_floor_add_one_iff_notMem _).2 ?_]
    · ring
    · rintro ⟨n, hn⟩
      exact ha k n (by field_simp at hn; linarith)
  simp only [endParity, hk, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  push_cast
  simp [CharTwo.neg_eq, CharTwo.sub_eq_add]

/-- **The parity of a triangle** is the sum of the parities of its ends and of the dimension. -/
theorem triangleParity_eq (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsTrianglePotential a b c S)
    {f : HeegaardFloer.StripBorder d} (hf : IsTriangleFraming f S) :
    ((f.m + f.n : ℕ) : ZMod 2) = endParity a + endParity b + endParity c + (d : ZMod 2) := by
  have h := congrArg (fun n : ℤ => (n : ZMod 2)) (((triangleSpaces d).index_eq_of_isFraming
    (realises_triangleModelMap ha hb hc hS) (isFredholm_triangleModelMap hS ha hb hc) hf).symm.trans
      (index_triangleModelMap ha hb hc hS))
  push_cast at h
  simp only [endParity]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination h + ((f.m : ZMod 2) - ∑ k, (⌊a k / Real.pi⌋ : ZMod 2) -
    ∑ k, (⌊b k / Real.pi⌋ : ZMod 2) - d) * h2

variable {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} {ρ ρ' : ℤ}

/-- **The middle end.** -/
theorem middle_mul_eq_pow (h : IsRotatedTriangleSign t a b c ρ)
    (h' : IsRotatedTriangleSign t a b' c ρ') (hs : IsSignSystem s) (ht : IsTriangleSignSystem s t)
    (ha : IsGeneric a) (hb : IsGeneric b) (hb' : IsGeneric b') (hc : IsGeneric c) :
    ρ' * ρ = (-1) ^ (endParity a * (endParity b' + endParity b)).val := by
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
  rw [neg_one_pow_val_mul] at e
  linear_combination -e

/-- **The first end.** -/
theorem first_mul_eq_pow (h : IsRotatedTriangleSign t a b c ρ)
    (h' : IsRotatedTriangleSign t a' b c ρ') (hs : IsSignSystem s)
    (ht : IsTriangleSignSystem s t) (ha : IsGeneric a) (ha' : IsGeneric a') (hb : IsGeneric b)
    (hc : IsGeneric c) {c₀ : ℤ} (hc₀ : c₀ = 1 ∨ c₀ = -1)
    (hflip : ∀ S g, IsPotential a' a S → IsModelFraming g S →
      s (-a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) = c₀ * s a' a S g) :
    ρ' * ρ * c₀ = (-1) ^ ((endParity a + endParity b + endParity c + (d : ZMod 2)) *
      (endParity a' + endParity a)).val := by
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
      (i := endParity a + endParity b + endParity c + (d : ZMod 2))
      (by simpa using h₁) hb hn hA hA'
      (by simpa using isTriangleModelSign_rotateSign_twice hM ha hb hc)
      (by simpa using isTriangleModelSign_rotateSign_twice hM ha' hb hc)
      (by simpa using fun S f hS hf => triangleParity_eq ha hb hc hS hf)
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
  rw [endParity_neg_add ha ha', neg_one_pow_val_mul, add_comm (endParity a) (endParity a')] at e
  generalize ((endParity a + endParity b + endParity c + (d : ZMod 2)) *
    (endParity a' + endParity a)).val = N at e ⊢
  have hc : c₀ * c₀ = 1 := by rcases hc₀ with rfl | rfl <;> rfl
  rcases neg_one_pow_eq_or ℤ N with u | u <;> rw [u] at e ⊢
  · linear_combination hc + c₀ * e
  · linear_combination -hc - c₀ * e

/-- **The last end.** -/
theorem last_mul_eq_pow (h : IsRotatedTriangleSign t a b c ρ)
    (h' : IsRotatedTriangleSign t a b c' ρ') (hs : IsSignSystem s)
    (ht : IsTriangleSignSystem s t) (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hc' : IsGeneric c') {c₀ : ℤ} (hc₀ : c₀ = 1 ∨ c₀ = -1)
    (hflip : ∀ S g, IsPotential (-c') (-c) S → IsModelFraming g S →
      s c c' (flipField S) (g.transport (flipOut d) (flipBack d)) = c₀ * s (-c') (-c) S g) :
    ρ' * ρ * c₀ = (-1) ^ ((endParity a + endParity c + (d : ZMod 2)) *
      (endParity c' + endParity c)).val := by
  have hM : IsTriangleModelSigns t := ht.isModelSign
  have hn := isGeneric_neg hc
  have hn' := isGeneric_neg hc'
  have hA := isGeneric_neg ha
  have hB := isGeneric_neg hb
  obtain ⟨r₁, hr₁, k₁⟩ := exists_isRotatedTriangleSign hM hb hn hA
  obtain ⟨r₁', -, k₁'⟩ := exists_isRotatedTriangleSign hM hb hn' hA
  obtain ⟨r₂, -, k₂⟩ := exists_isRotatedTriangleSign hM hn ha hB
  obtain ⟨r₂', -, k₂'⟩ := exists_isRotatedTriangleSign hM hn' ha hB
  have e₁ := middle_mul_eq_pow k₁ k₁' hs ht hb hn hn' hA
  have e₂ := first_mul_eq_pow k₂ k₂' hs ht hn hn' ha hB hc₀ (by simpa using hflip)
  rw [h.eq_mul k₁ k₂ hM ha hb hc, h'.eq_mul k₁' k₂' hM ha hb hc',
    show r₁' * r₂' * (r₁ * r₂) * c₀ = r₁' * r₁ * (r₂' * r₂ * c₀) by ring, e₁, e₂,
    neg_one_pow_val_add, endParity_neg hc, endParity_neg hc', endParity_neg hb]
  refine congrArg (fun x : ZMod 2 => (-1 : ℤ) ^ x.val) ?_
  ring_nf
  reduce_mod_char

end FurtherProofs.IntegralNaturality
