/-
The signs of turned rectangles and triangles in closed form.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.OuterValues
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.LowerNeck
import Canon.Lemmas.FurtherProofs.IntegralNaturality.Associativity.RotatedParity

/-!
# The signs of the turns in closed form

For a normalised system of orientations of rectangles the sign of the turn, that of two rotations of
a triangle and that of the half turn of a strip depend on the ends through one function on the outer
ends and through the parities.

## Main results

* `FurtherProofs.IntegralNaturality.exists_turnExponents`: **the closed form**.
-/

open Set SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs
open FloerTheory.RectangleSigns

noncomputable section

namespace FurtherProofs.IntegralNaturality

variable {d : ℕ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
  (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
  (hneck : ∀ (a b m c e : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric c →
    IsGeneric e → IsNeckSign a b m c e (t a b m) (t m c e)
      (fun T => sgn ![a, b, c, e] (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
  (ht : IsTriangleSignSystem s t) (hs : IsSignSystem s)
  (hfirst : ∀ (a' a b c e : Fin d → ℝ), IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
    IsGeneric e → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign (-1) hH ![a, b, c, e] ![a', b, c, e] a' a
      (s a' a) (sgn ![a, b, c, e] H hH) (sgn ![a', b, c, e] H hH)
      ((-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
        (endParity a' + endParity a)).val))
  (hlast : ∀ (a b c e e' : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e →
    IsGeneric e' → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign 1 hH ![a, b, c, e] ![a, b, c, e'] e e'
      (s e e') (sgn ![a, b, c, e] H hH) (sgn ![a, b, c, e'] H hH) 1)

/-- A sign is a power of minus one with exponent modulo two. -/
theorem exists_eq_neg_one_pow {u : ℤ} (hu : u = 1 ∨ u = -1) : ∃ x : ZMod 2, u = (-1) ^ x.val := by
  rcases hu with rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- Powers of minus one with exponents modulo two determine the exponent. -/
theorem neg_one_pow_val_injective {x y : ZMod 2} (h : (-1 : ℤ) ^ x.val = (-1) ^ y.val) : x = y := by
  revert h
  revert x y
  decide

include hsys hneck ht hs hfirst hlast in
/-- **The signs of the turns in closed form.** -/
theorem exists_turnExponents (hins : IsNormalised s) :
    ∃ (e₀ r₀ k₀ : ZMod 2) (k : (Fin d → ℝ) → ZMod 2),
      (∀ n a, IsGeneric a → k (shiftEnd n a) = k a) ∧
      (∀ a, IsGeneric a → k (-a) = k₀ + k a + (1 + (d : ZMod 2)) * endParity a) ∧
      (∀ a' a, IsGeneric a' → IsGeneric a → ∀ S g, IsPotential a' a S → IsModelFraming g S →
        s (-a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) =
          (-1) ^ (k a' + k a + endParity a * (endParity a' + endParity a)).val * s a' a S g) ∧
      (∀ a b c e, IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e →
        IsPotentialTurnSign ![a, b, c, e] (sgn ![a, b, c, e]) (sgn ![b, c, -e, -a])
          ((-1) ^ (e₀ + k a + k e + endParity e + (endParity b + endParity c + endParity e) *
            endParity a + (d : ZMod 2) * (endParity e + endParity c)).val)) ∧
      ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
        IsRotatedTriangleSign t a b c ((-1) ^ (r₀ + k a + k c + endParity c +
          (endParity b + endParity c + (d : ZMod 2)) * endParity a +
            (d : ZMod 2) * endParity c).val) := by
  have ht₄ : ∀ a b c e : Fin d → ℝ, turnedEnds ![a, b, c, e] = ![b, c, -e, -a] := fun a b c e => by
    funext j
    fin_cases j <;> simp [turnedEnds]
  choose! K hK using fun a' a (ha' : IsGeneric a') (ha : IsGeneric a) =>
    show ∃ x : ZMod 2, ∀ S g, IsPotential a' a S → IsModelFraming g S →
        s (-a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) =
          (-1) ^ x.val * s a' a S g by
      obtain ⟨c₀, hc₀, h⟩ := exists_flipSign_neg hs ha ha'
      obtain ⟨x, rfl⟩ := exists_eq_neg_one_pow hc₀
      exact ⟨x, h⟩
  choose! E hE using fun a b c e (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
      (he : IsGeneric e) =>
    show ∃ x : ZMod 2, IsPotentialTurnSign ![a, b, c, e] (sgn ![a, b, c, e])
        (sgn ![b, c, -e, -a]) ((-1) ^ x.val) by
      have hφ := isGenericEnds_vec ha hb hc he
      obtain ⟨η, hη, h⟩ :=
        exists_turn_sign_eq_mul hφ (hsys _ hφ) (hsys _ (isGenericEnds_turnedEnds hφ))
      obtain ⟨x, rfl⟩ := exists_eq_neg_one_pow hη
      rw [ht₄] at h
      exact ⟨x, h⟩
  choose! R hR using fun a b c (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) =>
    show ∃ x : ZMod 2, IsRotatedTriangleSign t a b c ((-1) ^ x.val) by
      obtain ⟨ρ, hρ, h⟩ := exists_isRotatedTriangleSign ht.isModelSign ha hb hc
      obtain ⟨x, rfl⟩ := exists_eq_neg_one_pow hρ
      exact ⟨x, h⟩
  set p : (Fin d → ℝ) → ZMod 2 := endParity with hp
  set o : Fin d → ℝ := fun _ => Real.pi / 2 with ho
  have go : IsGeneric o := isGeneric_halfPi
  have gn := isGeneric_neg go
  have po : p o = 0 := by
    have : ⌊Real.pi / 2 / Real.pi⌋ = 0 := by
      rw [div_right_comm, div_self Real.pi_ne_zero]
      norm_num
    simp [hp, ho, endParity, this]
  have pn : ∀ {a}, IsGeneric a → p (-a) = p a + (d : ZMod 2) := fun ha => endParity_neg ha
  -- the relations between the exponents
  have h₁ : ∀ {a' a b c e : Fin d → ℝ} (ha' : IsGeneric a') (ha : IsGeneric a) (hb : IsGeneric b)
      (hc : IsGeneric c) (he : IsGeneric e) (x : ZMod 2),
      (∀ S g, IsPotential a' a S → IsModelFraming g S →
        s (-a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) =
          (-1) ^ x.val * s a' a S g) →
      E a' b c e + E a b c e + x = (p a + p b + p c + p e) * (p a' + p a) := by
    intro a' a b c e ha' ha hb hc he x hx
    refine neg_one_pow_val_injective ?_
    rw [← neg_one_pow_val_add, ← neg_one_pow_val_add]
    exact turnSign_mul_eq_pow hsys hfirst hlast ha' ha hb hc he (by
      rw [ht₄]; exact hE a b c e ha hb hc he) (by rw [ht₄]; exact hE a' b c e ha' hb hc he) hx
  have h₂ : ∀ {a b c e m : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
      (he : IsGeneric e) (hm : IsGeneric m),
      E a b c e + E (-e) a b (-c) + (R m (-e) (-a) + R (-m) b (-c)) =
        (p b + p c + p m + d) * (p m + p (-e) + p (-a) + d) := by
    intro a b c e m ha hb hc he hm
    refine neg_one_pow_val_injective ?_
    rw [← neg_one_pow_val_add, ← neg_one_pow_val_add, ← neg_one_pow_val_add,
      ← neg_one_pow_val_mul]
    have h := hE (-e) a b (-c) (isGeneric_neg he) ha hb (isGeneric_neg hc)
    rw [neg_neg, neg_neg] at h
    exact turnSigns_mul_eq_rotatedSigns hsys hneck ht ha hb hc he hm
      (I := fun x y z => p x + p y + p z + d)
      (fun x y z hx hy hz S f hS hf => triangleParity_eq hx hy hz hS hf) (hE a b c e ha hb hc he) h
      (hR m (-e) (-a) hm (isGeneric_neg he) (isGeneric_neg ha))
      (hR (-m) b (-c) (isGeneric_neg hm) hb (isGeneric_neg hc))
  have h₃ : ∀ {a b b' c : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b) (hb' : IsGeneric b')
      (hc : IsGeneric c), R a b' c + R a b c = p a * (p b' + p b) := by
    intro a b b' c ha hb hb' hc
    refine neg_one_pow_val_injective ?_
    rw [← neg_one_pow_val_add]
    exact middle_mul_eq_pow (hR a b c ha hb hc) (hR a b' c ha hb' hc) hs ht ha hb hb' hc
  have h₄ : ∀ {a a' b c : Fin d → ℝ} (ha : IsGeneric a) (ha' : IsGeneric a') (hb : IsGeneric b)
      (hc : IsGeneric c), R a' b c + R a b c + K a' a = (p a + p b + p c + d) * (p a' + p a) := by
    intro a a' b c ha ha' hb hc
    refine neg_one_pow_val_injective ?_
    rw [← neg_one_pow_val_add, ← neg_one_pow_val_add]
    exact first_mul_eq_pow (hR a b c ha hb hc) (hR a' b c ha' hb hc) hs ht ha ha' hb hc
      (neg_one_pow_eq_or ℤ _) (hK a' a ha' ha)
  have h₅ : ∀ {a b c c' : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
      (hc' : IsGeneric c'),
      R a b c' + R a b c + K (-c') (-c) = (p a + p c + d) * (p c' + p c) := by
    intro a b c c' ha hb hc hc'
    refine neg_one_pow_val_injective ?_
    rw [← neg_one_pow_val_add, ← neg_one_pow_val_add]
    exact last_mul_eq_pow (hR a b c ha hb hc) (hR a b c' ha hb hc') hs ht ha hb hc hc'
      (neg_one_pow_eq_or ℤ _) (by
        simpa only [neg_neg] using hK (-c') (-c) (isGeneric_neg hc') (isGeneric_neg hc))
  have sq : ∀ x : ZMod 2, x * x = x := by decide
  have h₆ : ∀ {a' a : Fin d → ℝ} (ha' : IsGeneric a') (ha : IsGeneric a),
      K a' a = K a' o + K a o + p a * (p a' + p a) := by
    intro a' a ha' ha
    have e₁ := h₁ ha' ha go go go _ (hK a' a ha' ha)
    have e₂ := h₁ ha' go go go go _ (hK a' o ha' go)
    have e₃ := h₁ ha go go go go _ (hK a o ha go)
    rw [po] at e₁ e₂ e₃
    linear_combination (norm := (ring_nf; reduce_mod_char)) e₁ + e₂ + e₃
  have ko : K o o = 0 := by
    have e := h₆ go go
    rw [po] at e
    linear_combination (norm := (ring_nf; reduce_mod_char)) e
  have h₇ : ∀ {a : Fin d → ℝ} (ha : IsGeneric a), K (-a) (-o) = K a o + p a := by
    intro a ha
    have e := h₁ (isGeneric_neg ha) gn go go go (K o a) (by
      simpa only [neg_neg] using flipSign_symm go ha (neg_one_pow_eq_or ℤ _) (hK o a go ha))
    have e' := h₁ (isGeneric_neg ha) gn go go go _ (hK (-a) (-o) (isGeneric_neg ha) gn)
    have e'' := h₆ go ha
    rw [ko, po] at e''
    linear_combination (norm := (ring_nf; reduce_mod_char)) e + e' + e'' + sq (p a)
  -- the last, the third and the second end
  have l₄ : ∀ {a b c e : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
      (he : IsGeneric e), E a b c e + E a b c o = K e o + p e + (p a + d) * p e := by
    intro a b c e ha hb hc he
    have e₁ := h₂ ha hb hc he go
    have e₂ := h₂ ha hb hc go go
    have e₃ := h₁ (isGeneric_neg he) gn ha hb (isGeneric_neg hc) _
      (hK (-e) (-o) (isGeneric_neg he) gn)
    have e₄ := h₃ go gn (isGeneric_neg he) (isGeneric_neg ha)
    have e₅ := h₇ he
    simp only [pn ha, pn hc, pn he, pn go, po] at e₁ e₂ e₃ e₄
    linear_combination (norm := (ring_nf; reduce_mod_char)) e₁ + e₂ + e₃ + e₄ + e₅
  have l₃ : ∀ {a b c e : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
      (he : IsGeneric e), E a b c e + E a b o e = (p a + d) * p c := by
    intro a b c e ha hb hc he
    have nc := isGeneric_neg hc
    have ne := isGeneric_neg he
    have e₁ := h₂ ha hb hc he go
    have e₂ := h₂ ha hb go he go
    have e₃ := l₄ ne ha hb nc
    have e₄ := l₄ ne ha hb gn
    have e₅ := h₅ gn hb gn nc
    have e₆ := h₆ nc gn
    have e₇ := h₇ hc
    simp only [pn hc, pn he, pn ha, pn go, po, neg_neg] at e₁ e₂ e₃ e₄ e₅ e₆
    linear_combination (norm := (ring_nf; reduce_mod_char)) e₁ + e₂ + e₃ + e₄ + e₅ + e₆ + e₇
  have l₂ : ∀ {a b c e : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
      (he : IsGeneric e), E a b c e + E a o c e = p a * p b := by
    intro a b c e ha hb hc he
    have nc := isGeneric_neg hc
    have ne := isGeneric_neg he
    have e₁ := h₂ ha hb hc he go
    have e₂ := h₂ ha go hc he go
    have e₃ := l₃ ne ha hb nc
    have e₄ := h₃ gn go hb nc
    simp only [pn ha, pn he, pn go, po] at e₁ e₂ e₃ e₄
    linear_combination (norm := (ring_nf; reduce_mod_char)) e₁ + e₂ + e₃ + e₄
  have k₁ : ∀ {a : Fin d → ℝ}, IsGeneric a → K (shiftEnd 1 a) o = K a o := fun {a} ha => by
    have ha₁ := ha.shiftEnd 1
    have e₁ := h₁ ha ha₁ go go go 0 fun S g hS hg => by
      have hS' : IsPotential (-shiftEnd 1 a) (-a) (flipField S) := isPotential_flip hS
      have hg' : IsModelFraming (g.transport (flipOut d) (flipBack d)) (flipField S) :=
        (flipChange d).isFraming ⟨((stripModel d).realises _ _ S ha ha₁ hS).isLinearMap,
          fun u hu => ((stripModel d).realises _ _ S ha ha₁ hS).mapsTo ⟨u, hu⟩,
          fun _ hu => modelOperator_flip hu⟩ hg
      rw [flipSign_shiftEnd_one hs hins ha hS' hg', flipSign, flipField_flipField,
        transport_flip_flip]
      simp
    have e₂ := h₁ ha go go go go _ (hK a o ha go)
    have e₃ := h₁ ha₁ go go go go _ (hK _ o ha₁ go)
    rw [show p (shiftEnd 1 a) = p a from endParity_shiftEnd 1 a] at e₁ e₃
    linear_combination (norm := (ring_nf; reduce_mod_char)) e₁ + e₂ + e₃
  have kn : ∀ (n : ℤ) (a : Fin d → ℝ), IsGeneric a → K (shiftEnd n a) o = K a o := fun n => by
    induction n using Int.induction_on with
    | zero => exact fun a _ => by rw [shiftEnd_zero]
    | succ n ih => exact fun a ha => by rw [add_comm, ← shiftEnd_add, k₁ (ha.shiftEnd n), ih a ha]
    | pred n ih =>
      intro a ha
      rw [← k₁ (ha.shiftEnd _), shiftEnd_add, show 1 + (-(n : ℤ) - 1) = -n by ring, ih a ha]
  refine ⟨E o o o o, R o o o, K (-o) o, fun a => K a o, kn, fun a ha => ?_,
    fun a' a ha' ha S g hS hg => ?_, fun a b c e ha hb hc he => ?_, fun a b c ha hb hc => ?_⟩
  · have e := h₆ (isGeneric_neg ha) gn
    simp only [pn ha, pn go, po] at e
    linear_combination (norm := (ring_nf; reduce_mod_char)) e + h₇ ha
  · rw [← h₆ ha' ha]
    exact hK a' a ha' ha S g hS hg
  · have e₁ := h₁ ha go hb hc he _ (hK a o ha go)
    have e₂ := l₄ go hb hc he
    have e₃ := l₃ go hb hc go
    have e₄ := l₂ go hb go go
    rw [po] at e₁ e₂ e₃ e₄
    convert hE a b c e ha hb hc he using 3
    linear_combination (norm := (ring_nf; reduce_mod_char)) e₁ + e₂ + e₃ + e₄
  · have e₁ := h₄ go ha hb hc
    have e₂ := h₅ go hb go hc
    have e₃ := h₃ go go hb go
    have e₄ := h₇ hc
    rw [po] at e₁ e₂ e₃
    convert hR a b c ha hb hc using 3
    linear_combination (norm := (ring_nf; reduce_mod_char)) e₁ + e₂ + e₃ + e₄

end FurtherProofs.IntegralNaturality
