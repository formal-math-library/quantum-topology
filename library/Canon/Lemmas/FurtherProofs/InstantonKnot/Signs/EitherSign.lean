/-
Signs of the operators over the cylinder over a slice, at ends of either sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceTransposed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeightedLabels

/-!
# Signs at ends of either sign

At an end of the sign `-1` the earlier times of the cylinder lie further out.  So if the cylinder is
cut, the piece with the later times stands first.  The normal form of the signs exists for this
order, too, and it gives the signs at ends of the sign `1`.  There one more sign comes from the
order of the pieces.  It belongs to degrees of the limits, whose sums are the parities of the
operators.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.exists_isNormalLine_neg`: **the normal form** of the
  signs, with the later piece in the first place.
* `FurtherProofs.InstantonKnot.SliceDatum.multiplies_endSigns`: **the signs at ends of either
  sign** multiply.
* `FurtherProofs.InstantonKnot.SliceDatum.isMultiple_endSigns`: gauge transformations keep them.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

section Abstract

variable {𝓛 E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The signs `σ`, read backwards and changed for the other order of the pieces.  The limits have
the degrees `d`. -/
private def reversedSigns (d : 𝓛 → ZMod 2) (σ : 𝓛 → 𝓛 → BorderFunction E F) (s t : 𝓛) :
    BorderFunction E F :=
  ⟨fun S => (-1) ^ (d t * (d t + d s)).val * σ t s S⟩

private theorem isMultiple_reversedSigns (d : 𝓛 → ZMod 2) (σ : 𝓛 → 𝓛 → BorderFunction E F)
    (𝒟 : Set (E →L[ℝ] F)) (s t : 𝓛) :
    IsMultiple ((-1) ^ (d t * (d t + d s)).val) 𝒟 (σ t s) (reversedSigns d σ s t) :=
  fun _ _ _ _ _ => rfl

private theorem reversedSigns_carried {d : 𝓛 → ZMod 2} {σ : 𝓛 → 𝓛 → BorderFunction E F}
    {𝒟 𝒟' : Set (E →L[ℝ] F)} {s t s' t' : 𝓛} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
    (h : IsMultiple 1 𝒟 (σ t s) ((σ t' s').carried a b)) (h𝒟 : 𝒟' = 𝒟) (hs : d s' = d s)
    (ht : d t' = d t) :
    IsMultiple 1 𝒟' (reversedSigns d σ s t) ((reversedSigns d σ s' t').carried a b) := by
  subst h𝒟
  intro p q S hS i
  change (-1) ^ (d t' * (d t' + d s')).val * (σ t' s').carried a b S =
    1 * ((-1) ^ (d t * (d t + d s)).val * σ t s S)
  rw [h S hS i, hs, ht, one_mul, one_mul]

private theorem reversedSigns_eq {d : 𝓛 → ZMod 2} {σ : 𝓛 → 𝓛 → BorderFunction E F}
    {𝒟 𝒟' : Set (E →L[ℝ] F)} {s t : 𝓛} {τ : BorderFunction E F} (h : IsMultiple 1 𝒟 (σ t s) τ)
    (h𝒟 : 𝒟' = 𝒟) (hst : d s = d t) : IsMultiple 1 𝒟' (reversedSigns d σ s t) τ := by
  subst h𝒟
  intro p q S hS i
  change _ = 1 * ((-1) ^ (d t * (d t + d s)).val * σ t s S)
  rw [h S hS i, hst, CharTwo.add_self_eq_zero, mul_zero, ZMod.val_zero, pow_zero, one_mul, one_mul]

private theorem pow_val_mul_self (a : ZMod 2) : (-1 : ℤ) ^ a.val * (-1) ^ a.val = 1 := by
  revert a
  decide

private theorem pow_val_eq (a b c : ZMod 2) : (-1 : ℤ) ^ ((c + b) * (b + a)).val *
    ((-1) ^ (c * (c + a)).val * ((-1) ^ (c * (c + b)).val * (-1) ^ (b * (b + a)).val) * 1) = 1 := by
  revert a b c
  decide

end Abstract

namespace SliceDatum

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {v : N.UnitForm}

variable (hN : N.term.IsRegular) {ε : ℝ} (hε : ε * ε = 1)

section Cuts

variable {a : ℝ} {r s t : Label v} {χ : ℤ} {σ₀ σ₁ σ₂ : BorderFunction
    N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
  (h₀ : Orients (N.lines ε r.term t.term) σ₀) (h₁ : Orients (N.lines ε r.term s.term) σ₁)
  (h₂ : Orients (N.lines ε s.term t.term) σ₂)
  (h : Multiplies atTop (N.cuts ε hε a) χ (N.lines ε r.term t.term) σ₀ (N.lines ε r.term s.term)
    σ₁ (N.lines ε s.term t.term) σ₂)

include hN h₀ h₁ h₂ h

/-- Signs which multiply at one place of the cut do so at all places. -/
private theorem multiplies_cuts (a' : ℝ) :
    Multiplies atTop (N.cuts ε hε a') χ (N.lines ε r.term t.term) σ₀ (N.lines ε r.term s.term)
      σ₁ (N.lines ε s.term t.term) σ₂ :=
  have hG := isGlueing_lines hε (Label.isInvertible_line hN) a r s t
  h.of_areMoved hG.isExhausting (areMoved_cuts hε a a') (areKept_lines hε hG.whole h₀)
    (areKept_lines hε hG.first h₁) (areKept_lines hε hG.second h₂)

/-- The cylinder is read backwards. -/
private theorem multiplies_cuts_neg {ε' : ℝ} (h' : ε' = -ε) (hε' : ε' * ε' = 1) {e₁ e₂ : ZMod 2}
    (he₁ : HasParity (N.lines ε r.term s.term) e₁) (he₂ : HasParity (N.lines ε s.term t.term) e₂)
    {χ' : ℤ} (hχ' : (-1) ^ (e₁ * e₂).val * χ = χ') (a' : ℝ) :
    Multiplies atTop (N.cuts ε' hε' a') χ' (N.lines ε' t.term r.term) σ₀ (N.lines ε' t.term s.term)
      σ₂ (N.lines ε' s.term r.term) σ₁ := by
  subst h' hχ'
  have hG := isGlueing_lines hε (Label.isInvertible_line hN) a' r s t
  have h' := hG.multiplies_swap h₀ he₁ he₂ (multiplies_cuts hN hε h₀ h₁ h₂ h a')
  rw [lines_neg, lines_neg, lines_neg]
  exact h'.of_areMoved hG.swap.isExhausting (areMoved_cuts_neg hε hε' a')
    (areKept_lines hε hG.whole h₀) (areKept_lines hε hG.second h₂) (areKept_lines hε hG.first h₁)

end Cuts

variable {d : Label v → ZMod 2} (hd : ∀ s t : Label v, HasParity (N.lines 1 s.term t.term)
  (d s + d t))

include hε hd in
/-- The parities of the operators at an end of either sign. -/
theorem hasParity_lines (s t : Label v) : HasParity (N.lines ε s.term t.term) (d s + d t) := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · exact hd s t
  · rw [lines_neg, add_comm (d s)]
    exact hd t s

section Normal

variable (hd' : ∀ β β' : ComplexTerm v, d (.inr β) = d (.inr β'))

include hN hd hd'

/-- Gauge transformations keep the degrees of the limits. -/
theorem degree_smul (g : N.bundle.gaugeGroup) (s : Label v) : d (g • s) = d s := by
  obtain ⟨β⟩ := (inferInstance : Nonempty (ComplexTerm v))
  obtain ⟨p, q, S, hS, i⟩ :=
    (isGlueing_lines (one_mul 1) (Label.isInvertible_line hN) 0 s s
      (.inr β : Label v)).second.exists_isInvertible
  have h1 : ((p + q : ℕ) : ZMod 2) = d (g • s) + d (g • (.inr β : Label v)) :=
    hd _ _ (S := carried (N.conjugateJets g) (N.conjugateLp g) S)
      (by rw [corner_carried]; exact Label.conjugate_mem_lines g hS) (isInvertible_carried i)
  have h2 : d (g • (.inr β : Label v)) = d (.inr β) := hd' (g • β) β
  rw [hd s (.inr β) hS i, h2] at h1
  exact (add_right_cancel h1).symm

variable {σ : Label v → Label v → BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}

omit hd' in
/-- The signs multiply if the cylinder is read backwards. -/
private theorem multiplies_reversedSigns (h : (-1 : ℝ) * -1 = 1)
    (h₀ : ∀ s t : Label v, Orients (N.lines 1 s.term t.term) (σ s t)) {r s t : Label v}
    (hσ : ∀ᶠ a : Ioi (0 : ℝ) in atTop, Multiplies atTop (N.cuts 1 (one_mul 1) a) 1
      (N.lines 1 t.term r.term) (σ t r) (N.lines 1 t.term s.term) (σ t s)
        (N.lines 1 s.term r.term) (σ s r)) (a' : ℝ) :
    Multiplies atTop (N.cuts (-1) h a') 1 (N.lines (-1) r.term t.term) (reversedSigns d σ r t)
      (N.lines (-1) r.term s.term) (reversedSigns d σ r s) (N.lines (-1) s.term t.term)
        (reversedSigns d σ s t) := by
  have h1 (s t : Label v) : Orients (N.lines 1 t.term s.term) (reversedSigns d σ s t) :=
    (h₀ t s).of_isMultiple (isMultiple_reversedSigns d σ _ s t) (pow_val_mul_self _)
  have hG := isGlueing_lines (one_mul 1) (Label.isInvertible_line hN) hσ.exists.choose t s r
  have h2 := hG.multiplies_of_isMultiple hσ.exists.choose_spec
    (isMultiple_reversedSigns d σ _ r t) (isMultiple_reversedSigns d σ _ s t)
      (isMultiple_reversedSigns d σ _ r s) (pow_val_mul_self _) (pow_val_mul_self _)
  exact multiplies_cuts_neg hN (one_mul 1) (h1 r t) (h1 s t) (h1 r s) h2 rfl h (hd t s) (hd s r)
    (pow_val_eq _ _ _) a'

/-- **The normal form of the signs** with the later piece in the first place. -/
theorem exists_isNormalLine_neg (h : (-1 : ℝ) * -1 = 1) : ∃ σ, IsNormalLine atTop
    (fun a : Ioi (0 : ℝ) => N.cuts (-1) h a) (fun s t : Label v => N.lines (-1) s.term t.term)
    N.conjugateJets N.conjugateLp (range .inr)
    (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ :=
  (exists_isNormalLine hN v).elim fun σ hσ => ⟨reversedSigns d σ,
    { orients := fun s t => (congrArg (Orients · _) lines_neg).mpr
        ((hσ.orients t s).of_isMultiple (isMultiple_reversedSigns d σ _ s t) (pow_val_mul_self _))
      multiplies := fun r s t => .of_forall fun a =>
        multiplies_reversedSigns hN hd h hσ.orients (hσ.multiplies t s r) a
      isKept := fun g s t => reversedSigns_carried (hσ.isKept g t s) lines_neg
        (degree_smul hN hd hd' g s) (degree_smul hN hd hd' g t)
      eq_given := fun hs ht => reversedSigns_eq (hσ.eq_given ht hs) lines_neg
        (hs.elim fun β hβ => ht.elim fun β' hβ' => hβ ▸ hβ' ▸ hd' β β') }⟩

end Normal

section Reversed

variable {h : (-1 : ℝ) * -1 = 1} {σ : Label v → Label v → BorderFunction
    N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
  (h₀ : ∀ s t : Label v, Orients (N.lines (-1) s.term t.term) (σ s t))
  (h₁ : ∀ r s t : Label v, ∀ᶠ a : Ioi (0 : ℝ) in atTop, Multiplies atTop (N.cuts (-1) h a) 1
    (N.lines (-1) r.term t.term) (σ r t) (N.lines (-1) r.term s.term) (σ r s)
      (N.lines (-1) s.term t.term) (σ s t))

include hN h₀ h₁

/-- The signs multiply at ends of the sign `-1`, wherever the cylinder is cut. -/
private theorem multiplies_neg_one (a : ℝ) (r s t : Label v) : Multiplies atTop (N.cuts (-1) h a) 1
    (N.lines (-1) r.term t.term) (σ r t) (N.lines (-1) r.term s.term) (σ r s)
      (N.lines (-1) s.term t.term) (σ s t) :=
  multiplies_cuts hN h (h₀ r t) (h₀ r s) (h₀ s t) (h₁ r s t).exists.choose_spec a

include hd

/-- The signs multiply at ends of the sign `1`. -/
private theorem multiplies_one (h' : (1 : ℝ) * 1 = 1) (a : ℝ) (r s t : Label v) :
    Multiplies atTop (N.cuts 1 h' a) ((-1) ^ ((d r + d s) * (d s + d t)).val)
      (N.lines (-1) t.term r.term) (σ t r) (N.lines (-1) s.term r.term) (σ s r)
        (N.lines (-1) t.term s.term) (σ t s) := by
  rw [lines_neg, lines_neg, lines_neg]
  exact multiplies_cuts_neg hN h (h₀ t r) (h₀ t s) (h₀ s r) (multiplies_neg_one hN h₀ h₁ a t s r)
    (neg_neg 1).symm h' (hasParity_lines h hd t s) (hasParity_lines h hd s r)
      (by rw [mul_one, mul_comm, add_comm (d s), add_comm (d t)]) a

end Reversed

section Ends

variable {h : (-1 : ℝ) * -1 = 1} {σ : Label v → Label v → BorderFunction
    N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
  (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) h a)
    (fun s t : Label v => N.lines (-1) s.term t.term) N.conjugateJets N.conjugateLp (range .inr)
    (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ)

include hε hσ

/-- The signs at an end of either sign are an orientation. -/
theorem orients_endSigns (s t : Label v) :
    Orients (N.lines ε s.term t.term) (endSigns ε σ s t) :=
  orients_endSigns_of_neg (𝒟 := fun ε _ (s t : Label v) => N.lines ε s.term t.term) hε
    (fun _ _ _ _ => lines_neg) (fun _ => hσ.orients) s t

/-- **Gauge transformations of the slice keep the signs** at an end of either sign. -/
theorem isMultiple_endSigns (g : N.bundle.gaugeGroup) (s t : Label v) :
    IsMultiple 1 (N.lines ε s.term t.term) (endSigns ε σ s t)
      ((endSigns ε σ (g • s) (g • t)).carried (N.conjugateJets g).symm
        (N.conjugateLp g).symm) :=
  isMultiple_carried_endSigns_of_neg (𝒟 := fun ε _ (s t : Label v) => N.lines ε s.term t.term) hε
    (fun _ _ _ _ => lines_neg) (fun _ => hσ.isKept g s t) fun _ => hσ.isKept g t s

/-- The signs at an end of either sign are the complex signs if both limits are complex linear. -/
theorem endSigns_eq_complexSigns (β β' : ComplexTerm v) :
    IsMultiple 1 (N.lines ε β.1 β'.1) (endSigns ε σ (.inr β) (.inr β'))
      (complexSigns v.jetStructure v.lpStructure) :=
  isMultiple_endSigns_of_neg (𝒟 := fun ε _ (s t : Label v) => N.lines ε s.term t.term) hε
    (fun _ _ _ _ => lines_neg) (s := .inr β) (t := .inr β')
    (fun _ => hσ.eq_given (mem_range_self β) (mem_range_self β'))
    fun _ => hσ.eq_given (mem_range_self β') (mem_range_self β)

include hN hd

/-- **The signs at an end of either sign multiply** wherever the cylinder is cut. -/
theorem multiplies_endSigns (a : ℝ) (r s t : Label v) : Multiplies atTop (N.cuts ε hε a)
    (if ε = 1 then (-1) ^ ((d r + d s) * (d s + d t)).val else 1)
    (N.lines ε r.term t.term) (endSigns ε σ r t) (N.lines ε r.term s.term) (endSigns ε σ r s)
    (N.lines ε s.term t.term) (endSigns ε σ s t) :=
  multiplies_endSigns_of_neg (𝒟 := fun ε _ (s t : Label v) => N.lines ε s.term t.term)
    (P := fun ε hε => N.cuts ε hε a) hε (fun _ _ _ _ => lines_neg)
    (fun _ => multiplies_neg_one hN hσ.orients hσ.multiplies a r s t)
    fun _ h' => multiplies_one hN hd hσ.orients hσ.multiplies h' a r s t

end Ends

end SliceDatum

end FurtherProofs.InstantonKnot
