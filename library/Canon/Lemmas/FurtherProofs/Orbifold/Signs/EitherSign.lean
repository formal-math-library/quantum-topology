/-
Signs of the operators over the cylinder over a three-orbifold, at ends of either sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SliceSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SliceTransposed

/-!
# Signs at ends of either sign over orbifolds

At an end of the sign `-1` the earlier times of the cylinder lie further out.  So if the cylinder is
cut, the piece with the later times stands first.  Signs in normal form for this order give the
signs at ends of the sign `1`.  There one more sign comes from the order of the pieces.  It belongs
to degrees of the limits, whose sums are the parities of the operators.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.multiplies_endSigns_lines`: **the signs at ends of either
  sign** multiply.
* `FurtherProofs.Orbifold.SliceDatum.isMultiple_endSigns`: gauge transformations keep them.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open InstantonKnot (BorderFunction HasParity ImaginaryForm IsMultiple IsNormalLine Multiplies Orients
  carried complexSigns corner_carried endSigns isInvertible_carried
  isMultiple_carried_endSigns_of_neg isMultiple_endSigns_of_neg multiplies_endSigns_of_neg
  orients_endSigns_of_neg)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {v : N.UnitForm}

variable (hN : N.term.IsRegular) {ε : ℝ} (hε : ε * ε = 1)

section Lines

variable {𝓛 : Type*} {β : 𝓛 → N.ZeroTerm} (hβ : ∀ s, (N.line (.const ℝ (β s))).IsInvertible)

section Cuts

variable {a : ℝ} {r s t : 𝓛} {χ : ℤ} {σ₀ σ₁ σ₂ : BorderFunction
    N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
  (h₀ : Orients (N.lines ε (β r) (β t)) σ₀) (h₁ : Orients (N.lines ε (β r) (β s)) σ₁)
  (h₂ : Orients (N.lines ε (β s) (β t)) σ₂)
  (h : Multiplies atTop (N.cuts ε hε a) χ (N.lines ε (β r) (β t)) σ₀ (N.lines ε (β r) (β s)) σ₁
    (N.lines ε (β s) (β t)) σ₂)

include hβ h₀ h₁ h₂ h

/-- Signs which multiply at one place of the cut do so at all places. -/
private theorem multiplies_cuts (a' : ℝ) :
    Multiplies atTop (N.cuts ε hε a') χ (N.lines ε (β r) (β t)) σ₀ (N.lines ε (β r) (β s)) σ₁
      (N.lines ε (β s) (β t)) σ₂ :=
  have hG := isGlueing_lines hε hβ a r s t
  h.of_areMoved hG.isExhausting (areMoved_cuts hε a a') (areKept_lines hε hG.whole h₀)
    (areKept_lines hε hG.first h₁) (areKept_lines hε hG.second h₂)

/-- The cylinder is read backwards. -/
private theorem multiplies_cuts_neg {ε' : ℝ} (h' : ε' = -ε) (hε' : ε' * ε' = 1) {e₁ e₂ : ZMod 2}
    (he₁ : HasParity (N.lines ε (β r) (β s)) e₁) (he₂ : HasParity (N.lines ε (β s) (β t)) e₂)
    {χ' : ℤ} (hχ' : (-1) ^ (e₁ * e₂).val * χ = χ') (a' : ℝ) :
    Multiplies atTop (N.cuts ε' hε' a') χ' (N.lines ε' (β t) (β r)) σ₀ (N.lines ε' (β t) (β s)) σ₂
      (N.lines ε' (β s) (β r)) σ₁ := by
  subst h' hχ'
  have hG := isGlueing_lines hε hβ a' r s t
  have h' := hG.multiplies_swap h₀ he₁ he₂ (multiplies_cuts hε hβ h₀ h₁ h₂ h a')
  rw [lines_neg, lines_neg, lines_neg]
  exact h'.of_areMoved hG.swap.isExhausting (areMoved_cuts_neg hε hε' a')
    (areKept_lines hε hG.whole h₀) (areKept_lines hε hG.second h₂) (areKept_lines hε hG.first h₁)

end Cuts

variable {d : 𝓛 → ZMod 2} (hd : ∀ s t, HasParity (N.lines 1 (β s) (β t)) (d s + d t))

include hε hd in
/-- The parities of the operators at an end of either sign. -/
theorem hasParity_lines (s t : 𝓛) : HasParity (N.lines ε (β s) (β t)) (d s + d t) := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · exact hd s t
  · rw [lines_neg, add_comm (d s)]
    exact hd t s

variable {h : (-1 : ℝ) * -1 = 1} {σ : 𝓛 → 𝓛 → BorderFunction
    N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
  (h₀ : ∀ s t, Orients (N.lines (-1) (β s) (β t)) (σ s t))
  (h₁ : ∀ r s t, ∀ᶠ a : Ioi (0 : ℝ) in atTop, Multiplies atTop (N.cuts (-1) h a) 1
    (N.lines (-1) (β r) (β t)) (σ r t) (N.lines (-1) (β r) (β s)) (σ r s)
      (N.lines (-1) (β s) (β t)) (σ s t))

include hβ h₀ h₁

/-- The signs multiply at ends of the sign `-1`, wherever the cylinder is cut. -/
private theorem multiplies_neg_one (a : ℝ) (r s t : 𝓛) : Multiplies atTop (N.cuts (-1) h a) 1
    (N.lines (-1) (β r) (β t)) (σ r t) (N.lines (-1) (β r) (β s)) (σ r s)
      (N.lines (-1) (β s) (β t)) (σ s t) :=
  multiplies_cuts h hβ (h₀ r t) (h₀ r s) (h₀ s t) (h₁ r s t).exists.choose_spec a

include hd

/-- The signs multiply at ends of the sign `1`. -/
private theorem multiplies_one (h' : (1 : ℝ) * 1 = 1) (a : ℝ) (r s t : 𝓛) :
    Multiplies atTop (N.cuts 1 h' a) ((-1) ^ ((d r + d s) * (d s + d t)).val)
      (N.lines (-1) (β t) (β r)) (σ t r) (N.lines (-1) (β s) (β r)) (σ s r)
        (N.lines (-1) (β t) (β s)) (σ t s) := by
  rw [lines_neg, lines_neg, lines_neg]
  exact multiplies_cuts_neg h hβ (h₀ t r) (h₀ t s) (h₀ s r) (multiplies_neg_one hβ h₀ h₁ a t s r)
    (neg_neg 1).symm h' (hasParity_lines h hd t s) (hasParity_lines h hd s r)
      (by rw [mul_one, mul_comm, add_comm (d s), add_comm (d t)]) a

/-- **The signs at an end of either sign multiply** for any limits. -/
theorem multiplies_endSigns_lines (a : ℝ) (r s t : 𝓛) : Multiplies atTop (N.cuts ε hε a)
    (if ε = 1 then (-1) ^ ((d r + d s) * (d s + d t)).val else 1)
    (N.lines ε (β r) (β t)) (endSigns ε σ r t) (N.lines ε (β r) (β s)) (endSigns ε σ r s)
    (N.lines ε (β s) (β t)) (endSigns ε σ s t) :=
  multiplies_endSigns_of_neg (𝒟 := fun ε _ (s t : 𝓛) => N.lines ε (β s) (β t))
    (P := fun ε hε => N.cuts ε hε a) hε (fun _ _ _ _ => lines_neg)
    (fun _ => multiplies_neg_one hβ h₀ h₁ a r s t)
    fun _ h' => multiplies_one hβ hd h₀ h₁ h' a r s t

end Lines

variable {d : Label v → ZMod 2} (hd : ∀ s t : Label v, HasParity (N.lines 1 s.term t.term)
  (d s + d t))

include hN hd in
/-- Gauge transformations keep the degrees of the limits. -/
theorem degree_smul (hd' : ∀ β β' : ComplexTerm v, d (.inr β) = d (.inr β'))
    (g : N.bundle.gaugeGroup) (s : Label v) : d (g • s) = d s := by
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
  multiplies_endSigns_lines hε (Label.isInvertible_line hN) hd hσ.orients hσ.multiplies a r s t

end Ends

end FurtherProofs.Orbifold.SliceDatum
