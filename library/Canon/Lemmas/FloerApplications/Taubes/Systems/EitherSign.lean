/-
Coherent signs on the cylinder at ends of either sign.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.Signs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineTransposed

/-!
# Signs on the cylinder at ends of either sign

At an end of the sign `-1` the earlier times of the cylinder lie further out, and at an end of the
sign `1` the later ones.  Coherent signs on the cylinder belong to ends of both signs.  At an end of
the sign `1` one more sign comes from the order of the pieces.

## Main definition

* `FarFloer.Taubes.endLoops s A B`: the operators over the cylinder at an end of the sign `s`.

## Main result

* `FarFloer.Taubes.AreLoopSigns.multiplies_endSigns`: **the signs multiply** at ends of either sign.
-/

open Complex Filter Set
open FurtherProofs.InstantonKnot
open MetricFrame.End (laterPieces)

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {ε : ℝ} (hε : ε * ε = 1)

/-- The operators over the cylinder that tend to `A` towards the surface and to `B` away from it, at
an end of the sign `ε`. -/
def endLoops (A B : Loop) : Set (CylinderSobolev →L[ℝ] CylinderSquare) :=
  circleBundle.lineOperators (Ψ := circleMetric.cylinderEnd ε hε)
    (.trivial circleMetric.cylinder ℂ) ![.id ℝ ℂ, mulI] (.id ℝ ℂ) (.id ℝ ℂ) (loopTerm A.1)
      (loopTerm B.1)

/-- Translations of the trivial bundle over the cylinder. -/
theorem isIdentification_cylinder (c : ℝ) : (MetricBundle.trivial circleMetric.cylinder
    ℂ).IsIdentification (.trivial circleMetric.cylinder ℂ) (translate Circle c) :=
  (circleMetric.isIdentification_translate c).trivial

/-- The cylinder is cut at an end of the sign `ε`. -/
def endPieces (a : ℝ) : Ioi (0 : ℝ) → Pieces CylinderSobolev CylinderSquare
    (CylinderSobolev × CylinderSobolev) (CylinderSquare × CylinderSquare) :=
  laterPieces (Ψ := circleMetric.cylinderEnd ε hε) ℂ isIdentification_cylinder a

theorem isGlueing_endLoops (a : ℝ) (A B C : Loop) :
    IsGlueing atTop (endPieces hε a) (endLoops hε A C) (endLoops hε A B) (endLoops hε B C) :=
  MetricBundle.isGlueing_lineOperators (Ψ := circleMetric.cylinderEnd ε hε) (F := circleBundle)
    isIdentification_cylinder (β := fun A : Loop => loopTerm A.1)
    (fun A => exists_loopTerm.choose_spec.2.2 A.1 A.2.1 A.2.2) a A B C

/-- A cylinder that is read backwards. -/
theorem endLoops_neg (hε' : -ε * -ε = 1) (A B : Loop) :
    endLoops hε' A B = endLoops hε B A :=
  MetricBundle.lineOperators_neg (T := circleMetric) (hε := hε) (F := circleBundle)
    (F' := .trivial circleMetric.cylinder ℂ) (γ := ![.id ℝ ℂ, mulI]) (L := .id ℝ ℂ) (L' := .id ℝ ℂ)
    hε' (loopTerm A.1) (loopTerm B.1)

section Cuts

variable {A B C : Loop} {σ σ₁ σ₂ : BorderFunction CylinderSobolev CylinderSquare} {χ : ℤ}

/-- Translations keep the signs. -/
private theorem areKept_endLoops (h : IsOperatorClass (endLoops hε A B))
    (hσ : Orients (endLoops hε A B) σ) :
    AreKept (MetricFrame.translations isIdentification_cylinder ℂ) (endLoops hε A B) σ := by
  rintro _ ⟨c, rfl⟩
  exact MetricBundle.keepsSigns_lineOperators (Ψ := circleMetric.cylinderEnd ε hε)
    (F := circleBundle) isIdentification_cylinder h hσ c

variable {a : ℝ} (h₀ : Orients (endLoops hε A C) σ) (h₁ : Orients (endLoops hε A B) σ₁)
  (h₂ : Orients (endLoops hε B C) σ₂) (h : Multiplies atTop (endPieces hε a) χ (endLoops hε A C) σ
    (endLoops hε A B) σ₁ (endLoops hε B C) σ₂)

include h₀ h₁ h₂ h

/-- Signs that multiply at one place of the cut do so at all places. -/
private theorem multiplies_endPieces (a' : ℝ) : Multiplies atTop (endPieces hε a') χ
    (endLoops hε A C) σ (endLoops hε A B) σ₁ (endLoops hε B C) σ₂ :=
  have hG := isGlueing_endLoops hε a A B C
  h.of_areMoved hG.isExhausting (MetricFrame.areMoved_linePieces _ _ hε a a')
    (areKept_endLoops hε hG.whole h₀) (areKept_endLoops hε hG.first h₁)
      (areKept_endLoops hε hG.second h₂)

/-- The cylinder is read backwards. -/
private theorem multiplies_endPieces_neg {ε' : ℝ} (hε' : ε' * ε' = 1) (h' : ε' = -ε)
    {e₁ e₂ : ZMod 2} (he₁ : HasParity (endLoops hε A B) e₁) (he₂ : HasParity (endLoops hε B C) e₂)
    (a' : ℝ) : Multiplies atTop (endPieces hε' a') ((-1) ^ (e₁ * e₂).val * χ) (endLoops hε A C) σ
      (endLoops hε B C) σ₂ (endLoops hε A B) σ₁ := by
  subst h'
  have hG := isGlueing_endLoops hε a' A B C
  exact (hG.multiplies_swap h₀ he₁ he₂ (multiplies_endPieces hε h₀ h₁ h₂ h a')).of_areMoved
    hG.isExhausting.swap (MetricFrame.areMoved_linePieces_neg _ _ hε hε' a')
      (areKept_endLoops hε hG.whole h₀) (areKept_endLoops hε hG.second h₂)
        (areKept_endLoops hε hG.first h₁)

end Cuts

namespace AreLoopSigns

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (h : AreLoopSigns σ₀ d)

include h

/-- The signs at an end of the sign `-1`. -/
private theorem of_neg_one (h' : (-1 : ℝ) * -1 = 1) :
    (∀ A B, Orients (endLoops h' A B) (σ₀ A.1 B.1)) ∧
    (∀ A B C, ∃ a, Multiplies atTop (endPieces h' a) 1 (endLoops h' A C) (σ₀ A.1 C.1)
      (endLoops h' A B) (σ₀ A.1 B.1) (endLoops h' B C) (σ₀ B.1 C.1)) ∧
    (∀ A B, HasParity (endLoops h' A B) (d A.1 + d B.1)) ∧
    ∀ A B : Loop, (∀ t z, A.1 t (I * z) = I * A.1 t z) → (∀ t z, B.1 t (I * z) = I * B.1 t z) →
      IsMultiple 1 (endLoops h' A B) (σ₀ A.1 B.1)
        (complexSigns (jetsI circleMetric.cylinder) (squareI circleMetric.cylinder)) := by
  have h1 : (((-1 : ℤˣ) : ℤ) : ℝ) = -1 := by simp
  have h2 : (((-1 : ℤˣ) : ℤ) : ℝ) * (((-1 : ℤˣ) : ℤ) : ℝ) = 1 := by simp
  have h3 (A B : Loop) : Orients (endLoops h2 A B) (σ₀ A.1 B.1) := h.isNormalLine.orients A B
  have h4 (A B C : Loop) : ∃ a, Multiplies atTop (endPieces h2 a) 1 (endLoops h2 A C) (σ₀ A.1 C.1)
      (endLoops h2 A B) (σ₀ A.1 B.1) (endLoops h2 B C) (σ₀ B.1 C.1) :=
    ⟨_, (h.isNormalLine.multiplies A B C).exists.choose_spec⟩
  have h5 (A B : Loop) : HasParity (endLoops h2 A B) (d A.1 + d B.1) := h.hasParity A B
  have h6 (A B : Loop) (hA : ∀ t z, A.1 t (I * z) = I * A.1 t z)
      (hB : ∀ t z, B.1 t (I * z) = I * B.1 t z) : IsMultiple 1 (endLoops h2 A B) (σ₀ A.1 B.1)
        (complexSigns (jetsI circleMetric.cylinder) (squareI circleMetric.cylinder)) :=
    h.isNormalLine.eq_given hA hB
  generalize (((-1 : ℤˣ) : ℤ) : ℝ) = ε at *
  subst h1
  exact ⟨h3, h4, h5, h6⟩

/-- The signs at an end of either sign are an orientation. -/
theorem orients_endSigns (A B : Loop) :
    Orients (endLoops hε A B) (endSigns ε (fun A B : Loop => σ₀ A.1 B.1) A B) :=
  orients_endSigns_of_neg (𝒟 := fun _ hε => endLoops hε) hε
    (fun h h' _ _ => endLoops_neg h' h _ _) (fun h' => (h.of_neg_one h').1) A B

/-- The parities at an end of either sign. -/
theorem hasParity_endLoops (A B : Loop) : HasParity (endLoops hε A B) (d A.1 + d B.1) := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · have h1 : (-1 : ℝ) * -1 = 1 := by norm_num
    rw [← endLoops_neg hε h1, add_comm (d A.1)]
    exact (h.of_neg_one h1).2.2.1 B A
  · exact (h.of_neg_one hε).2.2.1 A B

/-- The signs at an end of either sign are the complex ones for complex linear limits. -/
theorem isMultiple_endSigns {A B : Loop} (hA : ∀ t z, A.1 t (I * z) = I * A.1 t z)
    (hB : ∀ t z, B.1 t (I * z) = I * B.1 t z) :
    IsMultiple 1 (endLoops hε A B) (endSigns ε (fun A B : Loop => σ₀ A.1 B.1) A B)
      (complexSigns (jetsI circleMetric.cylinder) (squareI circleMetric.cylinder)) :=
  isMultiple_endSigns_of_neg (𝒟 := fun _ hε => endLoops hε) hε
    (fun h h' _ _ => endLoops_neg h' h _ _) (fun h' => (h.of_neg_one h').2.2.2 A B hA hB)
      fun h' => (h.of_neg_one h').2.2.2 B A hB hA

/-- The signs multiply at ends of the sign `-1`, wherever the cylinder is cut. -/
private theorem multiplies_neg_one (h' : (-1 : ℝ) * -1 = 1) (a : ℝ) (A B C : Loop) :
    Multiplies atTop (endPieces h' a) 1 (endLoops h' A C) (σ₀ A.1 C.1) (endLoops h' A B)
      (σ₀ A.1 B.1) (endLoops h' B C) (σ₀ B.1 C.1) :=
  have h1 := (h.of_neg_one h').1
  multiplies_endPieces h' (h1 A C) (h1 A B) (h1 B C) ((h.of_neg_one h').2.1 A B C).choose_spec a

/-- **The signs at an end of either sign multiply**, wherever the cylinder is cut. -/
theorem multiplies_endSigns (a : ℝ) (A B C : Loop) : Multiplies atTop (endPieces hε a)
    (if ε = 1 then (-1) ^ ((d A.1 + d B.1) * (d B.1 + d C.1)).val else 1)
    (endLoops hε A C) (endSigns ε (fun A B : Loop => σ₀ A.1 B.1) A C)
    (endLoops hε A B) (endSigns ε (fun A B : Loop => σ₀ A.1 B.1) A B)
    (endLoops hε B C) (endSigns ε (fun A B : Loop => σ₀ A.1 B.1) B C) :=
  multiplies_endSigns_of_neg (𝒟 := fun _ hε => endLoops hε) (P := fun _ hε => endPieces hε a) hε
    (fun h h' _ _ => endLoops_neg h' h _ _) (fun h' => h.multiplies_neg_one h' a A B C)
    fun h' h'' => by
      have h1 : (-1 : ℤ) ^ ((d A.1 + d B.1) * (d B.1 + d C.1)).val =
          (-1) ^ ((d C.1 + d B.1) * (d B.1 + d A.1)).val * 1 := by
        rw [mul_one, mul_comm, add_comm (d A.1), add_comm (d C.1)]
      have h2 := (h.of_neg_one h').1
      rw [h1]
      exact multiplies_endPieces_neg h' (h2 C A) (h2 C B) (h2 B A)
        (h.multiplies_neg_one h' a C B A) h'' (neg_neg 1).symm (h.hasParity_endLoops h' C B)
          (h.hasParity_endLoops h' B A) a

end AreLoopSigns

end FarFloer.Taubes
