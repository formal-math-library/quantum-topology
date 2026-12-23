/-
Signs over a cylinder which is read backwards at ends of the sign one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedClasses

/-!
# Signs of a cylinder at ends of either sign

At an end of the sign `-1` the earlier times of the cylinder lie further out, and at an end of the
sign `1` the later ones.  So signs of the operators over the cylinder with given limits belong to
ends of both signs: at an end of the sign `1` the cylinder is read backwards.

## Main definition

* `FurtherProofs.InstantonKnot.endSigns ε σ`: the signs at an end of the sign `ε`.
-/

open Filter

namespace FurtherProofs.InstantonKnot

variable {𝓛 E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The signs of the operators over a cylinder at an end of the sign `ε`.  They are `σ` at ends of
the sign `-1`. -/
noncomputable def endSigns (ε : ℝ) (σ : 𝓛 → 𝓛 → BorderFunction E F) (s t : 𝓛) :
    BorderFunction E F :=
  if ε = 1 then σ t s else σ s t

variable {σ : 𝓛 → 𝓛 → BorderFunction E F}

theorem endSigns_one (s t : 𝓛) : endSigns 1 σ s t = σ t s := if_pos rfl

theorem endSigns_neg_one (s t : 𝓛) : endSigns (-1) σ s t = σ s t := if_neg (by norm_num)

variable {𝒟 : ∀ ε : ℝ, ε * ε = 1 → 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {ε : ℝ} (hε : ε * ε = 1)
include hε

variable (h𝒟 : ∀ h h' s t, 𝒟 (-1) h s t = 𝒟 1 h' t s)
include h𝒟

/-- The signs at ends of either sign are an orientation. -/
theorem orients_endSigns_of_neg (h : ∀ h s t, Orients (𝒟 (-1) h s t) (σ s t)) (s t : 𝓛) :
    Orients (𝒟 ε hε s t) (endSigns ε σ s t) := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · rw [endSigns_one, ← h𝒟 (by norm_num)]
    exact h _ t s
  · rw [endSigns_neg_one]
    exact h hε s t

/-- Isomorphisms carry the signs along at ends of either sign. -/
theorem isMultiple_carried_endSigns_of_neg {s t s' t' : 𝓛} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
    (h : ∀ h, IsMultiple 1 (𝒟 (-1) h s t) (σ s t) ((σ s' t').carried a b))
    (h' : ∀ h, IsMultiple 1 (𝒟 (-1) h t s) (σ t s) ((σ t' s').carried a b)) :
    IsMultiple 1 (𝒟 ε hε s t) (endSigns ε σ s t) ((endSigns ε σ s' t').carried a b) := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · rw [endSigns_one, endSigns_one, ← h𝒟 (by norm_num)]
    exact h' _
  · rw [endSigns_neg_one, endSigns_neg_one]
    exact h hε

/-- The signs at ends of either sign are given ones if this is so for both orders of the limits. -/
theorem isMultiple_endSigns_of_neg {s t : 𝓛} {τ : BorderFunction E F}
    (h : ∀ h, IsMultiple 1 (𝒟 (-1) h s t) (σ s t) τ)
    (h' : ∀ h, IsMultiple 1 (𝒟 (-1) h t s) (σ t s) τ) :
    IsMultiple 1 (𝒟 ε hε s t) (endSigns ε σ s t) τ := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · rw [endSigns_one, ← h𝒟 (by norm_num)]
    exact h' _
  · rw [endSigns_neg_one]
    exact h hε

/-- The signs multiply at ends of either sign.  At an end of the sign `1` the pieces stand in the
other order. -/
theorem multiplies_endSigns_of_neg {ι : Type*} {l : Filter ι}
    {P : ∀ ε : ℝ, ε * ε = 1 → ι → Pieces E F (E × E) (F × F)} {r s t : 𝓛} {χ : ℤ}
    (h : ∀ h, Multiplies l (P (-1) h) 1 (𝒟 (-1) h r t) (σ r t) (𝒟 (-1) h r s) (σ r s)
      (𝒟 (-1) h s t) (σ s t))
    (h' : ∀ h h', Multiplies l (P 1 h') χ (𝒟 (-1) h t r) (σ t r) (𝒟 (-1) h s r) (σ s r)
      (𝒟 (-1) h t s) (σ t s)) : Multiplies l (P ε hε) (if ε = 1 then χ else 1) (𝒟 ε hε r t)
        (endSigns ε σ r t) (𝒟 ε hε r s) (endSigns ε σ r s) (𝒟 ε hε s t) (endSigns ε σ s t) := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · have h1 : (-1 : ℝ) * -1 = 1 := by norm_num
    rw [endSigns_one, endSigns_one, endSigns_one, if_pos rfl, ← h𝒟 h1, ← h𝒟 h1, ← h𝒟 h1]
    exact h' h1 hε
  · rw [endSigns_neg_one, endSigns_neg_one, endSigns_neg_one, if_neg (by norm_num)]
    exact h hε

end FurtherProofs.InstantonKnot
