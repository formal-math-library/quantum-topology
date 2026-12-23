/-
Orientations of families of comparable operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SplitFredholm

/-!
# Comparable operators

Two operators are comparable if they differ by a limit of operators of finite rank.  An orientation
of a continuous family of Fredholm operators also gives signs for the comparable ones.  If all
operators of a connected family are comparable, the signs at two points are compared by relative
signs.

## Main definition

* `FurtherProofs.InstantonKnot.comparable T`: the operators which are comparable with `T`.

## Main results

* `FurtherProofs.InstantonKnot.isMoving_comparable`: comparable operators move along.
* `FurtherProofs.InstantonKnot.Orientation.sign_eq_mul_sign`: the signs at two points.
-/

namespace FurtherProofs.InstantonKnot

open PropertyP
open ContinuousLinearMap (IsFredholm)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {T T' : E →L[ℝ] F}

/-- The operators which differ from `T` by a limit of operators of finite rank. -/
def comparable (T : E →L[ℝ] F) : Set (E →L[ℝ] F) := {T' | T' - T ∈ approximable E F}

theorem mem_comparable : T' ∈ comparable T ↔ T' - T ∈ approximable E F := Iff.rfl

theorem self_mem_comparable (T : E →L[ℝ] F) : T ∈ comparable T := by
  rw [mem_comparable, sub_self]
  exact zero_mem _

theorem sub_mem_of_mem_comparable {T₀ : E →L[ℝ] F} (h : T ∈ comparable T₀)
    (h' : T' ∈ comparable T₀) : T' - T ∈ approximable E F := by
  have h1 := sub_mem (mem_comparable.1 h') (mem_comparable.1 h)
  rwa [sub_sub_sub_cancel_right] at h1

variable {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)}
  {σ : Z → BorderFunction E F}

/-- Signs for parameters which depend on others. -/
theorem OrientsMoving.comap {Y : Type*} [TopologicalSpace Y] (h : OrientsMoving D 𝒟 σ) {f : Y → Z}
    (hf : Continuous f) : OrientsMoving (fun y => D (f y)) (fun y => 𝒟 (f y)) fun y => σ (f y) where
  continuous := h.continuous.comp hf
  isOperatorClass _ := h.isOperatorClass _
  add_mem hT _ := h.add_mem hT _
  orients _ := h.orients _
  eventually_eq hS hi := hf.continuousAt.eventually (h.eventually_eq hS hi)

variable [CompleteSpace E] [CompleteSpace F]

/-- The operators which are comparable with Fredholm operators move along with these. -/
theorem isMoving_comparable (hD : Continuous D) (hF : ∀ z, IsFredholm (D z)) :
    IsMoving D fun z => comparable (D z) where
  continuous := hD
  isOperatorClass z := isOperatorClass_of_isFredholm sub_mem_of_mem_comparable
    (self_mem_comparable (D z)) (hF z)
  add_mem {z T} hT z' := by
    rw [mem_comparable] at *
    rwa [add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg]

/-- **The signs at two points** of a connected family of comparable operators. -/
theorem Orientation.sign_eq_mul_sign [PreconnectedSpace Z] (o : Orientation D) (hD : Continuous D)
    (h : ∀ z z', D z' - D z ∈ approximable E F) {z z' : Z} {p q p' q' : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    {S' : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)} (hS : corner S = D z) (hS' : corner S' = D z')
    (i : S.IsInvertible) (i' : S'.IsInvertible) :
    o.sign z' S' = o.sign z S * InstantonKnot.sign S S' := by
  have h1 : IsMoving D fun _ => comparable (D z) := ⟨hD, fun _ => ⟨sub_mem_of_mem_comparable,
    p, q, S, hS ▸ self_mem_comparable _, i⟩, fun {y T} hT y' => by
      rw [mem_comparable, add_sub_right_comm]
      exact add_mem hT (h y y')⟩
  obtain ⟨σ, hσ, hσo⟩ := h1.exists_orientsMoving_eq (h z) o
  have h2 := hσ.isMultiple ((hσ.orients z).orientsMoving h1) (.refl _ (σ z)) z' S' (hS' ▸ h z z') i'
  rw [one_mul] at h2
  rw [← hσo hS i, ← hσo hS' i', ← h2]
  exact (hσ.orients z).eq_mul_sign (hS ▸ self_mem_comparable _) (hS' ▸ h z z') i i'

end FurtherProofs.InstantonKnot
