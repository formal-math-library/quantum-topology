import Canon.Lemmas.Khovanov.ColourCycle.Complex
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Lee's complex in colour coordinates

Two maps of the proofs are Lee's differential `KhovanovB.leeDifferential` in another form.
`complexLee` is Lee's differential with coefficients extended from `ℚ` to `ℂ`.  `colourDiff` is the
same map in the coordinates of colourings: a chain over a state is given by its values at the
colourings of the points of the diagram, and only colourings that are constant on the circles of
the state count.

## Main results

* `complexLee_complexChains`: `complexLee` is the complexification of Lee's differential.
* `colourEquiv`: the complexified chains are the families of functions of colourings that vanish at
  the colourings that are not constant on the circles.
* `colourDiff_colourEquiv`: in these coordinates Lee's differential is `colourDiff`.
-/

noncomputable section

open Diagram KhovanovB KhovanovB.ColourCycle
open scoped TensorProduct

namespace Published2.Links.Lee

variable (D : PD)

/-- The complexified chains of Lee's complex as functions of enhanced states with complex values. -/
def complexChains : ℂ ⊗[ℚ] (EnhancedState D → ℚ) ≃ₗ[ℂ] (EnhancedState D → ℂ) :=
  TensorProduct.piScalarRight ℚ ℂ ℂ (EnhancedState D)

/-- For every link diagram `complexLee` is Lee's differential with coefficients extended from the
rational to the complex numbers. -/
theorem complexLee_complexChains (z : ℂ ⊗[ℚ] (EnhancedState D → ℚ)) :
    complexLee D (complexChains D z) = complexChains D ((leeDifferential D).baseChange ℂ z) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f =>
    funext y
    simp only [complexChains, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, complexLee_apply, leeDifferential_apply,
      LinearMap.baseChange_tmul, Finset.sum_smul, Rat.smul_def, Rat.cast_mul, Rat.cast_intCast]
    exact Finset.sum_congr rfl fun x _ => by ring

variable {D} {α : Type*} (Q : Points D α) (hl : D.loops = 0)

/-- The families of functions of colourings, one for each state, that vanish at the colourings which
are not constant on the circles of the state. -/
def colourChains : Submodule ℂ (D.State → (α → Bool) → ℂ) where
  carrier := {u | ∀ s κ, ¬ Invariant (Q.perm s) κ → u s κ = 0}
  add_mem' hu hv s κ h := by simp [hu s κ h, hv s κ h]
  zero_mem' _ _ _ := rfl
  smul_mem' a u hu s κ h := by simp [hu s κ h]

/-- The colour coordinates of a chain lie in `colourChains`. -/
theorem decode_mem_colourChains (f : EnhancedState D → ℂ) : decode Q hl f ∈ colourChains Q :=
  fun _ _ h => decode_of_not_invariant Q hl f h

variable [Fintype α]

variable {Q} in
include hl in
/-- A family in `colourChains` is determined by its values at the colourings of circles. -/
theorem eq_zero_of_forall_comp_circle {u : D.State → (α → Bool) → ℂ} (hu : u ∈ colourChains Q)
    (h : ∀ (s : D.State) (κ : D.Circle s → Bool), u s (κ ∘ circle Q s) = 0) : u = 0 := by
  funext s κ
  by_cases hκ : Invariant (Q.perm s) κ
  · rw [← comp_circlePoint_comp_circle Q hl hκ]
    exact h s _
  · exact hu s κ hκ

/-- Every family in `colourChains` is the family of colour coordinates of a chain. -/
theorem exists_decode_eq_of_mem_colourChains {u : D.State → (α → Bool) → ℂ}
    (hu : u ∈ colourChains Q) : ∃ f, decode Q hl f = u := by
  let R : (EnhancedState D → ℂ) →ₗ[ℂ] ((Σ s : D.State, D.Circle s → Bool) → ℂ) :=
    LinearMap.pi fun w => LinearMap.proj (w.2 ∘ circle Q w.1) ∘ₗ LinearMap.proj w.1 ∘ₗ decode Q hl
  have hR : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 := eq_zero_of_forall_comp_circle hl (decode_mem_colourChains Q hl f)
      fun s κ => congrFun hf ⟨s, κ⟩
    exact decode_injective Q hl (h0.trans (map_zero _).symm)
  have hfin : Module.finrank ℂ (EnhancedState D → ℂ) =
      Module.finrank ℂ ((Σ s : D.State, D.Circle s → Bool) → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_congr (EnhancedState.equivSigma D)
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hR
    fun w => u w.1 (w.2 ∘ circle Q w.1)
  exact ⟨f, sub_eq_zero.1 (eq_zero_of_forall_comp_circle hl
    (Submodule.sub_mem _ (decode_mem_colourChains Q hl f) hu)
    fun s κ => sub_eq_zero.2 (congrFun hf ⟨s, κ⟩))⟩

/-- The complexified chains of Lee's complex of a diagram without crossingless circles, in colour
coordinates: the families of functions of colourings that vanish at the colourings which are not
constant on the circles. -/
def colourEquiv : ℂ ⊗[ℚ] (EnhancedState D → ℚ) ≃ₗ[ℂ] colourChains Q :=
  complexChains D ≪≫ₗ LinearEquiv.ofBijective
    ((decode Q hl).codRestrict (colourChains Q) (decode_mem_colourChains Q hl))
    ⟨fun _ _ h => decode_injective Q hl (congrArg Subtype.val h), fun u =>
      let ⟨f, hf⟩ := exists_decode_eq_of_mem_colourChains Q hl u.2
      ⟨f, Subtype.ext hf⟩⟩

/-- For a link diagram without crossingless circles, Lee's differential with coefficients extended
to the complex numbers is `colourDiff` in colour coordinates. -/
theorem colourDiff_colourEquiv [DecidableEq α] (z : ℂ ⊗[ℚ] (EnhancedState D → ℚ)) :
    colourDiff Q (colourEquiv Q hl z) = colourEquiv Q hl ((leeDifferential D).baseChange ℂ z) := by
  refine (colourDiff_decode hl (complexChains D z)).trans ?_
  rw [complexLee_complexChains]
  rfl

end Published2.Links.Lee
