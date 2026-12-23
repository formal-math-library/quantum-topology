/-
Habiro Hopf algebras carried along automorphisms.
-/
import Canon.Lemmas.FurtherTheory.HabiroHopf.Copairing
import Canon.Lemmas.FurtherTheory.HabiroHopf.Duality
import Canon.Lemmas.FurtherTheory.HabiroHopf.StructureMaps
import Canon.Lemmas.StatementNotions.HabiroHopf.Image

/-!
# Habiro Hopf algebras carried along automorphisms

An automorphism of the underlying object carries a Habiro Hopf algebra to another one on the same
object.  The antipode and its inverse carry the product and the coproduct to the ones that cross
their factors.

## Main results

* `StatementNotions.HabiroHopfObj.exists_conj`: the structure carried along an automorphism.
* `StatementNotions.HabiroHopfObj.exists_crossed`, `exists_crossedInv`: the crossed structures.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonCopairing
open scoped MonObj ComonObj HopfObj

namespace StatementNotions.HabiroHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- An automorphism carries a Habiro Hopf algebra to another one. -/
theorem exists_conj (A : HabiroHopfObj X) (e : X ≅ X) : letI := A.hopf
    ∃ B : HabiroHopfObj X, B.HasStructureMaps ((e.inv ⊗ₘ e.inv) ≫ μ[X] ≫ e.hom) (η[X] ≫ e.hom)
      (e.inv ≫ Δ[X] ≫ (e.hom ⊗ₘ e.hom)) (e.inv ≫ ε[X]) (e.inv ≫ 𝒮[X] ≫ e.hom)
      (e.inv ≫ A.antipodeInv ≫ e.hom) (A.copairing ≫ (e.hom ⊗ₘ e.hom))
      ((e.inv ⊗ₘ e.inv) ≫ A.pairing) (A.ribbon ≫ e.hom) (A.ribbonInv ≫ e.hom) := by
  obtain ⟨B, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := exists_image (𝟭 C) A e
  refine ⟨B, h₁.trans ?_, h₂.trans ?_, h₃.trans ?_, h₄.trans ?_, h₅.trans ?_, h₆.trans ?_,
    h₇.trans ?_, h₈.trans ?_, h₉.trans ?_, h₁₀.trans ?_⟩ <;>
  simp [BPHopfObj.Transfer.tr, BPHopfObj.Transfer.tensorIso', BPHopfObj.Transfer.unitIso]

/-- The antipode as an automorphism. -/
@[simps]
def antipodeIso (A : HabiroHopfObj X) : letI := A.hopf; X ≅ X :=
  letI := A.hopf
  ⟨𝒮[X], A.antipodeInv, A.antipode_antipodeInv, A.antipodeInv_antipode⟩

/-- The pairing is fixed by reversal with the antipode on both legs. -/
theorem pairing_reversal (A : HabiroHopfObj X) : letI := A.hopf
    (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ A.pairing = A.pairing := by
  let := A.hopf
  obtain ⟨B, -, -, -, -, -, -, h₇, h₈, -, -⟩ := A.exists_conj A.antipodeIso
  have k₇ : B.copairing = A.copairing ≫ (β_ X X).inv := by
    rw [h₇, ← cancel_mono (β_ X X).hom]
    simpa using A.copairing_reversal
  have h := pairing_unique B.pairing_copairing (k₇ ▸ A.braidingInv_copairing_pairing)
  rw [← h, h₈]
  simp [A.antipode_antipodeInv]

variable {mul : X ⊗ X ⟶ X} {one : 𝟙_ C ⟶ X} {comul : X ⟶ X ⊗ X} {counit : X ⟶ 𝟙_ C}
  {antipode antipodeInv : X ⟶ X} {copairing : 𝟙_ C ⟶ X ⊗ X} {pairing : X ⊗ X ⟶ 𝟙_ C}
  {ribbon ribbonInv : 𝟙_ C ⟶ X}
  (h : ∃ A : HabiroHopfObj X, A.HasStructureMaps mul one comul counit antipode antipodeInv copairing
    pairing ribbon ribbonInv)
include h

/-- The antipode carries a Habiro Hopf algebra to the one whose product crosses its factors and
whose coproduct crosses them back. -/
theorem exists_crossed :
    ∃ A : HabiroHopfObj X, A.HasStructureMaps ((β_ X X).hom ≫ mul) one (comul ≫ (β_ X X).inv) counit
      antipode antipodeInv (copairing ≫ (β_ X X).inv) ((β_ X X).hom ≫ pairing) ribbon
      ribbonInv := by
  obtain ⟨A, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  let := A.hopf
  obtain ⟨B, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := A.exists_conj A.antipodeIso
  refine ⟨B, h₁.trans ?_, h₂.trans ?_, h₃.trans ?_, h₄.trans ?_, h₅.trans ?_, h₆.trans ?_,
    h₇.trans ?_, h₈.trans ?_, h₉.trans A.ribbon_antipode,
    h₁₀.trans (inverse_antipode A.pmul_ribbon A.ribbon_antipode)⟩
  · simp [HopfObj.mul_antipode, A.antipodeInv_antipode]
  · simp
  · rw [Iso.inv_comp_eq, ← cancel_mono (β_ X X).hom]
    simp [HopfObj.antipode_comul]
  · rw [Iso.inv_comp_eq]
    simp
  · simp [reassoc_of% A.antipodeInv_antipode]
  · simp [A.antipodeInv_antipode]
  · rw [← cancel_mono (β_ X X).hom]
    simpa using A.copairing_reversal
  · nth_rw 1 [← A.pairing_reversal]
    simp [A.antipodeInv_antipode]

/-- The inverse antipode carries a Habiro Hopf algebra to the one whose coproduct crosses its
factors and whose product crosses them back. -/
theorem exists_crossedInv :
    ∃ A : HabiroHopfObj X, A.HasStructureMaps ((β_ X X).inv ≫ mul) one (comul ≫ (β_ X X).hom) counit
      antipode antipodeInv (copairing ≫ (β_ X X).hom) ((β_ X X).inv ≫ pairing) ribbon
      ribbonInv := by
  obtain ⟨A, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  let := A.hopf
  have hS := A.antipodeInv_antipode
  have hS' := A.antipode_antipodeInv
  have k {p : 𝟙_ C ⟶ X} (hp : p ≫ 𝒮[X] = p) : p ≫ A.antipodeInv = p := by
    nth_rw 1 [← hp]
    simp [hS']
  obtain ⟨B, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := A.exists_conj A.antipodeIso.symm
  refine ⟨B, h₁.trans ?_, h₂.trans (k (HopfObj.one_antipode X)), h₃.trans ?_, h₄.trans ?_,
    h₅.trans ?_, h₆.trans ?_, h₇.trans ?_, h₈.trans ?_, h₉.trans (k A.ribbon_antipode),
    h₁₀.trans (k (inverse_antipode A.pmul_ribbon A.ribbon_antipode))⟩
  · rw [← cancel_epi (β_ X X).hom, ← cancel_mono A.antipodeIso.hom]
    simp [HopfObj.mul_antipode, hS]
  · simp [reassoc_of% HopfObj.antipode_comul X, hS']
  · simp
  · simp [hS']
  · simp [reassoc_of% hS']
  · nth_rw 1 [← A.copairing_reversal]
    simp [hS']
  · rw [← cancel_epi (β_ X X).hom]
    simpa using A.pairing_reversal

end StatementNotions.HabiroHopfObj
