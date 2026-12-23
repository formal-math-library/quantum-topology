/-
Kuperberg's rule for the numbers of a diagram and integrals of any type, read off.
-/
import Canon.Kuperberg.FramedObject
import Canon.Lemmas.Supplements.Kuperberg.TypedSystem
import Canon.Lemmas.Kuperberg.TypedCode

/-!
# Kuperberg's rule for the numbers of a diagram and integrals of any type

The phase elements, the antipode and the tilt in the rule for a system of integrals are unique. So
the scalar of a diagram is read off from one contraction.

## Main results

* `Kuperberg.TypedIntegrals.isCodeValue_iff`: the scalar of the rule is read off from the
  contraction with the phase elements, the antipode and the tilt.
* `Kuperberg.TypedIntegrals.isCodeValue_iff_endZPow`: the same with powers in the ring of the
  endomorphisms.
-/

open CategoryTheory MonoidalCategory
open scoped HopfObj

universe v u

namespace Kuperberg.TypedIntegrals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] {L : C} {P : TypedIntegrals H L} {a : 𝟙_ C ⟶ H}
  {α : H ⟶ 𝟙_ C} {S T : Aut H} {k : Type*} [Field k] [Linear k C]

/-- The rule for the numbers of a diagram, with the phase elements `a` and `α`, the antipode `S` and
the tilt `T`. The crossing `x` carries the power `n x + 1` of the antipode. -/
theorem isCodeValue_iff (ha : P.IsPhase a) (hα : P.IsDualPhase α) (hS : S.hom = 𝒮)
    (hT : T.hom = coadjointEnd α (𝒮 ≫ α) ≫ (S ^ (-2 : ℤ)).hom) {g c : ℕ}
    {lower upper : Fin g → ℝ × List (Fin c)} {n t : Fin c → ℤ} {z : k} :
    Integrals.IsDiagramValue.IsCodeValue P k lower upper n t z ↔ ∃ el mu : Fin g → ℤ,
      (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧ (∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) ∧
      ∃ h, P.contraction a α (fun x => (T ^ t x).hom ≫ (S ^ (n x + 1)).hom)
        (List.ofFn fun i => (el i, (lower i).2)) (List.ofFn fun j => (mu j, (upper j).2)) h =
          z • eqToHom (by simp) := by
  have hs (s : Fin c → ℤ) :
      (∀ x, (s x : ℝ) = 2 * Integrals.IsDiagramValue.rotationDifference (n x) - 1 / 2) ↔
        s = fun x => n x + 1 := by
    rw [funext_iff]
    refine forall_congr' fun x => ?_
    rw [← Int.cast_inj (α := ℝ)]
    refine Eq.congr_right ?_
    rw [Integrals.IsDiagramValue.rotationDifference]
    push_cast
    ring
  constructor
  · rintro ⟨a', α', S', T', el, mu, s, ha', hα', hS', hT', hel, hmu, hs', h⟩
    obtain rfl := ha'.eq P ha
    obtain rfl := hα'.eq P hα
    obtain rfl : S' = S := Iso.ext (hS'.trans hS.symm)
    obtain rfl : T' = T := Iso.ext (hT'.trans hT.symm)
    obtain rfl := (hs s).1 hs'
    exact ⟨el, mu, hel, hmu, h⟩
  · rintro ⟨el, mu, hel, hmu, h⟩
    exact ⟨a, α, S, T, el, mu, _, ha, hα, hS, hT, hel, hmu, (hs _).2 rfl, h⟩

/-- The rule with the powers of the antipode and of the tilt taken in the ring of the endomorphisms
of `H`, where an inverse is `0` unless it exists: it always exists. -/
theorem isCodeValue_iff_endZPow (ha : P.IsPhase a) (hα : P.IsDualPhase α) {g c : ℕ}
    {lower upper : Fin g → ℝ × List (Fin c)} {n t : Fin c → ℤ} {z : k} :
    Integrals.IsDiagramValue.IsCodeValue P k lower upper n t z ↔ ∃ el mu : Fin g → ℤ,
      (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧ (∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) ∧
      ∃ h, P.contraction a α (fun x => endZPow (𝒮 : End H) (n x + 1) *
          endZPow (endZPow (𝒮 : End H) (-2) * coadjointEnd α (𝒮 ≫ α)) (t x))
        (List.ofFn fun i => (el i, (lower i).2)) (List.ofFn fun j => (mu j, (upper j).2)) h =
          z • eqToHom (by simp) := by
  obtain ⟨⟨S, T⟩, ⟨hS, hT⟩, -⟩ := Supplements.TypedSystem.existsUnique_antipode_tilt P hα
  simp only [isCodeValue_iff ha hα hS hT,
    Supplements.TypedSystem.zpow_tilt_comp_zpow_antipode hS hT]

end Kuperberg.TypedIntegrals
