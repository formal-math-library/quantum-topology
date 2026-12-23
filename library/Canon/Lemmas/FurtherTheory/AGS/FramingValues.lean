import Canon.Lemmas.FurtherTheory.AGS.NaturalValues
import Canon.Lemmas.TensorCat.PositiveSpherical

/-!
# The central element with prescribed values at simple objects

In a semisimple category an automorphism of the identity functor, the categorical form of a central
element, is determined by its scalars on the simple objects.  So a choice of square roots of the
scalars of a twist combines to one framing factor.

## Main results

* `FurtherTheory.existsUnique_root_values`: square roots of the scalars give one central root.
-/

universe w v u

open CategoryTheory TensorCat

namespace FurtherTheory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]

/-- A choice of non-zero square roots `r a` of the scalars of an automorphism `t` of the identity
functor combines to exactly one square root of `t` with these values. -/
theorem existsUnique_root_values {t : 𝟭 C ≅ 𝟭 C} (r : SimpleClass C → k) (hr : ∀ a, r a ≠ 0)
    (ht : ∀ a : SimpleClass C, t.hom.app a.out = (r a * r a) • 𝟙 a.out) :
    ∃! κ : 𝟭 C ≅ 𝟭 C, (∀ a : SimpleClass C, κ.hom.app a.out = r a • 𝟙 a.out) ∧
      κ ≪≫ κ = t := by
  have ext' : ∀ {η η' : 𝟭 C ≅ 𝟭 C},
      (∀ a : SimpleClass C, η.hom.app a.out = η'.hom.app a.out) → η = η' := fun {η η'} h =>
    natIso_id_ext_of_simple fun S hS => by
      obtain ⟨a, ⟨e⟩⟩ := SimpleClass.exists_nonempty_iso_out S hS
      have h₁ := η.hom.naturality e.hom
      have h₂ := η'.hom.naturality e.hom
      simp only [Functor.id_map] at h₁ h₂
      rw [h] at h₁
      exact (cancel_mono e.hom).1 (h₁.symm.trans h₂)
  obtain ⟨κ, hκ⟩ := exists_natIso_values k r hr
  refine ⟨κ, ⟨hκ, ext' fun a => ?_⟩, fun κ' h => ext' fun a => (h.1 a).trans (hκ a).symm⟩
  show κ.hom.app a.out ≫ κ.hom.app a.out = _
  rw [hκ, ht]
  simp [smul_smul]

end FurtherTheory
