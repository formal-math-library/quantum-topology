/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CharacterInjective
import Canon.Lemmas.KTheory.FHT.FixedPointCharacters
import Canon.Lemmas.KTheory.FHT.ScalarClass

/-!
# Classes over a point and their characters

Over a point the equivariant classes of a twisting with fibre `ℂ` are the representation ring of the
group, so they are given by their characters.

## Main results

* `KTheory.CompactOperatorBundle.bijective_restrictPoint`: the classes over a point.
* `KTheory.CompactOperatorBundle.ext_of_characterAt_eq`: they are given by their characters.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [Subsingleton X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
  [IsTopologicalGroup G] [CompactSpace G] (σ : CompactOperatorBundle G X ℂ P)

/-- **Over a point the classes are the representation ring.** -/
theorem bijective_restrictPoint (p : P) (hp : ∀ g : G, g • σ.proj p = σ.proj p) :
    Function.Bijective fun x : σ.twistedK => σ.restrictPoint p hp x := by
  have hv : (σ.valueAt p : Unitization ℂ σ.Sections →ₐ[ℂ] ℂ) =
      Unitization.lift (σ.pointValue (σ.proj p)) := Unitization.algHom_ext'' fun s => by
    rw [valueAt_apply, Unitization.fst_inr, zero_add, Unitization.snd_inr]
    let t : σ.Sections := s
    change t p 1 = Unitization.lift (σ.pointValue (σ.proj p)) (t : Unitization ℂ σ.Sections)
    simp [Unitization.lift_apply, σ.lineValue_proj]
  have hf : ∀ g b, σ.pointValue (σ.proj p) (σ.sectionsAction.toFun g b) =
      (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (σ.pointValue (σ.proj p) b) := fun g b => by
    change σ.lineValue (σ.sectionsAction.toFun g b) (σ.proj p) = σ.lineValue b (σ.proj p)
    rw [σ.lineValue_proj, σ.lineValue_proj]
    exact congrArg (fun T : ℂ →L[ℂ] ℂ => T 1)
      (σ.apply_eq_of_proj_eq (p := g⁻¹ • p) b (by rw [σ.proj_smul, hp]))
  have h : Function.Bijective fun x : σ.twistedK => equivariantK0.map _
      (σ.sectionsAction.lift_unitAction _ hf) (x : equivariantK0 σ.action) :=
    σ.sectionsAction.bijective_map_k0 _ hf (σ.bijective_pointValue _)
  exact (funext fun x : σ.twistedK => k0_map_congr hv (σ.valueAt_action hp)
    (σ.sectionsAction.lift_unitAction _ hf) (x : equivariantK0 σ.action)) ▸ h

/-- **Over a point a class is given by its characters.** -/
theorem ext_of_characterAt_eq {p : P} (hp : ∀ g : G, g • p = p) {x y : σ.twistedK}
    (h : ∀ g, characterAt (hp g) x.1 = characterAt (hp g) y.1) : x = y := by
  have hq : ∀ g : G, g • σ.proj p = σ.proj p := fun g => Subsingleton.elim _ _
  refine (σ.bijective_restrictPoint p hq).1 (equivariantK0.eq_of_character_eq fun g => ?_)
  exact ((characterAt_eq_character (hp g) hq x.1).symm.trans (h g)).trans
    (characterAt_eq_character (hp g) hq y.1)

end KTheory.CompactOperatorBundle
