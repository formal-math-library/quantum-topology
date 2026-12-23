/-
The Schoenflies theorem for Jordan curves in the plane: the final statements.
-/
import Canon.Lemmas.Jordan.Schoenflies
import Canon.Lemmas.Jordan.Mesh

/-!
# The Schoenflies theorem

The back-and-forth construction of `Canon.Lemmas.Jordan.Schoenflies` extends a homeomorphism
between two Jordan curves to their closed Jordan domains, provided that Jordan domains can be cut
by crosscuts into pieces of small diameter.  That is the mesh lemma of `Canon.Lemmas.Jordan.Mesh`.
This file puts the two together.

* `Jordan.exists_homeomorph_cell`: a homeomorphism between two Jordan curves extends to a
  homeomorphism between the closed domains which they bound.
* `Jordan.schoenflies`: the same for two parametrised curves, the extension carrying one
  parametrisation to the other.
-/

open Set Topology Metric

namespace Jordan

/-- **The Schoenflies theorem**, set form: a homeomorphism between two Jordan curves of the plane
extends to a homeomorphism between the closed Jordan domains which they bound. -/
theorem exists_homeomorph_cell {J J' : Set ℂ} {h₀ : ℂ → ℂ} (hJ : IsJordanCurve J)
    (hJ' : IsJordanCurve J') (hc : ContinuousOn h₀ J) (hinj : InjOn h₀ J) (himg : h₀ '' J = J') :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell J) ∧ InjOn H (cell J) ∧ H '' cell J = cell J' ∧
      EqOn H h₀ J :=
  exists_homeomorph_cell_of_mesh (fun _ hK _ hε => divisible_dist_lt hK hε) hJ hJ' hc hinj himg

/-- **The Schoenflies theorem**: for two continuous injective maps `γ`, `γ'` of the circle into
the plane there is a homeomorphism between the closed Jordan domains of their images which
carries `γ ζ` to `γ' ζ` for every point `ζ` of the circle. -/
theorem schoenflies {γ γ' : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hγ' : Continuous γ') (hinj' : Function.Injective γ') :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell (range γ)) ∧ InjOn H (cell (range γ)) ∧
      H '' cell (range γ) = cell (range γ') ∧ ∀ ζ, H (γ ζ) = γ' ζ := by
  have hemb : IsEmbedding γ := (hγ.isClosedEmbedding hinj).isEmbedding
  have hleft : ∀ ζ, Function.invFun γ (γ ζ) = ζ := Function.leftInverse_invFun hinj
  have hc : ContinuousOn (fun z => γ' (Function.invFun γ z)) (range γ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (range γ).domRestrict (fun z => γ' (Function.invFun γ z)) =
        γ' ∘ hemb.toHomeomorph.symm := by
      funext z
      obtain ⟨ζ, hζ⟩ := z.2
      have hz : z = hemb.toHomeomorph ζ := Subtype.ext hζ.symm
      simp only [domRestrict_apply, Function.comp_apply]
      rw [hz, Homeomorph.symm_apply_apply]
      show γ' (Function.invFun γ (γ ζ)) = γ' ζ
      rw [hleft]
    rw [heq]
    exact hγ'.comp hemb.toHomeomorph.symm.continuous
  have hinjOn : InjOn (fun z => γ' (Function.invFun γ z)) (range γ) := by
    rintro _ ⟨ζ, rfl⟩ _ ⟨ζ', rfl⟩ h
    simp only [hleft] at h
    rw [hinj' h]
  have himg : (fun z => γ' (Function.invFun γ z)) '' range γ = range γ' := by
    ext w
    constructor
    · rintro ⟨_, ⟨ζ, rfl⟩, rfl⟩
      exact ⟨ζ, by simp only [hleft]⟩
    · rintro ⟨ζ, rfl⟩
      exact ⟨γ ζ, ⟨ζ, rfl⟩, by simp only [hleft]⟩
  obtain ⟨H, hHc, hHinj, hHimg, hHeq⟩ := exists_homeomorph_cell ⟨γ, hγ, hinj, rfl⟩
    ⟨γ', hγ', hinj', rfl⟩ hc hinjOn himg
  refine ⟨H, hHc, hHinj, hHimg, fun ζ => ?_⟩
  rw [hHeq ⟨ζ, rfl⟩]
  show γ' (Function.invFun γ (γ ζ)) = γ' ζ
  rw [hleft]

end Jordan
