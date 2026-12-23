/-
The motions of the thickened punctured surface in the proofs and the official ambient isotopies.
-/
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Lemmas.Links2.RogerYang.VerticalLines
import Canon.Lemmas.Skein.RogerYang.Quantum.Motion

/-!
# Motions of a thickened punctured surface

The proofs move generalized framed links by smooth families of diffeomorphisms of the thickened
surface that keep the line over each puncture and the order of heights on it. These are the ambient
isotopies that map the line over each puncture to itself.

## Main result

* `Published2.Links.RogerYang.isMotion_iff`: the two kinds of families agree.
-/

open Set Skein.RogerYang.Quantum
open scoped Manifold ContDiff

namespace Published2.Links.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- **A family of diffeomorphisms of the thickened surface is a motion exactly when it consists of
the stages of an ambient isotopy that maps the line over each puncture to itself**, for every smooth
surface and every set `V` of punctures. -/
theorem isMotion_iff [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar}
    {Ξ : ℝ → (Sbar × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (Sbar × ℝ)} :
    IsMotion V Ξ ↔ ∃ F : AmbientIsotopy ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Sbar × ℝ),
      (∀ v ∈ V, F.Preserves ({v} ×ˢ univ)) ∧ ∀ t, F.stage t = Ξ t := by
  constructor
  · rintro ⟨h, h0, hV, hfst, -⟩
    obtain ⟨F, hF⟩ := AmbientIsotopy.exists_stage_eq Ξ h h0
    refine ⟨F, fun v hv t => ?_, hF⟩
    rw [hF]
    refine Subset.antisymm ?_ fun x hx => ⟨(Ξ t).symm x, ⟨?_, trivial⟩, (Ξ t).apply_symm_apply x⟩
    · rintro _ ⟨x, ⟨rfl, -⟩, rfl⟩
      exact ⟨hfst t x hv, trivial⟩
    · have hx' : ((Ξ t) ((Ξ t).symm x)).1 = v := by rw [(Ξ t).apply_symm_apply]; exact hx.1
      exact (hfst t _ ((hV t _).1 (hx' ▸ hv))).symm.trans hx'
  · rintro ⟨F, hF, h⟩
    obtain rfl : (fun t => F.stage t) = Ξ := funext h
    exact ⟨F.contMDiff_stage, fun x => by rw [F.stage_zero]; rfl,
      fun t x => RogerYang.fst_stage_mem_iff hF t x,
      fun t x hx => RogerYang.fst_stage (hF _ hx) t x.2,
      fun t v hv => RogerYang.strictMono_stage (hF v hv) t⟩

end Published2.Links.RogerYang
