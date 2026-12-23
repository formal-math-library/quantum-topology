/-
Actions of the circle on parts of pieces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleAction

/-!
# Actions of the circle on parts

If the line acts on a piece and preserves a part of it, then it acts on this part.  A map respects
two actions if it does so up to the group.

## Main definitions

* `FurtherProofs.PropertyP.IsCircleHom Θ ζ Ξ ξ f U`: the map `f` respects the actions on `U`.

## Main results

* `FurtherProofs.PropertyP.IsCircleAction.exists_part`: the action on a part.
* `FurtherProofs.PropertyP.IsCircleAction.isCircleHom`: maps which respect the actions up to the
  group.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- On the set `U`, which is invariant, the map `f` respects the actions and their angles. -/
structure IsCircleHom {X Y : Type*} (Θ : ℝ → X → X) (ζ : X → ℂ) (Ξ : ℝ → Y → Y) (ξ : Y → ℂ)
    (f : X → Y) (U : Set X) : Prop where
  mem (s : ℝ) {x : X} : x ∈ U → Θ s x ∈ U
  apply_eq (s : ℝ) {x : X} : x ∈ U → f (Θ s x) = Ξ s (f x)
  angle_eq {x : X} : x ∈ U → ξ (f x) = ζ x

namespace IsCircleAction

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {g : G} {Ξ : ℝ → Y → Y} {ξ : Y → ℂ}
  (h : IsCircleAction (𝓡 4) g Ξ ξ) {f : X → Y}

include h

/-- **The action on a part.** -/
theorem exists_part [Nonempty X] (hf : Piece.IsPart f)
    (hΞ : ∀ s, MapsTo (Ξ s) (range f) (range f)) :
    ∃ Θ ζ, IsCircleAction (𝓡 4) g Θ ζ ∧ IsCircleHom Θ ζ Ξ ξ f univ := by
  obtain ⟨i, hi, hif⟩ := (Piece.isPartOn_univ.2 hf).exists_inverse
  rw [image_univ] at hi
  have hfi : ∀ y ∈ range f, f (i y) = y := by
    rintro _ ⟨x, rfl⟩
    rw [hif x trivial]
  let Θ (s : ℝ) (x : X) : X := i (Ξ s (f x))
  have h1 (s x) : f (Θ s x) = Ξ s (f x) := hfi _ (hΞ s ⟨x, rfl⟩)
  refine ⟨Θ, ξ ∘ f, ⟨fun z => ?_, fun x => ?_, fun s t x => ?_, fun x => ?_, fun a s x => ?_,
    h.contMDiff_angle.comp hf.contMDiff, fun x => h.norm_angle _, fun a x => ?_, fun s x => ?_⟩,
      ⟨fun _ _ _ => trivial, fun s x _ => h1 s x, fun _ => rfl⟩⟩
  · exact (hi.contMDiffAt (hΞ z.1 ⟨z.2, rfl⟩)).comp z ((h.contMDiff (z.1, f z.2)).comp z
      (f := fun z : ℝ × X => (z.1, f z.2)) (contMDiffAt_fst.prodMk
        ((hf.contMDiff z.2).comp z contMDiffAt_snd)))
  · exact hf.injective (by rw [h1, h.zero])
  · exact hf.injective (by rw [h1, h1, h1, h.add])
  · exact hf.injective (by rw [h1, h.one, hf.map_smul])
  · exact hf.injective (by rw [h1, hf.map_smul, hf.map_smul, h1, h.smul])
  · exact (congrArg ξ (hf.map_smul a x)).trans (h.angle_smul a _)
  · exact (congrArg ξ (h1 s x)).trans (h.angle_apply s _)

/-- **A map respects the actions** if it respects them up to the group. -/
theorem isCircleHom [Finite G] {Θ : ℝ → X → X} {ζ : X → ℂ} (h' : IsCircleAction (𝓡 4) g Θ ζ)
    {U : Set X} (hf : ContinuousOn f U) (hU : ∀ s, MapsTo (Θ s) U U) (hfζ : ∀ x ∈ U, ξ (f x) = ζ x)
    (hfs : ∀ s, ∀ x ∈ U, ∃ a : G, f (Θ s x) = a • Ξ s (f x)) : IsCircleHom Θ ζ Ξ ξ f U := by
  refine ⟨fun s x hx => hU s hx, fun s x hx => ?_, fun {x} => hfζ x⟩
  have h1 : Continuous fun s : ℝ => Ξ (-s) (f (Θ s x)) :=
    h.contMDiff.continuous.comp (continuous_neg.prodMk (hf.comp_continuous
      (h'.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)) fun s => hU s hx))
  have h2 : MapsTo (fun s : ℝ => Ξ (-s) (f (Θ s x))) univ (range fun a : G => a • f x) :=
    fun s _ => by
      obtain ⟨a, ha⟩ := hfs s x hx
      refine ⟨a, ?_⟩
      show a • f x = Ξ (-s) (f (Θ s x))
      rw [ha, h.smul, h.neg_apply]
  have h3 := isPreconnected_univ.constant_of_mapsTo (finite_range _).isDiscrete h1.continuousOn h2
    (mem_univ s) (mem_univ 0)
  simp only [neg_zero, h.zero, h'.zero] at h3
  rw [← h3, h.apply_neg]

end IsCircleAction

end FurtherProofs.PropertyP
