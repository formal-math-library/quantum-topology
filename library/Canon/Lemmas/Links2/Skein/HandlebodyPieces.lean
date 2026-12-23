/-
The first of the standard handlebodies of space, and the others, as pieces of their union.
-/
import Canon.Export.TQFT.StandardStateSpace
import Canon.Lemmas.WRT.HeegaardCollar

/-!
# The pieces of the standard handlebodies

The standard handlebodies of genera `g, g₁, …, gₙ` lie above each other in space.  The first one and
the union of the others, moved up by one step, are disjoint embedded pieces.

## Main definitions

* `Published2.Links.BHMV.firstHandlebody`: the embedding of the first handlebody.
* `Published2.Links.BHMV.otherHandlebodies`: the embedding of the others.

## Main results

* `Published2.Links.BHMV.firstHandlebody_ne_otherHandlebodies`: the two pieces are disjoint.
-/

open scoped Manifold ContDiff
open Export Function

noncomputable section

namespace Published2.Links.BHMV

variable (g : ℕ) (genera : List ℕ)

/-- The first standard handlebody inside the union of all. -/
def firstHandlebody (p : standardHandlebodies [g]) : standardHandlebodies (g :: genera) :=
  ⟨p, by
    obtain ⟨k, h1, h2, h3⟩ := p.2
    obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 k.2)
    exact ⟨⟨0, Nat.succ_pos _⟩, h1, h2, h3⟩⟩

/-- The translation of space by two units upwards. -/
def moveUp (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := p + !₂[0, 0, 2]

/-- The other standard handlebodies inside the union of all: they are moved up by two units. -/
def otherHandlebodies (p : standardHandlebodies genera) : standardHandlebodies (g :: genera) :=
  ⟨moveUp p, by
    obtain ⟨k, h1, h2, h3⟩ := p.2
    have h0 : spacePlaneCoord (moveUp p) = spacePlaneCoord p := by simp [moveUp, spacePlaneCoord]
    have h4 : moveUp p 2 = (p : EuclideanSpace ℝ (Fin 3)) 2 + 2 := by simp [moveUp]
    refine ⟨k.succ, ?_, by rw [h0]; exact h2, fun j => by rw [h0]; exact h3 j⟩
    rw [h4, Fin.val_succ]
    push_cast
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩

theorem contMDiff_moveUp : ContMDiff (𝓡 3) (𝓡 3) ∞ moveUp :=
  (contDiff_id.add contDiff_const).contMDiff

theorem preserves_moveUp :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) moveUp :=
  fun q => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
    have h : fderiv ℝ moveUp q = ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivAt_id q).add_const _).fderiv
    rw [h]
    simp [ContinuousLinearMap.det])

theorem contMDiff_firstHandlebody : ContMDiff (𝓡 3) (𝓡 3) ∞ (firstHandlebody g genera) :=
  WRT.contMDiff_of_coe_eq (fun _ => rfl) contMDiff_subtype_val

theorem firstHandlebody_injective : Injective (firstHandlebody g genera) :=
  WRT.injective_of_coe_eq (fun _ => rfl) Subtype.val_injective

theorem preserves_firstHandlebody : (standardHandlebodiesOrientation [g]).Preserves
    (standardHandlebodiesOrientation (g :: genera)) (firstHandlebody g genera) :=
  WRT.preserves_of_coe_eq ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _)
    (fun _ => rfl) contMDiff_subtype_val
    ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _)

theorem contMDiff_otherHandlebodies : ContMDiff (𝓡 3) (𝓡 3) ∞ (otherHandlebodies g genera) :=
  WRT.contMDiff_of_coe_eq (fun _ => rfl) (contMDiff_moveUp.comp contMDiff_subtype_val)

theorem otherHandlebodies_injective : Injective (otherHandlebodies g genera) :=
  WRT.injective_of_coe_eq (fun _ => rfl) ((add_left_injective _).comp Subtype.val_injective)

theorem preserves_otherHandlebodies : (standardHandlebodiesOrientation genera).Preserves
    (standardHandlebodiesOrientation (g :: genera)) (otherHandlebodies g genera) :=
  WRT.preserves_of_coe_eq ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _)
    (fun _ => rfl) (contMDiff_moveUp.comp contMDiff_subtype_val) fun x =>
      (preserves_moveUp _).comp ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _ x)
        (contMDiff_moveUp.mdifferentiableAt (by simp))
        (contMDiff_subtype_val (n := ∞).mdifferentiableAt (by simp))

/-- The first handlebody is disjoint from the others. -/
theorem firstHandlebody_ne_otherHandlebodies (x₁ : standardHandlebodies [g])
    (x₂ : standardHandlebodies genera) :
    firstHandlebody g genera x₁ ≠ otherHandlebodies g genera x₂ := fun h => by
  obtain ⟨k, h1, -⟩ := x₁.2
  obtain ⟨k', h2, -⟩ := x₂.2
  have h3 := congrArg (fun q : standardHandlebodies (g :: genera) =>
    (q : EuclideanSpace ℝ (Fin 3)) 2) h
  have h4 : (x₁ : EuclideanSpace ℝ (Fin 3)) 2 = (x₂ : EuclideanSpace ℝ (Fin 3)) 2 + 2 := by
    simpa [firstHandlebody, otherHandlebodies, moveUp] using h3
  have hk : (k : ℕ) = 0 := Nat.lt_one_iff.1 k.2
  rw [hk] at h1
  have h5 := h1.2
  have h6 := h2.1
  have h7 : (0 : ℝ) ≤ (k' : ℕ) := Nat.cast_nonneg _
  norm_num at h5
  linarith

end Published2.Links.BHMV

end
