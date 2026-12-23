/-
Odd homology of relabelled codes.
-/
import Canon.Lemmas.Khovanov.SpectrumRelabel
import Canon.Lemmas.Khovanov.Odd.PointHomology

/-!
# The odd cube of a relabelled code

A relabelling of a code only renames the coordinates of its cube and the points on its circles.

## Main results

* `KhovanovOdd.nonempty_homologyEquiv_relabel`: the cube with renamed coordinates.
* `KhovanovOdd.isPointRelated_of_isoCarrying`: oriented codes that differ by a relabelling.
-/

namespace KhovanovOdd

open Diagram Function KhovanovB KhovanovB.CubeRelabel

universe u

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {k : D'.Crossing → ZMod 4} {ty : Bool}
  {ε : D'.State → D'.Crossing → ℤˣ}

/-- Renaming the coordinates keeps the weight. -/
theorem weight_relabelState (e : D.Crossing ≃ D'.Crossing) (w : D.State) :
    ModCube.weight (relabelState e w) = ModCube.weight w := by
  have h : (Finset.univ.filter fun c => relabelState e w c = true) =
      (Finset.univ.filter fun c => w c = true).map e.toEmbedding := by
    ext c
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ c))).trans
      (by rw [Finset.mem_map_equiv]; simp)
  rw [ModCube.weight, ModCube.weight, h, Finset.card_map]

/-- **Renaming the coordinates.**  The cube of a code has the homology of the cube with the
coordinates of a code in bijection with its crossings. -/
theorem nonempty_homologyEquiv_relabel (R : Type u) [CommRing R] (hε : IsPointSign D' k ty ε)
    (ext_apply : ∀ w c, relabelState e w (e c) = w c)
    (ext_update : ∀ w c b, relabelState e (update w c b) = update (relabelState e w) (e c) b)
    (i j : ℤ) :
    Nonempty (pointHomology R hε i j ≃ₗ[R]
      (circleCube ((isPointCube_marks D' k).restrict ext_apply ext_update)
        (fun w => D'.circleOf_surjective (relabelState e w))
        ((hε.isOddSign R).restrict e.injective ext_apply ext_update) j).Homology i) := by
  have hpiece : ∀ w, pointPiece R (D'.circleOf (relabelState e w))
      (ModCube.weight (relabelState e w)) j =
      pointPiece R (D'.circleOf (relabelState e w)) (ModCube.weight w) j := fun w => by
    rw [weight_relabelState]
  have := ModCube.nonempty_homologyEquiv_of_face
    (C := circleCube (isPointCube_marks D' k) D'.circleOf_surjective (hε.isOddSign R) j)
    (C' := circleCube ((isPointCube_marks D' k).restrict ext_apply ext_update)
        (fun w => D'.circleOf_surjective (relabelState e w))
        ((hε.isOddSign R).restrict e.injective ext_apply ext_update) j)
    (N := (circleCube (isPointCube_marks D' k) D'.circleOf_surjective (hε.isOddSign R) j).obj)
    (K := fun _ => ⊥)
    (fun _ => le_rfl) (ModCube.isStable_obj _) (fun _ => bot_le) (ModCube.RelAcyclic.refl _)
    (ModCube.RelAcyclic.refl _) (relabelState e) (Equiv.injective _) e e.injective ext_apply
    ext_update 0 (fun w => by rw [weight_relabelState, add_zero])
    (fun v hv => absurd ((relabelState e).surjective v) hv)
    (fun w c _ hc => absurd (e.surjective c) hc) (fun _ => LinearMap.id)
    (fun w x hx => (hpiece w).le hx) (fun w y hy => ⟨y, (hpiece w).ge hy, rfl⟩)
    (fun w x _ => by rw [Submodule.mem_bot, LinearMap.id_apply]) (fun w c _ x _ => rfl) i
  rwa [add_zero] at this

/-- **Relabelled oriented codes.**  Signs of the code `Y` with the prescribed products give, along
a relabelling of `X` onto `Y` that keeps the directions, signs of `X` with the same homology. -/
theorem isPointRelated_of_isoCarrying (R : Type u) [CommRing R]
    {X Y : Σ D : PD, D.Orientation} {k : Y.1.Crossing → ZMod 4} {ty : Bool}
    {ε : Y.1.State → Y.1.Crossing → ℤˣ} (h : PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out)
    (hε : IsPointSign Y.1 k ty ε) (hk : ∀ c, Y.1.isOver (c, k c) = false) :
    IsPointRelated R Y X := by
  obtain ⟨hl, e, r, he, ho, hdir⟩ := h
  have h' : X.1.IsIsoVia Y.1 e r := ⟨hl, he, ho⟩
  refine ⟨k, ty, ε, hε, _, ty, _, hε.restrict h'.isFace h'.circleOf_edgeMap_edgeOf, hk,
    isOver_pullArrows ho hk, fun i j => ?_⟩
  have hh : rawHeight Y i = rawHeight X i := by
    simp only [rawHeight, h'.card_filter_sign_eq hdir]
  have hd : rawDegree Y j = rawDegree X j := by
    simp only [rawDegree, h'.card_filter_sign_eq hdir]
  rw [hh, hd]
  obtain ⟨e₁⟩ := nonempty_homologyEquiv_relabel R hε h'.isFace.ext_apply h'.isFace.ext_update
    (rawHeight X i) (rawDegree X j)
  obtain ⟨e₂⟩ := nonempty_homologyEquiv_pointHomology_face R hε h'.isFace
    h'.circleOf_edgeMap_edgeOf
    ((isPointCube_marks Y.1 k).restrict h'.isFace.ext_apply h'.isFace.ext_update)
    ((hε.isOddSign R).restrict e.injective h'.isFace.ext_apply h'.isFace.ext_update)
    (rawHeight X i) (rawDegree X j)
  exact ⟨e₁.trans e₂⟩

end KhovanovOdd
