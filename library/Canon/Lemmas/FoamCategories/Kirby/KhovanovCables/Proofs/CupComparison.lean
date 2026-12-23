/-
The movie of an annulus on labelled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CircleMaps
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.Proportional

/-!
# The movie of an annulus on labelled states

In the movie of an annulus a circle is born, an isotopy moves it, and a saddle joins its ends.
Chain maps that keep the rest of the drawn links, one to the link before the saddle and one from
there on, are proportional to the integral maps of this movie, and so are chain maps the other way
to those of the movie backwards.

## Main results

* `Canon.LinkHomology.areProportional_circleIn`,
  `Canon.LinkHomology.areProportional_circleOut`.
-/

open KhRTwo

noncomputable section

namespace Canon.LinkHomology

variable {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R] {Z V W Y : DrawnDiagram}
  {S S' : Set (ℝ × ℝ)} {M : Z.diagram.addCircle.Relabelling V.diagram}
  {G : Chains ℤ V.diagram →ₗ[ℤ] Chains ℤ W.diagram}
  {G' : Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ V.diagram}

/-- Maps that keep the degrees raise them by zero. -/
theorem raisesDegree_zero {F : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram}
    (h : KeepsDegrees Z W F) : RaisesDegree Z W 0 F := fun v g hg => by simpa using h v g hg

section Equivalence

variable (hG : IsOutsideEquiv V W (Equiv.refl _) S G G')
include hG

/-- An equivalence that leaves a part of the plane in its place has coefficients in every ring. -/
theorem keepsOver_of_isOutsideEquiv :
    KeepsOver V W S 0 (extendStates R G) ∧ KeepsOver W V S 0 (extendStates R G') ∧
      EqOnHomology R (extendStates R G ∘ₗ extendStates R G') LinearMap.id := by
  have hS : Equiv.refl (ℝ × ℝ) '' S = S := Set.image_id S
  have hk : KeepsOutside W V (Equiv.refl (ℝ × ℝ)).symm S G' := hS ▸ hG.keeps_from
  refine ⟨keepsOver_extendStates hG.keeps_to (raisesDegree_zero hG.degrees_to) hG.comm_to,
    keepsOver_extendStates hk (raisesDegree_zero hG.degrees_from) hG.comm_from, ?_⟩
  rw [← extendStates_comp]
  refine hG.to_from.extendStates.trans (.of_eq (hom_ext_castStates fun v => ?_))
  rw [extendStates_castStates]
  rfl

variable (hM : IsAddedCircle Z V M) (hcross : ∀ x, Z.drawing.crossingPoint x ∈ S)
  (hover : ∀ p, ∃ y ∈ S, IsOver Z p y)
include hM hcross hover

/-- **A circle is born and moves**: chain maps that keep all that the first link has and raise the
degree by one are proportional to the map of this movie. -/
theorem areProportional_circleIn {P : Chains R Z.diagram →ₗ[R] Chains R W.diagram}
    (hP : KeepsOver Z W S 1 P) : AreProportional (extendStates R (G ∘ₗ circleIn M)) P := by
  obtain ⟨hto, hfrom, hid⟩ := keepsOver_of_isOutsideEquiv (R := R) hG
  have hm : Matches Z W id S := Matches.comp (h := id) (by
    rw [Set.image_id]
    exact hG.matches_to) hM.matches_id
  obtain ⟨c, hc⟩ := KeepsOver.exists_smul_circleIn hM hcross hover hm hfrom hid hP
  refine ⟨extendStates R G ∘ₗ extendStates R (circleIn M), 1, c, ?_, .of_eq ?_, hc⟩
  · have hin : KeepsOver Z V S 1 (extendStates R (circleIn M)) :=
      keepsOver_extendStates hM.keepsOutside_circleIn (raisesDegree_circle M).1 (comm_circle M).1
    rw [← LinearMap.comp_assoc, hto.comm, LinearMap.comp_assoc, hin.comm, LinearMap.comp_assoc]
  · rw [one_smul, extendStates_comp]

/-- **A circle moves back and dies**: chain maps that keep all else and raise the degree by one are
proportional to the map of this movie. -/
theorem areProportional_circleOut {P : Chains R W.diagram →ₗ[R] Chains R Z.diagram}
    (hP : KeepsOver W Z S 1 P) : AreProportional (extendStates R (circleOut M ∘ₗ G')) P := by
  obtain ⟨hto, hfrom, hid⟩ := keepsOver_of_isOutsideEquiv (R := R) hG
  obtain ⟨c, hc⟩ :=
    KeepsOver.exists_smul_circleOut hM hcross hover hG.matches_to hto hid hP
  refine ⟨extendStates R (circleOut M) ∘ₗ extendStates R G', 1, c, ?_, .of_eq ?_, hc⟩
  · have hout : KeepsOver V Z S 1 (extendStates R (circleOut M)) :=
      keepsOver_extendStates hM.keepsOutside_circleOut (raisesDegree_circle M).2.1
        (comm_circle M).2.1
    rw [← LinearMap.comp_assoc, hout.comm, LinearMap.comp_assoc, hfrom.comm, LinearMap.comp_assoc]
  · rw [one_smul, extendStates_comp]

end Equivalence

end Canon.LinkHomology

end
