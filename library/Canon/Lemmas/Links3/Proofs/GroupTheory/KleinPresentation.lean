/-
The presentation of the group of a Klein vertex.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallModels
import Canon.Published3.GroupTheory.NonorientableSurfaceGroup

/-!
# The listed presentation of the group of the Klein bottle

* `Published3.Links.KleinPresentation.exists_mulEquiv`: the listed presentation with the relator
  `t a t⁻¹ a` presents the fundamental group of the Klein bottle, where `t` is the first of the two
  standard generators and `a` the second.
-/

open LowDimensionalTopology

namespace Published3.Links.KleinPresentation

/-- **The group of a Klein vertex is the fundamental group of the Klein bottle**: the letter `0` is
the generator that is inverted by the one of the letter `1`. -/
theorem exists_mulEquiv :
    ∃ e : listedGroup Fibred.kleinPresentation ≃* KleinBottleGroup,
      e (listedVal Fibred.kleinPresentation [(0, true)]) = KleinBottleGroup.generator 1 ∧
        e (listedVal Fibred.kleinPresentation [(1, true)]) = KleinBottleGroup.generator 0 := by
  set x := KleinBottleGroup.generator 0
  set y := KleinBottleGroup.generator 1
  let P := Fibred.kleinPresentation
  have hxy : y * x * y * x⁻¹ = 1 := PresentedGroup.one_of_mem (rels := {kleinBottleRelator}) rfl
  obtain ⟨A, hA⟩ := Sol.exists_hom_of_eval (P := P)
    (fun k => if k = 0 then y else if k = 1 then x else 1)
    (fun k (hk : 2 ≤ k) => by rw [if_neg (by omega), if_neg (by omega)])
    (fun r hr => by
      obtain rfl := List.mem_singleton.1 hr
      have h : x * (y * (x⁻¹ * y)) = y⁻¹ * (y * x * y * x⁻¹) * y := by group
      simp [h, hxy])
  have hP : Sol.gen P 1 * (Sol.gen P 0 * ((Sol.gen P 1)⁻¹ * Sol.gen P 0)) = 1 := by
    simpa using Sol.eval_gen_relator (P := P) (List.mem_singleton_self _)
  have hB : ∀ r ∈ ({kleinBottleRelator} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift ![Sol.gen P 1, Sol.gen P 0] r = 1 := by
    rintro _ rfl
    have h : Sol.gen P 0 * Sol.gen P 1 * Sol.gen P 0 * (Sol.gen P 1)⁻¹ = Sol.gen P 0 *
      (Sol.gen P 1 * (Sol.gen P 0 * ((Sol.gen P 1)⁻¹ * Sol.gen P 0))) * (Sol.gen P 0)⁻¹ := by group
    simp [kleinBottleRelator, h, hP]
  have hB' : ∀ i, PresentedGroup.toGroup hB (KleinBottleGroup.generator i) =
      ![Sol.gen P 1, Sol.gen P 0] i := fun i => PresentedGroup.toGroup.of hB
  refine ⟨MonoidHom.toMulEquiv A (PresentedGroup.toGroup hB) (PresentedGroup.ext fun k => ?_)
    (PresentedGroup.ext fun i => ?_), hA 0, hA 1⟩
  · refine (congrArg (PresentedGroup.toGroup hB) (hA k)).trans ?_
    rcases k with _ | _ | k
    · exact hB' 1
    · exact hB' 0
    · exact (map_one _).trans (listedVal_of_le (P := P) (show 2 ≤ k + 1 + 1 by omega)).symm
  · refine (congrArg A (hB' i)).trans ?_
    fin_cases i
    · exact hA 1
    · exact hA 0

end Published3.Links.KleinPresentation
