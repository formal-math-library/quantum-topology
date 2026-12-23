import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Stable.ArrowMaps
import Canon.Lemmas.InfinityCat.Stable.CofibreTriangle

/-!
# Maps of cofibre diagrams in the homotopy category

In a stable ∞-category a commutative square between the first arrows of two cofibre diagrams
extends to a map of the diagrams in their homotopy category.

## Main results

* `InfinityCat.exists_map_cofibreDiagrams`: extension of a square of first arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- Cofibre diagrams form an ∞-category. -/
instance quasicategory_cofibreDiagrams : Quasicategory (cofibreDiagrams C : SSet.{u}) :=
  quasicategory_fullSubcomplex {F | IsCofiberDiagram (homOfVertex F)}

/-- Cofibre diagrams of a stable ∞-category are equivalent to arrows. -/
theorem isEquivalence_hoFunctor_firstArrow (hC : IsStableCategory C) :
    (hoFunctor.map (firstArrow C)).toFunctor.IsEquivalence :=
  isEquivalence_hoFunctor_map
    (isEquivalence_of_trivialFibration _ (hasLiftingProperty_firstArrow hC))

omit [Quasicategory C] in
/-- The first map of a cofibre diagram is the homotopy of its first arrow. -/
theorem firstArrow_whiskerRight_evalHomotopy :
    (cofibreDiagrams C).ι ▷ Δ[1] ≫
        evalHomotopy C (SSet.yonedaEquiv.symm (cofiberShapeEdge 0 0 1 0).edge) =
      firstArrow C ▷ Δ[1] ≫ evalHomotopy C (𝟙 _) := by
  rw [firstArrow, MonoidalCategory.comp_whiskerRight_assoc, pre_whiskerRight_evalHomotopy,
    Category.id_comp]
  refine congrArg (fun e => _ ≫ evalHomotopy C e) (SSet.yonedaEquiv.injective ?_)
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)

/-- The first map of a cofibre diagram is its first arrow. -/
theorem cornerHom_app_eq_arrowHom (F : (cofibreDiagrams C : SSet.{u}) _⦋0⦌) :
    (cornerHom C 0 0 1 0).app (hoObj F) =
      (arrowHom C).app ((hoFunctor.map (firstArrow C)).toFunctor.obj (hoObj F)) := by
  refine congrArg (fun e : Edge ((rectangleCorner C 0 0).app _ F)
    ((rectangleCorner C 1 0).app _ F) =>
      Truncated.HomotopyCategory.homMk e.toTruncated) (Edge.ext ?_)
  refine congrArg SSet.yonedaEquiv (Eq.trans
    (congrArg (lift (SSet.const F) (𝟙 _) ≫ ·) firstArrow_whiskerRight_evalHomotopy) ?_)
  rw [lift_whiskerRight_assoc, SSet.const_comp]
  rfl

/-- **A square between first arrows extends to a map of cofibre diagrams.** -/
theorem exists_map_cofibreDiagrams (hC : IsStableCategory C)
    {F F' : hoFunctor.obj (cofibreDiagrams C : SSet.{u})}
    (u : (cornerFunctor C 0 0).obj F ⟶ (cornerFunctor C 0 0).obj F')
    (v : (cornerFunctor C 1 0).obj F ⟶ (cornerFunctor C 1 0).obj F')
    (h : (cornerHom C 0 0 1 0).app F ≫ v = u ≫ (cornerHom C 0 0 1 0).app F') :
    ∃ m : F ⟶ F', (cornerFunctor C 0 0).map m = u ∧ (cornerFunctor C 1 0).map m = v := by
  have := isEquivalence_hoFunctor_firstArrow hC
  obtain ⟨F, rfl⟩ : ∃ w, F = hoObj w := ⟨F.1.as, rfl⟩
  obtain ⟨F', rfl⟩ : ∃ w, F' = hoObj w := ⟨F'.1.as, rfl⟩
  obtain ⟨m, hm₀, hm₁⟩ := exists_map_arrows_of_comm
    (A := (hoFunctor.map (firstArrow C)).toFunctor.obj (hoObj F))
    (A' := (hoFunctor.map (firstArrow C)).toFunctor.obj (hoObj F')) u v
      (by rw [← cornerHom_app_eq_arrowHom, ← cornerHom_app_eq_arrowHom]; exact h)
  obtain ⟨m', rfl⟩ := (hoFunctor.map (firstArrow C)).toFunctor.map_surjective m
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m'
  exact ⟨Truncated.HomotopyCategory.homMk e.toTruncated, hm₀, hm₁⟩

end InfinityCat
