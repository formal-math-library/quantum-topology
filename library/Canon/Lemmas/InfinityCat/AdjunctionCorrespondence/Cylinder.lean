/-
Every functor is associated to a coCartesian fibration over the 1-simplex.
-/
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre

/-!
# The cylinder of a functor

Every functor `F : C ⟶ D` of infinity-categories is associated to a coCartesian fibration over the
1-simplex with fibres isomorphic to `C` over `0` and to `D` over `1` (the dual of Lurie, *Higher
topos theory*, Proposition 5.2.1.3 (1)).

## Main results

* `InfinityCat.exists_isCoCartesianFibration_stdSimplex_one`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open Monadicity Export

/-- The relative nerve of a diagram of infinity-categories has the values as fibres, and the functor
at a morphism is associated to its edge.  The base may be replaced by an isomorphic one. -/
theorem Monadicity.exists_isCoCartesianEdge_pushHom {I : Type u} [SmallCategory I]
    {E : I ⥤ SSet.{u}} (hE : ∀ i, Quasicategory (E.obj i)) {i j : I} (a : i ⟶ j) {T : SSet.{u}}
    (e : nerve I ⟶ T) [IsIso e] {s t : T _⦋0⦌} {f : T _⦋1⦌} (hs : e.app _ (objVertex i) = s)
    (ht : e.app _ (objVertex j) = t) (hf : e.app _ (homEdge a) = f) :
    ∃ (h₀ : E.obj i ⟶ (fibre (relativeNerve.proj E ≫ e) s : SSet.{u}))
      (h₁ : E.obj j ⟶ (fibre (relativeNerve.proj E ≫ e) t : SSet.{u})), IsIso h₀ ∧ IsIso h₁ ∧
      ∃ σ : E.obj i ⊗ Δ[1] ⟶ relativeNerve E,
        σ ≫ relativeNerve.proj E ≫ e = snd _ _ ≫ SSet.yonedaEquiv.symm f ∧
        ι₀ ≫ σ = h₀ ≫ (fibre _ s).ι ∧ ι₁ ≫ σ = E.map a ≫ h₁ ≫ (fibre _ t).ι ∧
        ∀ c, IsCoCartesianEdge (relativeNerve.proj E ≫ e)
          (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ σ)) := by
  subst hs ht hf
  refine ⟨(fibreValueIso E e i).hom, (fibreValueIso E e j).hom, inferInstance, inferInstance,
    pushHom E a, ?_, ι₀_pushHom a, ι₁_pushHom a, fun c =>
      isCoCartesianEdge_comp_iso e (isCoCartesianEdge_pushHom a hE c)⟩
  rw [← Category.assoc, pushHom_proj, Category.assoc, ← yonedaEquiv_symm_comp]

variable {C D : SSet.{u}}

/-- **The cylinder of a functor.**  Every functor is associated to a coCartesian fibration over the
1-simplex whose fibres are isomorphic to its source and its target. -/
theorem exists_isCoCartesianFibration_stdSimplex_one [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) :
    ∃ (M : SSet.{u}) (p : M ⟶ Δ[1]) (h₀ : C ⟶ (fibre p (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}))
      (h₁ : D ⟶ (fibre p (stdSimplex.obj₀Equiv.symm 1) : SSet.{u})),
      IsCoCartesianFibration p ∧ IsIso h₀ ∧ IsIso h₁ ∧ ∃ σ : C ⊗ Δ[1] ⟶ M, σ ≫ p = snd _ _ ∧
        ι₀ ≫ σ = h₀ ≫ (fibre p _).ι ∧ ι₁ ≫ σ = F ≫ h₁ ≫ (fibre p _).ι ∧
          ∀ c, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ σ)) := by
  let E : ULift.{u} (Fin 2) ⥤ SSet.{u} :=
    Monotone.functor (f := ULift.down) (fun _ _ h => h) ⋙ ComposableArrows.mk₁ F
  have hE : ∀ i, Quasicategory (E.obj i) := by
    rintro ⟨i⟩
    fin_cases i
    · exact ‹Quasicategory C›
    · exact ‹Quasicategory D›
  obtain ⟨h₀, h₁, i₀, i₁, σ, hσ, h⟩ := exists_isCoCartesianEdge_pushHom hE (i := ⟨0⟩) (j := ⟨1⟩)
    (homOfLE (Fin.zero_le _)) (stdSimplex.isoNerve.{u} 1).inv (s := stdSimplex.obj₀Equiv.symm 0)
    (t := stdSimplex.obj₀Equiv.symm 1) (f := SSet.yonedaEquiv (𝟙 Δ[1])) rfl rfl
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  rw [Equiv.symm_apply_apply, Category.comp_id] at hσ
  exact ⟨_, _, h₀, h₁, isCoCartesianFibration_proj_comp hE _, i₀, i₁, σ, hσ, h⟩

end InfinityCat
