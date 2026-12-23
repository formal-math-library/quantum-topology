import Canon.Lemmas.InfinityCat.LinearTransform.Families
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FinalUnique
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalArrows

/-!
# Families of linear functors given by vertical arrows

A family of linear functors into `E` with a transformation to a map `T` along `f₀ : E ⟶ N`, over
`A`, is a section of the vertical arrows over the parameters.  A family whose section has values
final over the parameters receives a transformation from any other one, and is naturally
equivalent to it when the components of that transformation at the underlying infinity-category
are invertible.

## Main results

* `InfinityCat.areNaturallyEquivalent_of_vertArrows_sections`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {A M E N X : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : E ⟶ A}
  {P : (M ⟶ E) → Prop} {q : N ⟶ A} {f₀ : E ⟶ N} {T : M ⊗ X ⟶ N}

/-- Two families of linear functors given by sections of vertical arrows, the second with values
final over the parameters, are naturally equivalent if every edge between their values at an
underlying object, over that object, has invertible image in `E`. -/
theorem areNaturallyEquivalent_of_vertArrows_sections [InnerFibration s] (hE : IsLeftTensored p s)
    (hM : IsCoCartesianFibration (r ≫ p)) (hf₀ : f₀ ≫ q = s) (hT : T ≫ q = fst M X ≫ r)
    {Φ Φ' : X ⟶ (linearFunctorsOn p r s P : SSet.{u})} {m m' : M ⊗ X ⟶ vertArrows q f₀ T}
    (hm : m ≫ vertArrows.π₁ q f₀ T = 𝟙 _) (hm' : m' ≫ vertArrows.π₁ q f₀ T = 𝟙 _)
    (hΦ : m ≫ vertArrows.π₀ q f₀ T =
      MonoidalClosed.uncurry (Φ ≫ (linearFunctorsOn p r s P).ι))
    (hΦ' : m' ≫ vertArrows.π₀ q f₀ T =
      MonoidalClosed.uncurry (Φ' ≫ (linearFunctorsOn p r s P).ι))
    (hfin : ∀ k, IsFinalOver (vertArrows.π₁ q f₀ T) (m'.app _ k))
    (hinv : ∀ (k : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) (x : X _⦋0⦌)
      (g : Δ[1] ⟶ vertArrows q f₀ T),
      g ≫ vertArrows.π₁ q f₀ T = SSet.const (show (M ⊗ X : SSet.{u}) _⦋0⦌ from (k.1, x)) →
      g.app _ (stdSimplex.obj₀Equiv.symm 0) = m.app _ (k.1, x) →
      g.app _ (stdSimplex.obj₀Equiv.symm 1) = m'.app _ (k.1, x) →
      IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (g ≫ vertArrows.π₀ q f₀ T)))) :
    AreNaturallyEquivalent Φ Φ' := by
  obtain ⟨Ψ, hΨ, hΨπ⟩ := exists_cylinder_of_isFinalOver (π := vertArrows.π₁ q f₀ T) ![m, m']
    (snd _ _) (fun ε => by
      fin_cases ε
      · exact (lift_snd _ _).trans hm.symm
      · exact (lift_snd _ _).trans hm'.symm) hfin
  let Z : (M ⊗ X) ⊗ Δ[1] ⟶ vertArrows q f₀ T := lift (snd _ _) (fst _ _) ≫ Ψ
  have hZ₀ : ι₀ ≫ Z = m := by
    rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]
    exact hΨ 0
  have hZ₁ : ι₁ ≫ Z = m' := by
    rw [← Category.assoc, comp_lift, ι₁_snd, ι₁_fst]
    exact hΨ 1
  refine areNaturallyEquivalent_linearFunctorsOn hE hM (Z ≫ vertArrows.π₀ q f₀ T)
    (by rw [reassoc_of% hZ₀, hΦ]) (by rw [reassoc_of% hZ₁, hΦ']) ?_ fun k x => ?_
  · rw [Category.assoc, ← hf₀, ← vertArrows.π₁_comp_eq, hT, Category.assoc, reassoc_of% hΨπ,
      lift_snd_assoc]
  · rw [← Category.assoc]
    refine hinv k x _ ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, hΨπ, lift_snd, lift_fst]
    · rw [← hZ₀, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
      exact congrArg (Z.app (op ⦋0⦌)) (Prod.ext (const_app_vertex (K := (M ⊗ X : SSet.{u}))
        (k.1, x) (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) rfl)
    · rw [← hZ₁, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
      exact congrArg (Z.app (op ⦋0⦌)) (Prod.ext (const_app_vertex (K := (M ⊗ X : SSet.{u}))
        (k.1, x) (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) rfl)

end InfinityCat
