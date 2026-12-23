import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.Families

/-!
# Evaluation of linear functors

Families of edges of a tensored infinity-category are carried by a family of linear functors to
families of edges of its target.

## Main definitions and results

* `InfinityCat.valueFamily`: the image of a family of edges under a family of linear functors.
* `InfinityCat.valueFamily.isCoCartesianEdge`: it keeps coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {A M E K X : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : E ⟶ A}
  {P : (M ⟶ E) → Prop}

/-- The image of a family of edges under a family of maps. -/
noncomputable def valueFamily (G : M ⊗ X ⟶ E) (e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M) :
    K ⊗ X ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
  curry (lift ((Δ[1] : SSet.{u}) ◁ fst K X ≫ uncurry e) (snd _ _ ≫ snd _ _) ≫ G)

namespace valueFamily

variable (G : M ⊗ X ⟶ E) (e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M)

/-- The ends of the images are the images of the ends. -/
theorem arrowEnd (i : Fin 2) :
    valueFamily G e ≫ InfinityCat.arrowEnd E i = (e ≫ InfinityCat.arrowEnd M i) ▷ X ≫ G := by
  rw [valueFamily, curry_arrowEnd, ← Category.assoc, ← lift_const_uncurry]
  refine congrArg (· ≫ G) ?_
  ext d z <;> rfl

/-- Over the base the images are the edges. -/
theorem map (hG : G ≫ s = fst M X ≫ r) :
    valueFamily G e ≫ (ihom (Δ[1] : SSet.{u})).map s =
      fst K X ≫ e ≫ (ihom (Δ[1] : SSet.{u})).map r := by
  apply uncurry_injective
  rw [valueFamily, uncurry_natural_right, uncurry_curry, Category.assoc, hG, lift_fst_assoc,
    uncurry_natural_left, uncurry_natural_right, Category.assoc]

/-- The image of the edge at a vertex. -/
theorem ihomEdge_app (k : K _⦋0⦌) (x : X _⦋0⦌) :
    ihomEdge ((valueFamily G e).app _ (k, x)) =
      (lift (𝟙 M) (SSet.const x) ≫ G).app _ (ihomEdge (e.app _ k)) := by
  refine (InfinityCat.ihomEdge_app (valueFamily G e)
    (show (K ⊗ X : SSet.{u}) _⦋0⦌ from (k, x))).trans ?_
  rw [InfinityCat.ihomEdge_app e, valueFamily, uncurry_curry, ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv ?_
  simp only [← Category.assoc]
  refine congrArg (· ≫ G) ?_
  ext d z <;> rfl

/-- Linear functors keep coCartesian edges. -/
theorem isCoCartesianEdge (hG : ∀ x : X _⦋0⦌, IsLinearFunctor p r s (lift (𝟙 M) (SSet.const x) ≫ G))
    (he : ∀ k, IsCoCartesianEdge (r ≫ p) (ihomEdge (e.app _ k))) (z : (K ⊗ X : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge (s ≫ p) (ihomEdge ((valueFamily G e).app _ z)) := by
  obtain ⟨k, x⟩ := z
  rw [ihomEdge_app]
  exact (hG x).2 _ (he k)

end valueFamily

end InfinityCat
