/-
Products of 1-morphisms of `Alg₁(Cat_k)` from functors of pairs that commute with the actions.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Product
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Lemmas.TensorCat.Dual.ProductAction

/-!
# Products of 1-morphisms from functors of pairs

* `HigherFusion.BimodCatC.externalProductOfLinearOver`: a universal functor of pairs that commutes
  with the componentwise actions presents a product of bimodule categories.
-/

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

namespace HigherFusion.BimodCatC

universe w

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : TensorCatC k} {M : BimodCatC k A₁ B₁}
  {N : BimodCatC k A₂ B₂} {TA : TensorCatC.Product A₁ A₂ A} {TB : TensorCatC.Product B₁ B₂ B}
  {P : BimodCatC k A B} {G : M.carrier × N.carrier ⥤ P.carrier}

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory

/-- A universal functor of pairs that commutes with the componentwise actions presents a product of
bimodule categories. -/
def externalProductOfLinearOver (hG : IsDeligneKellyProduct k (Functor.curry.obj G))
    {l : LeftLinearOver TB.functor G} {r : RightLinearOver TA.functor G} (h : IsBilinearOver l r) :
    ExternalProduct M N TA TB P where
  functor := Functor.curry.obj G
  isDeligneKellyProduct := hG
  leftIso b₁ b₂ m n := l.iso (b₁, b₂) (m, n)
  rightIso m n a₁ a₂ := r.iso (m, n) (a₁, a₂)
  leftIso_naturality {b₁ b₁' b₂ b₂' m m' n n'} f₁ f₂ g₁ g₂ := by
    change G.map ((f₁ ⊙ₗₘ g₁) ×ₘ 𝟙 (b₂ ⊙ₗ n)) ≫ G.map (𝟙 (b₁' ⊙ₗ m') ×ₘ (f₂ ⊙ₗₘ g₂)) ≫
        (l.iso (b₁', b₂') (m', n')).hom =
      (l.iso (b₁, b₂) (m, n)).hom ≫
        (TB.functor.map (f₁ ×ₘ f₂) ⊙ₗₘ (G.map (g₁ ×ₘ 𝟙 n) ≫ G.map (𝟙 m' ×ₘ g₂)))
    have e : ((f₁ ⊙ₗₘ g₁) ×ₘ 𝟙 (b₂ ⊙ₗ n)) ≫ (𝟙 (b₁' ⊙ₗ m') ×ₘ (f₂ ⊙ₗₘ g₂)) =
        (f₁ ×ₘ f₂) ⊵ₗ ((m, n) : M.carrier × N.carrier) ≫
          ((b₁', b₂') : B₁.carrier × B₂.carrier) ⊴ₗ (g₁ ×ₘ g₂) :=
      Prod.ext ((Category.comp_id _).trans (MonoidalLeftAction.actionHom_def f₁ g₁))
        ((Category.id_comp _).trans (MonoidalLeftAction.actionHom_def f₂ g₂))
    have e' : (g₁ ×ₘ 𝟙 n) ≫ (𝟙 m' ×ₘ g₂) = g₁ ×ₘ g₂ := by simp
    rw [← G.map_comp_assoc, e, ← G.map_comp, e', G.map_comp, Category.assoc, l.naturality_right,
      reassoc_of% l.naturality_left, MonoidalLeftAction.actionHom_def]
  rightIso_naturality {m m' n n' a₁ a₁' a₂ a₂'} g₁ g₂ f₁ f₂ := by
    change G.map ((g₁ ⊙ᵣₘ f₁) ×ₘ 𝟙 (n ⊙ᵣ a₂)) ≫ G.map (𝟙 (m' ⊙ᵣ a₁') ×ₘ (g₂ ⊙ᵣₘ f₂)) ≫
        (r.iso (m', n') (a₁', a₂')).hom =
      (r.iso (m, n) (a₁, a₂)).hom ≫
        ((G.map (g₁ ×ₘ 𝟙 n) ≫ G.map (𝟙 m' ×ₘ g₂)) ⊙ᵣₘ TA.functor.map (f₁ ×ₘ f₂))
    have e : ((g₁ ⊙ᵣₘ f₁) ×ₘ 𝟙 (n ⊙ᵣ a₂)) ≫ (𝟙 (m' ⊙ᵣ a₁') ×ₘ (g₂ ⊙ᵣₘ f₂)) =
        (g₁ ×ₘ g₂) ⊵ᵣ ((a₁, a₂) : A₁.carrier × A₂.carrier) ≫
          ((m', n') : M.carrier × N.carrier) ⊴ᵣ (f₁ ×ₘ f₂) :=
      Prod.ext ((Category.comp_id _).trans (MonoidalRightAction.actionHom_def g₁ f₁))
        ((Category.id_comp _).trans (MonoidalRightAction.actionHom_def g₂ f₂))
    have e' : (g₁ ×ₘ 𝟙 n) ≫ (𝟙 m' ×ₘ g₂) = g₁ ×ₘ g₂ := by simp
    rw [← G.map_comp_assoc, e, ← G.map_comp, e', G.map_comp, Category.assoc, r.naturality_right,
      reassoc_of% r.naturality_left, MonoidalRightAction.actionHom_def]
  leftIso_associativity b₁ b₁' b₂ b₂' m n := by
    refine Eq.trans ?_ (l.associativity (b₁, b₂) (b₁', b₂') (m, n)).symm
    exact (G.map_comp_assoc ((αₗ b₁ b₁' m).hom ×ₘ 𝟙 _) (𝟙 _ ×ₘ (αₗ b₂ b₂' n).hom) _).symm.trans
      (congrArg (G.map · ≫ _) (Prod.ext (Category.comp_id _) (Category.id_comp _)))
  leftIso_unitality m n := by
    refine (l.unitality (m, n)).trans ?_
    exact (congrArg G.map (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)).trans
      (G.map_comp ((λₗ m).hom ×ₘ 𝟙 _) (𝟙 _ ×ₘ (λₗ n).hom))
  rightIso_associativity m n a₁ a₁' a₂ a₂' := by
    refine Eq.trans ?_ (r.associativity (m, n) (a₁, a₂) (a₁', a₂')).symm
    exact (G.map_comp_assoc ((αᵣ m a₁ a₁').hom ×ₘ 𝟙 _) (𝟙 _ ×ₘ (αᵣ n a₂ a₂').hom) _).symm.trans
      (congrArg (G.map · ≫ _) (Prod.ext (Category.comp_id _) (Category.id_comp _)))
  rightIso_unitality m n := by
    refine (r.unitality (m, n)).trans ?_
    exact (congrArg G.map (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)).trans
      (G.map_comp ((ρᵣ m).hom ×ₘ 𝟙 _) (𝟙 _ ×ₘ (ρᵣ n).hom))
  middle b₁ b₂ m n a₁ a₂ := by
    refine Eq.trans ?_ (h (b₁, b₂) (m, n) (a₁, a₂))
    exact (G.map_comp_assoc ((BimoduleCategory.middleAssocIso b₁ m a₁).hom ×ₘ 𝟙 _)
      (𝟙 _ ×ₘ (BimoduleCategory.middleAssocIso b₂ n a₂).hom) _).symm.trans
        (congrArg (G.map · ≫ _) (Prod.ext (Category.comp_id _) (Category.id_comp _)))

end HigherFusion.BimodCatC
