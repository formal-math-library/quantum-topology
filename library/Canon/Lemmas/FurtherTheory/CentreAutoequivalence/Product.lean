/-
The functors between centres that belong to bimodule categories compose along composites.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.BalancedTransform
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralFactors
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndHom
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndProduct
import Canon.TensorCat.BimoduleCentreFactors

/-!
# Functors between centres and composites of bimodule categories

Let `M` be a bimodule category from `A` to `B`. A monoidal functor `α` from the centre of `B` to
that of `A` turns the right action on `M` into the left one when `α w ⊙ₗ - ≅ - ⊙ᵣ w`, monoidally
in `w`. If `α` does so for `M` and `β` for `N`, then `β ⋙ α` does so for a composite `P` of `M`
and `N`: on its generators `α (β z) ⊙ₗ (m ⊠ n) ≅ (α (β z) ⊙ₗ m) ⊠ n ≅ (m ⊙ᵣ β z) ⊠ n ≅
m ⊠ (β z ⊙ₗ n) ≅ m ⊠ (n ⊙ᵣ z) ≅ (m ⊠ n) ⊙ᵣ z`.

* `FurtherTheory.CentreAutoequivalence.cross`: this morphism for a pair of morphisms
  `x ⊙ₗ m ⟶ m ⊙ᵣ y` and `y ⊙ₗ n ⟶ n ⊙ᵣ z`; it is multiplicative (`cross_tensor`).
* `FurtherTheory.CentreAutoequivalence.exists_monoidal_comp`: the composite of two such functors.
-/

noncomputable section

namespace FurtherTheory.CentreAutoequivalence

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C}

section Cross

variable (c : FinBimodCat.Composite M N P) {x x' : A.carrier} {y y' : B.carrier} {z z' : C.carrier}

/-- The morphism `x ⊙ₗ (m ⊠ n) ⟶ (m ⊠ n) ⊙ᵣ z` made of `x ⊙ₗ m ⟶ m ⊙ᵣ y` and
`y ⊙ₗ n ⟶ n ⊙ᵣ z`. -/
def cross {m : M.carrier} {n : N.carrier} (f : x ⊙ₗ m ⟶ m ⊙ᵣ y) (g : y ⊙ₗ n ⟶ n ⊙ᵣ z) :
    x ⊙ₗ (c.functor.functor.obj m).obj n ⟶ (c.functor.functor.obj m).obj n ⊙ᵣ z :=
  μₗ (c.functor.functor.flip.obj n) x m ≫ (c.functor.functor.map f).app n ≫
    (c.functor.balancing m y n).hom ≫ (c.functor.functor.obj m).map g ≫
      δᵣ (c.functor.functor.obj m) n z

/-- The crossing of isomorphisms is an isomorphism. -/
theorem isIso_cross {m : M.carrier} {n : N.carrier} (f : x ⊙ₗ m ⟶ m ⊙ᵣ y) (g : y ⊙ₗ n ⟶ n ⊙ᵣ z)
    [IsIso f] [IsIso g] : IsIso (cross c f g) := by
  have h1 : IsIso (μₗ (c.functor.functor.flip.obj n) x m) :=
    (Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n) x m).isIso_hom
  have h2 : IsIso (δᵣ (c.functor.functor.obj m) n z) :=
    (Functor.RightLinear.μᵣIso (c.functor.functor.obj m) n z).isIso_inv
  exact IsIso.comp_isIso' h1 inferInstance

/-- The crossing is natural in the three acting objects. -/
theorem cross_natural {m : M.carrier} {n : N.carrier} {f : x ⊙ₗ m ⟶ m ⊙ᵣ y}
    {g : y ⊙ₗ n ⟶ n ⊙ᵣ z} {f' : x' ⊙ₗ m ⟶ m ⊙ᵣ y'} {g' : y' ⊙ₗ n ⟶ n ⊙ᵣ z'} (s : x ⟶ x')
    (t : y ⟶ y') (r : z ⟶ z') (hf : s ⊵ₗ m ≫ f' = f ≫ m ⊴ᵣ t) (hg : t ⊵ₗ n ≫ g' = g ≫ n ⊴ᵣ r) :
    s ⊵ₗ (c.functor.functor.obj m).obj n ≫ cross c f' g' =
      cross c f g ≫ (c.functor.functor.obj m).obj n ⊴ᵣ r := by
  have h1 : s ⊵ₗ (c.functor.functor.obj m).obj n ≫ μₗ (c.functor.functor.flip.obj n) x' m =
      μₗ (c.functor.functor.flip.obj n) x m ≫ (c.functor.functor.map (s ⊵ₗ m)).app n :=
    μₗ_naturality_left (c.functor.functor.flip.obj n) s m
  have h2 : δᵣ (c.functor.functor.obj m) n z ≫ (c.functor.functor.obj m).obj n ⊴ᵣ r =
      (c.functor.functor.obj m).map (n ⊴ᵣ r) ≫ δᵣ (c.functor.functor.obj m) n z' :=
    (δᵣ_naturality_right (c.functor.functor.obj m) n r).symm
  simp only [cross, Category.assoc]
  rw [reassoc_of% h1, h2, ← NatTrans.comp_app_assoc, ← Functor.map_comp, hf, Functor.map_comp,
    NatTrans.comp_app_assoc, ← Functor.map_comp_assoc, ← hg, Functor.map_comp_assoc,
    c.functor.balancing_naturality_middle_assoc]

/-- Two crossings after each other. -/
theorem cross_tensor {m : M.carrier} {n : N.carrier} (f : x ⊙ₗ m ⟶ m ⊙ᵣ y) (g : y ⊙ₗ n ⟶ n ⊙ᵣ z)
    (f' : x' ⊙ₗ (m ⊙ᵣ y) ⟶ (m ⊙ᵣ y) ⊙ᵣ y') (g' : y' ⊙ₗ n ⟶ n ⊙ᵣ z')
    (θ : ∀ p : P.carrier, x' ⊙ₗ p ⟶ p ⊙ᵣ z')
    (hθ : ∀ {p q : P.carrier} (u : p ⟶ q), x' ⊴ₗ u ≫ θ q = θ p ≫ u ⊵ᵣ z')
    (h : θ ((c.functor.functor.obj (m ⊙ᵣ y)).obj n) = cross c f' g') :
    x' ⊴ₗ cross c f g ≫ θ _ ≫ (αᵣ ((c.functor.functor.obj m).obj n) z z').inv =
      (αₗ x' x ((c.functor.functor.obj m).obj n)).inv ≫
        cross c ((αₗ x' x m).hom ≫ x' ⊴ₗ f ≫ f' ≫ (αᵣ m y y').inv)
          ((αₗ y y' n).hom ≫ y ⊴ₗ g' ≫ (BimoduleCategory.middleAssocIso y n z').inv ≫
            g ⊵ᵣ z' ≫ (αᵣ n z z').inv) := by
  obtain ⟨-, -, -, -, h5⟩ := c.isBimoduleBalanced
  have e1 : x' ⊴ₗ cross c f g ≫ θ _ =
      x' ⊴ₗ μₗ (c.functor.functor.flip.obj n) x m ≫ x' ⊴ₗ (c.functor.functor.map f).app n ≫
        cross c f' g' ≫ (c.functor.balancing m y n).hom ⊵ᵣ z' ≫
          (c.functor.functor.obj m).map g ⊵ᵣ z' ≫ δᵣ (c.functor.functor.obj m) n z ⊵ᵣ z' := by
    rw [← h]
    simp only [cross, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [hθ, reassoc_of% hθ, reassoc_of% hθ]
  have s1 : x' ⊴ₗ (c.functor.functor.map f).app n ≫
      μₗ (c.functor.functor.flip.obj n) x' (m ⊙ᵣ y) =
        μₗ (c.functor.functor.flip.obj n) x' (x ⊙ₗ m) ≫ (c.functor.functor.map (x' ⊴ₗ f)).app n :=
    μₗ_naturality_right (c.functor.functor.flip.obj n) x' f
  have s6 : δᵣ (c.functor.functor.obj m) (n ⊙ᵣ z) z' ≫ δᵣ (c.functor.functor.obj m) n z ⊵ᵣ z' ≫
      (αᵣ ((c.functor.functor.obj m).obj n) z z').inv =
        (c.functor.functor.obj m).map (αᵣ n z z').inv ≫
          δᵣ (c.functor.functor.obj m) n (z ⊗ z') :=
    δᵣ_associativity_inv (c.functor.functor.obj m) n z z'
  have s7 : x' ⊴ₗ μₗ (c.functor.functor.flip.obj n) x m ≫
      μₗ (c.functor.functor.flip.obj n) x' (x ⊙ₗ m) =
        (αₗ x' x ((c.functor.functor.obj m).obj n)).inv ≫
          μₗ (c.functor.functor.flip.obj n) (x' ⊗ x) m ≫
            (c.functor.functor.map (αₗ x' x m).hom).app n := by
    rw [Iso.eq_inv_comp]
    exact (μₗ_associativity (c.functor.functor.flip.obj n) x' x m).symm
  rw [reassoc_of% e1]
  simp only [cross, Category.assoc, Functor.map_comp, NatTrans.comp_app]
  rw [reassoc_of% s1, reassoc_of% s7, ← reassoc_of% h5, ← δᵣ_naturality_left_assoc, s6,
    reassoc_of% (c.functor.balancing_naturality_right m y g'),
    c.functor.balancing_comp_balancing_assoc]

/-- The crossing of the unit constraints. -/
theorem cross_unit (m : M.carrier) (n : N.carrier) :
    cross c ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ≫ (ρᵣ m : m ⊙ᵣ 𝟙_ B.carrier ≅ m).inv)
        ((λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).hom ≫ (ρᵣ n : n ⊙ᵣ 𝟙_ C.carrier ≅ n).inv) =
      (λₗ ((c.functor.functor.obj m).obj n)).hom ≫ (ρᵣ ((c.functor.functor.obj m).obj n)).inv := by
  have h1 : μₗ (c.functor.functor.flip.obj n) (𝟙_ A.carrier) m ≫
      (c.functor.functor.map (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom).app n =
        (λₗ ((c.functor.functor.obj m).obj n)).hom :=
    (μₗ_unitality (c.functor.functor.flip.obj n) m).symm
  have h2 : (c.functor.functor.obj m).map (ρᵣ n : n ⊙ᵣ 𝟙_ C.carrier ≅ n).inv ≫
      δᵣ (c.functor.functor.obj m) n (𝟙_ C.carrier) =
        (ρᵣ ((c.functor.functor.obj m).obj n)).inv :=
    (δᵣ_unitality_inv (c.functor.functor.obj m) n).symm
  simp only [cross, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% h1, h2, reassoc_of% (c.functor.triangle m n), ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]

end Cross

section Hom

variable (c : FinBimodCat.Composite M N P) {x : Center A.carrier} {y : Center B.carrier}
  {z : Center C.carrier}

/-- Transformations `x ⊙ₗ - ⟶ - ⊙ᵣ y` on `M` and `y ⊙ₗ - ⟶ - ⊙ᵣ z` on `N` give one
`x ⊙ₗ - ⟶ - ⊙ᵣ z` on the composite. -/
theorem exists_cross (F : M.actCenterObj x ⟶ M.actCenterRightObj y)
    (G : N.actCenterObj y ⟶ N.actCenterRightObj z) :
    ∃ θ : P.actCenterObj x ⟶ P.actCenterRightObj z, ∀ m n,
      θ.1.app ((c.functor.functor.obj m).obj n) = cross c (F.1.app m) (G.1.app n) := by
  let F' : M.actCenterObj x ⟶ 𝟙 M ≫ M.actCenterRightObj y := F ≫ (Bicategory.leftUnitor _).inv
  let G' : 𝟙 N ≫ N.actCenterObj y ⟶ N.actCenterRightObj z := (Bicategory.leftUnitor _).hom ≫ G
  obtain ⟨θ, hθ, -⟩ := (c.isInducedIso_actCenter x).existsUnique_hom
    (c.isInducedIso_actCenterRight z)
    (c.functor.isBalancedFamily_transform (FinBimodCat.isModuleFamily_app F')
      (FinBimodCat.isActionFamily_app G'))
    (c.functor.isOuterCompatible_transform c.isBimoduleBalanced
      (FinBimodCat.isLeftCompatible_app F') (FinBimodCat.isRightCompatible_app G'))
  refine ⟨θ, fun m n => ?_⟩
  have h := hθ m n
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
  have hF : F'.1.app m = F.1.app m := Category.comp_id _
  have hG : G'.1.app n = G.1.app n := Category.id_comp _
  refine h.trans ?_
  simp only [BalancedFunctor.transform, hF, hG, Category.assoc]
  rfl

end Hom

section Turns

open DrinfeldCenter (forget halfBraiding)

/-- Isomorphisms `α w ⊙ₗ - ≅ - ⊙ᵣ w` of endofunctors of `M`, natural in the central object `w`: the
functor `α` turns the right action of the centre into the left one. -/
abbrev Turning (M : FinBimodCat k A B) (α : DrinfeldCenter B.carrier ⥤ DrinfeldCenter A.carrier) :
    Type _ :=
  α ⋙ (leftCentreModule M).functor ⋙ forget M.oppositeEndCat ≅
    (letI := reverseBraiding (DrinfeldCenter B.carrier); (rightCentreModule M).functor) ⋙
      forget M.oppositeEndCat

variable {α : DrinfeldCenter B.carrier ⥤ DrinfeldCenter A.carrier} (φ : Turning M α)

/-- The transformation at a central object. -/
def homAt (w : DrinfeldCenter B.carrier) : M.actCenterObj (α.obj w) ⟶ M.actCenterRightObj w :=
  φ.hom.app w

/-- The morphism at a central object and an object of `M`. -/
def turn (w : DrinfeldCenter B.carrier) (m : M.carrier) :
    (forget A.carrier).obj (α.obj w) ⊙ₗ m ⟶ m ⊙ᵣ (forget B.carrier).obj w :=
  (homAt φ w).1.app m

/-- This morphism is invertible. -/
instance isIso_turn (w : DrinfeldCenter B.carrier) (m : M.carrier) : IsIso (turn φ w m) :=
  ((CentreFactors.evalAt M m).mapIso (φ.app w)).isIso_hom

/-- It is natural in the object of `M`. -/
theorem turn_natural (w : DrinfeldCenter B.carrier) {m m' : M.carrier} (f : m ⟶ m') :
    (forget A.carrier).obj (α.obj w) ⊴ₗ f ≫ turn φ w m' =
      turn φ w m ≫ f ⊵ᵣ (forget B.carrier).obj w :=
  (homAt φ w).1.naturality f

/-- It is natural in the central object. -/
theorem turn_natural_left {w w' : DrinfeldCenter B.carrier} (t : w ⟶ w') (m : M.carrier) :
    (forget A.carrier).map (α.map t) ⊵ₗ m ≫ turn φ w' m =
      turn φ w m ≫ m ⊴ᵣ (forget B.carrier).map t :=
  congrArg (CentreFactors.evalAt M m).map (φ.hom.naturality t)

/-- It commutes with the left action, through the half-braiding. -/
theorem turn_linear (w : DrinfeldCenter B.carrier) (a : A.carrier) (m : M.carrier) :
    (halfBraiding (α.obj w) a).hom ⊵ₗ m ≫ (αₗ a ((forget A.carrier).obj (α.obj w)) m).hom ≫
        a ⊴ₗ turn φ w m =
      (αₗ ((forget A.carrier).obj (α.obj w)) a m).hom ≫ turn φ w (a ⊙ₗ m) ≫
        (BimoduleCategory.middleAssocIso a m ((forget B.carrier).obj w)).hom := by
  have h : ((αₗ ((forget A.carrier).obj (α.obj w)) a m).inv ≫
      (halfBraiding (α.obj w) a).hom ⊵ₗ m ≫ (αₗ a ((forget A.carrier).obj (α.obj w)) m).hom) ≫
        a ⊴ₗ turn φ w m = turn φ w (a ⊙ₗ m) ≫
          (BimoduleCategory.middleAssocIso a m ((forget B.carrier).obj w)).hom :=
    (homAt φ w).2.1 a m
  rw [← h]
  simp

variable [α.Monoidal]

/-- The tensorator of a functor between centres. -/
def tensorMap (α : DrinfeldCenter B.carrier ⥤ DrinfeldCenter A.carrier) [α.Monoidal]
    (a b : DrinfeldCenter B.carrier) :
    (forget A.carrier).obj (α.obj a) ⊗ (forget A.carrier).obj (α.obj b) ⟶
      (forget A.carrier).obj (α.obj (a ⊗ b)) :=
  (forget A.carrier).map (μ α a b)

/-- The morphism at a tensor product. -/
def turnTensor (a b : DrinfeldCenter B.carrier) (m : M.carrier) :
    (forget A.carrier).obj (α.obj (a ⊗ b)) ⊙ₗ m ⟶
      m ⊙ᵣ ((forget B.carrier).obj a ⊗ (forget B.carrier).obj b) :=
  turn φ (a ⊗ b) m

/-- The morphism at a tensor product is made of those at the factors. -/
theorem turn_tensor [NatTrans.IsMonoidal φ.hom] (a b : DrinfeldCenter B.carrier) (m : M.carrier) :
    (halfBraiding (α.obj b) ((forget A.carrier).obj (α.obj a))).hom ⊵ₗ m ≫ tensorMap α a b ⊵ₗ m ≫
        turnTensor φ a b m =
      (αₗ _ _ m).hom ≫ (forget A.carrier).obj (α.obj b) ⊴ₗ turn φ a m ≫
        turn φ b (m ⊙ᵣ (forget B.carrier).obj a) ≫ (αᵣ m _ _).inv := by
  have h : ((𝟙 _ ≫
      (αₗ ((forget A.carrier).obj (α.obj b)) ((forget A.carrier).obj (α.obj a)) m).inv ≫
        (halfBraiding (α.obj b) ((forget A.carrier).obj (α.obj a))).hom ⊵ₗ m) ≫
          tensorMap α a b ⊵ₗ m) ≫ turnTensor φ a b m =
      ((forget A.carrier).obj (α.obj b) ⊴ₗ turn φ a m ≫
        turn φ b (m ⊙ᵣ (forget B.carrier).obj a)) ≫ 𝟙 _ ≫ (αᵣ m _ _).inv :=
    congrArg (CentreFactors.evalAt M m).map (NatTrans.IsMonoidal.tensor (τ := φ.hom) a b)
  simp only [Category.assoc, Category.id_comp] at h
  rw [← h, Iso.hom_inv_id_assoc]

/-- The morphism at the unit. -/
def turnUnit (m : M.carrier) :
    (forget A.carrier).obj (α.obj (𝟙_ _)) ⊙ₗ m ⟶ m ⊙ᵣ 𝟙_ B.carrier :=
  turn φ (𝟙_ _) m

/-- The unit constraint of a functor between centres. -/
def unitMap (α : DrinfeldCenter B.carrier ⥤ DrinfeldCenter A.carrier) [α.Monoidal] :
    𝟙_ A.carrier ⟶ (forget A.carrier).obj (α.obj (𝟙_ _)) :=
  (forget A.carrier).map (ε α)

/-- The morphism at the unit is given by the unit constraints of the actions. -/
theorem turn_unit [NatTrans.IsMonoidal φ.hom] (m : M.carrier) :
    unitMap α ⊵ₗ m ≫ turnUnit φ m = (λₗ m).hom ≫ (ρᵣ m).inv := by
  have h : ((𝟙 _ ≫ (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).inv) ≫ unitMap α ⊵ₗ m) ≫ turnUnit φ m =
      𝟙 _ ≫ (ρᵣ m).inv :=
    congrArg (CentreFactors.evalAt M m).map (NatTrans.IsMonoidal.unit (τ := φ.hom))
  simp only [Category.assoc, Category.id_comp] at h
  rw [← h, Iso.hom_inv_id_assoc]

variable {β : DrinfeldCenter C.carrier ⥤ DrinfeldCenter B.carrier} [β.Monoidal] (ψ : Turning N β)

/-- The morphisms at a tensor product, in the form in which crossings multiply. -/
theorem turn_tensor_right [NatTrans.IsMonoidal ψ.hom] (a b : DrinfeldCenter C.carrier)
    (n : N.carrier) :
    tensorMap β a b ⊵ₗ n ≫ turnTensor ψ a b n =
      (αₗ _ _ n).hom ≫ (forget B.carrier).obj (β.obj a) ⊴ₗ turn ψ b n ≫
        (BimoduleCategory.middleAssocIso _ n _).inv ≫
          turn ψ a n ⊵ᵣ (forget C.carrier).obj b ≫ (αᵣ n _ _).inv := by
  have h : IsIso ((halfBraiding (β.obj b) ((forget B.carrier).obj (β.obj a))).hom ⊵ₗ n) :=
    (((MonoidalLeftAction.curriedAction B.carrier N.carrier).mapIso
      (halfBraiding (β.obj b) ((forget B.carrier).obj (β.obj a)))).app n).isIso_hom
  rw [← cancel_epi ((halfBraiding (β.obj b) ((forget B.carrier).obj (β.obj a))).hom ⊵ₗ n),
    turn_tensor, reassoc_of% (turn_linear ψ b ((forget B.carrier).obj (β.obj a)) n),
    Iso.hom_inv_id_assoc, ← reassoc_of% (turn_natural ψ b (turn ψ a n))]

variable (c : FinBimodCat.Composite M N P)

/-- The crossing at the unit. -/
theorem cross_turn_unit [NatTrans.IsMonoidal φ.hom] [NatTrans.IsMonoidal ψ.hom] (m : M.carrier)
    (n : N.carrier) :
    (unitMap α ≫ (forget A.carrier).map (α.map (ε β))) ⊵ₗ (c.functor.functor.obj m).obj n ≫
        cross c (turn φ (β.obj (𝟙_ _)) m) (turnUnit ψ n) =
      (λₗ ((c.functor.functor.obj m).obj n)).hom ≫ (ρᵣ ((c.functor.functor.obj m).obj n)).inv := by
  have h : (forget A.carrier).map (α.map (ε β)) ⊵ₗ m ≫ turn φ (β.obj (𝟙_ _)) m =
      turnUnit φ m ≫ m ⊴ᵣ unitMap β := turn_natural_left φ (ε β) m
  rw [← cross_unit, cross_natural c _ (unitMap β) (𝟙 (𝟙_ C.carrier)) ?_ ?_]
  · rw [MonoidalRightAction.actionHomRight_id, Category.comp_id]
  · rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, h, reassoc_of% (turn_unit φ m),
      Category.assoc]
  · rw [turn_unit, MonoidalRightAction.actionHomRight_id, Category.comp_id]

/-- The crossing at a tensor product. -/
theorem cross_turn_tensor [NatTrans.IsMonoidal φ.hom] [NatTrans.IsMonoidal ψ.hom]
    (a b : DrinfeldCenter C.carrier) (m : M.carrier) (n : N.carrier)
    (θ : ∀ p : P.carrier, (forget A.carrier).obj (α.obj (β.obj b)) ⊙ₗ p ⟶
      p ⊙ᵣ (forget C.carrier).obj b)
    (hθ : ∀ {p q : P.carrier} (u : p ⟶ q), (forget A.carrier).obj (α.obj (β.obj b)) ⊴ₗ u ≫ θ q =
      θ p ≫ u ⊵ᵣ (forget C.carrier).obj b)
    (h : ∀ m n, θ ((c.functor.functor.obj m).obj n) = cross c (turn φ (β.obj b) m) (turn ψ b n))
    {t : (forget A.carrier).obj (α.obj (β.obj a)) ⊙ₗ (c.functor.functor.obj m).obj n ⟶
      (c.functor.functor.obj m).obj n ⊙ᵣ (forget C.carrier).obj a}
    (ht : t = cross c (turn φ (β.obj a) m) (turn ψ a n)) :
    ((𝟙 _ ≫ (αₗ _ _ ((c.functor.functor.obj m).obj n)).inv ≫
        (halfBraiding (α.obj (β.obj b)) ((forget A.carrier).obj (α.obj (β.obj a)))).hom ⊵ₗ
          (c.functor.functor.obj m).obj n) ≫
        (tensorMap α (β.obj a) (β.obj b) ≫ (forget A.carrier).map (α.map (μ β a b))) ⊵ₗ
          (c.functor.functor.obj m).obj n) ≫
        cross c (turn φ (β.obj (a ⊗ b)) m) (turnTensor ψ a b n) =
      ((forget A.carrier).obj (α.obj (β.obj b)) ⊴ₗ t ≫ θ _) ≫ 𝟙 _ ≫
        (αᵣ ((c.functor.functor.obj m).obj n) _ _).inv := by
  have e : (forget A.carrier).map (α.map (μ β a b)) ⊵ₗ m ≫ turn φ (β.obj (a ⊗ b)) m =
      turnTensor φ (β.obj a) (β.obj b) m ≫ m ⊴ᵣ tensorMap β a b :=
    turn_natural_left φ (μ β a b) m
  simp only [Category.id_comp, Category.assoc]
  rw [ht, cross_tensor c _ _ _ _ θ hθ (h _ _), ← MonoidalLeftAction.comp_actionHomLeft_assoc]
  congr 1
  rw [cross_natural c _ (tensorMap β a b) (𝟙 ((forget C.carrier).obj a ⊗ (forget C.carrier).obj b))
    ?_ ?_]
  · rw [MonoidalRightAction.actionHomRight_id, Category.comp_id]
  · rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft,
      Category.assoc, Category.assoc, e, reassoc_of% (turn_tensor φ (β.obj a) (β.obj b) m)]
    simp only [Category.assoc]
  · rw [turn_tensor_right, MonoidalRightAction.actionHomRight_id, Category.comp_id]

include c in
/-- If `α` turns the right action of the centre on `M` into the left one and `β` does so for `N`,
then `β ⋙ α` does so for a composite of `M` and `N`. -/
theorem exists_monoidal_comp [NatTrans.IsMonoidal φ.hom] [NatTrans.IsMonoidal ψ.hom] :
    ∃ θ : Turning P (β ⋙ α), NatTrans.IsMonoidal θ.hom := by
  choose θ hθ using fun z => exists_cross c (homAt φ (β.obj z)) (homAt ψ z)
  replace hθ : ∀ z m n, (θ z).1.app ((c.functor.functor.obj m).obj n) =
      cross c (turn φ (β.obj z) m) (turn ψ z n) := hθ
  have hiso : ∀ z, IsIso (θ z) := fun z => c.endHom_isIso _ fun m n => by
    rw [hθ]
    exact isIso_cross c _ _
  let Θ : Turning P (β ⋙ α) := NatIso.ofComponents (fun z => @asIso _ _ _ _ (θ z) (hiso z))
    fun {z z'} r => by
      refine c.endHom_ext fun m n => ?_
      have h := cross_natural c ((forget A.carrier).map (α.map (β.map r)))
        ((forget B.carrier).map (β.map r)) ((forget C.carrier).map r)
        (turn_natural_left φ (β.map r) m) (turn_natural_left ψ r n)
      rw [← hθ, ← hθ] at h
      exact h
  refine ⟨Θ, ⟨?_, fun a b => ?_⟩⟩
  · refine c.endHom_ext fun m n => (congrArg (_ ≫ ·) (hθ _ m n)).trans ?_
    have h : ((𝟙 _ ≫ (λₗ ((c.functor.functor.obj m).obj n) : 𝟙_ A.carrier ⊙ₗ _ ≅ _).inv) ≫
        (unitMap α ≫ (forget A.carrier).map (α.map (ε β))) ⊵ₗ (c.functor.functor.obj m).obj n) ≫
          cross c (turn φ (β.obj (𝟙_ _)) m) (turnUnit ψ n) =
        𝟙 _ ≫ (ρᵣ ((c.functor.functor.obj m).obj n)).inv := by
      rw [Category.id_comp, Category.id_comp, Category.assoc, Iso.inv_comp_eq]
      exact cross_turn_unit φ ψ c m n
    exact h
  · exact c.endHom_ext fun m n => (congrArg (_ ≫ ·) (hθ _ m n)).trans
      (cross_turn_tensor φ ψ c a b m n (θ b).1.app (fun u => (θ b).1.naturality u) (hθ b)
        (hθ a m n))

end Turns

end FurtherTheory.CentreAutoequivalence
