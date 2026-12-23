import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular

/-!
# The underlying n-fold Segal space preserves products

The underlying n-fold Segal space of a levelwise product of two n-uple simplicial spaces is the
levelwise product of their underlying n-fold Segal spaces: the comparison map, whose components
are induced by the two projections, is an isomorphism.

The route is an induction on `n` through the recursive construction, for cones that are
product cones at every level. The path space, the powers by the vertices of a simplex and the
homotopy fibre product take product cones of simplicial sets to product cones; hence so does
the step in the first direction, level by level, and the induction applies to its levels.

Here a product cone is any pair of maps `p : C ⟶ A`, `q : C ⟶ B` whose pairing `C ⟶ A ⊗ B` is
an isomorphism, which is the form that the induction needs. For the products of a family of
cospans see `HigherCat.hoPullbackPiIso`.

## Main statements

* `HigherCat.isIso_lift_hoPullback_map`: the homotopy fibre product of a product of two cospans
  is the product of the homotopy fibre products.
* `HigherCat.isIso_lift_underlyingSegal_map_app`: the underlying n-fold Segal space takes
  levelwise product cones to levelwise product cones.
* `HigherCat.isIso_prodComparison_underlyingSegal`: the underlying n-fold Segal space preserves
  products of two factors.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

section ProductCone

variable {K C A B : SSet.{u}}

/-- Two maps into the vertex of a product cone agree when their components agree. -/
theorem hom_ext_of_isIso_lift (p : C ⟶ A) (q : C ⟶ B) (h : IsIso (lift p q)) {u v : K ⟶ C}
    (h₁ : u ≫ p = v ≫ p) (h₂ : u ≫ q = v ≫ q) : u = v := by
  rw [← cancel_mono (lift p q)]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, lift_fst]
    exact h₁
  · rw [Category.assoc, Category.assoc, lift_snd]
    exact h₂

/-- The first component of the inverse of the comparison map of a product cone. -/
@[reassoc]
theorem inv_lift_comp_fst (p : C ⟶ A) (q : C ⟶ B) [IsIso (lift p q)] :
    inv (lift p q) ≫ p = fst A B := by
  rw [IsIso.inv_comp_eq, lift_fst]

/-- The second component of the inverse of the comparison map of a product cone. -/
@[reassoc]
theorem inv_lift_comp_snd (p : C ⟶ A) (q : C ⟶ B) [IsIso (lift p q)] :
    inv (lift p q) ≫ q = snd A B := by
  rw [IsIso.inv_comp_eq, lift_snd]

/-- The path space of a product is the product of the path spaces: the path space takes product
cones to product cones. -/
theorem isIso_lift_pathSpace_map (p : C ⟶ A) (q : C ⟶ B) (h : IsIso (lift p q)) :
    IsIso (lift ((ihom Δ[1]).map p) ((ihom Δ[1]).map q)) := by
  have : PreservesLimit (pair A B) (ihom (Δ[1] : SSet.{u})) :=
    ((ihom.adjunction (Δ[1] : SSet.{u})).rightAdjoint_preservesLimits.preservesLimitsOfShape
      (J := Discrete WalkingPair)).preservesLimit
  have e : lift ((ihom Δ[1]).map p) ((ihom Δ[1]).map q) =
      (ihom Δ[1]).map (lift p q) ≫ prodComparison (ihom Δ[1]) A B := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
        ← Functor.map_comp, lift_fst]
    · rw [lift_snd, Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
        ← Functor.map_comp, lift_snd]
  rw [e]
  infer_instance

/-- A power of a product by the vertices of a simplex is the product of the powers: the power
takes product cones to product cones. -/
theorem isIso_lift_vertexPower_map (a : SimplexCategoryᵒᵖ) (p : C ⟶ A) (q : C ⟶ B)
    (h : IsIso (lift p q)) :
    IsIso (lift ((vertexPower.obj a).map p) ((vertexPower.obj a).map q)) := by
  have hp : ∀ v, (lift (fst _ _ ≫ vertexPower.π a A v) (snd _ _ ≫ vertexPower.π a B v) ≫
      inv (lift p q)) ≫ p = fst _ _ ≫ vertexPower.π a A v := fun v => by
    rw [Category.assoc, inv_lift_comp_fst, lift_fst]
  have hq : ∀ v, (lift (fst _ _ ≫ vertexPower.π a A v) (snd _ _ ≫ vertexPower.π a B v) ≫
      inv (lift p q)) ≫ q = snd _ _ ≫ vertexPower.π a B v := fun v => by
    rw [Category.assoc, inv_lift_comp_snd, lift_snd]
  refine ⟨⟨vertexPower.lift a fun v => lift (fst _ _ ≫ vertexPower.π a A v)
    (snd _ _ ≫ vertexPower.π a B v) ≫ inv (lift p q), ?_, ?_⟩⟩
  · refine vertexPower.hom_ext fun v => hom_ext_of_isIso_lift p q h ?_ ?_
    · refine Eq.trans (b := lift ((vertexPower.obj a).map p) ((vertexPower.obj a).map q) ≫
        (lift (fst _ _ ≫ vertexPower.π a A v) (snd _ _ ≫ vertexPower.π a B v) ≫
          inv (lift p q)) ≫ p) (by simp only [Category.assoc]; rfl) ?_
      rw [hp, lift_fst_assoc, Category.id_comp]
      rfl
    · refine Eq.trans (b := lift ((vertexPower.obj a).map p) ((vertexPower.obj a).map q) ≫
        (lift (fst _ _ ≫ vertexPower.π a A v) (snd _ _ ≫ vertexPower.π a B v) ≫
          inv (lift p q)) ≫ q) (by simp only [Category.assoc]; rfl) ?_
      rw [hq, lift_snd_assoc, Category.id_comp]
      rfl
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.id_comp]
      refine vertexPower.hom_ext fun v => ?_
      exact hp v
    · rw [Category.assoc, lift_snd, Category.id_comp]
      refine vertexPower.hom_ext fun v => ?_
      exact hq v

end ProductCone

section HoPullback

variable {X Y Z X' Y' Z' X'' Y'' Z'' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
  {g' : Y' ⟶ Z'} {f'' : X'' ⟶ Z''} {g'' : Y'' ⟶ Z''}

/-- The homotopy fibre product of a product of two cospans is the product of the homotopy fibre
products: a cone of cospans that is a product cone at each of the three places induces a
product cone of homotopy fibre products. -/
theorem isIso_lift_hoPullback_map (α : X'' ⟶ X) (β : Y'' ⟶ Y) (γ : Z'' ⟶ Z)
    (hf : f'' ≫ γ = α ≫ f) (hg : g'' ≫ γ = β ≫ g) (α' : X'' ⟶ X') (β' : Y'' ⟶ Y')
    (γ' : Z'' ⟶ Z') (hf' : f'' ≫ γ' = α' ≫ f') (hg' : g'' ≫ γ' = β' ≫ g')
    (hα : IsIso (lift α α')) (hβ : IsIso (lift β β')) (hγ : IsIso (lift γ γ')) :
    IsIso (lift (hoPullback.map α β γ hf hg) (hoPullback.map α' β' γ' hf' hg')) := by
  have hp := isIso_lift_pathSpace_map γ γ' hγ
  have h₀ : (lift (fst _ _ ≫ hoPullback.fst f g) (snd _ _ ≫ hoPullback.fst f' g') ≫
      inv (lift α α')) ≫ f'' =
      (lift (fst _ _ ≫ hoPullback.path f g) (snd _ _ ≫ hoPullback.path f' g') ≫
        inv (lift ((ihom Δ[1]).map γ) ((ihom Δ[1]).map γ'))) ≫ pathSpace.ev Z'' 0 := by
    refine hom_ext_of_isIso_lift γ γ' hγ ?_ ?_
    · rw [Category.assoc, Category.assoc, hf, inv_lift_comp_fst_assoc, lift_fst_assoc,
        Category.assoc, Category.assoc, Category.assoc, ← pathSpace.map_ev,
        inv_lift_comp_fst_assoc, lift_fst_assoc, Category.assoc, hoPullback.condition₀]
    · rw [Category.assoc, Category.assoc, hf', inv_lift_comp_snd_assoc, lift_snd_assoc,
        Category.assoc, Category.assoc, Category.assoc, ← pathSpace.map_ev,
        inv_lift_comp_snd_assoc, lift_snd_assoc, Category.assoc, hoPullback.condition₀]
  have h₁ : (lift (fst _ _ ≫ hoPullback.snd f g) (snd _ _ ≫ hoPullback.snd f' g') ≫
      inv (lift β β')) ≫ g'' =
      (lift (fst _ _ ≫ hoPullback.path f g) (snd _ _ ≫ hoPullback.path f' g') ≫
        inv (lift ((ihom Δ[1]).map γ) ((ihom Δ[1]).map γ'))) ≫ pathSpace.ev Z'' 1 := by
    refine hom_ext_of_isIso_lift γ γ' hγ ?_ ?_
    · rw [Category.assoc, Category.assoc, hg, inv_lift_comp_fst_assoc, lift_fst_assoc,
        Category.assoc, Category.assoc, Category.assoc, ← pathSpace.map_ev,
        inv_lift_comp_fst_assoc, lift_fst_assoc, Category.assoc, hoPullback.condition₁]
    · rw [Category.assoc, Category.assoc, hg', inv_lift_comp_snd_assoc, lift_snd_assoc,
        Category.assoc, Category.assoc, Category.assoc, ← pathSpace.map_ev,
        inv_lift_comp_snd_assoc, lift_snd_assoc, Category.assoc, hoPullback.condition₁]
  refine ⟨⟨hoPullback.mk _ _ _ h₀ h₁, ?_, ?_⟩⟩
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.mk_fst, Category.id_comp]
      refine hom_ext_of_isIso_lift α α' hα ?_ ?_
      · rw [Category.assoc, Category.assoc, inv_lift_comp_fst, lift_fst, lift_fst_assoc,
          hoPullback.map_fst]
      · rw [Category.assoc, Category.assoc, inv_lift_comp_snd, lift_snd, lift_snd_assoc,
          hoPullback.map_fst]
    · rw [Category.assoc, hoPullback.mk_snd, Category.id_comp]
      refine hom_ext_of_isIso_lift β β' hβ ?_ ?_
      · rw [Category.assoc, Category.assoc, inv_lift_comp_fst, lift_fst, lift_fst_assoc,
          hoPullback.map_snd]
      · rw [Category.assoc, Category.assoc, inv_lift_comp_snd, lift_snd, lift_snd_assoc,
          hoPullback.map_snd]
    · rw [Category.assoc, hoPullback.mk_path, Category.id_comp]
      refine hom_ext_of_isIso_lift _ _ hp ?_ ?_
      · rw [Category.assoc, Category.assoc, inv_lift_comp_fst, lift_fst, lift_fst_assoc,
          hoPullback.map_path]
      · rw [Category.assoc, Category.assoc, inv_lift_comp_snd, lift_snd, lift_snd_assoc,
          hoPullback.map_path]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.id_comp]
      refine hoPullback.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, Category.assoc,
          inv_lift_comp_fst, lift_fst]
      · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, Category.assoc,
          inv_lift_comp_fst, lift_fst]
      · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, Category.assoc,
          inv_lift_comp_fst, lift_fst]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      refine hoPullback.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, Category.assoc,
          inv_lift_comp_snd, lift_snd]
      · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, Category.assoc,
          inv_lift_comp_snd, lift_snd]
      · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, Category.assoc,
          inv_lift_comp_snd, lift_snd]

end HoPullback

section Restrict

variable {n : ℕ}

/-- The step in the first direction takes a levelwise product cone of simplicial objects to a
levelwise product cone. -/
theorem isIso_lift_restrictObjects_map_app_app
    {S S' S'' : SimplicialObject (NUpleSimplicialSpace.{u} n)} (σ : S'' ⟶ S) (σ' : S'' ⟶ S')
    (hσ : ∀ a k, IsIso (lift ((σ.app a).app k) ((σ'.app a).app k))) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsIso (lift ((((restrictObjects n).map σ).app a).app k)
      ((((restrictObjects n).map σ').app a).app k)) := by
  have eα : ∀ {T T' : SimplicialObject (NUpleSimplicialSpace.{u} n)} (τ : T ⟶ T'),
      (τ.app a ≫ T'.map (𝟙 a)).app k ≫ (T'.obj a).map (𝟙 k) = (τ.app a).app k := by
    intro T T' τ
    simp
  have eγ : ∀ {T T' : SimplicialObject (NUpleSimplicialSpace.{u} n)} (τ : T ⟶ T'),
      (((vertexPowers n).map (τ.app (op ⦋0⦌))).app a ≫
        ((vertexPowers n).obj (T'.obj (op ⦋0⦌))).map (𝟙 a)).app k ≫
        (((vertexPowers n).obj (T'.obj (op ⦋0⦌))).obj a).map (𝟙 k) =
      (vertexPower.obj a).map ((τ.app (op ⦋0⦌)).app k) := by
    intro T T' τ
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have eβ : ∀ {T T' : SimplicialObject (NUpleSimplicialSpace.{u} n)} (τ : T ⟶ T'),
      (((vertexPowers n).map ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
        ((τ.app (op ⦋0⦌)).app (op (zeroIndex n))))).app a ≫
        ((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
          ((T'.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).map (𝟙 a)).app k ≫
        (((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
          ((T'.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).obj a).map (𝟙 k) =
      (vertexPower.obj a).map ((τ.app (op ⦋0⦌)).app (op (zeroIndex n))) := by
    intro T T' τ
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have hα : IsIso (lift ((σ.app a ≫ S.map (𝟙 a)).app k ≫ (S.obj a).map (𝟙 k))
      ((σ'.app a ≫ S'.map (𝟙 a)).app k ≫ (S'.obj a).map (𝟙 k))) := by
    rw [eα, eα]
    exact hσ a k
  have hγ : IsIso (lift
      ((((vertexPowers n).map (σ.app (op ⦋0⦌))).app a ≫
        ((vertexPowers n).obj (S.obj (op ⦋0⦌))).map (𝟙 a)).app k ≫
        (((vertexPowers n).obj (S.obj (op ⦋0⦌))).obj a).map (𝟙 k))
      ((((vertexPowers n).map (σ'.app (op ⦋0⦌))).app a ≫
        ((vertexPowers n).obj (S'.obj (op ⦋0⦌))).map (𝟙 a)).app k ≫
        (((vertexPowers n).obj (S'.obj (op ⦋0⦌))).obj a).map (𝟙 k))) := by
    rw [eγ, eγ]
    exact isIso_lift_vertexPower_map a _ _ (hσ _ _)
  have hβ : IsIso (lift
      ((((vertexPowers n).map ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
        ((σ.app (op ⦋0⦌)).app (op (zeroIndex n))))).app a ≫
        ((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
          ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).map (𝟙 a)).app k ≫
        (((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
          ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).obj a).map (𝟙 k))
      ((((vertexPowers n).map ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
        ((σ'.app (op ⦋0⦌)).app (op (zeroIndex n))))).app a ≫
        ((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
          ((S'.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).map (𝟙 a)).app k ≫
        (((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
          ((S'.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).obj a).map (𝟙 k))) := by
    rw [eβ, eβ]
    exact isIso_lift_vertexPower_map a _ _ (hσ _ _)
  exact isIso_lift_hoPullback_map _ _ _
    ((Functor.uncurry.map (Functor.uncurry.map (vertexMaps n))).naturality
      (Prod.mkHom (Prod.mkHom σ (𝟙 a)) (𝟙 k))).symm
    ((Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft
      ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌))
      (Functor.whiskerRight (zeroDegeneracies n) (vertexPowers n))))).naturality
      (Prod.mkHom (Prod.mkHom σ (𝟙 a)) (𝟙 k))).symm _ _ _
    ((Functor.uncurry.map (Functor.uncurry.map (vertexMaps n))).naturality
      (Prod.mkHom (Prod.mkHom σ' (𝟙 a)) (𝟙 k))).symm
    ((Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft
      ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌))
      (Functor.whiskerRight (zeroDegeneracies n) (vertexPowers n))))).naturality
      (Prod.mkHom (Prod.mkHom σ' (𝟙 a)) (𝟙 k))).symm hα hβ hγ

end Restrict

/-- The underlying n-fold Segal space takes levelwise product cones to levelwise product
cones. -/
theorem isIso_lift_underlyingSegal_map_app :
    ∀ (n : ℕ) {A B C : NUpleSimplicialSpace.{u} n} (p : C ⟶ A) (q : C ⟶ B),
      (∀ k, IsIso (lift (p.app k) (q.app k))) →
      ∀ k, IsIso (lift (((underlyingSegal n).map p).app k) (((underlyingSegal n).map q).app k))
  | 0, _, _, _, _, _, h, k => h k
  | 1, _, _, _, _, _, h, k => h k
  | n + 2, A, B, C, p, q, h, k => by
    have hσ : ∀ a κ, IsIso (lift ((((splitFirst (n + 1)).map p).app a).app κ)
        ((((splitFirst (n + 1)).map q).app a).app κ)) :=
      fun a κ => h (op ((consFunctor (n + 1)).obj (a.unop, κ.unop)))
    exact isIso_lift_underlyingSegal_map_app (n + 1)
      (((restrictObjects (n + 1)).map ((splitFirst (n + 1)).map p)).app (op (k.unop 0)))
      (((restrictObjects (n + 1)).map ((splitFirst (n + 1)).map q)).app (op (k.unop 0)))
      (fun κ => isIso_lift_restrictObjects_map_app_app _ _ hσ _ κ)
      (op fun j => k.unop j.succ)

/-- The underlying n-fold Segal space preserves products: at every level, the underlying n-fold
Segal space of a levelwise product `A ⊗ B` is the product of the levels of the underlying
n-fold Segal spaces of `A` and of `B`, by the map whose components are induced by the two
projections. -/
theorem isIso_lift_underlyingSegal_map_fst_snd_app (n : ℕ) (A B : NUpleSimplicialSpace.{u} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsIso (lift (((underlyingSegal n).map (fst A B)).app k)
      (((underlyingSegal n).map (snd A B)).app k)) := by
  refine isIso_lift_underlyingSegal_map_app n (fst A B) (snd A B) (fun k => ?_) k
  have e : lift ((fst A B).app k) ((snd A B).app k) = 𝟙 (A.obj k ⊗ B.obj k) :=
    lift_fst_snd (X := A.obj k) (Y := B.obj k)
  rw [e]
  exact inferInstanceAs (IsIso (𝟙 (A.obj k ⊗ B.obj k)))

/-- The underlying n-fold Segal space preserves products of two factors: the comparison map
from the underlying n-fold Segal space of a levelwise product `A ⊗ B` to the product of the
underlying n-fold Segal spaces of `A` and of `B` is an isomorphism. -/
instance isIso_prodComparison_underlyingSegal (n : ℕ) (A B : NUpleSimplicialSpace.{u} n) :
    IsIso (CartesianMonoidalCategory.prodComparison (underlyingSegal n) A B) := by
  have h : ∀ k, IsIso
      ((CartesianMonoidalCategory.prodComparison (underlyingSegal n) A B).app k) := fun k => by
    have e : (CartesianMonoidalCategory.prodComparison (underlyingSegal n) A B).app k =
        lift (((underlyingSegal n).map (fst A B)).app k)
          (((underlyingSegal n).map (snd A B)).app k) :=
      CartesianMonoidalCategory.hom_ext _ _
        ((congrArg (fun t => t.app k)
          (CartesianMonoidalCategory.prodComparison_fst (underlyingSegal n) A B)).trans
          (lift_fst _ _).symm)
        ((congrArg (fun t => t.app k)
          (CartesianMonoidalCategory.prodComparison_snd (underlyingSegal n) A B)).trans
          (lift_snd _ _).symm)
    rw [e]
    exact isIso_lift_underlyingSegal_map_fst_snd_app n A B k
  exact NatIso.isIso_of_isIso_app _

end HigherCat
