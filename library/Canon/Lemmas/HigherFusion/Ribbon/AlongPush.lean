import Canon.Lemmas.HigherFusion.Ribbon.AlongComparisons

/-!
# Comparisons of the two products read along a braided functor

Comparisons that exhibit a braided monoidal structure on the truncation of a triple simplicial
space as the induced one give, along every braided functor out of it, comparisons read along that
functor.  This is converse to `HigherFusion.AlongComparisons.nonempty_comparisons`.

## Main definitions

* `HigherFusion.EdgeProduct.push`, `HigherFusion.EdgeUnit.push`: the images of comparisons.
* `HigherFusion.BraidedTruncationComparisons.push`: the comparisons along a braided functor.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open Functor.LaxMonoidal

noncomputable section

namespace HigherFusion

variable {E : Type w} [Category.{v} E] [MonoidalCategory E]

section Images

variable {D : Type*} [Category D] [MonoidalCategory D] (F : D ⥤ E) [F.Monoidal]

/-- An associativity has its image. -/
theorem associator_map_image {a b c ab bc x : D} {u : b ⊗ c ⟶ bc} {z : a ⊗ bc ⟶ x}
    {v : a ⊗ b ⟶ ab} {y : ab ⊗ c ⟶ x} {u' : F.obj b ⊗ F.obj c ⟶ F.obj bc}
    {z' : F.obj a ⊗ F.obj bc ⟶ F.obj x} {v' : F.obj a ⊗ F.obj b ⟶ F.obj ab}
    {y' : F.obj ab ⊗ F.obj c ⟶ F.obj x} (hu : u' = μ F b c ≫ F.map u)
    (hz : z' = μ F a bc ≫ F.map z) (hv : v' = μ F a b ≫ F.map v) (hy : y' = μ F ab c ≫ F.map y)
    (h : (α_ a b c).hom ≫ (a ◁ u) ≫ z = (v ▷ c) ≫ y) :
    (α_ (F.obj a) (F.obj b) (F.obj c)).hom ≫ (F.obj a ◁ u') ≫ z' = (v' ▷ F.obj c) ≫ y' := by
  subst hu hz hv hy
  rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.assoc,
    μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp, ← F.map_comp, ← h, F.map_comp,
    ← associativity_assoc F]
  simp only [F.map_comp]

/-- A left unit law has its image. -/
theorem leftUnitor_map_image {d w : D} {e : 𝟙_ D ⟶ d} {t : d ⊗ w ⟶ w} {e' : 𝟙_ E ⟶ F.obj d}
    {t' : F.obj d ⊗ F.obj w ⟶ F.obj w} (he : e' = ε F ≫ F.map e) (ht : t' = μ F d w ≫ F.map t)
    (h : (λ_ w).hom = (e ⊗ₘ 𝟙 w) ≫ t) :
    (λ_ (F.obj w)).hom = (e' ⊗ₘ 𝟙 (F.obj w)) ≫ t' := by
  subst he ht
  rw [tensorHom_id] at h
  rw [tensorHom_id, comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp,
    ← h, left_unitality F w]

/-- A right unit law has its image. -/
theorem rightUnitor_map_image {d w : D} {e : 𝟙_ D ⟶ d} {t : w ⊗ d ⟶ w} {e' : 𝟙_ E ⟶ F.obj d}
    {t' : F.obj w ⊗ F.obj d ⟶ F.obj w} (he : e' = ε F ≫ F.map e) (ht : t' = μ F w d ≫ F.map t)
    (h : (ρ_ w).hom = (𝟙 w ⊗ₘ e) ≫ t) :
    (ρ_ (F.obj w)).hom = (𝟙 (F.obj w) ⊗ₘ e') ≫ t' := by
  subst he ht
  rw [id_tensorHom] at h
  rw [id_tensorHom, whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, ← F.map_comp,
    ← h, right_unitality F w]

end Images

section OneDirection

variable {X : SimplicialObject (NUpleSimplicialSpace.{u} 1)}
  [MonoidalCategory (hoCat (X _⦋1⦌))] (F : hoCat (X _⦋1⦌) ⥤ E) [F.Monoidal]

/-- The image of a comparison of the product. -/
def EdgeProduct.push (τ : EdgeProduct X) : ProductAlong F :=
  NatIso.ofComponents (fun t => Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (τ.app t))
    fun {t t'} f => by
      have hn := congrArg F.map (τ.hom.naturality f)
      simp only [Functor.comp_map, Functor.prod'_map, Functor.prod_map, tensor_map,
        F.map_comp] at hn ⊢
      simp only [Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Iso.app_hom,
        Category.assoc]
      erw [μ_natural_assoc, hn]

/-- Its value at a point. -/
theorem EdgeProduct.push_at (τ : EdgeProduct X) (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)}
    (ha : a = (hoCat.map (X.δ 2)).obj t) (hb : b = (hoCat.map (X.δ 0)).obj t)
    (hc : (hoCat.map (X.δ 1)).obj t = c) :
    (τ.push F).at t ha hb hc = μ F a b ≫ F.map (τ.at t ha hb hc).hom := by
  subst ha hb hc
  simp [EdgeProduct.at, ProductAlong.at, EdgeProduct.push]

/-- The image of a comparison of units. -/
def EdgeUnit.push (η : EdgeUnit X) : UnitAlong F :=
  NatIso.ofComponents (fun t => Functor.Monoidal.εIso F ≪≫ F.mapIso (η.app t))
    fun {t t'} f => by
      have hn := congrArg F.map (η.hom.naturality f)
      simp only [Functor.comp_map, Functor.const_obj_map, F.map_comp] at hn ⊢
      simp only [Iso.trans_hom, Functor.Monoidal.εIso_hom, Functor.mapIso_hom, Iso.app_hom,
        Category.assoc]
      rw [← hn]
      erw [F.map_id, Category.id_comp, Category.id_comp]

/-- Associators have images. -/
theorem EdgeProduct.isAssociator_push {τ : EdgeProduct X} (h : τ.IsAssociator) :
    (τ.push F).IsAssociator := fun t =>
  associator_map_image F (τ.push_at F _ _ _ _) (τ.push_at F _ _ _ _) (τ.push_at F _ _ _ _)
    (τ.push_at F _ _ _ _) (h t)

/-- Left unitors have images. -/
theorem EdgeProduct.isLeftUnitor_push {τ : EdgeProduct X} {η : EdgeUnit X}
    (h : τ.IsLeftUnitor η) : (τ.push F).IsLeftUnitor (η.push F) := fun w =>
  leftUnitor_map_image F rfl (τ.push_at F _ _ _ _) (h w)

/-- Right unitors have images. -/
theorem EdgeProduct.isRightUnitor_push {τ : EdgeProduct X} {η : EdgeUnit X}
    (h : τ.IsRightUnitor η) : (τ.push F).IsRightUnitor (η.push F) := fun w =>
  rightUnitor_map_image F rfl (τ.push_at F _ _ _ _) (h w)

end OneDirection

section Braided

variable [BraidedCategory E] {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
  (F : D ⥤ E) [F.Braided]

/-- An interchange has its image. -/
theorem interchange_map_image {a b c d ab cd ac bd x : D} {t₁ : a ⊗ b ⟶ ab} {t₂ : c ⊗ d ⟶ cd}
    {u : ab ⊗ cd ⟶ x} {u₁ : a ⊗ c ⟶ ac} {u₂ : b ⊗ d ⟶ bd} {t : ac ⊗ bd ⟶ x}
    {t₁' : F.obj a ⊗ F.obj b ⟶ F.obj ab} {t₂' : F.obj c ⊗ F.obj d ⟶ F.obj cd}
    {u' : F.obj ab ⊗ F.obj cd ⟶ F.obj x} {u₁' : F.obj a ⊗ F.obj c ⟶ F.obj ac}
    {u₂' : F.obj b ⊗ F.obj d ⟶ F.obj bd} {t' : F.obj ac ⊗ F.obj bd ⟶ F.obj x}
    (e₁ : t₁' = μ F a b ≫ F.map t₁) (e₂ : t₂' = μ F c d ≫ F.map t₂)
    (e : u' = μ F ab cd ≫ F.map u) (f₁ : u₁' = μ F a c ≫ F.map u₁)
    (f₂ : u₂' = μ F b d ≫ F.map u₂) (f : t' = μ F ac bd ≫ F.map t)
    (h : (t₁ ⊗ₘ t₂) ≫ u = tensorμ a b c d ≫ (u₁ ⊗ₘ u₂) ≫ t) :
    (t₁' ⊗ₘ t₂') ≫ u' = tensorμ (F.obj a) (F.obj b) (F.obj c) (F.obj d) ≫
      (u₁' ⊗ₘ u₂') ≫ t' := by
  subst e₁ e₂ e f₁ f₂ f
  simp only [← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc, ← F.map_comp]
  rw [h, reassoc_of% (tensorμ_comp_μ_tensorHom_μ_comp_μ F a b c d), ← F.map_comp]

end Braided

/-- **The comparisons along a braided functor out of the truncation.** -/
def BraidedTruncationComparisons.push [BraidedCategory E] {Y : NUpleSimplicialSpace.{u} (2 + 1)}
    [MonoidalCategory (BraidedTruncation Y)] [BraidedCategory (BraidedTruncation Y)]
    (B : BraidedTruncationComparisons Y) (F : BraidedTruncation Y ⥤ E) [F.Braided] :
    AlongComparisons F := by
  let : MonoidalCategory (hoCat ((secondDirection Y ⦋1⦌) _⦋1⦌)) :=
    (inferInstance : MonoidalCategory (BraidedTruncation Y))
  let F' : hoCat ((secondDirection Y ⦋1⦌) _⦋1⦌) ⥤ E := F
  let : F'.Monoidal := (inferInstance : F.Monoidal)
  let υ : EdgeProduct (secondDirection Y ⦋1⦌) := B.stackIso
  let η : EdgeUnit (secondDirection Y ⦋1⦌) := B.stackUnitIso
  exact {
    tensorIso := B.tensorIso.push F
    unitIso := B.unitIso.push F
    stackIso := υ.push F'
    stackUnitIso := η.push F'
    associator_eq := EdgeProduct.isAssociator_push F B.associator_eq
    leftUnitor_eq := EdgeProduct.isLeftUnitor_push F B.leftUnitor_eq
    stackLeftUnitor_eq := EdgeProduct.isLeftUnitor_push F' (η := η) B.stackLeftUnitor_eq
    stackRightUnitor_eq := EdgeProduct.isRightUnitor_push F' (η := η) B.stackRightUnitor_eq
    interchange_eq := fun t => interchange_map_image F (B.tensorIso.push_at F _ _ _ _)
      (B.tensorIso.push_at F _ _ _ _) (υ.push_at F' _ _ _ _)
      (υ.push_at F' _ _ _ _) (υ.push_at F' _ _ _ _)
      (B.tensorIso.push_at F _ _ _ _) (B.interchange_eq t) }

end HigherFusion

end
