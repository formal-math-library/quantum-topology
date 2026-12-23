/-
Functoriality of relative tensor products.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.OverIdentity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.ProductMaps

/-!
# Functoriality of relative tensor products

* `Square`: commutative squares of morphisms over braided functors.
* `mapProduct_id`, `mapProduct_square`: products of identities and of commutative squares.
-/

universe w u v v' v₁ v₂

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (restricted)

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

variable {E₁ : Type v₁} [Category.{u} E₁] [Preadditive E₁] [Linear k E₁] [MonoidalCategory E₁]
  [BraidedCategory E₁] {E₂ : Type v₂} [Category.{u} E₂] [Preadditive E₂] [Linear k E₂]
  [MonoidalCategory E₂] [BraidedCategory E₂] {E' : Type v'} [Category.{u} E'] [Preadditive E']
  [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E₁} [t.Braided] [t.Additive]
  [t.Linear k] {t' : E₁ ⥤ E'} [t'.Braided] [t'.Additive] [t'.Linear k] {s : E ⥤ E₂} [s.Braided]
  [s.Additive] [s.Linear k] {s' : E₂ ⥤ E'} [s'.Braided] [s'.Additive] [s'.Linear k]
  {X D : CentralCat.{w, u} k ι E} {Y C : CentralCat.{w, u} k ι E₁}
  {W B : CentralCat.{w, u} k ι E₂} {Z A : CentralCat.{w, u} k ι E'}

/-- A square of morphisms over braided functors commutes up to isomorphisms of coefficients. -/
structure Square (Φ : X ⟶ restricted t Y) (Φ' : Y ⟶ restricted t' Z) (Ψ : X ⟶ restricted s W)
    (Ψ' : W ⟶ restricted s' Z) (τ : ∀ e, t'.obj (t.obj e) ≅ s'.obj (s.obj e)) : Prop where
  /-- The square of functors commutes. -/
  functor : LinearGrayCat.Functor.comp (under Φ) (under Φ') =
    LinearGrayCat.Functor.comp (under Ψ) (under Ψ')
  /-- It is compatible with the central functors. -/
  central (i : ι) (e : E) : mapFun ((under Φ').fn i i) (compat Φ i e) * compat Φ' i (t.obj e) *
      cell ((Z.central.fn i).map (τ e).hom) =
    mapFun ((under Ψ').fn i i) (compat Ψ i e) * compat Ψ' i (s.obj e)

variable {Φ : X ⟶ restricted t Y} {Φ' : Y ⟶ restricted t' Z} {Ψ : X ⟶ restricted s W}
  {Ψ' : W ⟶ restricted s' Z} {τ : ∀ e, t'.obj (t.obj e) ≅ s'.obj (s.obj e)}

theorem Square.commutes (h : Square Φ Φ' Ψ Ψ' τ) (i j : ι) :
    (EquivariantFun.ofHom Φ i j).Commutes (EquivariantFun.ofHom Φ' i j)
      (EquivariantFun.ofHom Ψ i j) (EquivariantFun.ofHom Ψ' i j) τ where
  fn {x y f g} α := congrArg (fun F : LinearGrayCat.Functor X.toGrayCat Z.toGrayCat =>
    GrayCategories.cell (((F.fn i j).map x y).map α)) h.functor
  iso x e := by
    have h₀ : (under Φ').obj i j ((under Φ).obj i j x) = (under Ψ').obj i j ((under Ψ).obj i j x) :=
      congrArg (fun F : LinearGrayCat.Functor X.toGrayCat Z.toGrayCat => F.obj i j x) h.functor
    have h₁ := congrArg (Cells.tensorRight Z.toGrayCat ((under Φ').obj i j ((under Φ).obj i j x)))
      (h.central i e)
    rw [map_mul, map_mul, map_mul, ← mapFun_tensorRight, ← value_eq, ← value_eq, ← actMap_eq, h₀,
      ← mapFun_tensorRight, ← value_eq, ← value_eq, ← h₀] at h₁
    exact h₁

/-- Commutative squares over `E` are commutative over the identity of `E`. -/
theorem square_overIdentity {X Y W Z : CentralCat.{w, u} k ι E} {Φ : X ⟶ Y} {Φ' : Y ⟶ Z}
    {Ψ : X ⟶ W} {Ψ' : W ⟶ Z} (h : Φ ≫ Φ' = Ψ ≫ Ψ') :
    Square (overIdentity Φ) (overIdentity Φ') (overIdentity Ψ) (overIdentity Ψ')
      (fun e => Iso.refl e) where
  functor := congrArg CentralCat.Hom.functor h
  central i e := by
    have h₁ : cell ((Z.central.fn i).map (𝟙 e)) = 1 :=
      (congrArg cell ((Z.central.fn i).map_id _)).trans (cell_id _)
    refine (congrArg₂ (· * ·) (cell_compatIso_comp Φ Φ' i e).symm h₁).trans
      ((mul_one _).trans (Eq.trans ?_ (cell_compatIso_comp Ψ Ψ' i e)))
    rw [h]

theorem commutes_id (X : CentralCat.{w, u} k ι E) (i j : ι) :
    (EquivariantFun.ofHom (overIdentity (𝟙 X)) i j).Commutes (EquivariantFun.id X i j)
      (EquivariantFun.id X i j) (EquivariantFun.id X i j) (fun _ => Iso.refl _) where
  fn _ := rfl
  iso x e := by
    have h : cell ((EquivariantFun.ofHom (overIdentity (𝟙 X)) i j).iso x e).hom = 1 :=
      (value_eq (overIdentity (𝟙 X)) x e).trans ((congrArg _ (cell_compatIso_id X i e)).trans
        (map_one _))
    rw [h, EquivariantFun.cell_id_iso, EquivariantFun.cell_id_iso, EquivariantFun.cell_id_iso,
      map_one, EquivariantFun.actMap_refl, mul_one]

variable [IsAlgClosed k] [IsMultifusion k E]

/-- Products of identities are identities. -/
theorem mapProduct_id (X D : CentralCat.{w, u} k ι E) :
    mapProduct (overIdentity (𝟙 X)) (overIdentity (𝟙 D)) = LinearGrayCat.Functor.id _ :=
  GrayCategories.functor_ext fun α => (cell_map_id _).symm.trans
    ((cell_map_map (commutes_id X _ _) (commutes_id D _ _) α).trans
      ((cell_map_id _).trans (cell_map_id _)))

variable [IsMultifusion k E₁] [IsMultifusion k E₂] [IsMultifusion k E']

/-- Products of commutative squares are commutative squares. -/
theorem mapProduct_square {Γ : D ⟶ restricted t C} {Γ' : C ⟶ restricted t' A}
    {Δ : D ⟶ restricted s B} {Δ' : B ⟶ restricted s' A} (h : Square Φ Φ' Ψ Ψ' τ)
    (h' : Square Γ Γ' Δ Δ' τ) : (mapProduct Φ Γ).comp (mapProduct Φ' Γ') =
      (mapProduct Ψ Δ).comp (mapProduct Ψ' Δ') :=
  GrayCategories.functor_ext fun α => cell_map_map (h.commutes _ _) (h'.commutes _ _) α

end FurtherProofs.RelativeProduct
