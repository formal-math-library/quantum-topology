import Canon.Lemmas.HigherFusion.GappedBoundary.ChainFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Comparing the monoidal functors of maps of chain diagrams

Composable maps of chain diagrams give composable monoidal functors, and a map through a diagram
whose chains of length one are all uniquely isomorphic gives the trivial monoidal functor.

## Main results

* `HigherFusion.ChainDiagram.exists_functor_iso_comp`
* `HigherFusion.ChainDiagram.exists_functor_iso_unit`
* `HigherFusion.unique_hom_of_diagonal`: a category whose diagonal image is everything.
-/

open CategoryTheory Opposite MonoidalCategory Simplicial
open Functor.LaxMonoidal

universe v u v₁ u₁ v₂ u₂

namespace HigherFusion

/-- A functor whose pair with itself is an equivalence onto all pairs leaves exactly one morphism
between any two objects. -/
theorem unique_hom_of_diagonal {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    (F : P ⥤ C) [(F.prod' F).IsEquivalence] (p p' : P) : Nonempty (Unique (p ⟶ p')) := by
  have key : ∀ {a b : P} (f g : F.obj a ⟶ F.obj b), f = g := fun f g =>
    (congrArg Prod.fst ((F.prod' F).map_preimage (Prod.mkHom f g))).symm.trans
      (congrArg Prod.snd ((F.prod' F).map_preimage (Prod.mkHom f g)))
  let t := (F.prod' F).objObjPreimageIso (F.obj p, F.obj p')
  let e : F.obj p ≅ F.obj p' :=
    ((CategoryTheory.Prod.fst C C).mapIso t).symm ≪≫ (CategoryTheory.Prod.snd C C).mapIso t
  exact ⟨{ default := (F.prod' F).preimage (Prod.mkHom e.hom e.hom)
           uniq := fun f => (F.prod' F).map_injective (Prod.ext (key _ _) (key _ _)) }⟩

namespace ChainDiagram

variable {P Q R : ChainDiagram.{v, u}}

/-- Equal maps have equal tensorators. -/
theorem functorTensor_congr {Φ Φ' : P.diagram ⟶ Q.diagram} (h : Φ = Φ') (x y : P.Underlying) :
    (functorTensor Φ x y).hom ≫ eqToHom (show (functor Φ).obj _ = (functor Φ').obj _ by rw [h]) =
      tensorMap (eqToHom (show (functor Φ).obj x = (functor Φ').obj x by rw [h]))
          (eqToHom (show (functor Φ).obj y = (functor Φ').obj y by rw [h])) ≫
        (functorTensor Φ' x y).hom := by
  subst h
  simp [tensorMap_id]

/-- The monoidal functor of a composite is the composite of the monoidal functors. -/
theorem exists_functor_iso_comp (Φ : P.diagram ⟶ Q.diagram) (Ψ : Q.diagram ⟶ R.diagram)
    {χ : P.diagram ⟶ R.diagram} (h : Φ ≫ Ψ = χ) :
    letI := P.monoidalCategory
    letI := Q.monoidalCategory
    letI := R.monoidalCategory
    letI := functorMonoidal Φ
    letI := functorMonoidal Ψ
    letI := functorMonoidal χ
    ∃ e : functor Φ ⋙ functor Ψ ≅ functor χ,
      (∀ x, e.hom.app x = eqToHom (by rw [← h]; rfl)) ∧
      ∀ x y, μ (functor Φ ⋙ functor Ψ) x y ≫ e.hom.app (x ⊗ y) =
        (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ (functor χ) x y := by
  let := P.monoidalCategory
  let := Q.monoidalCategory
  let := R.monoidalCategory
  let := functorMonoidal Φ
  let := functorMonoidal Ψ
  let := functorMonoidal χ
  have he : functor Φ ⋙ functor Ψ = functor χ := by rw [← h]; rfl
  refine ⟨eqToIso he, fun x => eqToHom_app he x, fun x y => ?_⟩
  have hc := functorTensor_congr h x y
  rw [functorTensor_comp] at hc
  simp only [eqToIso.hom, eqToHom_app]
  exact hc

/-- The tensorator at a triangle, with equalities of objects for the edges of the image. -/
theorem functor_map_compIso_eqToHom {m : SimplexCategory} (Φ : P.diagram ⟶ Q.diagram)
    (φ : ⦋2⦌ ⟶ m) {p q r : ⦋1⦌ ⟶ m}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (W : P.Level m)
    (ep : (Q.pr p).obj ((levelMap Φ m).obj W) = (functor Φ).obj ((P.pr p).obj W))
    (eq : (Q.pr q).obj ((levelMap Φ m).obj W) = (functor Φ).obj ((P.pr q).obj W))
    (er : (Q.pr r).obj ((levelMap Φ m).obj W) = (functor Φ).obj ((P.pr r).obj W)) :
    (functorTensor Φ ((P.pr p).obj W) ((P.pr q).obj W)).hom ≫
        (functor Φ).map (compIso φ hp hq hr W).hom =
      tensorMap (eqToHom ep.symm) (eqToHom eq.symm) ≫
        (compIso φ hp hq hr ((levelMap Φ m).obj W)).hom ≫ eqToHom er := by
  rw [functor_map_compIso]
  simp only [imageCompIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    edgeIso_hom_app, edgeIso_inv_app]
  rfl

/-- A map out of a diagram with only trivial chains of length one is trivialised compatibly
with composition. -/
theorem exists_trivialisation (Ψ : Q.diagram ⟶ R.diagram)
    (hQ : ∀ W W' : Q.Underlying, Nonempty (Unique (W ⟶ W'))) :
    letI := Q.monoidalCategory
    letI := R.monoidalCategory
    letI := functorMonoidal Ψ
    ∃ t : ∀ W : Q.Underlying, (functor Ψ).obj W ≅ 𝟙_ R.Underlying,
      (∀ {W W' : Q.Underlying} (f : W ⟶ W'), (functor Ψ).map f ≫ (t W').hom = (t W).hom) ∧
      ∀ W W', μ (functor Ψ) W W' ≫ (t (W ⊗ W')).hom =
        ((t W).hom ⊗ₘ (t W').hom) ≫ (λ_ (𝟙_ R.Underlying)).hom := by
  let := Q.monoidalCategory
  let := R.monoidalCategory
  let := functorMonoidal Ψ
  have hsub : ∀ {W W' : Q.Underlying} (f g : W ⟶ W'), f = g := fun f g =>
    ((hQ _ _).some.uniq f).trans ((hQ _ _).some.uniq g).symm
  let d : ∀ W, W ≅ 𝟙_ Q.Underlying := fun W =>
    { hom := (hQ _ _).some.default
      inv := (hQ _ _).some.default
      hom_inv_id := hsub _ _
      inv_hom_id := hsub _ _ }
  let t : ∀ W, (functor Ψ).obj W ≅ 𝟙_ R.Underlying := fun W =>
    (functor Ψ).mapIso (d W) ≪≫ (Functor.Monoidal.εIso (functor Ψ)).symm
  refine ⟨t, fun {W W'} f => ?_, fun W W' => ?_⟩
  · simp only [t, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp]
    rw [hsub (f ≫ (d W').hom) (d W).hom]
  · have hu : μ (functor Ψ) (𝟙_ Q.Underlying) (𝟙_ Q.Underlying) ≫
        (functor Ψ).map (λ_ (𝟙_ Q.Underlying)).hom ≫ (Functor.Monoidal.εIso (functor Ψ)).inv =
          ((Functor.Monoidal.εIso (functor Ψ)).inv ⊗ₘ (Functor.Monoidal.εIso (functor Ψ)).inv) ≫
            (λ_ (𝟙_ R.Underlying)).hom := by
      have hl := left_unitality (functor Ψ) (𝟙_ Q.Underlying)
      rw [← cancel_epi ((Functor.Monoidal.εIso (functor Ψ)).hom ▷
        (functor Ψ).obj (𝟙_ Q.Underlying))]
      simp only [Functor.Monoidal.εIso_hom] at hl ⊢
      rw [← reassoc_of% hl, tensorHom_def, Category.assoc,
        ← comp_whiskerRight_assoc, ← Functor.Monoidal.εIso_hom, Iso.hom_inv_id, id_whiskerRight,
        Category.id_comp, leftUnitor_naturality]
    have hd : (d (W ⊗ W')).hom = ((d W).hom ⊗ₘ (d W').hom) ≫ (λ_ (𝟙_ Q.Underlying)).hom :=
      hsub _ _
    simp only [t, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [hd, Functor.map_comp, Category.assoc, ← μ_natural_assoc, hu,
      tensorHom_comp_tensorHom_assoc]

/-- A map through a trivialised map gives the trivial functor. -/
theorem exists_functor_iso_unit (Φ : P.diagram ⟶ Q.diagram) (Ψ : Q.diagram ⟶ R.diagram)
    {χ : P.diagram ⟶ R.diagram} (h : Φ ≫ Ψ = χ) :
    letI := P.monoidalCategory
    letI := Q.monoidalCategory
    letI := R.monoidalCategory
    letI := functorMonoidal χ
    letI := functorMonoidal Ψ
    ∀ (t : ∀ W : Q.Underlying, (functor Ψ).obj W ≅ 𝟙_ R.Underlying),
      (∀ {W W' : Q.Underlying} (f : W ⟶ W'), (functor Ψ).map f ≫ (t W').hom = (t W).hom) →
      (∀ W W', μ (functor Ψ) W W' ≫ (t (W ⊗ W')).hom =
        ((t W).hom ⊗ₘ (t W').hom) ≫ (λ_ (𝟙_ R.Underlying)).hom) →
    ∃ b : functor χ ≅ (Functor.const P.Underlying).obj (𝟙_ R.Underlying),
      (∀ x, b.hom.app x = eqToHom (by rw [← h]; rfl) ≫ (t ((functor Φ).obj x)).hom) ∧
      ∀ x y, μ (functor χ) x y ≫ b.hom.app (x ⊗ y) =
        (b.hom.app x ⊗ₘ b.hom.app y) ≫ (λ_ (𝟙_ R.Underlying)).hom := by
  let := P.monoidalCategory
  let := Q.monoidalCategory
  let := R.monoidalCategory
  let := functorMonoidal Φ
  let := functorMonoidal Ψ
  subst h
  let := functorMonoidal (Φ ≫ Ψ)
  intro t ht hμ
  refine ⟨NatIso.ofComponents (fun x => t ((functor Φ).obj x))
    (fun {x x'} f => (ht ((functor Φ).map f)).trans (Category.comp_id _).symm),
    fun x => (Category.id_comp _).symm, fun x y => ?_⟩
  have hn := ht (μ (functor Φ) x y)
  have hc : μ (functor (Φ ≫ Ψ)) x y =
      μ (functor Ψ) ((functor Φ).obj x) ((functor Φ).obj y) ≫
        (functor Ψ).map (μ (functor Φ) x y) := functorTensor_comp Φ Ψ x y
  refine (congrArg (· ≫ (t ((functor Φ).obj (x ⊗ y))).hom) hc).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn).trans (hμ _ _))

/-- A product of the values of two maps commutes with the tensorators up to the interchange of
the middle factors. -/
def InterchangesTensorators (Φ₂ Φ₀ Φ₁ : P.diagram ⟶ Q.diagram) :
    letI := Q.monoidalCategory
    BraidedCategory Q.Underlying →
      (∀ U, (functor Φ₂).obj U ⊗ (functor Φ₀).obj U ⟶ (functor Φ₁).obj U) → Prop :=
  letI := Q.monoidalCategory
  fun br p =>
    letI := br
    ∀ U V, (p U ⊗ₘ p V) ≫ (functorTensor Φ₁ U V).hom =
      tensorμ ((functor Φ₂).obj U) ((functor Φ₀).obj U) ((functor Φ₂).obj V)
          ((functor Φ₀).obj V) ≫
        ((functorTensor Φ₂ U V).hom ⊗ₘ (functorTensor Φ₀ U V).hom) ≫ p (tensor U V)

/-- Two products of the columns interchange at a chain of two when they do so for the
tensorators. -/
theorem compIso_interchange (Φ₂ Φ₀ Φ₁ : P.diagram ⟶ Q.diagram) :
    letI := P.monoidalCategory
    letI := Q.monoidalCategory
    ∀ (br : BraidedCategory Q.Underlying)
      (p : ∀ U, (functor Φ₂).obj U ⊗ (functor Φ₀).obj U ⟶ (functor Φ₁).obj U),
      letI := br
      (∀ {U V} (c : U ⟶ V), ((functor Φ₂).map c ⊗ₘ (functor Φ₀).map c) ≫ p V =
        p U ≫ (functor Φ₁).map c) →
      InterchangesTensorators Φ₂ Φ₀ Φ₁ br p →
      ∀ (W : P.Level ⦋2⦌)
        (e : ∀ (Φ : P.diagram ⟶ Q.diagram) (g : ⦋1⦌ ⟶ ⦋2⦌),
          (Q.pr g).obj ((levelMap Φ ⦋2⦌).obj W) = (functor Φ).obj ((P.pr g).obj W)),
        (p ((P.pr (SimplexCategory.δ (0 : Fin 3))).obj W) ⊗ₘ
            p ((P.pr (SimplexCategory.δ (2 : Fin 3))).obj W)) ≫
          (eqToHom (e Φ₁ _).symm ⊗ₘ eqToHom (e Φ₁ _).symm) ≫
            (compIso (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
              ((levelMap Φ₁ ⦋2⦌).obj W)).hom ≫
            eqToHom (e Φ₁ (SimplexCategory.δ (1 : Fin 3))) =
        tensorμ ((functor Φ₂).obj ((P.pr (SimplexCategory.δ (0 : Fin 3))).obj W))
            ((functor Φ₀).obj ((P.pr (SimplexCategory.δ (0 : Fin 3))).obj W))
            ((functor Φ₂).obj ((P.pr (SimplexCategory.δ (2 : Fin 3))).obj W))
            ((functor Φ₀).obj ((P.pr (SimplexCategory.δ (2 : Fin 3))).obj W)) ≫
          (((eqToHom (e Φ₂ _).symm ⊗ₘ eqToHom (e Φ₂ _).symm) ≫
              (compIso (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
                ((levelMap Φ₂ ⦋2⦌).obj W)).hom ≫
              eqToHom (e Φ₂ (SimplexCategory.δ (1 : Fin 3)))) ⊗ₘ
            ((eqToHom (e Φ₀ _).symm ⊗ₘ eqToHom (e Φ₀ _).symm) ≫
              (compIso (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
                ((levelMap Φ₀ ⦋2⦌).obj W)).hom ≫
              eqToHom (e Φ₀ (SimplexCategory.δ (1 : Fin 3))))) ≫
            p ((P.pr (SimplexCategory.δ (1 : Fin 3))).obj W) := by
  let := P.monoidalCategory
  let := Q.monoidalCategory
  intro br p hn hp W e
  let := br
  have h := fun Φ => functor_map_compIso_eqToHom Φ (𝟙 ⦋2⦌) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id (SimplexCategory.δ (1 : Fin 3))) W (e Φ _) (e Φ _)
    (e Φ _)
  refine (congrArg (_ ≫ ·) (h Φ₁).symm).trans (Eq.trans ?_
    (congrArg₂ (fun a b => tensorμ _ _ _ _ ≫ (a ⊗ₘ b) ≫ _) (h Φ₂) (h Φ₀)))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hp _ _))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) (hn _).symm).trans (tensorHom_comp_tensorHom_assoc _ _ _ _ _)

end ChainDiagram

end HigherFusion
