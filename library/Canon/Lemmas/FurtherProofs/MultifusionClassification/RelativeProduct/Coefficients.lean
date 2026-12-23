/-
Morphisms over a braided category and morphisms over functors into it.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Functoriality

/-!
# Changes of coefficients

A morphism of linear Gray categories over `E'` becomes a morphism over `s : E ⥤ E₁` after
restriction along functors `t : E ⥤ E'` and `t₁ : E₁ ⥤ E'` with `t ≅ s ⋙ t₁`.

* `regroup`: restriction along a composite is a repeated restriction.
* `spread`: the morphism over `s`.
* `square_spread`: squares of morphisms give squares of morphisms over functors.
-/

universe w u v v' v₁ v₂ v₃

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (restricted restrictCentral restrictHom restrictOverMap
  restrictIso_app changeIso_app)
open scoped MonoidalCategory

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type v'} [Category.{u} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'}
  [t.Braided] [t.Additive] [t.Linear k]

variable {E₁ : Type v₁} [Category.{u} E₁] [Preadditive E₁] [Linear k E₁] [MonoidalCategory E₁]
  [BraidedCategory E₁] (s : E ⥤ E₁) [s.Braided] [s.Additive] [s.Linear k] (t₁ : E₁ ⥤ E')
  [t₁.Braided] [t₁.Additive] [t₁.Linear k]

section

variable {D : LinearGrayCat.{w, u} k ι} (J : D.CentralFunctor E')

theorem cell_unitIso_comp (i : ι) : cell (unitIso (restrictCentral (s ⋙ t₁) J) i).hom =
    cell (unitIso (restrictCentral s (restrictCentral t₁ J)) i).hom := by
  refine (cell_unitIso_restrictCentral J i).trans (Eq.trans ?_
    (cell_unitIso_restrictCentral (restrictCentral t₁ J) i).symm)
  rw [cell_unitIso_restrictCentral, mul_assoc, Functor.LaxMonoidal.comp_ε, cell_fn_comp]
  rfl

theorem cell_mulIso_comp (i : ι) (e e' : E) :
    cell (mulIso (restrictCentral (s ⋙ t₁) J) i e e').hom =
      cell (mulIso (restrictCentral s (restrictCentral t₁ J)) i e e').hom := by
  refine (cell_mulIso_restrictCentral J i e e').trans (Eq.trans ?_
    (cell_mulIso_restrictCentral (restrictCentral t₁ J) i e e').symm)
  rw [cell_mulIso_restrictCentral, mul_assoc, Functor.LaxMonoidal.comp_μ, cell_fn_comp]
  rfl

end

/-- Restriction along a composite is a repeated restriction. -/
def regroup (W : CentralCat.{w, u} k ι E') :
    restricted (s ⋙ t₁) W ⟶ restricted s (restricted t₁ W) :=
  centralHom (X := restricted (s ⋙ t₁) W) (Y := restricted s (restricted t₁ W)) (𝟙 W.toGrayCat)
    (fun i e => compatIso (𝟙 W) i (t₁.obj (s.obj e)))
    (fun i e e' a => compatIso_natural (𝟙 W) i (t₁.map (s.map a)))
    (fun i => (congrArg₂ (· * ·) (mapFun_id _) (cell_compatIso_id W i _)).trans
      ((mul_one _).trans (cell_unitIso_comp s t₁ W.central i)))
    (fun i e e' => by
      refine (congrArg₂ (· * ·) (mapFun_id _) (cell_compatIso_id W i _)).trans
        ((mul_one _).trans ((cell_mulIso_comp s t₁ W.central i e e').trans ?_))
      refine Eq.trans (one_mul _).symm (congrArg (· * _) ?_)
      exact ((congrArg₂ (· * ·) ((congrArg _ (cell_compatIso_id W i _)).trans (map_one _))
        ((congrArg _ (cell_compatIso_id W i _)).trans (map_one _))).trans (one_mul _)).symm)
    (fun e i j x => compatIso_half (𝟙 W) (t₁.obj (s.obj e)) x)

/-- The isomorphisms of a restriction followed by a change of functors. -/
theorem cell_compatIso_restrict {t' : E ⥤ E'} [t'.Braided] [t'.Additive] [t'.Linear k] (f : t ≅ t')
    [NatTrans.IsMonoidal f.hom] {V W : CentralCat.{w, u} k ι E'} (Ψ : V ⟶ W) (i : ι) (e : E) :
    cell (compatIso (restrictHom t Ψ ≫ (restrictOverMap f).app W) i e).hom =
      cell (compatIso Ψ i (t.obj e)).hom * cell ((W.central.fn i).map (f.hom.app e)) :=
  (cell_compatIso_comp (restrictHom t Ψ) ((restrictOverMap f).app W) i e).trans
    (congrArg₂ (· * ·) ((mapFun_id _).trans (congrArg cell (restrictIso_app t Ψ i e)))
      (congrArg cell (changeIso_app f W i e)))

/-- The change of functors is natural for morphisms over `E'`. -/
theorem square_restrict {t' : E ⥤ E'} [t'.Braided] [t'.Additive] [t'.Linear k] (f : t ≅ t')
    [NatTrans.IsMonoidal f.hom] {V W : CentralCat.{w, u} k ι E'} (Ψ : V ⟶ W)
    {Φ : restricted t V ⟶ restricted t' W} (h : Φ = restrictHom t Ψ ≫ (restrictOverMap f).app W) :
    Square (overIdentity Φ) (𝟙 (restricted t' W)) (𝟙 (restricted t V)) (overIdentity Ψ)
      (fun e => f.symm.app e) where
  functor := congrArg CentralCat.Hom.functor h
  central i e := by
    have h₀ : compat (overIdentity Φ) i e =
        cell (compatIso Ψ i (t.obj e)).hom * cell ((W.central.fn i).map (f.hom.app e)) := by
      subst h
      exact cell_compatIso_restrict f Ψ i e
    have h₁ : compat (𝟙 (restricted t' W)) i ((𝟭 E).obj e) = 1 :=
      cell_compatIso_id (restricted t' W) i e
    have h₂ : compat (𝟙 (restricted t V)) i e = 1 := cell_compatIso_id (restricted t V) i e
    rw [h₁, h₂, h₀, mul_one, map_one, one_mul]
    refine (congrArg (· * _) (mapFun_id _)).trans ((mul_assoc _ _ _).trans ?_)
    refine (congrArg (_ * ·) ((cell_fn_comp W.central i _ _).symm.trans ?_)).trans (mul_one _)
    exact (congrArg (fun a => cell ((W.central.fn i).map a)) (f.hom_inv_id_app e)).trans
      (cell_fn_id W.central i _)

variable {s t₁} (f : t ≅ s ⋙ t₁) [NatTrans.IsMonoidal f.hom]

/-- A morphism over `E'` as a morphism over `s`, for an isomorphism of `t` with a composite with
`s`. -/
def spread {V W : CentralCat.{w, u} k ι E'} (Ψ : V ⟶ W) :
    restricted t V ⟶ restricted s (restricted t₁ W) :=
  restrictHom t Ψ ≫ (restrictOverMap f).app W ≫ regroup s t₁ W

theorem compat_spread {V W : CentralCat.{w, u} k ι E'} (Ψ : V ⟶ W) (i : ι) (e : E) :
    compat (spread f Ψ) i e =
      cell (compatIso Ψ i (t.obj e)).hom * cell ((W.central.fn i).map (f.hom.app e)) := by
  refine (cell_compatIso_comp (restrictHom t Ψ) ((restrictOverMap f).app W ≫ regroup s t₁ W)
    i e).trans (congrArg₂ (· * ·) ((mapFun_id _).trans (congrArg cell (restrictIso_app t Ψ i e)))
      ((cell_compatIso_comp ((restrictOverMap f).app W) (regroup s t₁ W) i e).trans ?_))
  exact (congrArg₂ (· * ·) ((mapFun_id _).trans (congrArg cell (changeIso_app f W i e)))
    (cell_compatIso_id W i _)).trans (mul_one _)

theorem mapFun_spread {V W Z : CentralCat.{w, u} k ι E'} (Ψ : V ⟶ W) (Ψ' : W ⟶ Z) (i : ι)
    {a b c : E'} (p : a ⟶ b) (q : b ⟶ c) :
    mapFun (Ψ'.functor.fn i i) (cell (compatIso Ψ i a).hom * cell ((W.central.fn i).map p)) *
        (cell (compatIso Ψ' i b).hom * cell ((Z.central.fn i).map q)) =
      cell (compatIso (Ψ ≫ Ψ') i a).hom * cell ((Z.central.fn i).map (p ≫ q)) := by
  rw [cell_compatIso_comp, cell_fn_comp, map_mul, mul_assoc, mul_assoc,
    ← mul_assoc (mapFun _ (cell ((W.central.fn i).map p))), compatIso_natural, mul_assoc]

section

variable {E₂ : Type v₂} [Category.{u} E₂] [Preadditive E₂] [Linear k E₂] [MonoidalCategory E₂]
  [BraidedCategory E₂] {E₃ : Type v₃} [Category.{u} E₃] [Preadditive E₃] [Linear k E₃]
  [MonoidalCategory E₃] [BraidedCategory E₃] {s' : E₁ ⥤ E₃} [s'.Braided] [s'.Additive]
  [s'.Linear k] {r : E ⥤ E₂} [r.Braided] [r.Additive] [r.Linear k] {r' : E₂ ⥤ E₃} [r'.Braided]
  [r'.Additive] [r'.Linear k] {t₂ : E₂ ⥤ E'} [t₂.Braided] [t₂.Additive] [t₂.Linear k]
  {t₃ : E₃ ⥤ E'} [t₃.Braided] [t₃.Additive] [t₃.Linear k] {V W W' Z : CentralCat.{w, u} k ι E'}

/-- Squares of morphisms over `E'` give squares of morphisms over the given functors. -/
theorem square_spread (f : t ≅ s ⋙ t₁) (f' : t₁ ≅ s' ⋙ t₃) (g : t ≅ r ⋙ t₂) (g' : t₂ ≅ r' ⋙ t₃)
    [NatTrans.IsMonoidal f.hom] [NatTrans.IsMonoidal f'.hom] [NatTrans.IsMonoidal g.hom]
    [NatTrans.IsMonoidal g'.hom] {Ψ : V ⟶ W} {Ψ' : W ⟶ Z} {Δ : V ⟶ W'} {Δ' : W' ⟶ Z}
    (h : Ψ ≫ Ψ' = Δ ≫ Δ') {τ : ∀ e, s'.obj (s.obj e) ≅ r'.obj (r.obj e)}
    (hτ : ∀ e, (f.hom.app e ≫ f'.hom.app (s.obj e)) ≫ t₃.map (τ e).hom =
      g.hom.app e ≫ g'.hom.app (r.obj e)) :
    Square (spread f Ψ) (spread f' Ψ') (spread g Δ) (spread g' Δ') τ where
  functor := congrArg CentralCat.Hom.functor h
  central i e := by
    refine (congrArg (· * _) ((congrArg₂ (· * ·) (congrArg _ (compat_spread f Ψ i e))
      (compat_spread f' Ψ' i (s.obj e))).trans (mapFun_spread Ψ Ψ' i _ _))).trans (Eq.trans ?_
        ((congrArg₂ (· * ·) (congrArg _ (compat_spread g Δ i e))
          (compat_spread g' Δ' i (r.obj e))).trans (mapFun_spread Δ Δ' i _ _)).symm)
    refine (mul_assoc _ _ _).trans (congrArg₂ (· * ·) (congrArg (fun F : V ⟶ Z =>
      cell (compatIso F i (t.obj e)).hom) h) ?_)
    exact (cell_fn_comp Z.central i _ _).symm.trans (congrArg (fun q => cell
      ((Z.central.fn i).map q)) (hτ e))

end

end FurtherProofs.RelativeProduct
