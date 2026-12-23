/-
Relative tensor products over a second braided category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.CentralMaps
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Coefficients

/-!
# Relative tensor products over a second braided category

For a braided functor `t : E ⥤ E'`, the relative tensor product of `X` over `E` and `V` over `E'`
is a linear Gray category over `E'`.

* `productOver X t V`: the relative tensor product over `E'`.
* `mapOver`: its functoriality, also in `t` and `E`.
* `mapOver_id`, `mapOver_square`, `mapOver_twist`, `mapOver_twist_twist`: its laws.
-/

universe w u v v' v₁ v₂ v₃

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (restricted)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E']

/-- The relative tensor product with a linear Gray category over `E'`, as one over `E'`. -/
noncomputable def productOver (X : CentralCat.{w, u} k ι E) (t : E ⥤ E') [t.Braided] [t.Additive]
    [t.Linear k] (V : CentralCat.{w, u} k ι E') : CentralCat.{w, u} k ι E' :=
  ⟨relativeProduct X (restricted t V), productCentral X (D := restricted t V) V.central⟩

variable {t : E ⥤ E'} [t.Braided] [t.Additive] [t.Linear k] {E₁ : Type v₁} [Category.{u} E₁]
  [Preadditive E₁] [Linear k E₁] [MonoidalCategory E₁] [BraidedCategory E₁] [IsMultifusion k E₁]
  {s : E ⥤ E₁} [s.Braided] [s.Additive] [s.Linear k] {t₁ : E₁ ⥤ E'} [t₁.Braided] [t₁.Additive]
  [t₁.Linear k] {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E₁}
  {V W : CentralCat.{w, u} k ι E'}

/-- The morphism over `E'` of relative tensor products. -/
noncomputable def mapOver (f : t ≅ s ⋙ t₁) [NatTrans.IsMonoidal f.hom] (Φ : X ⟶ restricted s Y)
    (Ψ : V ⟶ W) : productOver X t V ⟶ productOver Y t₁ W :=
  productHom (D := restricted t V) (D' := restricted t₁ W) (J := V.central) (J' := W.central) Φ
    (spread f Ψ) Ψ rfl

theorem liesOver_mapOver (f : t ≅ s ⋙ t₁) [NatTrans.IsMonoidal f.hom] (Φ : X ⟶ restricted s Y)
    (Ψ : V ⟶ W) : LiesOver (D := restricted t V) (D' := restricted t₁ W) (J := V.central)
      (J' := W.central) (mapOver f Φ Ψ) Ψ :=
  liesOver_productHom (D := restricted t V) (D' := restricted t₁ W) (J := V.central)
    (J' := W.central) Φ (spread f Ψ) Ψ rfl

section

variable {E₂ : Type v₂} [Category.{u} E₂] [Preadditive E₂] [Linear k E₂] [MonoidalCategory E₂]
  [BraidedCategory E₂] [IsMultifusion k E₂] {E₃ : Type v₃} [Category.{u} E₃] [Preadditive E₃]
  [Linear k E₃] [MonoidalCategory E₃] [BraidedCategory E₃] [IsMultifusion k E₃] {s' : E₁ ⥤ E₃}
  [s'.Braided] [s'.Additive] [s'.Linear k] {r : E ⥤ E₂} [r.Braided] [r.Additive] [r.Linear k]
  {r' : E₂ ⥤ E₃} [r'.Braided] [r'.Additive] [r'.Linear k] {t₂ : E₂ ⥤ E'} [t₂.Braided]
  [t₂.Additive] [t₂.Linear k] {t₃ : E₃ ⥤ E'} [t₃.Braided] [t₃.Additive] [t₃.Linear k]
  {Y' : CentralCat.{w, u} k ι E₂} {Z : CentralCat.{w, u} k ι E₃} {W' U : CentralCat.{w, u} k ι E'}
  {Φ : X ⟶ restricted s Y} {Φ' : Y ⟶ restricted s' Z} {Δ : X ⟶ restricted r Y'}
  {Δ' : Y' ⟶ restricted r' Z} {Ψ : V ⟶ W} {Ψ' : W ⟶ U} {Ξ : V ⟶ W'} {Ξ' : W' ⟶ U}

/-- Two composites of morphisms of relative tensor products are equal if those of the factors
are. -/
theorem mapOver_square (f : t ≅ s ⋙ t₁) (f' : t₁ ≅ s' ⋙ t₃) (g : t ≅ r ⋙ t₂) (g' : t₂ ≅ r' ⋙ t₃)
    [NatTrans.IsMonoidal f.hom] [NatTrans.IsMonoidal f'.hom] [NatTrans.IsMonoidal g.hom]
    [NatTrans.IsMonoidal g'.hom] {τ : ∀ e, s'.obj (s.obj e) ≅ r'.obj (r.obj e)}
    (h : Square Φ Φ' Δ Δ' τ) (h' : Ψ ≫ Ψ' = Ξ ≫ Ξ')
    (hτ : ∀ e, (f.hom.app e ≫ f'.hom.app (s.obj e)) ≫ t₃.map (τ e).hom =
      g.hom.app e ≫ g'.hom.app (r.obj e)) :
    mapOver f Φ Ψ ≫ mapOver f' Φ' Ψ' = mapOver g Δ Ξ ≫ mapOver g' Δ' Ξ' :=
  ((liesOver_mapOver f Φ Ψ).comp Φ' (spread f' Ψ') Ψ' rfl).eq
    (h' ▸ (liesOver_mapOver g Δ Ξ).comp Δ' (spread g' Ξ') Ξ' rfl)
    (mapProduct_square h (square_spread f f' g g' h' hτ))

end

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem spread_eq (f : t ≅ 𝟭 E ⋙ t) [NatTrans.IsMonoidal f.hom] {Ψ : V ⟶ V} (h : Ψ.functor = 𝟙 _)
    (h' : ∀ i e, compat (spread f Ψ) i e = 1) :
    spread f Ψ = overIdentity (𝟙 (restricted t V)) :=
  centralHom_ext h fun i e => (h' i e).trans (cell_compatIso_id (restricted t V) i e).symm

theorem mapProduct_spread (f : t ≅ 𝟭 E ⋙ t) [NatTrans.IsMonoidal f.hom] {Ψ : V ⟶ V}
    (h : Ψ.functor = 𝟙 _) (h' : ∀ i e, compat (spread f Ψ) i e = 1) :
    mapProduct (overIdentity (𝟙 X)) (spread f Ψ) = LinearGrayCat.Functor.id _ :=
  (congrArg (mapProduct _) (spread_eq f h h')).trans (mapProduct_id X (restricted t V))

/-- The morphism of relative tensor products given by identities is the identity. -/
theorem mapOver_id (f : t ≅ 𝟭 E ⋙ t) [NatTrans.IsMonoidal f.hom] (hf : ∀ e, f.hom.app e = 𝟙 _) :
    mapOver f (overIdentity (𝟙 X)) (𝟙 V) = 𝟙 (productOver X t V) := by
  refine (liesOver_mapOver f (overIdentity (𝟙 X)) (𝟙 V)).eq liesOver_id
    (mapProduct_spread f rfl fun i e => (compat_spread f (𝟙 V) i e).trans ?_)
  rw [cell_compatIso_id, one_mul, hf]
  exact (congrArg cell ((V.central.fn i).map_id _)).trans (cell_id _)

/-- The morphism of relative tensor products given by twists is a twist. -/
theorem mapOver_twist (θ : MonoidalInvolution E') (f : t ≅ 𝟭 E ⋙ t) [NatTrans.IsMonoidal f.hom]
    (hf : ∀ e, f.hom.app e = θ.natIso.hom.app (t.obj e)) :
    mapOver f (overIdentity (𝟙 X)) ((CentralCat.twist θ).app V) =
      (CentralCat.twist θ).app (productOver X t V) := by
  refine (liesOver_mapOver f (overIdentity (𝟙 X)) ((CentralCat.twist θ).app V)).eq
    (liesOver_twist θ) (mapProduct_spread f rfl fun i e =>
      (compat_spread f ((CentralCat.twist θ).app V) i e).trans ?_)
  have h : cell (compatIso ((CentralCat.twist θ).app V) i (t.obj e)).hom =
      cell ((V.central.fn i).map (θ.natIso.hom.app (t.obj e))) :=
    congrArg cell (CentralCat.Hom.twist_app θ V i (t.obj e))
  rw [h, hf, ← cell_fn_comp]
  exact (congrArg (fun a => cell ((V.central.fn i).map a)) (θ.toIdInvolution.square _)).trans
    ((congrArg cell ((V.central.fn i).map_id _)).trans (cell_id _))

omit [IsAlgClosed k] [IsMultifusion k E] in
/-- A functor with the isomorphisms of a twist is the identity up to the involution. -/
theorem square_twist (θ : MonoidalInvolution E) {X : CentralCat.{w, u} k ι E}
    {Φ : X ⟶ restricted (𝟭 E) X} (h : under Φ = LinearGrayCat.Functor.id _)
    (h' : ∀ i e, compat Φ i e = cell ((X.central.fn i).map (θ.natIso.hom.app e))) :
    Square Φ (overIdentity (𝟙 X)) (overIdentity (𝟙 X)) (overIdentity (𝟙 X))
      (fun e => θ.natIso.app e) where
  functor := h
  central i e := by
    have h₁ (e : E) : compat (overIdentity (𝟙 X)) i e = 1 := cell_compatIso_id X i e
    have h₂ (e : E) : compat (overIdentity (𝟙 X)) i ((𝟭 E).obj e) = 1 := cell_compatIso_id X i e
    rw [h', h₂, h₁, map_one, mul_one, mul_one]
    refine (congrArg (· * _) (mapFun_id _)).trans ((cell_fn_comp X.central i _ _).symm.trans ?_)
    exact (congrArg (fun a => cell ((X.central.fn i).map a)) (θ.toIdInvolution.square e)).trans
      (cell_fn_id X.central i e)

/-- The morphism of products given by two twists is a twist. -/
theorem mapOver_twist_twist (θ : MonoidalInvolution E) (f : 𝟭 E ≅ 𝟭 E ⋙ 𝟭 E)
    [NatTrans.IsMonoidal f.hom] (hf : ∀ e, f.hom.app e = 𝟙 _) (X V : CentralCat.{w, u} k ι E) :
    mapOver f (overIdentity ((CentralCat.twist θ).app X)) ((CentralCat.twist θ).app V) =
      (CentralCat.twist θ).app (productOver X (𝟭 E) V) := by
  refine (liesOver_mapOver f _ ((CentralCat.twist θ).app V)).eq (liesOver_twist θ) ?_
  have h₁ := square_twist θ (Φ := overIdentity ((CentralCat.twist θ).app X)) rfl fun i e =>
    congrArg cell (CentralCat.Hom.twist_app θ X i e)
  have h₂ := square_twist θ (X := restricted (𝟭 E) V)
    (Φ := spread f ((CentralCat.twist θ).app V)) rfl fun i e => by
      refine (compat_spread f ((CentralCat.twist θ).app V) i e).trans ?_
      rw [hf]
      exact (congrArg₂ (· * ·) (congrArg cell (CentralCat.Hom.twist_app θ V i e))
        (cell_fn_id V.central i e)).trans (mul_one _)
  have h := mapProduct_square h₁ h₂
  rw [mapProduct_id] at h
  exact h

end FurtherProofs.RelativeProduct
