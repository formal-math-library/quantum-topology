/-
Transparent objects of invertible braided tensor categories are made of the unit.
-/
import Canon.BraidedDualizability.Invertible
import Canon.HigherFusion.GappedBoundary.InvertibleBraided
import Canon.Lemmas.BraidedDualizability.UnitEndScalar
import Canon.Lemmas.BraidedDualizability.VectRelativeProduct
import Canon.Lemmas.HigherFusion.GappedBoundary.InvertibleIdempotent
import Canon.Lemmas.HigherFusion.GappedBoundary.InvertibleTransfer
import Canon.Lemmas.PrTensor.CenterAction
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.UnitFunctor

/-!
# Transparent objects and invertibility

Let `g` be a transparent object of a braided tensor category `P` that is equivalent to the vector
spaces through central algebras `C` and `D`. Transparency is an isomorphism `1 ⊠ g ⟶ g ⊠ 1` of
the centre over `P`; transferred to `C ⊠ D` and evaluated by a functional on `D` it shows that
the image of `g` in the centre of `C` is a quotient of copies of the unit, and transferred back,
that morphisms from the unit to `g` are jointly epimorphic. So an invertible braided category
has no nonzero transparent object without a map from the unit, for instance none besides the
unit among the simple objects of a braided fusion category.

## Main results

* `HigherFusion.exists_jointly_epi_of_isEquivalentObject`: the statement over `P`.
* `HigherFusion.isZero_of_isInvertibleObject_of_transparent`: for an invertible object.
* `HigherFusion.IsInvertibleBraidedCategory.isZero_of_transparent`: for an invertible category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor BraidedDualizability

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

universe u

namespace HigherFusion

variable {k : Type u} [Field k]

/-- A monoidal functor compatible with the braidings keeps trivial double braidings. -/
theorem double_braiding_of_map {V V' : Type*} [Category V] [MonoidalCategory V] [Category V']
    [MonoidalCategory V'] [BraidedCategory V'] {F : V ⥤ V'} [F.Monoidal] {a b : V}
    {m : a ⊗ b ⟶ b ⊗ a} {m' : b ⊗ a ⟶ a ⊗ b}
    (h : μ F a b ≫ F.map m = (β_ (F.obj a) (F.obj b)).hom ≫ μ F b a)
    (h' : μ F b a ≫ F.map m' = (β_ (F.obj b) (F.obj a)).hom ≫ μ F a b)
    (e : F.map m ≫ F.map m' = 𝟙 _) :
    (β_ (F.obj a) (F.obj b)).hom ≫ (β_ (F.obj b) (F.obj a)).hom = 𝟙 _ := by
  rw [← cancel_mono (μ F a b), Category.assoc, ← h', ← Category.assoc, ← h, Category.assoc, e,
    Category.comp_id, Category.id_comp]

section Functional

variable {C D E : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [IsLocallyPresentable.{u} C]

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [IsLocallyPresentable.{u} C] in
/-- Isomorphisms at the ends keep a morphism epi. -/
theorem epi_iso_conj {a b c d : C} (i : a ≅ b) (f : b ⟶ c) (hf : Epi f) (i' : d ≅ c) :
    Epi (i.hom ≫ f ≫ i'.inv) :=
  have := hf
  inferInstance

omit [Preadditive C] [IsLocallyPresentable.{u} C] in
/-- Conjugation moves a commutation with crossings. -/
theorem whisker_conj_eq {w w' p p' x : C} (i : w ≅ p) (i' : w' ≅ p') (f : w ⟶ w')
    {b : p ⊗ x ⟶ x ⊗ p} {b' : p' ⊗ x ⟶ x ⊗ p'}
    (h : f ▷ x ≫ i'.hom ▷ x ≫ b' ≫ x ◁ i'.inv = i.hom ▷ x ≫ b ≫ x ◁ i.inv ≫ x ◁ f) :
    (i.inv ≫ f ≫ i'.hom) ▷ x ≫ b' = b ≫ x ◁ (i.inv ≫ f ≫ i'.hom) := by
  rw [← cancel_epi (i.hom ▷ x), ← cancel_mono (x ◁ i'.inv)]
  simpa using h

omit [Preadditive C] [IsLocallyPresentable.{u} C] in
/-- A morphism commuting with crossings does so seen through isomorphisms of its ends. -/
theorem crossing_transport {a a' p p' o : C} (i : a ⟶ p) (i' : a' ≅ p') (f : p ⟶ p')
    {oo oo' qq qq' : C} (μa : a ⊗ o ⟶ oo) (Ua : oo ⟶ qq) (δa : qq ⟶ o ⊗ a)
    (μb : a' ⊗ o ⟶ oo') (Ub : oo' ⟶ qq') (δb : qq' ⟶ o ⊗ a')
    {bp : p ⊗ o ⟶ o ⊗ p} {bp' : p' ⊗ o ⟶ o ⊗ p'}
    (ha : i ▷ o ≫ bp = μa ≫ Ua ≫ δa ≫ o ◁ i) (hf : f ▷ o ≫ bp' = bp ≫ o ◁ f)
    (hb : i'.hom ▷ o ≫ bp' = μb ≫ Ub ≫ δb ≫ o ◁ i'.hom) :
    (i ≫ f ≫ i'.inv) ▷ o ≫ μb ≫ Ub ≫ δb = (μa ≫ Ua ≫ δa) ≫ o ◁ (i ≫ f ≫ i'.inv) := by
  rw [← cancel_mono (o ◁ i'.hom)]
  simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    whiskerLeft_inv_hom, Category.comp_id]
  rw [← hb, inv_hom_whiskerRight_assoc, hf, reassoc_of% ha]

omit [Preadditive C] [IsLocallyPresentable.{u} C] in
/-- A morphism between two sources of crossings that commutes with these commutes with the
crossings of their targets. -/
theorem crossing_of_map {a a' p p' o : C} (i : a ≅ p) (i' : a' ≅ p') (m : a ⟶ a')
    {oo oo' qq qq' : C} (μa : a ⊗ o ⟶ oo) (Ua : oo ⟶ qq) (δa : qq ⟶ o ⊗ a)
    (μb : a' ⊗ o ⟶ oo') (Ub : oo' ⟶ qq') (δb : qq' ⟶ o ⊗ a') (m₁ : oo ⟶ oo') (m₂ : qq ⟶ qq')
    {bp : p ⊗ o ⟶ o ⊗ p} {bp' : p' ⊗ o ⟶ o ⊗ p'}
    (ha : i.hom ▷ o ≫ bp = μa ≫ Ua ≫ δa ≫ o ◁ i.hom)
    (hb : i'.hom ▷ o ≫ bp' = μb ≫ Ub ≫ δb ≫ o ◁ i'.hom)
    (n1 : m ▷ o ≫ μb = μa ≫ m₁) (n3 : m₁ ≫ Ub = Ua ≫ m₂) (n2 : m₂ ≫ δb = δa ≫ o ◁ m) :
    i.hom ▷ o ≫ (i.inv ≫ m ≫ i'.hom) ▷ o ≫ bp' =
      i.hom ▷ o ≫ bp ≫ o ◁ (i.inv ≫ m ≫ i'.hom) := by
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    hom_inv_whiskerRight_assoc, hb, reassoc_of% n1, reassoc_of% n3, reassoc_of% n2,
    reassoc_of% ha, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    whiskerLeft_hom_inv_assoc]

/-- A functional on the second factor of a product sends a morphism that commutes with the
half-braidings of the first factor to one that does. -/
theorem comm_of_functional {U : C × D ⥤ E} [U.Monoidal]
    (hU : IsDeligneKellyProduct k (Functor.curry.obj U))
    (hC : IsCocontinuousBilinear k (curriedTensor C))
    (hE : IsCocontinuousBilinear k (curriedTensor E))
    {K : E ⥤ C} (hK : IsCocontinuousLinear k K) (r : D ⥤ Center C)
    (I : ∀ c d, K.obj (U.obj (c, d)) ≅ c ⊗ (r.obj d).1)
    (hI : ∀ {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d'),
      K.map (U.map (Prod.mkHom f g)) ≫ (I c' d').hom =
        (I c d).hom ≫ (f ⊗ₘ (r.map g).f))
    {a a' : Center C} {d d' : Center D} (ψ : U.obj (a.1, d.1) ⟶ U.obj (a'.1, d'.1))
    (hψ : ∀ x : C, ψ ▷ U.obj (x, 𝟙_ D) ≫ μ U (a'.1, d'.1) (x, 𝟙_ D) ≫
        U.map (Prod.mkHom (a'.2.β x).hom (d'.2.β (𝟙_ D)).hom) ≫ δ U (x, 𝟙_ D) (a'.1, d'.1) =
      (μ U (a.1, d.1) (x, 𝟙_ D) ≫ U.map (Prod.mkHom (a.2.β x).hom (d.2.β (𝟙_ D)).hom) ≫
        δ U (x, 𝟙_ D) (a.1, d.1)) ≫ U.obj (x, 𝟙_ D) ◁ ψ) (x : C) :
    ((I a.1 d.1).inv ≫ K.map ψ ≫ (I a'.1 d'.1).hom) ▷ x ≫
        ((a' ⊗ r.obj d'.1).2.β x).hom =
      ((a ⊗ r.obj d.1).2.β x).hom ≫
        x ◁ ((I a.1 d.1).inv ≫ K.map ψ ≫ (I a'.1 d'.1).hom) := by
  let o : E := U.obj (x, 𝟙_ D)
  let θR : ∀ (c : C) (e : D), K.obj (U.obj (c, e)) ⊗ x ⟶ K.obj (U.obj (c, e) ⊗ o) := fun c e =>
    (I c e).hom ▷ x ≫ (α_ c _ x).hom ≫ c ◁ ((r.obj e).2.β x).hom ≫ (α_ c x _).inv ≫
      (c ⊗ x) ◁ (r.map (ρ_ e).inv).f ≫ (I (c ⊗ x) (e ⊗ 𝟙_ D)).inv ≫
        K.map (δ U (c, e) (x, 𝟙_ D))
  let θL : ∀ (c : C) (e : D), K.obj (o ⊗ U.obj (c, e)) ⟶ x ⊗ K.obj (U.obj (c, e)) := fun c e =>
    K.map (μ U (x, 𝟙_ D) (c, e)) ≫ (I (x ⊗ c) (𝟙_ D ⊗ e)).hom ≫
      (x ⊗ c) ◁ (r.map (λ_ e).hom).f ≫ (α_ x c _).hom ≫ x ◁ (I c e).inv
  have hI' : ∀ {c c' : C} {e e' : D} (f : c ⟶ c') (g : e ⟶ e'),
      (I c e).inv ≫ K.map (U.map (Prod.mkHom f g)) = (f ⊗ₘ (r.map g).f) ≫ (I c' e').inv :=
    fun f g => by rw [Iso.inv_comp_eq, ← Category.assoc, ← hI, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hR : ∀ {c c' : C} {e e' : D} (f : c ⟶ c') (g : e ⟶ e'),
      K.map (U.map (Prod.mkHom f g)) ▷ x ≫ θR c' e' =
        θR c e ≫ K.map (U.map (Prod.mkHom f g) ▷ o) := fun {c c' e e'} f g => by
    have n1 : U.map (Prod.mkHom f g) ▷ o ≫ μ U (c', e') (x, 𝟙_ D) =
        μ U (c, e) (x, 𝟙_ D) ≫ U.map (Prod.mkHom (f ▷ x) (g ▷ 𝟙_ D)) :=
      μ_natural_left U (Prod.mkHom f g) (x, 𝟙_ D)
    have n2 : δ U (c, e) (x, 𝟙_ D) ≫ U.map (Prod.mkHom f g) ▷ o =
        U.map (Prod.mkHom (f ▷ x) (g ▷ 𝟙_ D)) ≫ δ U (c', e') (x, 𝟙_ D) :=
      δ_natural_left U (Prod.mkHom f g) (x, 𝟙_ D)
    have b := (r.map g).comm x
    have hρ : (r.map g).f ≫ (r.map (ρ_ e').inv).f =
        (r.map (ρ_ e).inv).f ≫ (r.map (g ▷ 𝟙_ D)).f := by
      rw [← Center.comp_f, ← Center.comp_f, ← r.map_comp, ← r.map_comp, rightUnitor_inv_naturality]
    simp only [θR, Category.assoc]
    rw [← comp_whiskerRight_assoc, hI, ← K.map_comp, n2, K.map_comp, reassoc_of% hI',
      tensorHom_def, tensorHom_def, comp_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc c', b,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc (c' ⊗ x), hρ,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← whisker_exchange_assoc]
  have hL : ∀ {c c' : C} {e e' : D} (f : c ⟶ c') (g : e ⟶ e'),
      K.map (o ◁ U.map (Prod.mkHom f g)) ≫ θL c' e' =
        θL c e ≫ x ◁ K.map (U.map (Prod.mkHom f g)) := fun {c c' e e'} f g => by
    have n1 : o ◁ U.map (Prod.mkHom f g) ≫ μ U (x, 𝟙_ D) (c', e') =
        μ U (x, 𝟙_ D) (c, e) ≫ U.map (Prod.mkHom (x ◁ f) (𝟙_ D ◁ g)) :=
      μ_natural_right U (x, 𝟙_ D) (Prod.mkHom f g)
    have hl : (r.map (𝟙_ D ◁ g)).f ≫ (r.map (λ_ e').hom).f =
        (r.map (λ_ e).hom).f ≫ (r.map g).f := by
      rw [← Center.comp_f, ← Center.comp_f, ← r.map_comp, ← r.map_comp, leftUnitor_naturality]
    simp only [θL, Category.assoc]
    rw [← K.map_comp_assoc, n1, K.map_comp_assoc, reassoc_of% hI, tensorHom_def]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp x (I c e).inv, hI', tensorHom_def,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc (x ⊗ c'), hl,
      MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc]
    simp only [Category.assoc]
    rw [associator_naturality_right_assoc, associator_naturality_middle_assoc]
  obtain ⟨γR, hγR⟩ := hU.exists_natTrans_app (hK.comp k (hC.2 x)) ((hE.2 o).comp k hK) θR
    (fun {c c' e e'} f g => by
      have e1 : ((Functor.curry.obj U).map f).app e ≫ ((Functor.curry.obj U).obj c').map g =
          U.map (Prod.mkHom f g) := by
        simp [← U.map_comp, Prod.mkHom]
      change K.map _ ▷ x ≫ _ = _ ≫ K.map (_ ▷ o)
      rw [e1]
      exact hR f g)
  obtain ⟨γL, hγL⟩ := hU.exists_natTrans_app ((hE.1 o).comp k hK) (hK.comp k (hC.1 x)) θL
    (fun {c c' e e'} f g => by
      have e1 : ((Functor.curry.obj U).map f).app e ≫ ((Functor.curry.obj U).obj c').map g =
          U.map (Prod.mkHom f g) := by
        simp [← U.map_comp, Prod.mkHom]
      change K.map (o ◁ _) ≫ _ = _ ≫ x ◁ K.map _
      rw [e1]
      exact hL f g)
  have nR : K.map ψ ▷ x ≫ θR a'.1 d'.1 = θR a.1 d.1 ≫ K.map (ψ ▷ o) := by
    have := γR.naturality ψ
    rw [← hγR, ← hγR]
    exact this
  have nL : K.map (o ◁ ψ) ≫ θL a'.1 d'.1 = θL a.1 d.1 ≫ x ◁ K.map ψ := by
    have := γL.naturality ψ
    rw [← hγL, ← hγL]
    exact this
  have br : ∀ (b : Center C) (e : Center D),
      θR b.1 e.1 ≫ K.map (μ U (b.1, e.1) (x, 𝟙_ D) ≫
          U.map (Prod.mkHom (b.2.β x).hom (e.2.β (𝟙_ D)).hom) ≫ δ U (x, 𝟙_ D) (b.1, e.1)) ≫
        θL b.1 e.1 =
      (I b.1 e.1).hom ▷ x ≫ ((b ⊗ r.obj e.1).2.β x).hom ≫ x ◁ (I b.1 e.1).inv := by
    intro b e
    have h1 : (ρ_ e.1).inv ≫ (e.2.β (𝟙_ D)).hom ≫ (λ_ e.1).hom = 𝟙 e.1 := by
      rw [PrTensorLemmas.halfBraiding_tensorUnit]
      simp
    simp only [θR, θL, K.map_comp, Category.assoc]
    rw [← K.map_comp_assoc (δ U (b.1, e.1) (x, 𝟙_ D)), Functor.Monoidal.δ_μ,
      K.map_id, Category.id_comp, ← K.map_comp_assoc (δ U (x, 𝟙_ D) (b.1, e.1)),
      Functor.Monoidal.δ_μ, K.map_id, Category.id_comp, reassoc_of% hI',
      Iso.inv_hom_id_assoc, Center.tensor_β]
    simp only [tensorHom_def, Category.assoc, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← Center.comp_f, ← r.map_comp, h1]
    simp
  have key := congrArg (fun s => θR a.1 d.1 ≫ K.map s ≫ θL a'.1 d'.1) (hψ x)
  simp only [K.map_comp, Category.assoc] at key
  rw [← reassoc_of% nR, nL] at key
  have ba := br a d
  have ba' := br a' d'
  simp only [K.map_comp, Category.assoc] at ba ba'
  rw [ba', reassoc_of% ba] at key
  exact whisker_conj_eq (I a.1 d.1) (I a'.1 d'.1) (K.map ψ)
    (key.trans (congrArg ((I a.1 d.1).hom ▷ x ≫ ·) (Category.assoc _ _ _)))

end Functional

section Objects

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

/-- Morphisms from the unit to a transparent object of a braided tensor category that is
equivalent to the vector spaces are jointly epimorphic. -/
theorem exists_jointly_epi_of_isEquivalentObject {S : SubBrTens k} {P : S.Obj}
    (h : IsEquivalentObject S P ⟨BrTensCat.vect k, S.obj_vect⟩) {g : P.1.carrier}
    (hg : ∀ y : P.1.carrier, (β_ g y).hom ≫ (β_ y g).hom = 𝟙 _) :
    ∃ (ι : Type u) (s : ι → (𝟙_ P.1.carrier ⟶ g)),
      ∀ {z : P.1.carrier} (f : g ⟶ z), (∀ i, s i ≫ f = 0) → f = 0 := by
  obtain ⟨C, D, E, F, ⟨cE⟩, ⟨M, N, Q, Q', ⟨cQ⟩, ⟨eQ, -, -⟩, ⟨cQ'⟩, ⟨eQ', -, -⟩⟩, ⟨cF⟩,
    ⟨MF, NF, -, QF', -, -, ⟨cQF'⟩, ⟨eF', -, -⟩⟩⟩ := h
  obtain ⟨W, hW, hW1⟩ := exists_functional cF cQF' eF'
  obtain ⟨v, l, hvl⟩ := exists_retract_of_not_isZero hW1
  have := P.1.toTensCat.isPrTensor.monoidalPreadditiveB
  -- transparency as a morphism of the centre
  let R := CentralAlg.regular P.1
  let o : P.1.bop.carrier := 𝟙_ P.1.bop.carrier
  let Fo := Center.ofBraided P.1.carrier
  let Fo' := @Center.ofBraided P.1.carrier _ _ (reverseBraiding P.1.carrier)
  let _ : Fo'.Monoidal :=
    inferInstanceAs ((@Center.ofBraided P.1.carrier _ _ (reverseBraiding P.1.carrier)).Monoidal)
  let ψ₀ : Fo'.obj g ⟶ Fo.obj g :=
    ⟨𝟙 g, fun y => by
      change 𝟙 g ▷ y ≫ (β_ g y).hom = (β_ y g).inv ≫ y ◁ 𝟙 g
      rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
        ← cancel_mono (β_ y g).hom, hg y, Iso.inv_hom_id]⟩
  have : IsIso ψ₀.f := inferInstanceAs (IsIso (𝟙 g))
  have : IsIso ψ₀ := (Center.isoMk ψ₀).isIso_hom
  let φ : Fo.obj (𝟙_ _) ⊗ Fo'.obj g ⟶ Fo.obj g ⊗ Fo'.obj (𝟙_ _) :=
    ((Functor.Monoidal.εIso Fo).inv ⊗ₘ ψ₀) ≫ (λ_ (Fo.obj g)).hom ≫ (ρ_ (Fo.obj g)).inv ≫
      (𝟙 (Fo.obj g) ⊗ₘ (Functor.Monoidal.εIso Fo').hom)
  have hφ' : IsIso φ := inferInstance
  have hφ : ∀ {z : P.1.carrier} (f : (Fo.obj g ⊗ Fo'.obj (𝟙_ _)).1 ⟶ z), φ.f ≫ f = 0 → f = 0 :=
    fun {z} f hf => by
      have : IsIso φ.f := (Center.forget P.1.carrier).map_isIso φ
      exact (cancel_epi φ.f).1 (hf.trans comp_zero.symm)
  obtain ⟨ψs, hψs⟩ := exists_centerHom_of_invertible cQ eQ
    (p := (𝟙_ P.1.carrier, g)) (q := (g, o)) (fun _ : PUnit.{u + 1} => φ)
    (fun f hf => hφ f (hf PUnit.unit))
  let ψE := ψs PUnit.unit
  -- the functional on the composite
  have := C.1.toTensCat.isPrTensor.locallyPresentable
  let : MonoidalRightAction (ModuleCat.{u} k) C.1.carrier := C.1.rightAction
  let : MonoidalLeftAction (ModuleCat.{u} k) D.1.carrier := D.1.leftAction
  let U := Functor.uncurry.obj cE.balanced.functor
  have hU : IsDeligneKellyProduct k (Functor.curry.obj U) :=
    (isDeligneKellyProduct_of_isRelativeDeligneKellyProduct cE.isRelativeDeligneKellyProduct
      (fun x => C.1.rightAction_isCocontinuousBilinear.2 x)
      (fun y => (PrTensorLemmas.leftAction_isCocontinuousBilinear D.1).2 y)).of_iso
      (NatIso.ofComponents (F := cE.balanced.functor) (G := Functor.curry.obj U) fun c =>
        NatIso.ofComponents (fun d => Iso.refl _))
  let r : D.1.carrier ⥤ Center C.1.carrier := W ⋙ C.1.right
  let H : C.1.carrier ⥤ D.1.carrier ⥤ C.1.carrier :=
    (W ⋙ MonoidalRightAction.curriedAction (BrTensCat.vect k).carrier C.1.carrier).flip
  have hH : IsCocontinuousBilinear k H :=
    ⟨fun x => hW.comp k (C.1.rightAction_isCocontinuousBilinear.2 x),
      fun y => C.1.rightAction_isCocontinuousBilinear.1 (W.obj y)⟩
  have := hU.isEquivalence C.1.carrier
  obtain ⟨K, ⟨i₀⟩⟩ := Functor.EssSurj.mem_essImage
    (F := postcompBilinear k C.1.carrier _ hU.isCocontinuousBilinear) ⟨H, hH⟩
  let i' := (ObjectProperty.ι _).mapIso i₀
  let I : ∀ c d, K.obj.obj (U.obj (c, d)) ≅ c ⊗ (r.obj d).1 := fun c d => (i'.app c).app d
  have hI : ∀ {c c' : C.1.carrier} {d d' : D.1.carrier} (f : c ⟶ c') (a : d ⟶ d'),
      K.obj.map (U.map (Prod.mkHom f a)) ≫ (I c' d').hom =
        (I c d).hom ≫ (f ⊗ₘ (r.map a).f) := fun {c c' d d'} f a => by
    have n1 := NatTrans.congr_app (i'.hom.naturality f) d
    have n2 := (i'.hom.app c').naturality a
    have e1 : U.map (Prod.mkHom f a) =
        U.map (Prod.mkHom f (𝟙 d)) ≫ U.map (Prod.mkHom (𝟙 c') a) := by
      simp [← U.map_comp, Prod.mkHom]
    rw [e1, K.obj.map_comp, Category.assoc, tensorHom_def]
    exact (congrArg (_ ≫ ·) n2).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) n1).trans (Category.assoc _ _ _)))
  let c₁ := C.1.left.obj (𝟙_ P.1.carrier)
  let cg := C.1.left.obj g
  let dg := D.1.right.obj g
  let d₁ := D.1.right.obj o
  let ep := cE.centralIso.app (𝟙_ P.1.carrier, g)
  let eq := cE.centralIso.app (g, o)
  let ψ' : U.obj (c₁.1, dg.1) ⟶ U.obj (cg.1, d₁.1) := ep.hom ≫ ψE.f ≫ eq.inv
  have hψ' : ∀ x : C.1.carrier, ψ' ▷ U.obj (x, 𝟙_ D.1.carrier) ≫
        μ U (cg.1, d₁.1) (x, 𝟙_ _) ≫
          U.map (Prod.mkHom (cg.2.β x).hom (d₁.2.β (𝟙_ _)).hom) ≫ δ U (x, 𝟙_ _) (cg.1, d₁.1) =
      (μ U (c₁.1, dg.1) (x, 𝟙_ _) ≫ U.map (Prod.mkHom (c₁.2.β x).hom (dg.2.β (𝟙_ _)).hom) ≫
        δ U (x, 𝟙_ _) (c₁.1, dg.1)) ≫ U.obj (x, 𝟙_ _) ◁ ψ' := fun x => by
    have kp : ep.hom ▷ U.obj (x, 𝟙_ D.1.carrier) ≫ _ = _ :=
      cE.centralIso_halfBraiding (𝟙_ P.1.carrier, g) x (𝟙_ _)
    have kq : eq.hom ▷ U.obj (x, 𝟙_ D.1.carrier) ≫ _ = _ :=
      cE.centralIso_halfBraiding (g, o) x (𝟙_ _)
    exact crossing_transport _ eq _ _ _ _ _ _ _ kp (ψE.comm _) kq
  let Φ : c₁ ⊗ r.obj dg.1 ⟶ cg ⊗ r.obj d₁.1 :=
    ⟨(I c₁.1 dg.1).inv ≫ K.obj.map ψ' ≫ (I cg.1 d₁.1).hom, fun x =>
      comm_of_functional hU C.1.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
        E.1.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor K.property r I hI ψ' hψ' x⟩
  have hΦ : Epi Φ.f := by
    have h1 : Epi ψE.f :=
      Preadditive.epi_of_cancel_zero _ fun f hf => hψs f (fun _ => hf)
    have h2 : Epi ψ' := epi_iso_conj ep ψE.f h1 eq
    have := K.property.2.2
    exact epi_iso_conj (I c₁.1 dg.1).symm (K.obj.map ψ') inferInstance (I cg.1 d₁.1).symm
  -- central morphisms from the unit
  let sv : W.obj dg.1 → (𝟙_ (ModuleCat.{u} k) ⟶ W.obj dg.1) := fun y =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ y)
  let R₁ : ModuleCat.{u} k ⥤ Center C.1.carrier := C.1.right
  let tu : W.obj dg.1 → (c₁ ⟶ cg) := fun y =>
    (ρ_ c₁).inv ≫ c₁ ◁ (ε C.1.right ≫ R₁.map (sv y)) ≫ Φ ≫
      cg ◁ (R₁.map l ≫ η C.1.right) ≫ (ρ_ cg).hom
  have htu : ∀ {z : C.1.carrier} (f : cg.1 ⟶ z), (∀ y, (tu y).f ≫ f = 0) → f = 0 :=
    fun {z} f hf => by
      have : HasCoproducts.{u} (BrTensCat.vect k).carrier := fun J =>
        inferInstanceAs (HasColimitsOfShape (Discrete J) (ModuleCat.{u} k))
      let Z : c₁.1 ⊗ (R₁.obj (W.obj dg.1)).1 ⟶ z :=
        Φ.f ≫ (cg ◁ (R₁.map l ≫ η C.1.right) ≫ (ρ_ cg).hom).f ≫ f
      have hZ : Z = 0 := by
        refine eq_zero_of_map_jointly_epi
          (G := (MonoidalRightAction.curriedAction (BrTensCat.vect k).carrier
            C.1.carrier).flip.obj c₁.1)
          (C.1.rightAction_isCocontinuousBilinear.2 c₁.1) (f := sv) ?_ Z fun y => ?_
        · refine fun {z' : ModuleCat.{u} k} h' h0 => ?_
          refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
          have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h0 y)) (1 : k)
          change h'.hom ((1 : k) • (y : W.obj dg.1)) = 0 at this
          rwa [one_smul] at this
        · have : IsIso ((ρ_ c₁).inv ≫ c₁ ◁ (ε C.1.right)).f :=
            (Center.forget C.1.carrier).map_isIso ((ρ_ c₁).inv ≫ c₁ ◁ (ε C.1.right))
          refine (cancel_epi ((ρ_ c₁).inv ≫ c₁ ◁ (ε C.1.right)).f).1 (Eq.trans ?_ comp_zero.symm)
          have e := hf y
          simp only [tu, MonoidalCategory.whiskerLeft_comp, Center.comp_f, Category.assoc] at e
          simp only [Z, Center.comp_f, Category.assoc]
          exact (Category.assoc _ _ _).trans e
      have h1 : (cg ◁ (R₁.map l ≫ η C.1.right) ≫ (ρ_ cg).hom).f ≫ f = 0 :=
        (cancel_epi Φ.f).1 (hZ.trans comp_zero.symm)
      have e1 : (cg ◁ (ε C.1.right ≫ R₁.map v)) ≫ cg ◁ (R₁.map l ≫ η C.1.right) ≫
          (ρ_ cg).hom = (ρ_ cg).hom := by
        have e0 : R₁.map v ≫ R₁.map l = 𝟙 _ := by rw [← R₁.map_comp, hvl, R₁.map_id]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]
        erw [reassoc_of% e0, Functor.Monoidal.ε_η, MonoidalCategory.whiskerLeft_id,
          Category.id_comp]
      have h2 := congrArg (fun s => s.f ≫ f) e1
      simp only [Center.comp_f, Category.assoc] at h1 h2
      rw [h1, comp_zero] at h2
      have : IsIso (ρ_ cg).hom.f := (Center.forget C.1.carrier).map_isIso (ρ_ cg).hom
      exact (cancel_epi (ρ_ cg).hom.f).1 (h2.symm.trans comp_zero.symm)
  let e₁ := cE.centralIso.app (𝟙_ P.1.carrier, o)
  let τ : W.obj dg.1 → (E.1.functor.obj (𝟙_ P.1.carrier, o) ⟶ E.1.functor.obj (g, o)) :=
    fun y => ⟨e₁.inv ≫ U.map (Prod.mkHom (tu y).f (𝟙 d₁.1)) ≫ eq.hom, fun z => by
      have hE := E.1.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
      let τf := e₁.inv ≫ U.map (Prod.mkHom (tu y).f (𝟙 d₁.1)) ≫ eq.hom
      let γ : tensorLeft (E.1.functor.obj (𝟙_ P.1.carrier, o)).1 ⟶
          tensorRight (E.1.functor.obj (g, o)).1 :=
        { app := fun w => τf ▷ w ≫ ((E.1.functor.obj (g, o)).2.β w).hom
          naturality := fun w w' f => by
            change _ ◁ f ≫ _ = _
            exact ((whisker_exchange_assoc τf f _).trans
              (congrArg (_ ≫ ·) (HalfBraiding.naturality _ f))).trans
                (Category.assoc _ _ _).symm }
      let γ' : tensorLeft (E.1.functor.obj (𝟙_ P.1.carrier, o)).1 ⟶
          tensorRight (E.1.functor.obj (g, o)).1 :=
        { app := fun w => ((E.1.functor.obj (𝟙_ P.1.carrier, o)).2.β w).hom ≫ w ◁ τf
          naturality := fun w w' f => by
            change _ ◁ f ≫ _ = _
            exact ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (HalfBraiding.naturality _ f))).trans
                ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (whisker_exchange f τf).symm).trans
                  (Category.assoc _ _ _).symm)) }
      have := E.1.toTensCat.isPrTensor.locallyPresentable
      have hγ : γ = γ' := hU.natTrans_ext (hE.1 _) (hE.2 _) fun c d => by
        have k₁ : e₁.hom ▷ U.obj (c, d) ≫ _ = _ :=
          cE.centralIso_halfBraiding (𝟙_ P.1.carrier, o) c d
        have kq : eq.hom ▷ U.obj (c, d) ≫ _ = _ := cE.centralIso_halfBraiding (g, o) c d
        have hc := (tu y).comm c
        have n1 : U.map (Prod.mkHom (tu y).f (𝟙 d₁.1)) ▷ U.obj (c, d) ≫ μ U (cg.1, d₁.1) (c, d) =
            μ U (c₁.1, d₁.1) (c, d) ≫ U.map (Prod.mkHom ((tu y).f ▷ c) (𝟙 d₁.1 ▷ d)) :=
          μ_natural_left U (Prod.mkHom (tu y).f (𝟙 d₁.1)) (c, d)
        have n2 : U.map (Prod.mkHom (c ◁ (tu y).f) (d ◁ 𝟙 d₁.1)) ≫ δ U (c, d) (cg.1, d₁.1) =
            δ U (c, d) (c₁.1, d₁.1) ≫ U.obj (c, d) ◁ U.map (Prod.mkHom (tu y).f (𝟙 d₁.1)) :=
          (δ_natural_right U (c, d) (Prod.mkHom (tu y).f (𝟙 d₁.1))).symm
        have n3 : U.map (Prod.mkHom ((tu y).f ▷ c) (𝟙 d₁.1 ▷ d)) ≫
              U.map (Prod.mkHom (cg.2.β c).hom (d₁.2.β d).hom) =
            U.map (Prod.mkHom (c₁.2.β c).hom (d₁.2.β d).hom) ≫
              U.map (Prod.mkHom (c ◁ (tu y).f) (d ◁ 𝟙 d₁.1)) := by
          simp [← U.map_comp, Prod.mkHom, hc]
        refine (Iso.cancel_iso_hom_left (whiskerRightIso e₁ (U.obj (c, d))) _ _).1 ?_
        exact crossing_of_map e₁ eq _ _ _ _ _ _ _ _ _ k₁ kq n1 n3 n2
      exact NatTrans.congr_app hγ z⟩
  have hτ : ∀ {z : E.1.carrier} (f : (E.1.functor.obj (g, o)).1 ⟶ z),
      (∀ y, (τ y).f ≫ f = 0) → f = 0 := fun {z} f hf => by
    have : HasCoproducts.{u} C.1.carrier := by
      obtain ⟨κ, hκ, _⟩ := IsLocallyPresentable.exists_cardinal.{u} (C := C.1.carrier)
      exact fun J => inferInstance
    have h1 : eq.hom ≫ f = 0 := by
      refine eq_zero_of_map_jointly_epi (G := cE.balanced.functor.flip.obj d₁.1)
        (cE.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 d₁.1)
        (f := fun y => (tu y).f) (fun h hh => htu h hh) _ fun y => ?_
      have e : e₁.inv ≫ U.map (Prod.mkHom (tu y).f (𝟙 d₁.1)) ≫ eq.hom ≫ f = 0 := by
        have := hf y
        exact ((congrArg (e₁.inv ≫ ·) (Category.assoc _ _ _)).symm.trans
          (Category.assoc _ _ _).symm).trans this
      have e2 : U.map (Prod.mkHom (tu y).f (𝟙 d₁.1)) =
          (cE.balanced.functor.map (tu y).f).app d₁.1 := by
        change _ ≫ (cE.balanced.functor.obj cg.1).map (𝟙 d₁.1) = _
        simp
      exact (Iso.cancel_iso_inv_left e₁ _ _).1
        ((congrArg (fun s => e₁.inv ≫ s ≫ eq.hom ≫ f) e2.symm).trans (e.trans comp_zero.symm))
    exact (Iso.cancel_iso_hom_left eq _ _).1 (h1.trans comp_zero.symm)
  obtain ⟨s, hs⟩ := exists_centerHom_of_invertible cQ' eQ' τ hτ
  refine ⟨W.obj dg.1, fun y => (ρ_ (𝟙_ P.1.carrier)).inv ≫ (s y).f ≫ (ρ_ g).hom,
    fun {z} f hf => ?_⟩
  refine (Iso.cancel_iso_hom_left (ρ_ g) _ _).1 (Eq.trans ?_ comp_zero.symm)
  refine hs ((ρ_ g).hom ≫ f) fun y => ?_
  exact (Iso.cancel_iso_inv_left (ρ_ (𝟙_ P.1.carrier)) _ _).1
    (((congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans (Category.assoc _ _ _).symm).trans
      ((hf y).trans comp_zero.symm))

end Objects

section Invertible

/-- An invertible object has no nonzero transparent object without a morphism from the unit. -/
theorem isZero_of_isInvertibleObject_of_transparent {S : SubBrTens k} {X : S.Obj}
    (h : IsInvertibleObject S X) {g : X.1.carrier}
    (hg : ∀ y : X.1.carrier, (β_ g y).hom ≫ (β_ y g).hom = 𝟙 _)
    (h0 : ∀ f : 𝟙_ X.1.carrier ⟶ g, f = 0) : IsZero g := by
  obtain ⟨Y, P, ⟨T⟩, hP⟩ := h
  let _ : T.functor.Monoidal := T.monoidal
  let g' := T.functor.obj (g, 𝟙_ Y.1.carrier)
  have hT := T.isDeligneKellyProduct
  have : IsLocallyPresentable.{u} P.1.toTensCat.carrier :=
    P.1.toTensCat.isPrTensor.locallyPresentable
  have : IsLocallyPresentable.{u} P.1.carrier := this
  have hg' : ∀ y : P.1.carrier, (β_ g' y).hom ≫ (β_ y g').hom = 𝟙 _ := fun y => by
    let γ : tensorLeft g' ⟶ tensorLeft g' :=
      { app := fun w => (β_ g' w).hom ≫ (β_ w g').hom
        naturality := fun w w' f => by
          simp [BraidedCategory.braiding_naturality_right_assoc] }
    have hP' := P.1.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 g'
    have e : γ = 𝟙 _ := hT.natTrans_ext hP' hP' fun c d => by
      have e1 := T.isProdBraided g c (𝟙_ Y.1.carrier) d
      have e2 := T.isProdBraided c g d (𝟙_ Y.1.carrier)
      have e3 : T.functor.map (Prod.mkHom (β_ g c).hom (β_ (𝟙_ Y.1.carrier) d).hom) ≫
          T.functor.map (Prod.mkHom (β_ c g).hom (β_ d (𝟙_ Y.1.carrier)).hom) =
            𝟙 (T.functor.obj (g ⊗ c, 𝟙_ Y.1.carrier ⊗ d)) := by
        rw [← T.functor.map_comp]
        refine (congrArg T.functor.map ?_).trans (T.functor.map_id _)
        ext
        · exact hg c
        · change (β_ (𝟙_ Y.1.carrier) d).hom ≫ (β_ d (𝟙_ Y.1.carrier)).hom = 𝟙 _
          rw [braiding_tensorUnit_left, braiding_tensorUnit_right]
          simp
      exact double_braiding_of_map e1 e2 e3
    exact NatTrans.congr_app e y
  obtain ⟨ι, s, hs⟩ := exists_jointly_epi_of_isEquivalentObject hP hg'
  -- back from the product
  obtain ⟨W, hW, hW1⟩ := exists_functional_of_isEquivalentObject hP
  let WY : Y.1.carrier ⥤ ModuleCat.{u} k := (Functor.curry.obj T.functor).obj (𝟙_ _) ⋙ W
  have hWY : IsCocontinuousLinear k WY := (hT.isCocontinuousBilinear.1 _).comp k hW
  have hWY1 : ¬ IsZero (WY.obj (𝟙_ Y.1.carrier)) := fun hz =>
    hW1 (hz.of_iso (W.mapIso (Functor.Monoidal.εIso T.functor)))
  obtain ⟨v, l, hvl⟩ := exists_retract_of_not_isZero hWY1
  have : MonoidalPreadditive X.1.carrier := X.1.toTensCat.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k X.1.carrier := X.1.toTensCat.isPrTensor.monoidalLinear
  have : IsLocallyPresentable.{u} X.1.carrier := X.1.toTensCat.isPrTensor.locallyPresentable
  obtain ⟨κ, hκ, _⟩ := IsLocallyPresentable.exists_cardinal.{u} (C := X.1.carrier)
  have : HasCoproducts.{u} X.1.carrier := fun J => inferInstance
  obtain ⟨κ', hκ', _⟩ := IsLocallyPresentable.exists_cardinal.{u} (C := P.1.carrier)
  have : HasCoproducts.{u} P.1.carrier := fun J => inferInstance
  let U := PrTensorLemmas.unitFunctor k X.1.carrier
  let adj := PrTensorLemmas.unitAdjunction k X.1.carrier
  have hU : IsCocontinuousLinear k U := ⟨inferInstance, inferInstance, inferInstance⟩
  let H : X.1.carrier ⥤ Y.1.carrier ⥤ X.1.carrier :=
    ((WY ⋙ U) ⋙ (curriedTensor X.1.carrier).flip).flip
  have hH : IsCocontinuousBilinear k H :=
    ⟨fun x => (hWY.comp k hU).comp k (X.1.isPrTensor.isCocontinuousBilinear_curriedTensor.1 x),
      fun y => X.1.isPrTensor.isCocontinuousBilinear_curriedTensor.2 _⟩
  have := hT.isEquivalence X.1.carrier
  obtain ⟨G, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage
    (F := postcompBilinear k X.1.carrier _ hT.isCocontinuousBilinear) ⟨H, hH⟩
  let i' := (ObjectProperty.ι _).mapIso i
  let V := WY.obj (𝟙_ Y.1.carrier)
  let ig : G.obj.obj g' ≅ g ⊗ U.obj V := (i'.app g).app (𝟙_ Y.1.carrier)
  let i1 : G.obj.obj (𝟙_ P.1.carrier) ≅ U.obj V := G.obj.mapIso (Functor.Monoidal.εIso T.functor) ≪≫
    (i'.app (𝟙_ X.1.carrier)).app (𝟙_ Y.1.carrier) ≪≫ λ_ _
  let hU1 : 𝟙_ X.1.carrier ≅ U.obj (𝟙_ (ModuleCat.{u} k)) :=
    haveI := PrTensorLemmas.isIso_η_unitFunctor k X.1.carrier
    (asIso (@Functor.OplaxMonoidal.η _ _ _ _ _ _ U
      (PrTensorLemmas.unitFunctorOplaxMonoidal k X.1.carrier))).symm
  have hzero : ∀ f : U.obj V ⟶ g, f = 0 := fun f => by
    apply (adj.homEquiv _ _).injective
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    exact (h0 _).trans (h0 _).symm
  let Z : G.obj.obj g' ⟶ g := ig.hom ≫ g ◁ (U.map l ≫ hU1.inv) ≫ (ρ_ g).hom
  have hZ : Z = 0 := by
    refine eq_zero_of_map_jointly_epi G.property (f := s) hs Z fun j => ?_
    refine (cancel_epi i1.inv).1 ((hzero _).trans (hzero _).symm)
  refine (IsZero.iff_id_eq_zero g).2 ?_
  have e : (ρ_ g).inv ≫ g ◁ (hU1.hom ≫ U.map v) ≫ ig.inv ≫ Z = 𝟙 g := by
    simp only [Z, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ← U.map_comp_assoc, hvl,
      U.map_id, Category.id_comp, hU1.hom_inv_id]
    simp
  rw [← e, hZ]
  simp

/-- In an invertible braided category a transparent object without a morphism from the unit is
zero. So a braided fusion category with a nontrivial simple transparent object is not
invertible. -/
theorem IsInvertibleBraidedCategory.isZero_of_transparent {B : Type (u + 1)} [Category.{u} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B]
    (h : IsInvertibleBraidedCategory k B) {g : B}
    (hg : ∀ Y : B, (β_ g Y).hom ≫ (β_ Y g).hom = 𝟙 _) (h0 : ∀ f : 𝟙_ B ⟶ g, f = 0) :
    IsZero g := by
  obtain ⟨-, -, X, I, _, _, _, hI, hX⟩ := h
  have := hI.full
  have := hI.faithful
  have hgI : ∀ y : X.carrier, (β_ (I.obj g) y).hom ≫ (β_ y (I.obj g)).hom = 𝟙 _ := fun y => by
    obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit y
    let γ : tensorLeft (I.obj g) ⟶ tensorLeft (I.obj g) :=
      { app := fun w => (β_ (I.obj g) w).hom ≫ (β_ w (I.obj g)).hom
        naturality := fun w w' f => by
          simp [BraidedCategory.braiding_naturality_right_assoc] }
    have hB : ∀ b : B, γ.app (I.obj b) = 𝟙 _ := fun b =>
      double_braiding_of_map (Functor.LaxBraided.braided g b) (Functor.LaxBraided.braided b g)
        (by rw [← I.map_comp, hg, I.map_id])
    have := (X.isPrTensor.isCocontinuousBilinear_curriedTensor.1 (I.obj g)).2.2
    have hp : γ.app c.pt = 𝟙 _ :=
      (isColimitOfPreserves (tensorLeft (I.obj g)) hc).hom_ext fun j => by
        change (tensorLeft (I.obj g)).map (c.ι.app j) ≫ γ.app c.pt = _ ≫ 𝟙 _
        refine (γ.naturality _).trans (Eq.trans ?_ (Category.comp_id _).symm)
        exact (congrArg (· ≫ _) (hB (F.obj j))).trans (Category.id_comp _)
    have n := γ.naturality e.hom
    rw [hp, Category.id_comp] at n
    exact (cancel_epi ((tensorLeft (I.obj g)).map e.hom)).1 (n.trans (Category.comp_id _).symm)
  have h1 : ∀ f : 𝟙_ X.carrier ⟶ I.obj g, f = 0 := fun f => by
    obtain ⟨f₀, hf₀⟩ := I.map_surjective (η I ≫ f)
    rw [h0 f₀, I.map_zero] at hf₀
    exact (cancel_epi (η I)).1 (hf₀.symm.trans comp_zero.symm)
  have hz := isZero_of_isInvertibleObject_of_transparent (X := ⟨X, trivial⟩) hX hgI h1
  exact (IsZero.iff_id_eq_zero g).2 (I.map_injective (hz.eq_of_src _ _))

end Invertible

end HigherFusion

end
