import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Basic

/-!
# Classes of trivialised objects under base change

A square of monoidal left adjoints with exchange maps carries the triangle on the unit of the
first side to one on the second, and classes of trivialised objects to classes.

## Main definitions and results

* `LanglandsSpectral.RankOne.UnitTriangle.IsBaseChange`: the connecting maps agree along a square.
* `UnitTriangle.exists_isBaseChange`: the triangle of the second side.
* `UnitTriangle.IsBaseChange.classOf_eq`: naturality of the class.
* `UnitTriangle.IsBaseChange.of_comp`: base change cancels from composites.
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LanglandsSpectral.RankOne

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Exchange

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A' : Type u₃} [Category.{v₃} A'] {B' : Type u₄} [Category.{v₄} B']
  {P : A ⥤ B} {R : B ⥤ A} {P' : A' ⥤ B'} {R' : B' ⥤ A'} {Q : A ⥤ A'} {Q' : B ⥤ B'}
  (adj : P ⊣ R) (adj' : P' ⊣ R') (e : Q ⋙ P' ⟶ P ⋙ Q')

/-- The exchange map carries transposes to transposes. -/
theorem map_homEquiv_exchangeMap {X : A} {M : B} (f : P.obj X ⟶ M) :
    Q.map (adj.homEquiv X M f) ≫ adj.exchangeMap adj' e M =
      adj'.homEquiv _ _ (e.app X ≫ Q'.map f) := by
  have h := e.naturality (adj.homEquiv X M f)
  simp only [Functor.comp_map] at h
  rw [Adjunction.exchangeMap, ← adj'.homEquiv_naturality_left, reassoc_of% h, ← Q'.map_comp,
    ← adj.homEquiv_counit, Equiv.symm_apply_apply]

end Exchange

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {I : D ⥤ C} [I.Monoidal] {S : C ⥤ D} {adj : I ⊣ S}
  {C' : Type u₃} [Category.{v₃} C'] [MonoidalCategory C']
  {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D'] [Preadditive D'] [HasShift D' ℤ]
  [HasZeroObject D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {I' : D' ⥤ C'} [I'.Monoidal] {S' : C' ⥤ D'} {adj' : I' ⊣ S'}

namespace UnitTriangle

/-- The connecting map of `T'` is the image of that of `T` along the square, with `l` comparing
the degrees. -/
def IsBaseChange (T : UnitTriangle adj) (T' : UnitTriangle adj') {F : D ⥤ D'} {G : C ⥤ C'}
    [G.Monoidal] (c : F ⋙ I' ≅ I ⋙ G) (l : G.obj T.degree ⟶ T'.degree) : Prop :=
  adj.exchangeMap adj' c.hom (𝟙_ C) ≫ S'.map (η G) ≫ T'.boundary =
    F.map T.boundary ≫ adj.exchangeMap adj' c.hom T.degree ≫ S'.map l

variable {F : D ⥤ D'} {G : C ⥤ C'} [G.Monoidal] (c : F ⋙ I' ≅ I ⋙ G)
  {T : UnitTriangle adj}

/-- **The class is natural.** -/
theorem IsBaseChange.classOf_eq {T' : UnitTriangle adj'} {l : G.obj T.degree ⟶ T'.degree}
    (h : T.IsBaseChange T' c l) {M : D} (t : I.obj M ≅ 𝟙_ C) :
    T'.classOf (c.app M ≪≫ G.mapIso t ≪≫ (Functor.Monoidal.εIso G).symm) =
      ε G ≫ G.map (T.classOf t) ≫ l := by
  refine T'.classOf_eq _ ?_
  have h₁ : adj'.homEquiv _ _ (c.app M ≪≫ G.mapIso t ≪≫ (Functor.Monoidal.εIso G).symm).hom =
      F.map (adj.homEquiv _ _ t.hom) ≫ adj.exchangeMap adj' c.hom (𝟙_ C) ≫ S'.map (η G) := by
    rw [reassoc_of% (map_homEquiv_exchangeMap adj adj' c.hom t.hom),
      ← adj'.homEquiv_naturality_right]
    simp
  rw [h₁, assoc, assoc, h, ← F.map_comp_assoc, T.lift_boundary,
    reassoc_of% (map_homEquiv_exchangeMap adj adj' c.hom (t.hom ≫ T.classOf t)),
    ← adj'.homEquiv_naturality_right]
  congr 1
  simp

/-- Naturality of the class, the degrees being compared to a third one. -/
theorem IsBaseChange.classOf_comp_inv {T' : UnitTriangle adj'} {X : C} {Y : C'}
    {l₁ : X ≅ T.degree} {b : G.obj X ⟶ Y} {l₃ : Y ≅ T'.degree}
    (h : T.IsBaseChange T' c (G.map l₁.inv ≫ b ≫ l₃.hom)) {M : D} (t : I.obj M ≅ 𝟙_ C) :
    T'.classOf (c.app M ≪≫ G.mapIso t ≪≫ (Functor.Monoidal.εIso G).symm) ≫ l₃.inv =
      ε G ≫ G.map (T.classOf t ≫ l₁.inv) ≫ b := by
  rw [h.classOf_eq]
  simp

variable [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated]

/-- **The triangle of the second side**: it exists as soon as the exchange maps at the unit and at
the degree are invertible. -/
theorem exists_isBaseChange (T : UnitTriangle adj)
    (hc : c.hom.app (𝟙_ D) ≫ G.map (η I) ≫ η G = I'.map (η F) ≫ η I')
    [IsIso (adj.exchangeMap adj' c.hom (𝟙_ C))] [IsIso (adj.exchangeMap adj' c.hom T.degree)] :
    ∃ (T' : UnitTriangle adj') (l : G.obj T.degree ≅ T'.degree),
      T.IsBaseChange T' c l.hom := by
  let φ : F.obj (S.obj (𝟙_ C)) ≅ S'.obj (𝟙_ C') :=
    asIso (adj.exchangeMap adj' c.hom (𝟙_ C)) ≪≫ S'.mapIso (Functor.Monoidal.εIso G).symm
  have hmem : Triangle.mk (F.map T.incl ≫ η F) (adj'.homEquiv _ _ (η I'))
      (φ.inv ≫ F.map T.connecting ≫ (F.commShiftIso (1 : ℤ)).hom.app T.fibre) ∈ distTriang D' := by
    refine isomorphic_distinguished _ (F.map_distinguished _ T.mem) _
      (Triangle.isoMk _ _ (Iso.refl _) (Functor.Monoidal.εIso F) φ.symm ?_ ?_ ?_)
    · change (F.map T.incl ≫ η F) ≫ ε F = 𝟙 _ ≫ F.map T.incl
      simp
    · change adj'.homEquiv _ _ (η I') ≫ φ.inv = ε F ≫ F.map (adj.homEquiv _ _ (η I))
      rw [Iso.comp_inv_eq]
      simp only [φ, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom,
        Functor.Monoidal.εIso_inv, assoc]
      rw [reassoc_of% (map_homEquiv_exchangeMap adj adj' c.hom (η I)),
        ← adj'.homEquiv_naturality_right, assoc, hc, adj'.homEquiv_naturality_left,
        Functor.Monoidal.ε_η_assoc]
    · change (φ.inv ≫ F.map T.connecting ≫ (F.commShiftIso (1 : ℤ)).hom.app T.fibre) ≫
        (𝟙 (F.obj T.fibre))⟦(1 : ℤ)⟧' =
          φ.inv ≫ F.map T.connecting ≫ (F.commShiftIso (1 : ℤ)).hom.app T.fibre
      simp
  refine ⟨⟨_, G.obj T.degree, _, _, hmem,
    ((F.commShiftIso (1 : ℤ)).app T.fibre).symm ≪≫ F.mapIso T.cofibreIso ≪≫
      asIso (adj.exchangeMap adj' c.hom T.degree)⟩, Iso.refl _, ?_⟩
  simp [IsBaseChange, boundary, φ]

end UnitTriangle

section Composite

variable {C'' : Type*} [Category C''] [MonoidalCategory C'']
  {D'' : Type*} [Category D''] [MonoidalCategory D''] [Preadditive D''] [HasShift D'' ℤ]
  [HasZeroObject D''] [∀ n : ℤ, (shiftFunctor D'' n).Additive] [Pretriangulated D'']
  {I'' : D'' ⥤ C''} [I''.Monoidal] {S'' : C'' ⥤ D''} {adj'' : I'' ⊣ S''}
  {F₁ : D ⥤ D'} {G₁ : C ⥤ C'} [G₁.Monoidal] {c₁ : F₁ ⋙ I' ≅ I ⋙ G₁}
  {F₂ : D' ⥤ D''} {G₂ : C' ⥤ C''} [G₂.Monoidal] {c₂ : F₂ ⋙ I'' ≅ I' ⋙ G₂}
  {F₃ : D ⥤ D''} {G₃ : C ⥤ C''} [G₃.Monoidal] {c₃ : F₃ ⋙ I'' ≅ I ⋙ G₃}

omit [MonoidalCategory C] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [I.Monoidal] [MonoidalCategory C']
  [MonoidalCategory D'] [Preadditive D'] [HasShift D' ℤ] [HasZeroObject D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [I'.Monoidal]
  [MonoidalCategory C''] [MonoidalCategory D''] [Preadditive D''] [HasShift D'' ℤ]
  [HasZeroObject D''] [∀ n : ℤ, (shiftFunctor D'' n).Additive] [Pretriangulated D'']
  [I''.Monoidal] [G₁.Monoidal] [G₂.Monoidal] [G₃.Monoidal] in
/-- The exchange maps of squares compose. -/
theorem exchangeMap_comp (a : F₃ ≅ F₁ ⋙ F₂) (b : G₃ ≅ G₁ ⋙ G₂)
    (h : ∀ X, c₃.hom.app X ≫ b.hom.app (I.obj X) =
      I''.map (a.hom.app X) ≫ c₂.hom.app (F₁.obj X) ≫ G₂.map (c₁.hom.app X)) (M : C) :
    adj.exchangeMap adj'' c₃.hom M ≫ S''.map (b.hom.app M) =
      a.hom.app (S.obj M) ≫ F₂.map (adj.exchangeMap adj' c₁.hom M) ≫
        adj'.exchangeMap adj'' c₂.hom (G₁.obj M) := by
  have hb := b.hom.naturality (adj.counit.app M)
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hb
  conv_rhs => rw [Adjunction.exchangeMap, map_homEquiv_exchangeMap adj' adj'' c₂.hom,
    ]
  dsimp only [Functor.comp_obj]
  erw [← adj''.homEquiv_naturality_left]
  rw [Adjunction.exchangeMap, ← adj''.homEquiv_naturality_right, assoc]
  congr 1
  rw [hb, reassoc_of% (h (S.obj M)), Functor.map_comp]

/-- **Base change cancels from composites.** -/
theorem UnitTriangle.IsBaseChange.of_comp {T₀ : UnitTriangle adj} {T₁ : UnitTriangle adj'}
    {T₂ : UnitTriangle adj''} {l₁ : G₁.obj T₀.degree ⟶ T₁.degree}
    {l₂ : G₂.obj T₁.degree ⟶ T₂.degree} {l₃ : G₃.obj T₀.degree ⟶ T₂.degree}
    (h₁ : T₀.IsBaseChange T₁ c₁ l₁) (h₃ : T₀.IsBaseChange T₂ c₃ l₃)
    [IsIso (adj.exchangeMap adj' c₁.hom (𝟙_ C))] (a : F₃ ≅ F₁ ⋙ F₂) (b : G₃ ≅ G₁ ⋙ G₂)
    (h : ∀ X, c₃.hom.app X ≫ b.hom.app (I.obj X) =
      I''.map (a.hom.app X) ≫ c₂.hom.app (F₁.obj X) ≫ G₂.map (c₁.hom.app X))
    (hb : η G₃ = b.hom.app (𝟙_ C) ≫ G₂.map (η G₁) ≫ η G₂)
    (hl : l₃ = b.hom.app T₀.degree ≫ G₂.map l₁ ≫ l₂) :
    T₁.IsBaseChange T₂ c₂ l₂ := by
  unfold UnitTriangle.IsBaseChange at h₁ h₃ ⊢
  have hn : ∀ {M N : C'} (f : M ⟶ N),
      adj'.exchangeMap adj'' c₂.hom M ≫ S''.map (G₂.map f) =
        F₂.map (S'.map f) ≫ adj'.exchangeMap adj'' c₂.hom N :=
    fun f => (adj'.exchangeMap_naturality adj'' c₂.hom f).symm
  have e := exchangeMap_comp (adj := adj) (adj' := adj') (adj'' := adj'') a b h
  have ha := a.hom.naturality T₀.boundary
  simp only [Functor.comp_map] at ha
  rw [← cancel_epi (F₂.map (adj.exchangeMap adj' c₁.hom (𝟙_ C) ≫ S'.map (η G₁))),
    ← cancel_epi (a.hom.app (S.obj (𝟙_ C)))]
  rw [← F₂.map_comp_assoc (adj.exchangeMap adj' c₁.hom (𝟙_ C) ≫ S'.map (η G₁)) T₁.boundary,
    assoc (adj.exchangeMap adj' c₁.hom (𝟙_ C)), h₁, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, assoc, assoc, assoc, ← reassoc_of% (hn (η G₁)),
    ← reassoc_of% (hn l₁), ← reassoc_of% ha, ← reassoc_of% (e (𝟙_ C)),
    ← reassoc_of% (e T₀.degree), ← S''.map_comp, ← S''.map_comp, ← hl,
    ← S''.map_comp_assoc, ← S''.map_comp_assoc, assoc, ← hb, h₃]

omit [Preadditive D] [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [Preadditive D'] [HasShift D' ℤ] [HasZeroObject D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [Preadditive D''] [HasShift D'' ℤ]
  [HasZeroObject D''] [∀ n : ℤ, (shiftFunctor D'' n).Additive] [Pretriangulated D'']
  [MonoidalCategory C] [MonoidalCategory D] [I.Monoidal] [MonoidalCategory C'] [MonoidalCategory D']
  [I'.Monoidal] [MonoidalCategory C''] [MonoidalCategory D''] [I''.Monoidal] [G₁.Monoidal]
  [G₂.Monoidal] [G₃.Monoidal] in
/-- Composites of identifications of objects agree. -/
theorem app_comp_eq_of_eqToHom (a : F₃ ≅ F₁ ⋙ F₂) (b : G₃ ≅ G₁ ⋙ G₂)
    (h₁ : ∀ X, ∃ h, c₁.hom.app X = eqToHom h) (h₂ : ∀ X, ∃ h, c₂.hom.app X = eqToHom h)
    (h₃ : ∀ X, ∃ h, c₃.hom.app X = eqToHom h) (ha : ∀ X, ∃ h, a.hom.app X = eqToHom h)
    (hb : ∀ X, ∃ h, b.hom.app X = eqToHom h) (X : D) :
    c₃.hom.app X ≫ b.hom.app (I.obj X) =
      I''.map (a.hom.app X) ≫ c₂.hom.app (F₁.obj X) ≫ G₂.map (c₁.hom.app X) := by
  obtain ⟨_, h₁⟩ := h₁ X
  obtain ⟨_, h₂⟩ := h₂ (F₁.obj X)
  obtain ⟨_, h₃⟩ := h₃ X
  obtain ⟨_, ha⟩ := ha X
  obtain ⟨_, hb⟩ := hb (I.obj X)
  simp [h₁, h₂, h₃, ha, hb, eqToHom_map]

omit [Preadditive D] [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [Preadditive D'] [HasShift D' ℤ] [HasZeroObject D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [Preadditive D''] [HasShift D'' ℤ]
  [HasZeroObject D''] [∀ n : ℤ, (shiftFunctor D'' n).Additive] [Pretriangulated D'']
  [MonoidalCategory D] [I.Monoidal] [MonoidalCategory D'] [I'.Monoidal] [MonoidalCategory D'']
  [I''.Monoidal] in
/-- A monoidal isomorphism to a composite carries the comparisons of units. -/
theorem η_eq_app_comp_map_η (b : G₃ ≅ G₁ ⋙ G₂) [NatTrans.IsMonoidal b.hom] :
    η G₃ = b.hom.app (𝟙_ C) ≫ G₂.map (η G₁) ≫ η G₂ := by
  rw [← cancel_epi (ε G₃), reassoc_of% NatTrans.IsMonoidal.unit (τ := b.hom)]
  simp [← Functor.map_comp_assoc]

/-- **Base change cancels from composites along identifications of objects.** -/
theorem UnitTriangle.IsBaseChange.of_comp_eqToHom {T₀ : UnitTriangle adj}
    {T₁ : UnitTriangle adj'} {T₂ : UnitTriangle adj''} {l₁ : G₁.obj T₀.degree ≅ T₁.degree}
    {l₃ : G₃.obj T₀.degree ≅ T₂.degree}
    (h₁ : T₀.IsBaseChange T₁ c₁ l₁.hom) (h₃ : T₀.IsBaseChange T₂ c₃ l₃.hom)
    [IsIso (adj.exchangeMap adj' c₁.hom (𝟙_ C))] (a : F₃ ≅ F₁ ⋙ F₂) (b : G₃ ≅ G₁ ⋙ G₂)
    [NatTrans.IsMonoidal b.hom] (hc₁ : ∀ X, ∃ h, c₁.hom.app X = eqToHom h)
    (hc₂ : ∀ X, ∃ h, c₂.hom.app X = eqToHom h) (hc₃ : ∀ X, ∃ h, c₃.hom.app X = eqToHom h)
    (ha : ∀ X, ∃ h, a.hom.app X = eqToHom h) (hb : ∀ X, ∃ h, b.hom.app X = eqToHom h) :
    T₁.IsBaseChange T₂ c₂ (G₂.map l₁.inv ≫ b.inv.app T₀.degree ≫ l₃.hom) :=
  UnitTriangle.IsBaseChange.of_comp h₁ h₃ a b (app_comp_eq_of_eqToHom a b hc₁ hc₂ hc₃ ha hb)
    (η_eq_app_comp_map_η b) (by simp [← Functor.map_comp_assoc])

end Composite

end LanglandsSpectral.RankOne

end
