/-
Pulling back comparisons with endomorphism categories along maps.
-/
import Canon.HigherCat.LoopGamma
import Canon.HigherFusion.GappedBoundary.LoopCategory

/-!
# Endomorphism comparisons along maps

A map `g` of multiple simplicial spaces that carries `y` to `y'` carries chains of endomorphisms
of `y` to those of `y'`, compatibly with edges and structure maps. If it induces an equivalence
between the homotopy categories of endomorphisms, comparisons of `y'` with a monoidal category
give comparisons of `y` with the same category.

* `HigherFusion.edgeFunctor_push`: the value at an edge of the image of a chain.
* `HigherFusion.conjTensorIso`, `HigherFusion.conjUnitIso`: comparisons transported along a
  functor; they are used only through their values at equal objects.
* `HigherFusion.EndComparisons.pullback`: the comparisons along the map.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

universe u v w

noncomputable section

namespace HigherFusion

variable {n : ℕ}

section Push

variable {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} (g : Y ⟶ Y') {y : Y.Obj} {y' : Y'.Obj}
  (h : objMap g y = y')

/-- The map induced on chains of length one is the map induced on arrows. -/
theorem endChainsPush_comp_endChainsOneToHom :
    endChainsPush g h ⦋1⦌ ≫ endChainsOneToHom y' =
      endChainsOneToHom y ≫ homSpaceMapOfEq g h h := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp
  · ext : 1 <;> simp

/-- The edges of the image of a chain are the images of its edges. -/
theorem chainEdge_comp_homSpaceMapOfEq {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    chainEdge y f ≫ homSpaceMapOfEq g h h = endChainsPush g h a ≫ chainEdge y' f := by
  rw [chainEdge, chainEdge, Category.assoc, ← endChainsPush_comp_endChainsOneToHom,
    ← Category.assoc, endChainsMap_comp_endChainsPush g h f, Category.assoc]

end Push

/-- A functor equal to a composite has the values of the composite. -/
theorem obj_eq_of_eq_comp {C D : Type u} {E : Type w} [Category.{u} C]
    [Category.{u} D] [Category.{v} E] {F : C ⥤ E}
    {P : C ⥤ D} {K : D ⥤ E} (h : F = P ⋙ K) (T : C) : F.obj T = K.obj (P.obj T) := by
  subst h
  rfl

section Pullback

variable {Y Y' : NUpleSimplicialSpace.{u} (n + 2)} (g : Y ⟶ Y') {y : Y.Obj} {y' : Y'.Obj}
  (h : objMap g y = y') {B : Type w} [Category.{v} B] (G : hoCat (Y'.homSpace y' y') ⥤ B)

/-- The value of a pulled back functor at an edge of a chain is the value at that edge of the
image of the chain. -/
theorem edgeFunctor_push {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    edgeFunctor Y y (hoCat.map (homSpaceMapOfEq g h h) ⋙ G) f =
      hoCat.map (endChainsPush g h a) ⋙ edgeFunctor Y' y' G f := by
  rw [edgeFunctor, edgeFunctor, ← Functor.assoc, ← Functor.assoc, ← hoCat.map_comp,
    ← hoCat.map_comp, chainEdge_comp_homSpaceMapOfEq]

/-- The structure maps of chains commute with the maps induced on homotopy categories. -/
theorem push_obj_map_endChainsMap {a b : SimplexCategory} (φ : b ⟶ a)
    (T : hoCat (endChainSpace Y y a)) :
    (hoCat.map (endChainsPush g h b)).obj ((hoCat.map (endChainsMap y φ)).obj T) =
      (hoCat.map (endChainsMap y' φ)).obj ((hoCat.map (endChainsPush g h a)).obj T) := by
  have := congrArg (fun m => (hoCat.map m).obj T) (endChainsMap_comp_endChainsPush g h φ)
  simpa only [hoCat.map_comp, Functor.comp_obj] using this

variable [MonoidalCategory B]

/-- Equalities of the factors give the equality of their tensor product. -/
theorem eqToHom_tensorHom_eqToHom {a a' b b' : B} (p : a = a') (q : b = b') :
    eqToHom p ⊗ₘ eqToHom q = eqToHom (congrArg₂ (· ⊗ ·) p q) := by
  subst p q
  simp

/-- The associator at equal objects. -/
theorem associator_hom_eqToHom {a a' b b' c c' : B} (p : a = a') (q : b = b') (r : c = c') :
    (α_ a b c).hom = eqToHom (by rw [p, q, r]) ≫ (α_ a' b' c').hom ≫ eqToHom (by rw [p, q, r]) := by
  subst p q r
  simp

/-- Whiskering on the left at equal objects. -/
theorem whiskerLeft_eqToHom_conj {a a' b c : B} (p : a = a') (f : b ⟶ c) :
    a ◁ f = eqToHom (by rw [p]) ≫ a' ◁ f ≫ eqToHom (by rw [p]) := by
  subst p
  simp

/-- Whiskering on the right at equal objects. -/
theorem whiskerRight_eqToHom_conj {a a' b c : B} (p : a = a') (f : b ⟶ c) :
    f ▷ a = eqToHom (by rw [p]) ≫ f ▷ a' ≫ eqToHom (by rw [p]) := by
  subst p
  simp

/-- Precomposition commutes with the tensor product of two functors. -/
theorem comp_prod'_tensor {C D : Type u} [Category.{u} C] [Category.{u} D] (P : C ⥤ D)
    (F F' : D ⥤ B) :
    (P ⋙ F).prod' (P ⋙ F') ⋙ tensor B = P ⋙ (F.prod' F' ⋙ tensor B) :=
  rfl

/-- A comparison with the tensor product can be transported along a functor and equalities of
functors, so that it reads at equal objects as the comparison it comes from. -/
theorem exists_conjTensorIso {C D : Type u} [Category.{u} C] [Category.{u} D] (P : C ⥤ D)
    {F₁ F₂ F₃ : C ⥤ B} {K₁ K₂ K₃ : D ⥤ B} (h₁ : F₁ = P ⋙ K₁) (h₂ : F₂ = P ⋙ K₂)
    (h₃ : F₃ = P ⋙ K₃) (η : K₁.prod' K₂ ⋙ tensor B ≅ K₃) :
    ∃ η' : F₁.prod' F₂ ⋙ tensor B ≅ F₃, ∀ {U : C} {V : D}, P.obj U = V →
      ∀ {a b c a' b' c' : B} (ea : a = F₁.obj U) (eb : b = F₂.obj U) (ec : c = F₃.obj U)
        (ea' : a' = K₁.obj V) (eb' : b' = K₂.obj V) (ec' : c' = K₃.obj V) (pa : a = a')
        (pb : b = b') (pc : c = c'),
        ((eqToIso ea ⊗ᵢ eqToIso eb) ≪≫ η'.app U ≪≫ (eqToIso ec).symm).hom =
          (eqToHom pa ⊗ₘ eqToHom pb) ≫ ((eqToIso ea' ⊗ᵢ eqToIso eb') ≪≫ η.app V ≪≫
            (eqToIso ec').symm).hom ≫ eqToHom pc.symm := by
  subst h₁ h₂ h₃
  refine ⟨Functor.isoWhiskerLeft P η, ?_⟩
  intro U V eV a b c a' b' c' ea eb ec ea' eb' ec' pa pb pc
  subst eV ea eb ec pa pb pc
  simp

/-- A comparison with the unit can be transported along a functor and an equality of functors, so
that it reads at equal objects as the comparison it comes from. -/
theorem exists_conjUnitIso {C D : Type u} [Category.{u} C] [Category.{u} D] (P : C ⥤ D)
    {F : C ⥤ B} {K : D ⥤ B} (h : F = P ⋙ K) (u : (Functor.const D).obj (𝟙_ B) ≅ K) :
    ∃ u' : (Functor.const C).obj (𝟙_ B) ≅ F, ∀ {U : C} {V : D}, P.obj U = V →
      ∀ {b b' : B} (i : b = F.obj U) (i' : b' = K.obj V) (pb : b = b'),
        u'.hom.app U ≫ (eqToIso i).inv =
          (u.hom.app V ≫ (eqToIso i').inv) ≫ eqToHom pb.symm := by
  subst h
  refine ⟨Functor.isoWhiskerLeft P u, ?_⟩
  intro U V eV b b' i i' pb
  subst eV i i'
  simp

/-- A comparison with the tensor product, transported along a functor and equalities of
functors. -/
def conjTensorIso {C D : Type u} [Category.{u} C] [Category.{u} D] (P : C ⥤ D) {F₁ F₂ F₃ : C ⥤ B}
    {K₁ K₂ K₃ : D ⥤ B} (h₁ : F₁ = P ⋙ K₁) (h₂ : F₂ = P ⋙ K₂) (h₃ : F₃ = P ⋙ K₃)
    (η : K₁.prod' K₂ ⋙ tensor B ≅ K₃) : F₁.prod' F₂ ⋙ tensor B ≅ F₃ :=
  (exists_conjTensorIso P h₁ h₂ h₃ η).choose

/-- A comparison with the unit, transported along a functor and an equality of functors. -/
def conjUnitIso {C D : Type u} [Category.{u} C] [Category.{u} D] (P : C ⥤ D) {F : C ⥤ B}
    {K : D ⥤ B} (h : F = P ⋙ K) (u : (Functor.const D).obj (𝟙_ B) ≅ K) :
    (Functor.const C).obj (𝟙_ B) ≅ F :=
  (exists_conjUnitIso P h u).choose

/-- A transported comparison, read at equal objects. -/
theorem conjTensorIso_conj_hom {C D : Type u} [Category.{u} C] [Category.{u} D] (P : C ⥤ D)
    {F₁ F₂ F₃ : C ⥤ B} {K₁ K₂ K₃ : D ⥤ B} (h₁ : F₁ = P ⋙ K₁) (h₂ : F₂ = P ⋙ K₂)
    (h₃ : F₃ = P ⋙ K₃) (η : K₁.prod' K₂ ⋙ tensor B ≅ K₃) {U : C} {V : D} (eV : P.obj U = V)
    {a b c a' b' c' : B} (ea : a = F₁.obj U) (eb : b = F₂.obj U) (ec : c = F₃.obj U)
    (ea' : a' = K₁.obj V) (eb' : b' = K₂.obj V) (ec' : c' = K₃.obj V) (pa : a = a') (pb : b = b')
    (pc : c = c') :
    ((eqToIso ea ⊗ᵢ eqToIso eb) ≪≫ (conjTensorIso P h₁ h₂ h₃ η).app U ≪≫
        (eqToIso ec).symm).hom =
      (eqToHom pa ⊗ₘ eqToHom pb) ≫ ((eqToIso ea' ⊗ᵢ eqToIso eb') ≪≫ η.app V ≪≫
        (eqToIso ec').symm).hom ≫ eqToHom pc.symm :=
  (exists_conjTensorIso P h₁ h₂ h₃ η).choose_spec eV ea eb ec ea' eb' ec' pa pb pc

/-- A transported unit comparison, read at equal objects. -/
theorem conjUnitIso_hom_app {C D : Type u} [Category.{u} C] [Category.{u} D] (P : C ⥤ D)
    {K : D ⥤ B} {F : C ⥤ B} (u : (Functor.const D).obj (𝟙_ B) ≅ K) (e : F = P ⋙ K) {U : C}
    {V : D} (eV : P.obj U = V) {b b' : B} (i : b = F.obj U) (i' : b' = K.obj V) (pb : b = b') :
    (conjUnitIso P e u).hom.app U ≫ (eqToIso i).inv =
      (u.hom.app V ≫ (eqToIso i').inv) ≫ eqToHom pb.symm :=
  (exists_conjUnitIso P e u).choose_spec eV i i' pb

/-- A left unitor law, read at equal objects. -/
theorem leftUnitor_conj {a a' b b' : B} (pa : a = a') (pb : b = b') {f : 𝟙_ B ⟶ b}
    {f' : 𝟙_ B ⟶ b'} (hf : f = f' ≫ eqToHom pb.symm) {C' : b' ⊗ a' ⟶ a'}
    (hn : (λ_ a').hom = (f' ▷ a') ≫ C') :
    (λ_ a).hom = (f ▷ a) ≫ (eqToHom pb ⊗ₘ eqToHom pa) ≫ C' ≫ eqToHom pa.symm := by
  subst pa pb
  simp [hf, hn]

/-- A right unitor law, read at equal objects. -/
theorem rightUnitor_conj {a a' b b' : B} (pa : a = a') (pb : b = b') {f : 𝟙_ B ⟶ b}
    {f' : 𝟙_ B ⟶ b'} (hf : f = f' ≫ eqToHom pb.symm) {C' : a' ⊗ b' ⟶ a'}
    (hn : (ρ_ a').hom = (a' ◁ f') ≫ C') :
    (ρ_ a).hom = (a ◁ f) ≫ (eqToHom pa ⊗ₘ eqToHom pb) ≫ C' ≫ eqToHom pa.symm := by
  subst pa pb
  simp [hf, hn]

/-- The comparison of composites of the pulled back functor, at equal objects the comparison
of composites. -/
def pullbackTensorIso
    (τ : (edgeFunctor Y' y' G (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y' y' G (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
      edgeFunctor Y' y' G (SimplexCategory.δ (1 : Fin 3))) :
    (edgeFunctor Y y (hoCat.map (homSpaceMapOfEq g h h) ⋙ G)
        (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y y (hoCat.map (homSpaceMapOfEq g h h) ⋙ G)
          (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
      edgeFunctor Y y (hoCat.map (homSpaceMapOfEq g h h) ⋙ G)
        (SimplexCategory.δ (1 : Fin 3)) :=
  conjTensorIso (hoCat.map (endChainsPush g h ⦋2⦌)) (edgeFunctor_push g h G _)
    (edgeFunctor_push g h G _) (edgeFunctor_push g h G _) τ

/-- The pulled back comparison at a triangle of a chain is the comparison at the triangle of
the image. -/
theorem compositeIsoAt_pullbackTensorIso_hom
    (τ : (edgeFunctor Y' y' G (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y' y' G (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
      edgeFunctor Y' y' G (SimplexCategory.δ (1 : Fin 3)))
    {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (endChainSpace Y y a)) :
    (compositeIsoAt Y y (hoCat.map (homSpaceMapOfEq g h h) ⋙ G) (pullbackTensorIso g h G τ) φ
        hp hq hr T).hom =
      (eqToHom (Functor.congr_obj (edgeFunctor_push g h G p) T) ⊗ₘ
          eqToHom (Functor.congr_obj (edgeFunctor_push g h G q) T)) ≫
        (compositeIsoAt Y' y' G τ φ hp hq hr ((hoCat.map (endChainsPush g h a)).obj T)).hom ≫
          eqToHom (Functor.congr_obj (edgeFunctor_push g h G r) T).symm :=
  conjTensorIso_conj_hom _ _ _ _ τ (push_obj_map_endChainsMap g h φ T) _ _ _ _ _ _
    (Functor.congr_obj (edgeFunctor_push g h G p) T)
    (Functor.congr_obj (edgeFunctor_push g h G q) T)
    (Functor.congr_obj (edgeFunctor_push g h G r) T)

/-- The pulled back unit at the image of a chain is the unit at the image. -/
theorem conjUnitIso_edgeCompIso_inv {a a' : SimplexCategory} {f : ⦋1⦌ ⟶ a'}
    (u : (Functor.const (hoCat (endChainSpace Y' y' a'))).obj (𝟙_ B) ≅ edgeFunctor Y' y' G f)
    (φ : a' ⟶ a) {p : ⦋1⦌ ⟶ a} (hc : f ≫ φ = p) (T : hoCat (endChainSpace Y y a)) :
    (conjUnitIso (hoCat.map (endChainsPush g h a')) (edgeFunctor_push g h G f) u).hom.app
        ((hoCat.map (endChainsMap y φ)).obj T) ≫
      (edgeCompIso Y y _ φ hc T).inv =
    (u.hom.app ((hoCat.map (endChainsMap y' φ)).obj ((hoCat.map (endChainsPush g h a)).obj T)) ≫
        (edgeCompIso Y' y' G φ hc ((hoCat.map (endChainsPush g h a)).obj T)).inv) ≫
      eqToHom (obj_eq_of_eq_comp (edgeFunctor_push g h G p) T).symm :=
  conjUnitIso_hom_app _ _ _ (push_obj_map_endChainsMap g h φ T) _ _
    (obj_eq_of_eq_comp (edgeFunctor_push g h G p) T)

/-- Comparisons of the endomorphisms of `y'` with a monoidal category give, along a map that
carries `y` to `y'` and is an equivalence on homotopy categories of endomorphisms, comparisons
of those of `y`. -/
def EndComparisons.pullback [(hoCat.map (homSpaceMapOfEq g h h)).IsEquivalence]
    (c : EndComparisons Y' y' B) : EndComparisons Y y B where
  realize := hoCat.map (homSpaceMapOfEq g h h) ⋙ c.realize
  isEquivalence := by
    have := c.isEquivalence
    infer_instance
  tensorIso := pullbackTensorIso g h c.realize c.tensorIso
  unitIso := conjUnitIso (hoCat.map (endChainsPush g h ⦋0⦌)) (edgeFunctor_push g h c.realize _)
    c.unitIso
  associator_eq T := by
    have hn := c.associator_eq ((hoCat.map (endChainsPush g h ⦋3⦌)).obj T)
    simp only [compositeIsoAt_pullbackTensorIso_hom, eqToHom_tensorHom_eqToHom]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc]
    rw [associator_hom_eqToHom (Functor.congr_obj (edgeFunctor_push g h c.realize _) T)
        (Functor.congr_obj (edgeFunctor_push g h c.realize _) T)
        (Functor.congr_obj (edgeFunctor_push g h c.realize _) T),
      whiskerLeft_eqToHom_conj (Functor.congr_obj (edgeFunctor_push g h c.realize _) T),
      whiskerRight_eqToHom_conj (Functor.congr_obj (edgeFunctor_push g h c.realize _) T)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    simp only [Functor.comp_obj]
    rw [reassoc_of% hn]
  leftUnitor_eq T := by
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (compositeIsoAt_pullbackTensorIso_hom g h c.realize c.tensorIso _ _ _ _ T).symm)
    exact leftUnitor_conj (obj_eq_of_eq_comp (edgeFunctor_push g h c.realize _) T) _
      (conjUnitIso_edgeCompIso_inv g h c.realize c.unitIso _ _ T)
      (c.leftUnitor_eq ((hoCat.map (endChainsPush g h ⦋1⦌)).obj T))
  rightUnitor_eq T := by
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (compositeIsoAt_pullbackTensorIso_hom g h c.realize c.tensorIso _ _ _ _ T).symm)
    exact rightUnitor_conj (obj_eq_of_eq_comp (edgeFunctor_push g h c.realize _) T) _
      (conjUnitIso_edgeCompIso_inv g h c.realize c.unitIso _ _ T)
      (c.rightUnitor_eq ((hoCat.map (endChainsPush g h ⦋1⦌)).obj T))

end Pullback

end HigherFusion
