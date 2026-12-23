/-
Maps between shifts that are one apart.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.ShiftClass

/-!
# Maps between shifts that are one apart

A map `f : Y ⟶ Y'` gives `Y⟦a⟧ ⟶ Y'⟦a - 1⟧⟦1⟧`.  The operations that take one split tower to the
next keep maps of this form: a functor that commutes with shifts, a shift, and a natural map that
commutes with shifts, evaluated at one object.

## Main definitions

* `FloerLinks.shiftEdge`

## Main results

* `FloerLinks.map_shiftEdge`, `FloerLinks.shift_shiftEdge`
* `FloerLinks.mapped_eq_shiftEdge`, `FloerLinks.shifted_eq_shiftEdge`,
  `FloerLinks.crossed_eq_shiftEdge`
-/

universe v v' u u'

open CategoryTheory Category

noncomputable section

namespace FloerLinks

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] {D' : Type u'} [Category.{v'} D']
  [HasShift D' ℤ]

/-- A map of two objects as one from a shift of the first to the shift by one less of the second,
shifted by one. -/
def shiftEdge {Y Y' : D} (f : Y ⟶ Y') (a a' : ℤ) (h : a' + 1 = a) : Y⟦a⟧ ⟶ (Y'⟦a'⟧)⟦(1 : ℤ)⟧ :=
  f⟦a⟧' ≫ (shiftFunctorAdd' D a' 1 a h).hom.app Y'

/-- Isomorphic ends give conjugate maps. -/
theorem shiftEdge_conj {Y Y' Z Z' : D} (φ : Y ≅ Z) (φ' : Y' ≅ Z') (g : Z ⟶ Z') (a a' : ℤ)
    (h : a' + 1 = a) :
    shiftEdge (φ.hom ≫ g ≫ φ'.inv) a a' h =
      φ.hom⟦a⟧' ≫ shiftEdge g a a' h ≫ (φ'.inv⟦a'⟧' )⟦(1 : ℤ)⟧' := by
  have hn := (shiftFunctorAdd' D a' 1 a h).hom.naturality φ'.inv
  simp only [Functor.comp_map] at hn
  simp only [shiftEdge, Functor.map_comp, assoc, hn]

variable (F : D ⥤ D') [F.CommShift ℤ]

/-- **A functor that commutes with shifts takes such a map to one.** -/
theorem map_shiftEdge {Y Y' : D} (f : Y ⟶ Y') (a a' : ℤ) (h : a' + 1 = a) :
    F.map (shiftEdge f a a' h) ≫ (F.commShiftIso (1 : ℤ)).hom.app (Y'⟦a'⟧) =
      (F.commShiftIso a).hom.app Y ≫ shiftEdge (F.map f) a a' h ≫
        ((F.commShiftIso a').inv.app Y')⟦(1 : ℤ)⟧' := by
  have hc : (F.commShiftIso a).hom.app Y' =
      F.map ((shiftFunctorAdd' D a' 1 a h).hom.app Y') ≫
        (F.commShiftIso (1 : ℤ)).hom.app (Y'⟦a'⟧) ≫
          ((F.commShiftIso a').hom.app Y')⟦(1 : ℤ)⟧' ≫
            (shiftFunctorAdd' D' a' 1 a h).inv.app (F.obj Y') := by
    simp [F.commShiftIso_add' h]
  have hn := (F.commShiftIso a).hom.naturality f
  simp only [Functor.comp_map] at hn
  have key : F.map ((shiftFunctorAdd' D a' 1 a h).hom.app Y') ≫
      (F.commShiftIso (1 : ℤ)).hom.app (Y'⟦a'⟧) =
      (F.commShiftIso a).hom.app Y' ≫ (shiftFunctorAdd' D' a' 1 a h).hom.app (F.obj Y') ≫
        ((F.commShiftIso a').inv.app Y')⟦(1 : ℤ)⟧' := by
    rw [hc]
    simp only [assoc, Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp (shiftFunctor D' (1 : ℤ)), Iso.hom_inv_id_app]
    simp
  simp only [shiftEdge, F.map_comp, assoc, key, reassoc_of% hn]

/-- Maps between shifts of a shift are maps between shifts. -/
theorem shiftEdge_shift {Y Y' : D} (g : Y ⟶ Y') (n a a' b b' : ℤ) (h : a' + 1 = a)
    (hb : n + a = b) (hb' : n + a' = b') :
    shiftEdge (g⟦n⟧' ) a a' h =
      (shiftFunctorAdd' D n a b hb).inv.app Y ≫
        shiftEdge g b b' (by omega) ≫
          ((shiftFunctorAdd' D n a' b' hb').hom.app Y')⟦(1 : ℤ)⟧' := by
  have hn := (shiftFunctorAdd' D n a b hb).inv.naturality g
  simp only [Functor.comp_map] at hn
  have hA := shiftFunctorAdd'_assoc_hom_app n a' 1 b' a b hb' h (by omega) Y'
  simp only [shiftEdge, assoc]
  rw [← reassoc_of% hn, hA, Iso.inv_hom_id_app_assoc]

/-- **A shift takes such a map to one**, through the commutation of shifts. -/
theorem shift_shiftEdge {Y Y' : D} (g : Y ⟶ Y') (n a a' b b' : ℤ) (h : a' + 1 = a)
    (hb : a + n = b) (hb' : a' + n = b') :
    (shiftEdge g a a' h)⟦n⟧' ≫ (shiftFunctorComm D (1 : ℤ) n).hom.app (Y'⟦a'⟧) =
      (shiftFunctorAdd' D a n b hb).inv.app Y ≫ shiftEdge g b b' (by omega) ≫
        ((shiftFunctorAdd' D a' n b' hb').hom.app Y')⟦(1 : ℤ)⟧' := by
  have hn := (shiftFunctorComm D a n).hom.naturality g
  simp only [Functor.comp_map] at hn
  have hc := shiftFunctorComm_hom_app_of_add a' 1 a n h Y'
  have h₁ : ∀ (c : ℤ) (e : a + n = c) (X : D), (shiftFunctorComm D a n).hom.app X =
      (shiftFunctorAdd' D a n c e).inv.app X ≫
        (shiftFunctorAdd' D n a c (by omega)).hom.app X := fun c e X => by
    rw [shiftFunctorComm_eq D a n c e]
    rfl
  have h₂ : ((shiftFunctorComm D a' n).inv.app Y') =
      (shiftFunctorAdd' D n a' b' (by omega)).inv.app Y' ≫
        (shiftFunctorAdd' D a' n b' hb').hom.app Y' := by
    rw [shiftFunctorComm_eq D a' n b' hb']
    rfl
  have key : ((shiftFunctorAdd' D a' 1 a h).hom.app Y')⟦n⟧' ≫
      (shiftFunctorComm D (1 : ℤ) n).hom.app (Y'⟦a'⟧) =
      (shiftFunctorComm D a n).hom.app Y' ≫ (shiftFunctorAdd' D a' 1 a h).hom.app (Y'⟦n⟧) ≫
        ((shiftFunctorComm D a' n).inv.app Y')⟦(1 : ℤ)⟧' := by
    rw [hc]
    simp only [assoc, Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp (shiftFunctor D (1 : ℤ)), Iso.hom_inv_id_app]
    simp
  rw [show (shiftEdge g a a' h)⟦n⟧' = g⟦a⟧' ⟦n⟧' ≫ ((shiftFunctorAdd' D a' 1 a h).hom.app Y')⟦n⟧'
    from Functor.map_comp _ _ _, assoc, key, reassoc_of% hn, h₁ b hb Y, assoc,
    show g⟦n⟧' ⟦a⟧' ≫ (shiftFunctorAdd' D a' 1 a h).hom.app (Y'⟦n⟧) ≫ _ =
      shiftEdge (g⟦n⟧' ) a a' h ≫ _ from (assoc _ _ _).symm,
    shiftEdge_shift g n a a' b b' h (by omega) (by omega), h₂]
  simp only [assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp]

section Operations

variable [Preadditive D] [Preadditive D']

/-- The piece over the image of an object under a functor. -/
abbrev mappedPiece {P Y : D} {M Z : D'} {a : ℤ} (γ : F.obj P ≅ M) (π : P ≅ Y⟦a⟧)
    (φ : F.obj Y ≅ Z) : M ≅ Z⟦a⟧ :=
  γ.symm ≪≫ F.mapIso π ≪≫ (F.commShiftIso a).app Y ≪≫ (shiftFunctor D' a).mapIso φ

/-- **The image of a component.** -/
theorem mapped_eq_shiftEdge [F.Additive] {Y Y' P P' : D} {Z Z' M M' : D'} {f : Y ⟶ Y'}
    {a a' : ℤ} {h : a' + 1 = a} {π : P ≅ Y⟦a⟧} {π' : P' ≅ Y'⟦a'⟧} (φ : F.obj Y ≅ Z)
    (φ' : F.obj Y' ≅ Z') (γ : F.obj P ≅ M) (γ' : F.obj P' ≅ M') {C : P ⟶ P'⟦(1 : ℤ)⟧}
    {E : M ⟶ M'⟦(1 : ℤ)⟧} {r : ℤ}
    (hC : C = r • (π.hom ≫ shiftEdge f a a' h ≫ π'.inv⟦(1 : ℤ)⟧' ))
    (hE : γ.hom ≫ E = F.map C ≫ (F.commShiftIso (1 : ℤ)).hom.app P' ≫ γ'.hom⟦(1 : ℤ)⟧' ) :
    E = r • ((mappedPiece F γ π φ).hom ≫ shiftEdge (φ.inv ≫ F.map f ≫ φ'.hom) a a' h ≫
      (mappedPiece F γ' π' φ').inv⟦(1 : ℤ)⟧' ) := by
  have hn := (F.commShiftIso (1 : ℤ)).hom.naturality π'.inv
  simp only [Functor.comp_map] at hn
  have he := shiftEdge_conj φ.symm φ'.symm (F.map f) a a' h
  simp only [Iso.symm_hom, Iso.symm_inv] at he
  rw [← cancel_epi γ.hom, hE, hC, F.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  congr 1
  simp only [F.map_comp, assoc, reassoc_of% hn, reassoc_of% (map_shiftEdge F f a a' h), he,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Functor.map_comp, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc (shiftFunctor D' a) φ.hom, φ.hom_inv_id,
    CategoryTheory.Functor.map_id, id_comp,
    ← Functor.map_comp_assoc (shiftFunctor D' (1 : ℤ)) ((shiftFunctor D' a').map φ'.hom),
    ← Functor.map_comp (shiftFunctor D' a'), φ'.hom_inv_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, id_comp]

/-- The piece over a shift of an object. -/
abbrev shiftedPiece {M P Y : D} (n : ℤ) {a b : ℤ} (i : M ≅ P⟦n⟧) (π : P ≅ Y⟦a⟧) (hb : a + n = b) :
    M ≅ Y⟦b⟧ :=
  i ≪≫ (shiftFunctor D n).mapIso π ≪≫ ((shiftFunctorAdd' D a n b hb).app Y).symm

/-- **The shift of a component.** -/
theorem shifted_eq_shiftEdge [∀ n : ℤ, (shiftFunctor D n).Additive] {Y Y' P P' M M' : D} {f : Y ⟶ Y'} {a a' : ℤ} {h : a' + 1 = a}
    {π : P ≅ Y⟦a⟧} {π' : P' ≅ Y'⟦a'⟧} (n : ℤ) (i : M ≅ P⟦n⟧) (i' : M' ≅ P'⟦n⟧)
    {b b' : ℤ} (hb : a + n = b) (hb' : a' + n = b') {C : P ⟶ P'⟦(1 : ℤ)⟧}
    {E : M ⟶ M'⟦(1 : ℤ)⟧} {r s : ℤ}
    (hC : C = r • (π.hom ≫ shiftEdge f a a' h ≫ π'.inv⟦(1 : ℤ)⟧' ))
    (hE : E = s • (i.hom ≫ C⟦n⟧' ≫ (shiftFunctorComm D (1 : ℤ) n).hom.app P' ≫
      i'.inv⟦(1 : ℤ)⟧' )) :
    E = (s * r) • ((shiftedPiece n i π hb).hom ≫ shiftEdge f b b' (by omega) ≫
      (shiftedPiece n i' π' hb').inv⟦(1 : ℤ)⟧' ) := by
  have hn := (shiftFunctorComm D (1 : ℤ) n).hom.naturality π'.inv
  simp only [Functor.comp_map] at hn
  rw [hE, hC, (shiftFunctor D n).map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    smul_smul]
  congr 1
  simp only [Functor.map_comp, assoc, reassoc_of% hn,
    reassoc_of% (shift_shiftEdge f n a a' b b' h hb hb'), Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv]

omit [Preadditive D] in
/-- **The value of a natural map that commutes with shifts, read as a component.** -/
theorem crossed_eq_shiftEdge {C₀ : Type*} [Category* C₀] [HasShift C₀ ℤ] {F₀ F₁ : C₀ ⥤ D}
    [F₀.CommShift ℤ] [F₁.CommShift ℤ] (θ : F₀ ⟶ F₁) [NatTrans.CommShift θ ℤ] {P Y : C₀} {a b : ℤ}
    (π : P ≅ Y⟦a⟧) {M₀ M₁ M Z₀ Z₁ : D} (γ₀ : F₀.obj P ≅ M₀) (γ₁ : F₁.obj P ≅ M₁)
    (φ₀ : F₀.obj Y ≅ Z₀) (φ₁ : F₁.obj Y ≅ Z₁) {q : M₀ ⟶ M₁}
    (hq : γ₀.hom ≫ q = θ.app P ≫ γ₁.hom) (i : M ≅ M₁⟦(-1 : ℤ)⟧) (hb : a + -1 = b)
    {E : M₀ ⟶ M⟦(1 : ℤ)⟧}
    (hE : E = q ≫ (shiftFunctorCompIsoId D (-1 : ℤ) 1 (by omega)).inv.app M₁ ≫
      i.inv⟦(1 : ℤ)⟧' ) :
    E = (mappedPiece F₀ γ₀ π φ₀).hom ≫ shiftEdge (φ₀.inv ≫ θ.app Y ≫ φ₁.hom) a b (by omega) ≫
      (shiftedPiece (-1) i (mappedPiece F₁ γ₁ π φ₁) hb).inv⟦(1 : ℤ)⟧' := by
  have hθ := θ.naturality π.hom
  have hs := NatTrans.shift_app_comm θ a Y
  have hk : ∀ X : D, (shiftFunctorCompIsoId D (-1 : ℤ) 1 (by omega)).inv.app (X⟦a⟧) =
      (shiftFunctorAdd' D b 1 a (by omega)).hom.app X ≫
        ((shiftFunctorAdd' D a (-1) b hb).hom.app X)⟦(1 : ℤ)⟧' := fun X => by
    rw [shiftFunctorAdd'_assoc_hom_app a (-1) 1 b 0 a hb (by omega) (by omega) X,
      shiftFunctorAdd'_add_zero_hom_app]
    rfl
  have he := shiftEdge_conj φ₀.symm φ₁.symm (θ.app Y) a b (by omega)
  simp only [Iso.symm_hom, Iso.symm_inv] at he
  have hm : q = γ₀.inv ≫ F₀.map π.hom ≫ (F₀.commShiftIso a).hom.app Y ≫ (θ.app Y)⟦a⟧' ≫
      (F₁.commShiftIso a).inv.app Y ≫ F₁.map π.inv ≫ γ₁.hom := by
    rw [← cancel_epi γ₀.hom, hq, Iso.hom_inv_id_assoc, reassoc_of% hs, Iso.hom_inv_id_app_assoc,
      reassoc_of% hθ, ← F₁.map_comp_assoc, π.hom_inv_id, F₁.map_id, id_comp]
  let t : (F₁.obj Y)⟦a⟧ ⟶ M₁ := (F₁.commShiftIso a).inv.app Y ≫ F₁.map π.inv ≫ γ₁.hom
  have ht := (shiftFunctorCompIsoId D (-1 : ℤ) 1 (by omega)).inv.naturality t
  simp only [Functor.comp_map, Functor.id_map, t, assoc] at ht
  have hnb := (shiftFunctorAdd' D a (-1) b hb).hom.naturality φ₁.inv
  simp only [Functor.comp_map] at hnb
  have hnb' := congrArg (shiftFunctor D (1 : ℤ)).map hnb
  simp only [Functor.map_comp] at hnb'
  rw [hE, hm, he]
  simp only [assoc, reassoc_of% ht, hk, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Functor.map_comp,
    shiftEdge]
  rw [← Functor.map_comp_assoc (shiftFunctor D a) φ₀.hom, φ₀.hom_inv_id,
    CategoryTheory.Functor.map_id, id_comp]
  have hnφ := (shiftFunctorAdd' D b 1 a (by omega : b + 1 = a)).hom.naturality φ₁.hom
  simp only [Functor.comp_map] at hnφ
  rw [← reassoc_of% hnb', ← Functor.map_comp_assoc (shiftFunctor D (1 : ℤ))
    ((shiftFunctor D b).map φ₁.hom), ← Functor.map_comp (shiftFunctor D b), φ₁.hom_inv_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_comp]

end Operations

end FloerLinks

end
