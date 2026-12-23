import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationFibre

/-!
# Transport along maps of operations and functors over them

A functor between categories cofibred in groupoids over operations and algebras, over a functor of
operations, gives morphisms of the prestacks of objects over one operation.  They commute with
transport along maps of operations up to a unique isomorphism over the algebras.

## Main definitions

* `LanglandsTheory.Hecke.fibreFunctor`: the morphism on objects over one operation.
* `LanglandsTheory.Hecke.fibreTransportIso`: its comparison with transports.

## Main results

* `LanglandsTheory.Hecke.existsUnique_verticalMap`: images of one object along one map are
  uniquely isomorphic.
-/

universe u v v'

open CategoryTheory DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {B' : Type (u + 1)}
  [Category.{v'} B'] {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {p : C ⥤ B × CommAlgCat.{u} k} {p' : C' ⥤ B' × CommAlgCat.{u} k} (G : C ⥤ C') (J : B ⥤ B')
  (hG : G ⋙ p' = p ⋙ J.prod (𝟭 _))

include hG in
/-- The operation under the image of an object. -/
theorem fst_obj_functor (a : C) : (p'.obj (G.obj a)).1 = J.obj (p.obj a).1 :=
  congrArg Prod.fst (Functor.congr_obj hG a)

include hG in
/-- The algebra under the image of an object. -/
theorem snd_obj_functor (a : C) : (p'.obj (G.obj a)).2 = (p.obj a).2 :=
  congrArg Prod.snd (Functor.congr_obj hG a)

include hG in
/-- The map of operations under the image of a morphism. -/
theorem fst_map_functor {a b : C} (φ : a ⟶ b) : (p'.map (G.map φ)).1 =
    eqToHom (fst_obj_functor G J hG a) ≫ J.map (p.map φ).1 ≫
      eqToHom (fst_obj_functor G J hG b).symm := by
  refine (congrArg Prod.fst (Functor.congr_hom hG φ)).trans ?_
  simp

include hG in
/-- The map of algebras under the image of a morphism. -/
theorem snd_map_functor {a b : C} (φ : a ⟶ b) : (p'.map (G.map φ)).2 =
    eqToHom (snd_obj_functor G J hG a) ≫ (p.map φ).2 ≫
      eqToHom (snd_obj_functor G J hG b).symm := by
  refine (congrArg Prod.snd (Functor.congr_hom hG φ)).trans ?_
  simp

variable (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hlift' : ∀ (a : C') {d : B' × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ)
  (hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g)

/-- The image of an object over an operation. -/
def fibreObj {ρ : B} (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    (p' ⋙ CategoryTheory.Prod.fst _ _).Fiber (J.obj ρ) :=
  ⟨G.obj a.1, (fst_obj_functor G J hG a.1).trans (congrArg J.obj a.2)⟩

/-- **A functor over operations and algebras on the objects over one operation.** -/
def fibreFunctor (ρ : B) :
    (operationFibre p hlift hfac ρ).toBasedCategory ⥤ᵇ
      (operationFibre p' hlift' hfac' (J.obj ρ)).toBasedCategory where
  obj a := fibreObj G J hG a
  map {a b} φ := ⟨G.map φ.1, IsHomLift.of_fac' _ _ _ (fibreObj G J hG a).2
    (fibreObj G J hG b).2 (by
      refine (fst_map_functor G J hG φ.1).trans ?_
      rw [fiber_map_fst p φ]
      simp [eqToHom_map]
      rfl)⟩
  map_id a := Subtype.ext (G.map_id a.1)
  map_comp φ ψ := Subtype.ext (G.map_comp φ.1 ψ.1)
  w := CategoryTheory.Functor.ext (fun a => snd_obj_functor G J hG a.1)
    fun _ _ φ => snd_map_functor G J hG φ.1

include hfac' in
/-- Images of one object along one map of operations and algebras are uniquely isomorphic. -/
theorem existsUnique_verticalMap {x y z : C'} (φ : x ⟶ y) (ψ : x ⟶ z) (e : p'.obj y = p'.obj z)
    (h : p'.map φ ≫ eqToHom e = p'.map ψ) :
    ∃! χ : y ⟶ z, p'.map χ = eqToHom e ∧ φ ≫ χ = ψ :=
  hfac' φ ψ _ h

include hfac' in
/-- Morphisms out of an image that agree over operations and algebras and on the object agree. -/
theorem hom_ext_of_comp {x y z : C'} (φ : x ⟶ y) {χ χ' : y ⟶ z}
    (h : p'.map χ = p'.map χ') (h' : φ ≫ χ = φ ≫ χ') : χ = χ' :=
  (hfac' φ (φ ≫ χ') (p'.map χ') (p'.map_comp _ _).symm).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

variable {ρ σ : B} (f : ρ ⟶ σ)

/-- The image of the image lies over the same operation and algebra as the image of the image. -/
theorem obj_fibreTransport (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    p'.obj (fibreObj G J hG (transportObj p hlift f a)).1 =
      p'.obj (transportObj p' hlift' (J.map f) (fibreObj G J hG a)).1 :=
  Prod.ext ((fibreObj G J hG (transportObj p hlift f a)).2.trans
      (transportObj p' hlift' (J.map f) (fibreObj G J hG a)).2.symm)
    (((snd_obj_functor G J hG _).trans (transportObj_snd p hlift f a).symm).trans
      ((snd_obj_functor G J hG a.1).symm.trans
        (transportObj_snd p' hlift' (J.map f) (fibreObj G J hG a))))

/-- Two transports of a morphism along equalities of its ends agree. -/
theorem eqToHom_conj_eq {D : Type*} [Category D] {a b a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : D} (m : a ⟶ b)
    (e₁ : a₁ = a) (e₂ : b = b₁) (e₃ : a₂ = a₁) (e₄ : b₁ = b₂) (e₅ : b₂ = b₃) (e₆ : a₂ = a₃)
    (e₇ : a₃ = a₄) (e₈ : a₄ = a) (e₉ : b = b₄) (e₁₀ : b₄ = b₃) :
    (eqToHom e₃ ≫ (eqToHom e₁ ≫ m ≫ eqToHom e₂) ≫ eqToHom e₄) ≫ eqToHom e₅ =
      eqToHom e₆ ≫ eqToHom e₇ ≫ (eqToHom e₈ ≫ m ≫ eqToHom e₉) ≫ eqToHom e₁₀ := by
  subst_vars
  simp

/-- Components of an identification in a product. -/
theorem eqToHom_fst_snd {D E : Type*} [Category D] [Category E] {x y : D × E} (e : x = y) :
    (eqToHom e : x ⟶ y).1 = eqToHom (congrArg Prod.fst e) ∧
      (eqToHom e : x ⟶ y).2 = eqToHom (congrArg Prod.snd e) := by
  subst e
  exact ⟨rfl, rfl⟩

/-- The maps to the two images agree over operations and algebras. -/
theorem map_transport_fibreObj (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    p'.map (G.map (transportHom p hlift f a)) ≫ eqToHom (obj_fibreTransport G J hG hlift hlift' f a) =
      p'.map (transportHom p' hlift' (J.map f) (fibreObj G J hG a)) := by
  refine Prod.ext ?_ ?_
  · refine (congrArg₂ (· ≫ ·) (fst_map_functor G J hG _) (eqToHom_fst_snd _).1).trans
      (Eq.trans ?_ (congrArg Prod.fst (map_transportHom p' hlift' (J.map f) (fibreObj G J hG a))).symm)
    rw [map_transportHom]
    simp [eqToHom_map]
    rfl
  · refine (congrArg₂ (· ≫ ·) (snd_map_functor G J hG _) (eqToHom_fst_snd _).2).trans
      (Eq.trans ?_ (congrArg Prod.snd (map_transportHom p' hlift' (J.map f) (fibreObj G J hG a))).symm)
    rw [map_transportHom]
    simp
    rfl

/-- The comparison of the image of a transport with the transport of the image, on one object. -/
def fibreTransportApp (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    fibreObj G J hG (transportObj p hlift f a) ≅
      transportObj p' hlift' (J.map f) (fibreObj G J hG a) :=
  have e := obj_fibreTransport G J hG hlift hlift' f a
  have h := map_transport_fibreObj G J hG hlift hlift' f a
  have h' : p'.map (transportHom p' hlift' (J.map f) (fibreObj G J hG a)) ≫ eqToHom e.symm =
      p'.map (G.map (transportHom p hlift f a)) := by
    refine (congrArg (· ≫ eqToHom e.symm) h.symm).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) ((eqToHom_trans e e.symm).trans (eqToHom_refl _ _))).trans
      (Category.comp_id _)
  let u := existsUnique_verticalMap hfac' _ _ e h
  let u' := existsUnique_verticalMap hfac' _ _ e.symm h'
  { hom := ⟨u.choose, IsHomLift.of_fac' _ _ _ (fibreObj G J hG _).2
      (transportObj p' hlift' (J.map f) _).2 (((congrArg Prod.fst u.choose_spec.1.1).trans (eqToHom_fst_snd _).1).trans (by
        simp))⟩
    inv := ⟨u'.choose, IsHomLift.of_fac' _ _ _ (transportObj p' hlift' (J.map f) _).2
      (fibreObj G J hG _).2 (((congrArg Prod.fst u'.choose_spec.1.1).trans (eqToHom_fst_snd _).1).trans (by
        simp))⟩
    hom_inv_id := Subtype.ext (hom_ext_of_comp hfac' (G.map (transportHom p hlift f a))
      (by
        change p'.map (u.choose ≫ u'.choose) = p'.map (𝟙 _)
        rw [p'.map_comp, u.choose_spec.1.1, u'.choose_spec.1.1, eqToHom_trans, eqToHom_refl]
        exact (p'.map_id _).symm)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u'.choose) u.choose_spec.1.2).trans
        (u'.choose_spec.1.2.trans (Category.comp_id _).symm))))
    inv_hom_id := Subtype.ext (hom_ext_of_comp hfac'
      (transportHom p' hlift' (J.map f) (fibreObj G J hG a))
      (by
        change p'.map (u'.choose ≫ u.choose) = p'.map (𝟙 _)
        rw [p'.map_comp, u.choose_spec.1.1, u'.choose_spec.1.1, eqToHom_trans, eqToHom_refl]
        exact (p'.map_id _).symm)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u.choose) u'.choose_spec.1.2).trans
        (u.choose_spec.1.2.trans (Category.comp_id _).symm)))) }

/-- The comparison lies over the identity of the algebras, and under the object. -/
theorem fibreTransportApp_spec (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    p'.map (fibreTransportApp G J hG hlift hlift' hfac' f a).hom.1 =
        eqToHom (obj_fibreTransport G J hG hlift hlift' f a) ∧
      G.map (transportHom p hlift f a) ≫ (fibreTransportApp G J hG hlift hlift' hfac' f a).hom.1 =
        transportHom p' hlift' (J.map f) (fibreObj G J hG a) :=
  (existsUnique_verticalMap hfac' _ _ _
    (map_transport_fibreObj G J hG hlift hlift' f a)).choose_spec.1

/-- **Functors over operations and algebras commute with transports**, over the algebras. -/
def fibreTransportIso :
    ((operationTransport p hlift hfac f).comp
        (fibreFunctor G J hG hlift hfac hlift' hfac' σ)).toFunctor ≅
      ((fibreFunctor G J hG hlift hfac hlift' hfac' ρ).comp
        (operationTransport p' hlift' hfac' (J.map f))).toFunctor :=
  NatIso.ofComponents (fun a => fibreTransportApp G J hG hlift hlift' hfac' f a) fun {a b} φ => by
    let T := operationTransport p hlift hfac f
    let F := fun ρ => fibreFunctor G J hG hlift hfac hlift' hfac' ρ
    let T' := operationTransport p' hlift' hfac' (J.map f)
    change (F σ).map (T.map φ) ≫ (fibreTransportApp G J hG hlift hlift' hfac' f b).hom =
      (fibreTransportApp G J hG hlift hlift' hfac' f a).hom ≫ T'.map ((F ρ).map φ)
    have nT := (existsUnique_transportMap p hlift hfac f φ).choose_spec.1
    have nT' := (existsUnique_transportMap p' hlift' hfac' (J.map f)
      ((F ρ).map φ)).choose_spec.1
    have sa := fibreTransportApp_spec G J hG hlift hlift' hfac' f a
    have sb := fibreTransportApp_spec G J hG hlift hlift' hfac' f b
    refine Subtype.ext (hom_ext_of_comp hfac' (G.map (transportHom p hlift f a))
      (Prod.ext ?_ ?_) ?_)
    · exact (fiber_map_fst p' ((F σ).map (T.map φ) ≫ _)).trans
        (fiber_map_fst p' (_ ≫ T'.map ((F ρ).map φ))).symm
    · change (p'.map (G.map (T.map φ).1 ≫ _)).2 = (p'.map (_ ≫ (T'.map ((F ρ).map φ)).1)).2
      refine (congrArg Prod.snd (p'.map_comp _ _)).trans (Eq.trans ?_
        (congrArg Prod.snd (p'.map_comp _ _)).symm)
      refine ((congrArg (fun m => (p'.map (G.map (T.map φ).1)).2 ≫ m)
        (congrArg Prod.snd sb.1))).trans (Eq.trans ?_
          (congrArg (fun m => m ≫ (p'.map (T'.map ((F ρ).map φ)).1).2)
            (congrArg Prod.snd sa.1)).symm)
      refine (congrArg₂ (· ≫ ·) ((snd_map_functor G J hG (T.map φ).1).trans
        (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) (congrArg Prod.snd nT.1)))
          (eqToHom_fst_snd _).2).trans ?_
      refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (eqToHom_fst_snd _).2
        (congrArg Prod.snd nT'.1)).symm
      change _ = eqToHom _ ≫ eqToHom _ ≫ (p'.map (G.map φ.1)).2 ≫ eqToHom _
      rw [snd_map_functor G J hG φ.1]
      exact eqToHom_conj_eq (p.map φ.1).2 _ _ _ _ _ _ _ _ _ _
    · change G.map _ ≫ G.map (T.map φ).1 ≫ _ = G.map _ ≫ _ ≫ (T'.map ((F ρ).map φ)).1
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((G.map_comp _ _).symm.trans
        ((congrArg G.map nT.2).trans (G.map_comp _ _)))).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (G.map φ.1 ≫ ·) sb.2).trans ?_)
      refine nT'.2.symm.trans ?_
      exact (congrArg (· ≫ _) sa.2.symm).trans (Category.assoc _ _ _)

/-- The comparison with transports lies over the identities of the algebras. -/
theorem map_fibreTransportIso_hom (a : (operationFibre p hlift hfac ρ).obj) :
    (operationFibre p' hlift' hfac' (J.obj σ)).p.map
        ((fibreTransportIso G J hG hlift hfac hlift' hfac' f).hom.app a) =
      eqToHom ((BasedFunctor.w_obj ((operationTransport p hlift hfac f).comp
          (fibreFunctor G J hG hlift hfac hlift' hfac' σ)) a).trans
        (BasedFunctor.w_obj ((fibreFunctor G J hG hlift hfac hlift' hfac' ρ).comp
          (operationTransport p' hlift' hfac' (J.map f))) a).symm) :=
  (congrArg Prod.snd (fibreTransportApp_spec G J hG hlift hlift' hfac' f a).1).trans
    (eqToHom_fst_snd _).2

end LanglandsTheory.Hecke

end
