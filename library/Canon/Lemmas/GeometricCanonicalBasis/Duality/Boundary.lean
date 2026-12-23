import Canon.Lemmas.GeometricCanonicalBasis.Duality.ShiftedAction
import Canon.Lemmas.GeometricCanonicalBasis.Generation.ShiftInvertible
import Canon.Lemmas.GeometricCanonicalBasis.Mates

/-!
# The boundary of a section

Let `r : X ⟶ S` be a morphism with a section `i`, and `t : V ⟶ S` its restriction to the complement
of the section. Suppose that every complex on `S` is the direct image of its inverse image on `X`.
Then the cone of the unit `N ⟶ t_* t^* N` is the shift of `i^! r^* N`. So if `t_* t^* N` is the
direct sum of `N` and `N⟦-1⟧`, then `i^! r^* N` is `N⟦-2⟧`. If the decomposition comes from a
natural morphism `κ : K ⟶ K⟦1⟧` of complexes on `V`, then this isomorphism is natural in `N`. We
prove this in the language of adjoint functors between triangulated categories.

## Main definitions

* `unitShift`: the morphism `N ⟶ t_* t^* N⟦1⟧` that is given by `κ`.
* `unitSumLocus`: the objects `N` for which it describes a complement of the unit.

## Main results

* `unitSumLocus_map`: direct images belong to `unitSumLocus`.
* `exists_boundary`: the cone of the unit is natural.
* `isIso_unitShift_comp`: the composition of `unitShift` with the boundary.
-/

open CategoryTheory Category Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

section Locus

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  (κ : 𝟭 D ⟶ shiftFunctor D (1 : ℤ)) {R R' : D ⥤ C} [R.CommShift ℤ] [R'.CommShift ℤ] {M M' : D}

/-- A natural morphism of degree one stays natural after a functor is applied. -/
theorem shiftedHom_map_comp_map (f : M ⟶ M') :
    ShiftedHom.map (κ.app M : ShiftedHom M M (1 : ℤ)) R ≫ (R.map f)⟦(1 : ℤ)⟧' =
      R.map f ≫ ShiftedHom.map (κ.app M' : ShiftedHom M' M' (1 : ℤ)) R := by
  have h₁ := (R.commShiftIso (1 : ℤ)).hom.naturality f
  have h₂ := R.congr_map (κ.naturality f)
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at h₁ h₂
  rw [ShiftedHom.map, ShiftedHom.map, assoc, ← h₁, reassoc_of% h₂]

variable {L L' : C ⥤ D} (adj : L ⊣ R) (adj' : L' ⊣ R')

/-- The composition of the unit with a natural morphism of degree one. -/
@[simps]
def unitShift : 𝟭 C ⟶ (L ⋙ R) ⋙ shiftFunctor C (1 : ℤ) where
  app N := adj.unit.app N ≫ ShiftedHom.map (κ.app (L.obj N) : ShiftedHom _ _ (1 : ℤ)) R
  naturality N N' f := by
    have h := adj.unit.naturality f
    simp only [Functor.comp_map, Functor.id_map] at h ⊢
    rw [reassoc_of% h, assoc, shiftedHom_map_comp_map]

variable [Preadditive C] [HasBinaryBiproducts C]

/-- The decomposition of `R M` by a morphism `η : N ⟶ R M` and a natural morphism of degree one does
not change if `R` and `M` are replaced by isomorphic ones. -/
theorem isDirectSum_shiftedHom_iff (σ : R ⟶ R') [IsIso σ] [NatTrans.CommShift σ ℤ] (φ : M ⟶ M')
    [IsIso φ] {N : C} {η : N ⟶ R.obj M} {η' : N ⟶ R'.obj M'} (h : η ≫ σ.app M ≫ R'.map φ = η') :
    IsDirectSum (η⟦(1 : ℤ)⟧' ) (η ≫ ShiftedHom.map (κ.app M : ShiftedHom M M (1 : ℤ)) R) ↔
      IsDirectSum (η'⟦(1 : ℤ)⟧' )
        (η' ≫ ShiftedHom.map (κ.app M' : ShiftedHom M' M' (1 : ℤ)) R') := by
  have h₁ := shiftedHom_map_comp_app σ (κ.app M : ShiftedHom M M (1 : ℤ))
  have h₂ := shiftedHom_map_comp_map κ (R := R') φ
  rw [← isDirectSum_iff_comp _ _ ((σ.app M ≫ R'.map φ)⟦(1 : ℤ)⟧' ), ← Functor.map_comp, h,
    Functor.map_comp, assoc, reassoc_of% h₁, h₂, ← h, assoc, assoc]

/-- The objects `N` for which `R (L N)` is the direct sum of `N` and `N⟦-1⟧`, where the second
summand is given by a natural morphism of degree one. -/
def unitSumLocus : ObjectProperty C :=
  fun N ↦ IsDirectSum ((adj.unit.app N)⟦(1 : ℤ)⟧' ) ((unitShift κ adj).app N)

/-- The property does not depend on the choice of the adjoint functors. -/
theorem unitSumLocus_congr (σ : R ≅ R') [NatTrans.CommShift σ.hom ℤ] :
    unitSumLocus κ adj = unitSumLocus κ adj' := by
  ext N
  let e : L' ≅ L := (conjugateIsoEquiv adj adj').symm σ
  have h : adj.unit.app N ≫ σ.hom.app (L.obj N) = adj'.unit.app N ≫ R'.map (e.hom.app N) :=
    unit_conjugateEquiv_symm adj adj' σ.hom N
  refine isDirectSum_shiftedHom_iff κ σ.hom (e.inv.app N) ?_
  rw [← assoc, h, assoc, ← R'.map_comp]
  exact (congrArg (_ ≫ R'.map ·) (e.hom_inv_id_app N)).trans
    ((congrArg (_ ≫ ·) (R'.map_id _)).trans (comp_id _))

variable {C' D' : Type*} [Category* C'] [Category* D'] [HasShift C' ℤ] [HasShift D' ℤ]
  [Preadditive C'] [HasBinaryBiproducts C'] {L' : C' ⥤ D'} {R' : D' ⥤ C'} (adj' : L' ⊣ R')
  [R'.CommShift ℤ] (κ' : 𝟭 D' ⟶ shiftFunctor D' (1 : ℤ)) {G : C' ⥤ C} {H : D' ⥤ D} [G.Additive]
  [G.CommShift ℤ] [H.CommShift ℤ]

/-- The property in a square of adjunctions. -/
theorem unitSumLocus_map (σ : R' ⋙ G ⟶ H ⋙ R) [IsIso σ] [NatTrans.CommShift σ ℤ]
    (hκ : ∀ M, ShiftedHom.map (κ'.app M : ShiftedHom M M (1 : ℤ)) H = κ.app (H.obj M)) {N : C'}
    [IsIso ((mate adj' adj σ).app N)] (h : unitSumLocus κ' adj' N) :
    unitSumLocus κ adj (G.obj N) := by
  let u : N ⟶ R'.obj (L'.obj N) := adj'.unit.app N
  let v : ShiftedHom (L'.obj N) (L'.obj N) (1 : ℤ) := κ'.app (L'.obj N)
  have : IsDirectSum (u⟦(1 : ℤ)⟧' ) (u ≫ v.map R') := h
  have h₁ := isDirectSum_map (u⟦(1 : ℤ)⟧' ) (u ≫ v.map R') G
  rw [← isDirectSum_iff_comp _ _ ((G.commShiftIso (1 : ℤ)).hom.app (R'.obj (L'.obj N)))] at h₁
  have h₂ : (G.map (u⟦(1 : ℤ)⟧' )) ≫ (G.commShiftIso (1 : ℤ)).hom.app _ =
      (G.commShiftIso (1 : ℤ)).hom.app _ ≫ (G.map u)⟦(1 : ℤ)⟧' :=
    (G.commShiftIso (1 : ℤ)).hom.naturality u
  have h₃ : G.map (u ≫ v.map R') ≫ (G.commShiftIso (1 : ℤ)).hom.app _ =
      G.map u ≫ v.map (R' ⋙ G) := by
    rw [ShiftedHom.comp_map, G.map_comp, assoc]
    rfl
  have h₄ := isDirectSum_comp ((G.commShiftIso (1 : ℤ)).inv.app N) (𝟙 _) h₁
  rw [h₂, h₃, id_comp, Iso.inv_hom_id_app_assoc, isDirectSum_shiftedHom_iff κ' σ (𝟙 (L'.obj N))
    (η' := G.map u ≫ σ.app (L'.obj N)) (by simp), ShiftedHom.comp_map, hκ] at h₄
  refine (isDirectSum_shiftedHom_iff κ (𝟙 R) ((mate adj' adj σ).app N) ?_).2 h₄
  rw [NatTrans.id_app, id_comp, unit_app_comp_map_mate_app]

end Locus

section Triangle

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- If the first two morphisms of distinguished triangles are natural and there are no morphisms
from the shift of the first object to the third one, then the third morphisms are natural as
well. -/
theorem exists_natTrans_of_distinguished {F H G : C ⥤ D} (α : F ⟶ H) (β : H ⟶ G)
    (hT : ∀ M, ∃ δ, Triangle.mk (α.app M) (β.app M) δ ∈ distTriang D)
    (h0 : ∀ M M' (f : (F.obj M)⟦(1 : ℤ)⟧ ⟶ G.obj M'), f = 0) :
    ∃ δ : G ⟶ F ⋙ shiftFunctor D (1 : ℤ),
      ∀ M, Triangle.mk (α.app M) (β.app M) (δ.app M) ∈ distTriang D := by
  choose δ hδ using hT
  refine ⟨{ app := δ, naturality := fun M M' f ↦ ?_ }, hδ⟩
  obtain ⟨c, hc₁, hc₂⟩ : ∃ c : G.obj M ⟶ G.obj M', β.app M ≫ c = H.map f ≫ β.app M' ∧
      δ M ≫ (F.map f)⟦(1 : ℤ)⟧' = c ≫ δ M' :=
    complete_distinguished_triangle_morphism _ _ (hδ M) (hδ M') (F.map f) (H.map f)
      (α.naturality f).symm
  obtain ⟨e, he⟩ : ∃ e : (F.obj M)⟦(1 : ℤ)⟧ ⟶ G.obj M', c - G.map f = δ M ≫ e :=
    Triangle.yoneda_exact₃ _ (hδ M) _ (by
      change β.app M ≫ (c - G.map f) = 0
      rw [Preadditive.comp_sub, hc₁, β.naturality, sub_self])
  rw [h0 _ _ e, comp_zero, sub_eq_zero] at he
  subst he
  exact hc₂.symm

/-- If the first object of a distinguished triangle is a direct summand of the second one, then the
other summand is isomorphic to the third object. -/
theorem isIso_comp_of_isDirectSum [HasBinaryBiproducts D] {A B X E : D} {a : A ⟶ X} {b : X ⟶ E}
    {w : E ⟶ A⟦(1 : ℤ)⟧} (h : Triangle.mk a b w ∈ distTriang D) (v : B ⟶ X) [IsDirectSum a v] :
    IsIso (v ≫ b) := by
  have hab : a ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ h
  have ha : a ≫ inv (biprod.desc a v) ≫ biprod.fst = 𝟙 A := by
    rw [← biprod.inl_desc_assoc a v, IsIso.hom_inv_id_assoc, biprod.inl_fst]
  have : Mono a := ⟨fun f g hfg ↦ by
    rw [← comp_id f, ← comp_id g, ← ha, reassoc_of% hfg]⟩
  have hb : Epi b := Triangle.epi₂ _ h (Triangle.mor₃_eq_zero_of_mono₁ _ h this)
  obtain ⟨q, hq⟩ : ∃ q : E ⟶ B, directSumSnd a v = b ≫ q :=
    Triangle.yoneda_exact₂ _ h _ (comp_directSumSnd a v)
  obtain ⟨p, hp⟩ := exists_eq_add a v
  refine ⟨q, by rw [assoc, ← hq, comp_directSumSnd'], ?_⟩
  rw [← cancel_epi b, ← assoc, ← hq, comp_id, ← assoc, ← sub_eq_iff_eq_add'.2 hp,
    Preadditive.sub_comp, assoc, hab, comp_zero, sub_zero, id_comp]

end Triangle

section Boundary

variable {S X V : Type*} [Category* S] [Category* X] [Category* V] [HasZeroObject S] [HasShift S ℤ]
  [Preadditive S] [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]

/-- If the direct image of the inverse image of `N` is the direct sum of `N` and `N⟦-1⟧`, then the
second summand is isomorphic to the cone of the unit. -/
theorem isIso_unitShift_comp [HasBinaryBiproducts S] [HasShift V ℤ] {L : S ⥤ V} {R : V ⥤ S}
    (adj : L ⊣ R) [R.CommShift ℤ] (κ : 𝟭 V ⟶ shiftFunctor V (1 : ℤ)) {N E : S}
    {b : R.obj (L.obj N) ⟶ E} {w : E ⟶ N⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (adj.unit.app N) b w ∈ distTriang S) (h : unitSumLocus κ adj N) :
    IsIso ((unitShift κ adj).app N ≫ b⟦(1 : ℤ)⟧' ) := by
  have : IsDirectSum ((adj.unit.app N)⟦(1 : ℤ)⟧' ) ((unitShift κ adj).app N) := h
  obtain ⟨w', hT' : Triangle.mk ((adj.unit.app N)⟦(1 : ℤ)⟧' ) (b⟦(1 : ℤ)⟧' ) w' ∈ distTriang S⟩ :=
    PreservesTriangles.exists_distinguished (Φ := shiftFunctor S (1 : ℤ)) hT
  exact isIso_comp_of_isDirectSum hT' _

variable [HasZeroObject X] [HasShift X ℤ] [Preadditive X] [∀ n : ℤ, (shiftFunctor X n).Additive]
  [Pretriangulated X] {L : S ⥤ X} {R : X ⥤ S} (adj : L ⊣ R) [R.CommShift ℤ] [R.IsTriangulated]
  {L₁ : X ⥤ V} {R₁ : V ⥤ X} (adj₁ : L₁ ⊣ R₁) {I : S ⥤ X} {J : X ⥤ S} (adj' : I ⊣ J)
  (τ : I ⋙ R ≅ 𝟭 S)

include τ in
/-- Let `r : X ⟶ S` be a morphism with a section `i`, and `j : V ⟶ X` the inclusion of the
complement of the section. If the unit of `r` at `N` is an isomorphism, then the unit of `j ≫ r` has
a natural cone, the shift of `i^! r^* N`. This is stated here for adjoint functors. -/
theorem exists_boundary
    (hT : ∀ M, ∃ δ, Triangle.mk (adj'.counit.app M) (adj₁.unit.app M) δ ∈ distTriang X)
    (h0 : ∀ (A : S) (B : V) (f : (I.obj A)⟦(1 : ℤ)⟧ ⟶ R₁.obj B), f = 0) :
    ∃ b : (L ⋙ L₁) ⋙ R₁ ⋙ R ⟶ (L ⋙ J) ⋙ shiftFunctor S (1 : ℤ), ∀ N, IsIso (adj.unit.app N) →
      ∃ w, Triangle.mk ((adj.comp adj₁).unit.app N) (b.app N) w ∈ distTriang S := by
  obtain ⟨δ, hδ⟩ := exists_natTrans_of_distinguished adj'.counit adj₁.unit hT
    fun M M' f ↦ h0 _ _ f
  let b : (L ⋙ L₁) ⋙ R₁ ⋙ R ⟶ (L ⋙ J) ⋙ shiftFunctor S (1 : ℤ) :=
    { app N := R.map (δ.app (L.obj N)) ≫ (R.commShiftIso (1 : ℤ)).hom.app _ ≫
        (τ.hom.app (J.obj (L.obj N)))⟦(1 : ℤ)⟧'
      naturality N N' f := by
        have h₁ := R.congr_map (δ.naturality (L.map f))
        have h₂ := (R.commShiftIso (1 : ℤ)).hom.naturality (I.map (J.map (L.map f)))
        have h₃ := (shiftFunctor S (1 : ℤ)).congr_map (τ.hom.naturality (J.map (L.map f)))
        simp only [Functor.comp_map, Functor.comp_obj, Functor.map_comp, Functor.id_map, assoc]
          at h₁ h₂ h₃ ⊢
        rw [reassoc_of% h₁, reassoc_of% h₂, h₃] }
  refine ⟨b, fun N hN ↦ ?_⟩
  let T := (R.mapTriangle.obj (Triangle.mk (adj'.counit.app (L.obj N)) (adj₁.unit.app (L.obj N))
    (δ.app (L.obj N)))).rotate
  have hT : T ∈ distTriang S := rot_of_distTriang _ (R.map_distinguished _ (hδ (L.obj N)))
  let e₁ : N ≅ T.obj₁ := @asIso _ _ N (R.obj (L.obj N)) (adj.unit.app N) hN
  let e₃ : (J.obj (L.obj N))⟦(1 : ℤ)⟧ ≅ T.obj₃ :=
    (shiftFunctor S (1 : ℤ)).mapIso (τ.symm.app (J.obj (L.obj N)))
  refine ⟨e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧' , isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ e₁ (Iso.refl _) e₃ ?_ ?_ ?_)⟩
  · exact (comp_id _).trans (adj.comp_unit_app adj₁ N)
  · have h : (τ.hom.app (J.obj (L.obj N)))⟦(1 : ℤ)⟧' ≫ e₃.hom = 𝟙 _ :=
      ((shiftFunctor S (1 : ℤ)).map_comp _ _).symm.trans
        ((congrArg _ (τ.hom_inv_id_app _)).trans ((shiftFunctor S (1 : ℤ)).map_id _))
    refine Eq.trans (assoc _ _ _) (Eq.trans ?_ (id_comp _).symm)
    exact congrArg (_ ≫ ·) ((assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (comp_id _)))
  · change (e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧' ) ≫ e₁.hom⟦(1 : ℤ)⟧' = e₃.hom ≫ T.mor₃
    rw [assoc, assoc, ← Functor.map_comp, e₁.inv_hom_id, CategoryTheory.Functor.map_id, comp_id]

end Boundary

end ComparisonTheorems.GeometricCanonicalBasis
