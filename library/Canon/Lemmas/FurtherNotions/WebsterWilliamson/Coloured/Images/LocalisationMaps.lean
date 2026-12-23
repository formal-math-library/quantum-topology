import Canon.Lemmas.StatementNotions.WebsterWilliamson.StratumMaps

/-!
# Functors that respect localisations

A triangulated functor may take the subobjects of a localisation of its source to the subobjects of
a localisation of its target. Then every map from an image under the functor induces a map of the
subobjects and a map of the quotients.

## Main definitions

* `FurtherNotions.WebsterWilliamson.RespectsLocalisation`: the functor respects two localisations.
* `FurtherNotions.WebsterWilliamson.RespectsLocalisation.subMap`: the map of the subobjects.
* `FurtherNotions.WebsterWilliamson.RespectsLocalisation.quotientMap`: the map of the quotients.

## Main results

* `FurtherNotions.WebsterWilliamson.RespectsLocalisation.eq_subMap`,
  `FurtherNotions.WebsterWilliamson.RespectsLocalisation.eq_quotientMap`: squares determine the maps.
* `FurtherNotions.WebsterWilliamson.RespectsLocalisation.isZero_sub_obj`: a right adjoint of the functor
  takes quotients to objects without a subobject.
-/

open CategoryTheory Limits Pretriangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {D D' : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Category* D'] [HasZeroObject D']
  [HasShift D' ℤ] [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {A C : D ⥤ D} (τ : A ⟶ 𝟭 D) (η : 𝟭 D ⟶ C) {A' C' : D' ⥤ D'} (τ' : A' ⟶ 𝟭 D') (η' : 𝟭 D' ⟶ C')
  (L : D ⥤ D')

/-- A functor takes the subobjects of a localisation to the subobjects of another one. -/
structure RespectsLocalisation : Prop where
  source : IsLocalisation τ η
  target : IsLocalisation τ' η'
  isZero (X : D) : IsZero (C'.obj (L.obj (A.obj X)))

namespace RespectsLocalisation

variable {τ η τ' η' L} (h : RespectsLocalisation τ η τ' η' L) {M : D} {M' : D'} (m : L.obj M ⟶ M')

section Sub

include h in
/-- The images of the subobjects are their own subobjects. -/
theorem isIso_app_map (M : D) : IsIso (τ'.app (L.obj (A.obj M))) := by
  obtain ⟨δ, hδ⟩ := h.target.1 (L.obj (A.obj M))
  exact (Triangle.isZero₃_iff_isIso₁ _ hδ).1 (h.isZero M)

/-- The map of the subobjects. -/
def subMap : L.obj (A.obj M) ⟶ A'.obj M' :=
  have := h.isIso_app_map M
  inv (τ'.app (L.obj (A.obj M))) ≫ A'.map (L.map (τ.app M) ≫ m)

/-- The map of the subobjects is compatible with the inclusions. -/
@[reassoc]
theorem subMap_comp : h.subMap m ≫ τ'.app M' = L.map (τ.app M) ≫ m := by
  have := h.isIso_app_map M
  rw [subMap, Category.assoc, IsIso.inv_comp_eq]
  exact τ'.naturality _

variable [A'.CommShift ℤ] [A'.IsTriangulated]

variable {m} in
/-- The map of the subobjects is determined by the inclusions. -/
theorem eq_subMap {p : L.obj (A.obj M) ⟶ A'.obj M'} (hp : p ≫ τ'.app M' = L.map (τ.app M) ≫ m) :
    p = h.subMap m := by
  have := h.isIso_app_map M
  have := h.target.isIso_map_left M'
  refine (cancel_epi (τ'.app (L.obj (A.obj M)))).1 (h.target.lift_unique (τ'.app M') ?_)
  exact (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (hp.trans (h.subMap_comp m).symm))).trans
    (Category.assoc _ _ _).symm)

end Sub

section Quotient

variable [L.CommShift ℤ] [L.IsTriangulated] [C'.CommShift ℤ] [C'.IsTriangulated]

include h in
/-- The functor takes the projection to a map that is an isomorphism on the quotients. -/
theorem isIso_map_map (M : D) : IsIso (C'.map (L.map (η.app M))) := by
  obtain ⟨δ, hδ⟩ := h.source.1 M
  exact (Triangle.isZero₁_iff_isIso₂ _
    (C'.map_distinguished _ (L.map_distinguished _ hδ))).1 (h.isZero M)

include h in
/-- There is a map of the quotients that is compatible with the projections. -/
theorem exists_quotientMap :
    ∃ p : L.obj (C.obj M) ⟶ C'.obj M', L.map (η.app M) ≫ p = m ≫ η'.app M' :=
  have := h.isIso_map_map M
  h.target.exists_desc (L.map (η.app M)) _

/-- The map of the quotients. -/
def quotientMap : L.obj (C.obj M) ⟶ C'.obj M' := (h.exists_quotientMap m).choose

/-- The map of the quotients is compatible with the projections. -/
@[reassoc]
theorem comp_quotientMap : L.map (η.app M) ≫ h.quotientMap m = m ≫ η'.app M' :=
  (h.exists_quotientMap m).choose_spec

variable {m} in
/-- The map of the quotients is determined by the projections. -/
theorem eq_quotientMap {p : L.obj (C.obj M) ⟶ C'.obj M'}
    (hp : L.map (η.app M) ≫ p = m ≫ η'.app M') : p = h.quotientMap m :=
  have := h.isIso_map_map M
  h.target.desc_unique (L.map (η.app M)) (hp.trans (h.comp_quotientMap m).symm)

end Quotient

section Naturality

variable {M₁ : D} {M₁' : D'} {m} {m₁ : L.obj M₁ ⟶ M₁'} {x : M ⟶ M₁} {x' : M' ⟶ M₁'}
  (hx : L.map x ≫ m₁ = m ≫ x')

include h hx

/-- The maps of the subobjects are natural. -/
theorem map_comp_sub [A'.CommShift ℤ] [A'.IsTriangulated] {p : L.obj (A.obj M) ⟶ A'.obj M'}
    {p₁ : L.obj (A.obj M₁) ⟶ A'.obj M₁'} (hp : p ≫ τ'.app M' = L.map (τ.app M) ≫ m)
    (hp₁ : p₁ ≫ τ'.app M₁' = L.map (τ.app M₁) ≫ m₁) :
    L.map (A.map x) ≫ p₁ = p ≫ A'.map x' := by
  have h₁ := τ.naturality x
  have h₂ := τ'.naturality x'
  simp only [Functor.id_obj, Functor.id_map] at h₁ h₂
  refine (h.eq_subMap (m := m ≫ x') ?_).trans (h.eq_subMap ?_).symm
  · rw [Category.assoc, hp₁, ← L.map_comp_assoc, h₁, L.map_comp_assoc, hx]
  · rw [Category.assoc, h₂, reassoc_of% hp]

variable [L.CommShift ℤ] [L.IsTriangulated] [C'.CommShift ℤ] [C'.IsTriangulated]

/-- The maps of the quotients are natural. -/
theorem map_comp_quotient {p : L.obj (C.obj M) ⟶ C'.obj M'} {p₁ : L.obj (C.obj M₁) ⟶ C'.obj M₁'}
    (hp : L.map (η.app M) ≫ p = m ≫ η'.app M') (hp₁ : L.map (η.app M₁) ≫ p₁ = m₁ ≫ η'.app M₁') :
    L.map (C.map x) ≫ p₁ = p ≫ C'.map x' := by
  have h₁ := η.naturality x
  have h₂ := η'.naturality x'
  simp only [Functor.id_obj, Functor.id_map] at h₁ h₂
  refine (h.eq_quotientMap (m := m ≫ x') ?_).trans (h.eq_quotientMap ?_).symm
  · rw [← L.map_comp_assoc, ← h₁, L.map_comp_assoc, hp₁, reassoc_of% hx, Category.assoc]
  · rw [reassoc_of% hp, ← h₂, Category.assoc]

end Naturality

section Composite

variable {D'' : Type*} [Category* D''] [HasZeroObject D''] [HasShift D'' ℤ] [Preadditive D'']
  [∀ n : ℤ, (shiftFunctor D'' n).Additive] [Pretriangulated D''] {A'' C'' : D'' ⥤ D''}
  {τ'' : A'' ⟶ 𝟭 D''} {η'' : 𝟭 D'' ⟶ C''} {L' : D' ⥤ D''} {L'' : D ⥤ D''}
  (h'' : RespectsLocalisation τ η τ'' η'' L'') (c : L ⋙ L' ≅ L'') {m} {M'' : D''}
  {m' : L'.obj M' ⟶ M''} {m'' : L''.obj M ⟶ M''} (hm : c.hom.app M ≫ m'' = L'.map m ≫ m')

include h'' hm

omit [HasZeroObject D'] [HasShift D' ℤ] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']

/-- The composite of two maps of subobjects. -/
theorem sub_comp_sub [A''.CommShift ℤ] [A''.IsTriangulated] {p : L.obj (A.obj M) ⟶ A'.obj M'}
    {p' : L'.obj (A'.obj M') ⟶ A''.obj M''} {p'' : L''.obj (A.obj M) ⟶ A''.obj M''}
    (hp : p ≫ τ'.app M' = L.map (τ.app M) ≫ m) (hp' : p' ≫ τ''.app M'' = L'.map (τ'.app M') ≫ m')
    (hp'' : p'' ≫ τ''.app M'' = L''.map (τ.app M) ≫ m'') :
    c.hom.app (A.obj M) ≫ p'' = L'.map p ≫ p' := by
  have h₁ := c.hom.naturality_assoc (τ.app M) m''
  simp only [Functor.id_obj, Functor.comp_map] at h₁
  rw [← Iso.app_hom, ← Iso.eq_inv_comp]
  refine (h''.eq_subMap hp'').trans (h''.eq_subMap ?_).symm
  rw [Category.assoc, Category.assoc, hp', ← L'.map_comp_assoc, hp, L'.map_comp_assoc, ← hm, h₁,
    Iso.app_inv, Iso.inv_hom_id_app_assoc]

variable [L''.CommShift ℤ] [L''.IsTriangulated] [C''.CommShift ℤ] [C''.IsTriangulated]

/-- The composite of two maps of quotients. -/
theorem quotient_comp_quotient {p : L.obj (C.obj M) ⟶ C'.obj M'}
    {p' : L'.obj (C'.obj M') ⟶ C''.obj M''} {p'' : L''.obj (C.obj M) ⟶ C''.obj M''}
    (hp : L.map (η.app M) ≫ p = m ≫ η'.app M') (hp' : L'.map (η'.app M') ≫ p' = m' ≫ η''.app M'')
    (hp'' : L''.map (η.app M) ≫ p'' = m'' ≫ η''.app M'') :
    c.hom.app (C.obj M) ≫ p'' = L'.map p ≫ p' := by
  have h₁ := c.inv.naturality_assoc (η.app M) (L'.map p ≫ p')
  simp only [Functor.id_obj, Functor.comp_map] at h₁
  rw [← Iso.app_hom, ← Iso.eq_inv_comp]
  refine (h''.eq_quotientMap hp'').trans (h''.eq_quotientMap ?_).symm
  rw [Iso.app_inv, h₁, ← L'.map_comp_assoc, hp, L'.map_comp_assoc, hp', ← reassoc_of% hm,
    Iso.inv_hom_id_app_assoc]

end Composite

section Adjoint

variable {R : D' ⥤ D} (adj : L ⊣ R) [A.CommShift ℤ] [A.IsTriangulated]

include h adj

/-- The right adjoint takes the quotients to objects without subobject. -/
theorem isZero_sub_obj (N : D') : IsZero (A.obj (R.obj (C'.obj N))) := by
  have h₀ : τ.app (R.obj (C'.obj N)) = 0 := (adj.homEquiv _ _).symm.injective
    ((h.target.eq_zero_of_isZero (h.isZero _) _).trans
      (h.target.eq_zero_of_isZero (h.isZero _) _).symm)
  have h₁ := h.source.isIso_map_left (R.obj (C'.obj N))
  rw [h₀, A.map_zero] at h₁
  exact (IsZero.iff_id_eq_zero _).2 (isIsoZeroEquiv _ _ h₁).2

/-- The right adjoint takes the quotients to quotients. -/
theorem isIso_app_rightAdjoint (N : D') : IsIso (η.app (R.obj (C'.obj N))) := by
  obtain ⟨δ, hδ⟩ := h.source.1 (R.obj (C'.obj N))
  exact (Triangle.isZero₁_iff_isIso₂ _ hδ).1 (h.isZero_sub_obj adj N)

/-- The direct image has the same subobject as the direct image of the subobject. -/
theorem isIso_map_rightAdjoint [R.CommShift ℤ] [R.IsTriangulated] (N : D') :
    IsIso (A.map (R.map (τ'.app N))) := by
  obtain ⟨δ, hδ⟩ := h.target.1 N
  exact (Triangle.isZero₃_iff_isIso₁ _ (A.map_distinguished _ (R.map_distinguished _ hδ))).1
    (h.isZero_sub_obj adj N)

end Adjoint

end RespectsLocalisation

end FurtherNotions.WebsterWilliamson
