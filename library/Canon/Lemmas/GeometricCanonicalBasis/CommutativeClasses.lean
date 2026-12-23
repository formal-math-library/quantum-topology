import Canon.Lemmas.GeometricCanonicalBasis.KFlat
import Canon.Lemmas.GeometricCanonicalBasis.KFlatResolution
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Commutativity of the cohomology of a scheme

The graded ring of endomorphisms of the constant sheaf in the derived category is the cohomology
ring of the scheme. We prove that its elements of even degree are central. The proof is formal: the
constant sheaf is the unit for the tensor product of complexes, and an endomorphism of it is a
fraction of morphisms of complexes with a K-flat denominator.

## Main results

* `comp_comm_of_fractions`: endomorphisms of even degree of the unit for a product are central.
* `comp_comm_tensorUnit`: the case of the derived category of a monoidal category.
* `AdicComplex.comp_comm_constant`: classes of degree two commute with all classes.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory HomologicalComplex AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section Formal

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] [Preadditive D] [HasShift A ℤ]
  [HasShift B ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]

/-- A functor in two variables, compatible with shifts, is applied to morphisms of degrees `m` and
`n` in both orders. If `m` is even, the results agree. -/
theorem map_comp_map_of_even (G : A ⥤ B ⥤ D) [G.CommShift₂Int] {X X' : A} {Y Y' : B} {m n p : ℤ}
    (hm : Even m) (f : ShiftedHom X X' m) (g : ShiftedHom Y Y' n) (h : n + m = p)
    (h' : m + n = p) :
    (f.map (G.flip.obj Y)).comp (g.map (G.obj X')) h =
      (g.map (G.obj X)).comp (f.map (G.flip.obj Y')) h' := by
  have h₁ : ((G.flip.obj Y).commShiftIso m).hom.app X' ≫ ((G.obj X').map g)⟦m⟧' =
      (G.obj (X'⟦m⟧)).map g ≫ ((G.flip.obj (Y'⟦n⟧)).commShiftIso m).hom.app X' :=
    NatTrans.shift_app_comm (G.flip.map g) m X'
  have h₂ : ((G.obj X).commShiftIso n).hom.app Y' ≫ ((G.map f).app Y')⟦n⟧' =
      (G.map f).app (Y'⟦n⟧) ≫ ((G.obj (X'⟦m⟧)).commShiftIso n).hom.app Y' :=
    NatTrans.shift_app_comm (G.map f) n Y'
  have h₃ := G.commShift₂_comm .int X' Y' m n
  rw [show (CommShift₂Setup.int (D := D)).ε m n = 1 from (hm.mul_right n).neg_one_zpow] at h₃
  have h₄ : (shiftComm ((G.obj X').obj Y') m n).inv ≫
      (shiftFunctorAdd' D m n p h').inv.app ((G.obj X').obj Y') =
        (shiftFunctorAdd' D n m p h).inv.app ((G.obj X').obj Y') := by
    simp [shiftFunctorComm_eq D m n p h']
  simp only [ShiftedHom.comp, ShiftedHom.map, Category.assoc, Functor.map_comp]
  change (G.map f).app Y ≫ _ = _ ≫ _ ≫ ((G.map f).app Y')⟦n⟧' ≫ _ ≫
    (shiftFunctorAdd' D m n p h').inv.app ((G.obj X').obj Y')
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, ← h₄, ← (G.map f).naturality_assoc]
  exact congrArg (_ ≫ _ ≫ _ ≫ _ ≫ _ ≫ ·) (Category.id_comp _).symm

/-- The composition of two fractions of shifted morphisms. -/
theorem map_comp_of_fractions {K D : Type*} [Category* K] [Category* D] [HasShift K ℤ]
    [HasShift D ℤ] (L : K ⥤ D) [L.CommShift ℤ] {A P S X Y Z : K} {m n p : ℤ} {w : P ⟶ X}
    {w' : S ⟶ Y} {f : ShiftedHom P Y m} {g : ShiftedHom S Z n}
    {c : ShiftedHom (L.obj X) (L.obj Y) m} {d : ShiftedHom (L.obj Y) (L.obj Z) n}
    (hc : L.map w ≫ c = f.map L) (hd : L.map w' ≫ d = g.map L) {a : A ⟶ P} {x : ShiftedHom A S m}
    (hx : x ≫ w'⟦m⟧' = a ≫ f) (h : n + m = p) :
    L.map (a ≫ w) ≫ c.comp d h = (x.comp g h).map L := by
  have h₁ : L.map a ≫ f.map L = x.map L ≫ (L.map w')⟦m⟧' := by
    rw [ShiftedHom.map, ShiftedHom.map, ← L.map_comp_assoc, ← hx, L.map_comp_assoc, Category.assoc,
      L.commShiftIso_hom_naturality]
  rw [ShiftedHom.map_comp, L.map_comp, Category.assoc, ShiftedHom.comp, ShiftedHom.comp,
    reassoc_of% hc, reassoc_of% h₁, ← hd, Functor.map_comp_assoc]

variable {K D : Type*} [Category* K] [Category* D] [Preadditive K] [HasShift K ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor K n).Additive] (G : K ⥤ K ⥤ K) [G.CommShift₂Int] {E : K}
  (l : G.obj E ⟶ 𝟭 K) (r : G.flip.obj E ⟶ 𝟭 K) [NatTrans.CommShift l ℤ] [NatTrans.CommShift r ℤ]
  (hlr : l.app E = r.app E) {P S : K} {m n p : ℤ}

include hlr in
/-- The product of two morphisms to the unit `E` of a product `G`, of degrees `m` and `n`. If `m` is
even, it does not depend on the order. -/
theorem map_comp_comp_of_even (hm : Even m) (f : ShiftedHom P E m) (g : ShiftedHom S E n)
    (h : n + m = p) (h' : m + n = p) :
    ((f.map (G.flip.obj S)).comp (.mk₀ 0 rfl (l.app S)) (zero_add m)).comp g h =
      ((g.map (G.obj P)).comp (.mk₀ 0 rfl (r.app P)) (zero_add n)).comp f h' := by
  have h₁ := g.map_naturality l
  have h₂ := f.map_naturality r
  have h₃ := map_comp_map_of_even G hm f g h h'
  rw [ShiftedHom.id_map] at h₁ h₂
  calc
    _ = (f.map (G.flip.obj S)).comp ((g.map (G.obj E)).comp (.mk₀ 0 rfl (l.app E)) (zero_add n))
        h := by
      rw [h₁, ShiftedHom.comp_assoc _ _ _ _ (add_zero n) (by lia)]
    _ = ((g.map (G.obj P)).comp (f.map (G.flip.obj E)) h').comp (.mk₀ 0 rfl (r.app E))
        (zero_add p) := by
      rw [← h₃, ← hlr, ShiftedHom.comp_assoc _ _ _ _ (zero_add n) (by lia)]
    _ = (g.map (G.obj P)).comp ((f.map (G.flip.obj E)).comp (.mk₀ 0 rfl (r.app E)) (zero_add m))
        h' := by
      rw [ShiftedHom.comp_assoc _ _ _ _ (zero_add m) (by lia)]
    _ = _ := by
      rw [h₂, ShiftedHom.comp_assoc _ _ _ _ (add_zero m) (by lia)]

variable (L : K ⥤ D) [L.CommShift ℤ]

include hlr in
/-- Let `E` be a unit for a product `G` that is compatible with shifts, and let `L` be a functor.
Endomorphisms of `L E` of even degree `m` commute with those of degree `n` if they are given by
fractions with denominators `w` and `w'` such that `L` inverts the product of these. -/
theorem comp_comm_of_fractions {w : P ⟶ E} {w' : S ⟶ E}
    [Epi (L.map (((G.flip.obj S).map w ≫ l.app S) ≫ w'))] (hm : Even m) {f : ShiftedHom P E m}
    {g : ShiftedHom S E n} {c : ShiftedHom (L.obj E) (L.obj E) m}
    {d : ShiftedHom (L.obj E) (L.obj E) n} (hc : L.map w ≫ c = f.map L)
    (hd : L.map w' ≫ d = g.map L) (h : n + m = p) (h' : m + n = p) :
    c.comp d h = d.comp c h' := by
  have h₁ := map_comp_comp_of_even G l r hlr hm f g h h'
  have h₂ := map_comp_comp_of_even G l r hlr hm f (.mk₀ 0 rfl w') (zero_add m) (add_zero m)
  have h₃ := map_comp_comp_of_even G l r hlr Even.zero (.mk₀ 0 rfl w) g (add_zero n) (zero_add n)
  have h₄ : ((G.flip.obj S).map w ≫ l.app S) ≫ w' = ((G.obj P).map w' ≫ r.app P) ≫ w := by
    have h := r.naturality w
    have h' := l.naturality w'
    simp only [Functor.id_map] at h h'
    rw [Category.assoc, Category.assoc, ← h, ← h', hlr]
    exact ((G.map w).naturality_assoc w' _).symm
  rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] at h₂
  rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] at h₃
  rw [← cancel_epi (L.map (((G.flip.obj S).map w ≫ l.app S) ≫ w')),
    map_comp_of_fractions L hd hc h₃.symm h', h₄, map_comp_of_fractions L hc hd h₂ h, h₁]

end Formal

section Fractions

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A morphism in the derived category from a complex in degrees at most `n` to a shift of a complex
is a fraction of morphisms of complexes. -/
theorem exists_map_comp_eq_map {X Y : CochainComplex C ℤ} {m : ℤ}
    (c : ShiftedHom (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y) m) (n : ℤ)
    [X.IsStrictlyLE n] :
    ∃ (P : CochainComplex C ℤ) (w : P ⟶ X) (f : ShiftedHom P Y m), P.IsStrictlyLE n ∧
      QuasiIso w ∧ DerivedCategory.Q.map w ≫ c = f.map DerivedCategory.Q := by
  obtain ⟨P, hP, w, hw, f, hf⟩ := DerivedCategory.right_fac_of_isStrictlyLE
    (c ≫ (DerivedCategory.Q.commShiftIso m).inv.app Y) n
  refine ⟨P, w, f, hP, (DerivedCategory.isIso_Q_map_iff_quasiIso _ w).1 hw, ?_⟩
  rw [ShiftedHom.map, ← (IsIso.eq_inv_comp _).1 hf, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app]
  exact congrArg (_ ≫ ·) (Category.comp_id c).symm

end Fractions

section Complexes

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The components of the inverse of the left unitor of complexes. -/
theorem leftUnitor_inv_f (K : CochainComplex C ℤ) (n : ℤ) :
    (HomologicalComplex.leftUnitor K).inv.f n = (λ_ (K.X n)).inv ≫
      (singleObjXSelf (.up ℤ) 0 (𝟙_ C)).inv ▷ K.X n ≫
        ιTensorObj (HomologicalComplex.tensorUnit C (.up ℤ)) K 0 n n (zero_add n) :=
  leftUnitor'_inv K n

/-- The components of the inverse of the right unitor of complexes. -/
theorem rightUnitor_inv_f (K : CochainComplex C ℤ) (n : ℤ) :
    (HomologicalComplex.rightUnitor K).inv.f n = (ρ_ (K.X n)).inv ≫
      K.X n ◁ (singleObjXSelf (.up ℤ) 0 (𝟙_ C)).inv ≫
        ιTensorObj K (HomologicalComplex.tensorUnit C (.up ℤ)) n 0 n (add_zero n) :=
  rightUnitor'_inv K n

variable [HasCountableCoproducts C]

variable (C) in
/-- The tensor product of complexes, as a functor in two variables. -/
abbrev complexTensor : CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  (curriedTensor C).map₂CochainComplex

variable (C) in
/-- The unit complex is a left unit for the tensor product of complexes. -/
def complexLeftUnitor : 𝟭 _ ≅ (complexTensor C).obj (HomologicalComplex.tensorUnit C (.up ℤ)) :=
  NatIso.ofComponents (fun K ↦ (HomologicalComplex.leftUnitor K).symm) fun {K L} f ↦ by
    ext n
    change f.f n ≫ (HomologicalComplex.leftUnitor L).inv.f n =
      (HomologicalComplex.leftUnitor K).inv.f n ≫ (mapBifunctorMap (𝟙 _) f _ _).f n
    rw [leftUnitor_inv_f, leftUnitor_inv_f, leftUnitor_inv_naturality_assoc, Category.assoc,
      Category.assoc, ι_mapBifunctorMap, whisker_exchange_assoc]
    simp

variable (C) in
/-- The unit complex is a right unit for the tensor product of complexes. -/
def complexRightUnitor :
    𝟭 _ ≅ (complexTensor C).flip.obj (HomologicalComplex.tensorUnit C (.up ℤ)) :=
  NatIso.ofComponents (fun K ↦ (HomologicalComplex.rightUnitor K).symm) fun {K L} f ↦ by
    ext n
    change f.f n ≫ (HomologicalComplex.rightUnitor L).inv.f n =
      (HomologicalComplex.rightUnitor K).inv.f n ≫ (mapBifunctorMap f (𝟙 _) _ _).f n
    rw [rightUnitor_inv_f, rightUnitor_inv_f, rightUnitor_inv_naturality_assoc, Category.assoc,
      Category.assoc, ι_mapBifunctorMap, ← whisker_exchange_assoc]
    simp

/-- On the summand of degree zero in the first factor, moving a shift of the second factor out of
a tensor product is the identity. -/
theorem ιTensorObj_shift₂Iso (K L : CochainComplex C ℤ) (n i : ℤ) :
    (ιTensorObj K (L⟦n⟧) 0 i i (zero_add i) ≫ (CochainComplex.mapBifunctorShift₂Iso K L
      (curriedTensor C) n).hom.f i : K.X 0 ⊗ L.X (i + n) ⟶ (tensorObj K L).X (i + n)) =
        ιTensorObj K L 0 (i + n) (i + n) (zero_add _) := by
  refine (CochainComplex.ι_mapBifunctorShift₂Iso_hom_f K L (curriedTensor C) n 0 i i (zero_add i)
    (i + n) (i + n) rfl rfl).trans ?_
  rw [zero_mul, Int.negOnePow_zero, one_smul]
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _))
  exact congrArg (· ≫ _ ≫ _) (CategoryTheory.Functor.map_id _ _)

/-- On the summand of degree zero in the second factor, moving a shift of the first factor out of
a tensor product is the identity. -/
theorem ιTensorObj_shift₁Iso (K L : CochainComplex C ℤ) (n i : ℤ) :
    (ιTensorObj (K⟦n⟧) L i 0 i (add_zero i) ≫ (CochainComplex.mapBifunctorShift₁Iso K L
      (curriedTensor C) n).hom.f i : K.X (i + n) ⊗ L.X 0 ⟶ (tensorObj K L).X (i + n)) =
        ιTensorObj K L (i + n) 0 (i + n) (add_zero _) := by
  refine (CochainComplex.ι_mapBifunctorShift₁Iso_hom_f K L (curriedTensor C) n i 0 i (add_zero i)
    (i + n) (i + n) rfl rfl).trans ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _))
  exact congrArg (· ≫ _ ≫ _)
    (CategoryTheory.Functor.map_id ((curriedTensor C).flip.obj (L.X 0)) (K.X (i + n)))

instance : NatTrans.CommShift (complexLeftUnitor C).hom ℤ where
  shift_comm n := by
    ext K i
    rw [NatTrans.comp_app, NatTrans.comp_app, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      Functor.commShiftIso_id_hom_app, HomologicalComplex.id_f]
    refine (Category.id_comp _).trans ?_
    change (HomologicalComplex.leftUnitor K).inv.f (i + n) =
      (HomologicalComplex.leftUnitor (K⟦n⟧)).inv.f i ≫ (CochainComplex.mapBifunctorShift₂Iso
        (HomologicalComplex.tensorUnit C (.up ℤ)) K (curriedTensor C) n).hom.f i
    rw [leftUnitor_inv_f, leftUnitor_inv_f, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ _ ≫ ·) (ιTensorObj_shift₂Iso _ _ _ _).symm

instance : NatTrans.CommShift (complexRightUnitor C).hom ℤ where
  shift_comm n := by
    ext K i
    rw [NatTrans.comp_app, NatTrans.comp_app, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      Functor.commShiftIso_id_hom_app, HomologicalComplex.id_f]
    refine (Category.id_comp _).trans ?_
    change (HomologicalComplex.rightUnitor K).inv.f (i + n) =
      (HomologicalComplex.rightUnitor (K⟦n⟧)).inv.f i ≫ (CochainComplex.mapBifunctorShift₁Iso
        K (HomologicalComplex.tensorUnit C (.up ℤ)) (curriedTensor C) n).hom.f i
    rw [rightUnitor_inv_f, rightUnitor_inv_f, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ _ ≫ ·) (ιTensorObj_shift₁Iso _ _ _ _).symm

/-- On the unit complex, both unit isomorphisms agree. -/
theorem complexLeftUnitor_app_tensorUnit :
    (complexLeftUnitor C).hom.app (HomologicalComplex.tensorUnit C (.up ℤ)) =
      (complexRightUnitor C).hom.app (HomologicalComplex.tensorUnit C (.up ℤ)) := by
  refine HomologicalComplex.from_single_hom_ext ?_
  change (HomologicalComplex.leftUnitor _).inv.f 0 = (HomologicalComplex.rightUnitor _).inv.f 0
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ C)
  rw [leftUnitor_inv_f, rightUnitor_inv_f, ← cancel_epi e.inv, leftUnitor_inv_naturality_assoc,
    rightUnitor_inv_naturality_assoc, whisker_exchange_assoc, unitors_inv_equal]

variable [HasDerivedCategory.{w} C] [BraidedCategory C]

/-- Let every complex in nonpositive degrees have a K-flat resolution. Then endomorphisms of even
degree of the unit in the derived category commute with all endomorphisms of this object. -/
theorem comp_comm_tensorUnit (hC : ∀ K : CochainComplex C ℤ, K.IsStrictlyLE 0 →
      ∃ (P : CochainComplex C ℤ) (π : P ⟶ K), QuasiIso π ∧ P.IsKFlat) {m n p : ℤ} (hm : Even m)
    (c : ShiftedHom (DerivedCategory.Q.obj (HomologicalComplex.tensorUnit C (.up ℤ)))
      (DerivedCategory.Q.obj (HomologicalComplex.tensorUnit C (.up ℤ))) m)
    (d : ShiftedHom (DerivedCategory.Q.obj (HomologicalComplex.tensorUnit C (.up ℤ)))
      (DerivedCategory.Q.obj (HomologicalComplex.tensorUnit C (.up ℤ))) n) (h : n + m = p)
    (h' : m + n = p) : c.comp d h = d.comp c h' := by
  have : CochainComplex.IsStrictlyLE (HomologicalComplex.tensorUnit C (.up ℤ)) 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyLE ((CochainComplex.singleFunctor C 0).obj (𝟙_ C)) 0)
  obtain ⟨P, w, f, -, hw, hf⟩ := exists_map_comp_eq_map c 0
  obtain ⟨S₀, w₀, g, hS₀, hw₀, hg⟩ := exists_map_comp_eq_map d 0
  obtain ⟨S, π, hπ, hS⟩ := hC S₀ hS₀
  have := NatTrans.CommShift.of_iso_inv (complexLeftUnitor C) ℤ
  have := NatTrans.CommShift.of_iso_inv (complexRightUnitor C) ℤ
  have hlr : (complexLeftUnitor C).inv.app (HomologicalComplex.tensorUnit C (.up ℤ)) =
      (complexRightUnitor C).inv.app (HomologicalComplex.tensorUnit C (.up ℤ)) := by
    rw [← cancel_epi ((complexLeftUnitor C).hom.app _), Iso.hom_inv_id_app,
      complexLeftUnitor_app_tensorUnit, Iso.hom_inv_id_app]
  have h₁ : QuasiIso (((complexTensor C).flip.obj S).map w) := quasiIso_tensorHom_id hS w
  have h₂ : QuasiIso ((((complexTensor C).flip.obj S).map w ≫ (complexLeftUnitor C).inv.app S) ≫
      π ≫ w₀) := inferInstance
  have h₃ := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 h₂
  have hg' : DerivedCategory.Q.map (π ≫ w₀) ≫ d = ShiftedHom.map (π ≫ g) DerivedCategory.Q := by
    rw [Functor.map_comp, Category.assoc, hg, ShiftedHom.map, ShiftedHom.map,
      Functor.map_comp_assoc]
  exact comp_comm_of_fractions (complexTensor C) (complexLeftUnitor C).inv
    (complexRightUnitor C).inv hlr DerivedCategory.Q hm hf hg' h h'

end Complexes

namespace AdicComplex

attribute [local instance] HasDerivedCategory.standard AdicSheaf.monoidalCategory
  AdicSheaf.symmetricCategory AdicSheaf.monoidalPreadditive

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- Cohomology classes of degree two commute with all cohomology classes. -/
theorem comp_comm_constant (c : ShiftedHom (constant ℓ X) (constant ℓ X) (2 : ℤ)) {m m' : ℤ}
    (d : ShiftedHom (constant ℓ X) (constant ℓ X) m) (h : m + 2 = m') (h' : 2 + m = m') :
    c.comp d h = d.comp c h' := by
  have h₁ := comp_comm_tensorUnit (C := AdicSheaf ℓ X) (fun K hK ↦
    have ⟨P, π, hπ, _, hP, _⟩ := AdicSheaf.exists_isKFlat K 0
    ⟨P, π, hπ, hP⟩) even_two (c.map DerivedCategory.Plus.ι) (d.map DerivedCategory.Plus.ι) h h'
  have h₂ : (c.comp d h).map DerivedCategory.Plus.ι = (d.comp c h').map DerivedCategory.Plus.ι :=
    (ShiftedHom.map_comp _ _ _ _).trans (h₁.trans (ShiftedHom.map_comp _ _ _ _).symm)
  exact DerivedCategory.Plus.ι.map_injective ((cancel_mono _).1 h₂)

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
