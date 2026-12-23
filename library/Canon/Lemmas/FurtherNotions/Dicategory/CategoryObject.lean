/-
Category objects as dicategory objects whose 2-cells are identities.
-/
import Canon.FieldTheoryResults.Dicategory

/-!
# Category objects as dicategory objects

A category object in a concrete 2-category, with strict composition, is a dicategory object: its
2-cells are the identities of the 1-cells, and all its 2-morphisms are equalities.

## Main definitions

* `FurtherNotions.CategoryObjects.CategoryObject`: category objects in which an isomorphism of 1-cells
  is determined by its source and target, and isomorphisms of sources and targets lift.
* `FurtherNotions.CategoryObjects.CategoryObject.dicategory`: the dicategory object.
-/

universe u v

noncomputable section

namespace FurtherNotions.CategoryObjects

open CategoryTheory FieldTheoryResults ConcreteTwoCategory Dicategory

section EqToHom

variable {C D : Type*} [Category C] [Category D] {a b c d : C}

instance isEqToHom_eqToIso (e : a = b) : IsEqToHom (eqToIso e).hom :=
  ⟨e, rfl⟩

instance isEqToHom_refl (a : C) : IsEqToHom (Iso.refl a).hom :=
  ⟨rfl, rfl⟩

instance isEqToHom_symm (f : a ≅ b) [h : IsEqToHom f.hom] : IsEqToHom f.symm.hom :=
  h.isoInv

instance isEqToHom_trans (f : a ≅ b) (g : b ≅ c) [hf : IsEqToHom f.hom] [hg : IsEqToHom g.hom] :
    IsEqToHom (f ≪≫ g).hom := by
  obtain ⟨rfl, hf⟩ := hf
  obtain ⟨rfl, hg⟩ := hg
  exact ⟨rfl, by simp [hf, hg]⟩

instance isEqToHom_mapIso (F : C ⥤ D) (f : a ≅ b) [IsEqToHom f.hom] :
    IsEqToHom (F.mapIso f).hom :=
  IsEqToHom.map F

instance isEqToHom_isoMk {A B C : Type*} [Category A] [Category B] [Category C] {F : A ⥤ B}
    {G : C ⥤ B} {x y : StrictPullback F G} (a : x.fst ≅ y.fst) (c : x.snd ≅ y.snd)
    (w : F.map a.hom ≫ eqToHom y.eq = eqToHom x.eq ≫ G.map c.hom) [ha : IsEqToHom a.hom]
    [hc : IsEqToHom c.hom] : IsEqToHom (StrictPullback.isoMk a c w).hom :=
  StrictPullback.isEqToHom_of_components ha hc

/-- Two isomorphisms that are equalities of objects agree. -/
theorem agree_of_isEqToHom (f : a ≅ b) (g : c ≅ d) (e : a = c) (e' : b = d)
    [hf : IsEqToHom f.hom] [hg : IsEqToHom g.hom] : Agree f g e e' := by
  obtain ⟨h, hf⟩ := hf
  obtain ⟨h', hg⟩ := hg
  subst h h' e
  rw [Agree, hf, hg]

/-- Two morphisms that are equalities of objects are equal up to equalities of their ends. -/
theorem isEqUpTo_of_isEqToHom {f : a ⟶ b} {g : c ⟶ d} (e : a = c) (hf : IsEqToHom f)
    (hg : IsEqToHom g) : IsEqUpTo f g :=
  (hf.isEqUpTo e).trans (hg.isEqUpTo' rfl)

end EqToHom

section Pullback

variable {K : ConcreteTwoCategory.{u, v}} {A B C X Y : K.Obj}

/-- Equal morphisms are isomorphic by equalities. -/
theorem isTwoIso_of_eq {f g : X ⟶ Y} (h : f = g) {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x}
    (hφ : ∀ x, IsEqToHom (φ x).hom) : IsTwoIso f g φ := by
  subst h
  refine ⟨Iso.refl _, K.twoCell_id _, fun x => Iso.ext ?_⟩
  obtain ⟨h, e⟩ := hφ x
  exact e.symm

/-- A morphism followed by that of a pair is the morphism of the composites. -/
@[reassoc]
theorem comp_lift {f : A ⟶ B} {g : C ⟶ B} [IsIsofibration g.toFunctor] (r : Y ⟶ X) (p : X ⟶ A)
    (q : X ⟶ C) (h : p ≫ f = q ≫ g) :
    r ≫ lift p q h = lift (r ≫ p) (r ≫ q) (by rw [Category.assoc, Category.assoc, h]) :=
  pullback_hom_ext (by simp) (by simp)

/-- The morphism of the two projections is the identity. -/
theorem lift_fst_snd {f : A ⟶ B} {g : C ⟶ B} [IsIsofibration g.toFunctor]
    (h : fst f g ≫ f = snd f g ≫ g) : lift (fst f g) (snd f g) h = 𝟙 _ :=
  pullback_hom_ext (by simp) (by simp)

/-- The target of the upper 2-cell of a composable pair is the source of the lower one. -/
theorem vUpper_comp_t₁ (C : Cells K) : C.vUpper ≫ C.t₁ = C.vLower ≫ C.s₁ :=
  pullback_square _ _

end Pullback

/-- 0-cells and 1-cells with source and target, where isomorphisms of the source and the target of a
1-cell lift to exactly one isomorphism of the 1-cell. -/
structure OneCells (K : ConcreteTwoCategory.{u, v}) where
  /-- The 0-cells. -/
  C₀ : K.Obj
  /-- The 1-cells. -/
  C₁ : K.Obj
  /-- The source. -/
  s : C₁ ⟶ C₀
  /-- The target. -/
  t : C₁ ⟶ C₀
  isIso₀ : ∀ {a b : C₀.carrier} (f : a ⟶ b), IsIso f
  isIso₁ : ∀ {a b : C₁.carrier} (f : a ⟶ b), IsIso f
  lift : ∀ (D : C₁.carrier) {a b : C₀.carrier} (φ : Hom.obj s D ≅ a) (ψ : Hom.obj t D ≅ b),
    ∃ (D' : C₁.carrier) (e : D ≅ D') (ha : Hom.obj s D' = a) (hb : Hom.obj t D' = b),
      Hom.map s e.hom ≫ eqToHom ha = φ.hom ∧ Hom.map t e.hom ≫ eqToHom hb = ψ.hom
  unique : ∀ (h : C₁.carrier) {D E : C₁.carrier} (φ : h ≅ D) (ψ : h ≅ E),
    IsEqUpTo (Hom.map s φ.hom) (Hom.map s ψ.hom) → IsEqUpTo (Hom.map t φ.hom) (Hom.map t ψ.hom) →
      ∃ e : D = E, φ.hom ≫ eqToHom e = ψ.hom

namespace OneCells

variable {K : ConcreteTwoCategory.{u, v}} (C : OneCells K)

/-- The cells, with identities as 2-cells. -/
abbrev cells : Cells K where
  C₀ := C.C₀
  C₁ := C.C₁
  C₂ := C.C₁
  s₀ := C.s
  t₀ := C.t
  s₁ := 𝟙 C.C₁
  t₁ := 𝟙 C.C₁
  target_source := rfl
  target_target := rfl
  isIso₀ := C.isIso₀
  isIso₁ := C.isIso₁
  fibration₁ := C.lift
  fibration₂ h D E φ ψ hs ht := by
    obtain ⟨rfl, e⟩ := C.unique h φ ψ hs ht
    exact ⟨_, φ, rfl, rfl, by simp [Hom.map]; rfl, by simp [Hom.map] at e ⊢; exact e⟩

instance : IsIsofibration C.s.toFunctor :=
  have h : ∀ D : Cells K, IsIsofibration D.s₀.toFunctor := fun _ => inferInstance
  h C.cells

end OneCells

/-- A category object: cells with strict identities and composition. -/
structure CategoryObject (K : ConcreteTwoCategory.{u, v}) extends OneCells K where
  /-- The identities. -/
  id : C₀ ⟶ C₁
  id_s : id ≫ s = 𝟙 C₀
  id_t : id ≫ t = 𝟙 C₀
  /-- The composition. -/
  comp : toOneCells.cells.H ⟶ C₁
  comp_s : comp ≫ s = toOneCells.cells.hLeft ≫ s
  comp_t : comp ≫ t = toOneCells.cells.hRight ≫ t
  id_comp : toOneCells.cells.leftUnitPair id id_t ≫ comp = 𝟙 C₁
  comp_id : toOneCells.cells.rightUnitPair id id_s ≫ comp = 𝟙 C₁

namespace CategoryObject

variable {K : ConcreteTwoCategory.{u, v}} (C : CategoryObject K)

/-- The operations: 2-cells are identities, so a composite of 2-cells is either of them. -/
abbrev operations : Operations K where
  toCells := C.cells
  id₁ := C.id
  id₁_source := C.id_s
  id₁_target := C.id_t
  hcomp := C.comp
  hcomp_source := C.comp_s
  hcomp_target := C.comp_t
  id₂ := 𝟙 C.C₁
  id₂_source := Category.comp_id _
  id₂_target := Category.comp_id _
  vcomp := C.cells.vUpper
  vcomp_source := rfl
  vcomp_target := vUpper_comp_t₁ C.cells
  whiskerR := C.cells.rSource ≫ C.comp
  whiskerR_source := Category.comp_id _
  whiskerR_target := Category.comp_id _
  whiskerL := C.cells.lSource ≫ C.comp
  whiskerL_source := Category.comp_id _
  whiskerL_target := Category.comp_id _
  leftId := 𝟙 C.C₁
  leftId_source := (Category.comp_id _).trans C.id_comp.symm
  leftId_target := Category.comp_id _
  rightId := 𝟙 C.C₁
  rightId_source := (Category.comp_id _).trans C.comp_id.symm
  rightId_target := Category.comp_id _

variable (h : C.operations.hassocSrc = C.operations.hassocTgt)

include h in
/-- Composition is associative. -/
theorem comp_assoc (D E F : C.C₁.carrier) (e : Hom.obj C.t D = Hom.obj C.s E)
    (e' : Hom.obj C.t E = Hom.obj C.s F) :
    C.operations.compH (C.operations.compH D E e) F (Operations.compH_left e e') =
      C.operations.compH D (C.operations.compH E F e') (Operations.compH_right e e') :=
  Hom.congr_obj h ⟨⟨D, E, e⟩, F, e'⟩

/-- The identity of the source is a unit. -/
theorem idCell_comp (D : C.C₁.carrier) :
    C.operations.compH (C.operations.idCell₁ (Hom.obj C.s D)) D (Hom.congr_obj C.id_t _) = D :=
  Hom.congr_obj C.id_comp D

/-- The identity of the target is a unit. -/
theorem comp_idCell (D : C.C₁.carrier) :
    C.operations.compH D (C.operations.idCell₁ (Hom.obj C.t D)) (Hom.congr_obj C.id_s _).symm = D :=
  Hom.congr_obj C.comp_id D

/-- Composites of equal cells are equal. -/
theorem comp_congr {D D' E E' : C.C₁.carrier} (hD : D = D') (hE : E = E')
    (e : Hom.obj C.t D = Hom.obj C.s E) (e' : Hom.obj C.t D' = Hom.obj C.s E') :
    C.operations.compH D E e = C.operations.compH D' E' e' := by
  subst hD hE
  rfl

/-- An isomorphism of equal objects goes to an isomorphism of equal objects. -/
theorem isEqToHom_map {X Y : K.Obj} (F : X ⟶ Y) {x y : X.carrier} (h : x = y) :
    IsEqToHom (F.toFunctor.map (eqToIso h).hom) :=
  IsEqToHom.map _ (h := ⟨h, rfl⟩)

/-- Composition is associative on morphisms into the composable pairs and the 1-cells. -/
theorem lift_comp_assoc (h : C.operations.hassocSrc = C.operations.hassocTgt) {X : K.Obj}
    (r : X ⟶ C.cells.H) (c : X ⟶ C.C₁) (h₀ : (r ≫ C.comp) ≫ C.t = c ≫ C.s)
    (h₁ : (r ≫ snd C.t C.s) ≫ C.t = c ≫ C.s)
    (h₂ : (r ≫ fst C.t C.s) ≫ C.t = (lift (r ≫ snd C.t C.s) c h₁ ≫ C.comp) ≫ C.s) :
    lift (r ≫ C.comp) c h₀ ≫ C.comp =
      lift (r ≫ fst C.t C.s) (lift (r ≫ snd C.t C.s) c h₁ ≫ C.comp) h₂ ≫ C.comp := by
  have := congrArg (fun k => (lift r c (by simpa using h₁) : X ⟶ C.operations.H₃) ≫ k) h
  simpa [Operations.hassocSrc, Operations.hassocTgt, comp_lift_assoc, comp_lift] using this

/-- Composition is associative on morphisms into the 1-cells. -/
theorem lift_lift_comp_assoc (h : C.operations.hassocSrc = C.operations.hassocTgt) {X : K.Obj}
    (a b c : X ⟶ C.C₁) (hab : a ≫ C.t = b ≫ C.s) (hbc : b ≫ C.t = c ≫ C.s)
    (h₁ : (lift a b hab ≫ C.comp) ≫ C.t = c ≫ C.s) (h₂ : a ≫ C.t = (lift b c hbc ≫ C.comp) ≫ C.s) :
    lift (lift a b hab ≫ C.comp) c h₁ ≫ C.comp = lift a (lift b c hbc ≫ C.comp) h₂ ≫ C.comp :=
  (C.lift_comp_assoc h (lift a b hab) c h₁ (by simpa using hbc) (by simpa using h₂)).trans (by simp)

theorem switchSrc_eq : C.operations.switchSrc = C.operations.switchTgt := by
  simp [Operations.switchSrc, Operations.switchTgt, Cells.lSource, Cells.rSource, comp_lift_assoc]

theorem flipSrc_eq : C.operations.flipSrc = C.operations.flipTgt := by
  simp [Operations.flipSrc, Operations.flipTgt, Cells.lSource, Cells.rSource, comp_lift_assoc]

include h in
theorem whiskerAssocRSrc_eq : C.operations.whiskerAssocRSrc = C.operations.whiskerAssocRTgt := by
  simp only [Operations.whiskerAssocRSrc, Operations.whiskerAssocRTgt, Cells.rSource,
    Category.comp_id, comp_lift_assoc, lift_fst, lift_snd]
  exact C.lift_lift_comp_assoc h _ _ _ _ _ _ _

include h in
theorem whiskerAssocLSrc_eq : C.operations.whiskerAssocLSrc = C.operations.whiskerAssocLTgt := by
  simp only [Operations.whiskerAssocLSrc, Operations.whiskerAssocLTgt, Cells.lSource,
    Category.comp_id, comp_lift_assoc, lift_fst, lift_snd]
  exact C.lift_comp_assoc h _ _ _ _ _

include h in
theorem whiskerAssocMSrc_eq : C.operations.whiskerAssocMSrc = C.operations.whiskerAssocMTgt := by
  simp only [Operations.whiskerAssocMSrc, Operations.whiskerAssocMTgt, Cells.lSource,
    Cells.rSource, Category.comp_id, comp_lift_assoc, lift_fst, lift_snd]
  exact C.lift_lift_comp_assoc h _ _ _ _ _ _ _

theorem passLSrc_eq : C.operations.passLSrc = C.operations.passLTgt := by
  simp only [Operations.passLSrc, Operations.passLTgt, Cells.lSource, Category.id_comp,
    Category.comp_id, comp_lift_assoc, lift_fst, lift_snd]
  exact C.id_comp

theorem passRSrc_eq : C.operations.passRSrc = C.operations.passRTgt := by
  simp only [Operations.passRSrc, Operations.passRTgt, Cells.rSource, Category.id_comp,
    Category.comp_id, comp_lift_assoc, lift_fst, lift_snd]
  exact C.comp_id

/-- The structure isomorphisms are equalities. -/
abbrev transformations : Transformations K where
  toOperations := C.operations
  topId _ := eqToIso rfl
  bottomId _ := eqToIso rfl
  vassoc _ _ _ _ _ := eqToIso rfl
  expandR _ _ _ := eqToIso rfl
  expandL _ _ _ := eqToIso rfl
  topId_source _ := isEqToHom_map _ _
  topId_target _ := isEqToHom_map _ _
  bottomId_source _ := isEqToHom_map _ _
  bottomId_target _ := isEqToHom_map _ _
  vassoc_source _ _ _ _ _ := isEqToHom_map _ _
  vassoc_target _ _ _ _ _ := isEqToHom_map _ _
  expandR_source _ _ _ := isEqToHom_map _ _
  expandR_target _ _ _ := isEqToHom_map _ _
  expandL_source _ _ _ := isEqToHom_map _ _
  expandL_target _ _ _ := isEqToHom_map _ _
  topId_isTwoIso := isTwoIso_of_eq (by simp [Operations.topIdSrc]) fun _ => isEqToHom_eqToIso _
  bottomId_isTwoIso := isTwoIso_of_eq (by simp [Operations.bottomIdSrc])
    fun _ => isEqToHom_eqToIso _
  vassoc_isTwoIso := isTwoIso_of_eq (by simp [Operations.vassocSrc, Operations.vassocTgt])
    fun _ => isEqToHom_eqToIso _
  expandR_isTwoIso := isTwoIso_of_eq
    (by simp [Operations.expandRSrc, Cells.rSource, comp_lift_assoc, lift_fst_snd])
    fun _ => isEqToHom_eqToIso _
  expandL_isTwoIso := isTwoIso_of_eq
    (by simp [Operations.expandLSrc, Cells.lSource, comp_lift_assoc, lift_fst_snd])
    fun _ => isEqToHom_eqToIso _
  dewhiskerR _ _ _ _ _ := eqToIso rfl
  dewhiskerL _ _ _ _ _ := eqToIso rfl
  switch _ _ _ := eqToIso rfl
  dewhiskerR_source _ _ _ _ _ := isEqToHom_map _ _
  dewhiskerR_target _ _ _ _ _ := isEqToHom_map _ _
  dewhiskerL_source _ _ _ _ _ := isEqToHom_map _ _
  dewhiskerL_target _ _ _ _ _ := isEqToHom_map _ _
  switch_source _ _ _ := isEqToHom_map _ _
  switch_target _ _ _ := isEqToHom_map _ _
  dewhiskerR_isTwoIso := isTwoIso_of_eq
    (by simp [Operations.dewhiskerRSrc, Operations.dewhiskerRTgt, Cells.rSource])
    fun _ => isEqToHom_eqToIso _
  dewhiskerL_isTwoIso := isTwoIso_of_eq
    (by simp [Operations.dewhiskerLSrc, Operations.dewhiskerLTgt, Cells.lSource, comp_lift_assoc])
    fun _ => isEqToHom_eqToIso _
  switch_isTwoIso := isTwoIso_of_eq C.switchSrc_eq fun _ => isEqToHom_eqToIso _
  whiskerAssocR D E F e e' := eqToIso (C.comp_assoc h D E F e e')
  whiskerAssocL D E F e e' := eqToIso (C.comp_assoc h D E F e e')
  whiskerAssocM D E F e e' := eqToIso (C.comp_assoc h D E F e e')
  hassoc D E F e e' := eqToIso (C.comp_assoc h D E F e e')
  hassoc_source _ _ _ _ _ := isEqToHom_map _ _
  hassoc_target _ _ _ _ _ := isEqToHom_map _ _
  whiskerAssocR_source _ _ _ _ _ :=
    isEqUpTo_of_isEqToHom rfl (isEqToHom_map _ _) (isEqToHom_eqToIso _)
  whiskerAssocL_source _ _ _ _ _ :=
    isEqUpTo_of_isEqToHom rfl (isEqToHom_map _ _) (isEqToHom_eqToIso _)
  whiskerAssocM_source _ _ _ _ _ :=
    isEqUpTo_of_isEqToHom rfl (isEqToHom_map _ _) (isEqToHom_eqToIso _)
  whiskerAssocR_target _ _ _ _ _ :=
    isEqUpTo_of_isEqToHom rfl (isEqToHom_map _ _) (isEqToHom_eqToIso _)
  whiskerAssocL_target _ _ _ _ _ :=
    isEqUpTo_of_isEqToHom rfl (isEqToHom_map _ _) (isEqToHom_eqToIso _)
  whiskerAssocM_target _ _ _ _ _ :=
    isEqUpTo_of_isEqToHom rfl (isEqToHom_map _ _) (isEqToHom_eqToIso _)
  whiskerAssocR_isTwoIso := isTwoIso_of_eq (C.whiskerAssocRSrc_eq h) fun _ => isEqToHom_eqToIso _
  whiskerAssocL_isTwoIso := isTwoIso_of_eq (C.whiskerAssocLSrc_eq h) fun _ => isEqToHom_eqToIso _
  whiskerAssocM_isTwoIso := isTwoIso_of_eq (C.whiskerAssocMSrc_eq h) fun _ => isEqToHom_eqToIso _
  hassoc_isTwoIso := isTwoIso_of_eq h fun _ => isEqToHom_eqToIso _
  passL D := eqToIso (C.idCell_comp D)
  passR D := eqToIso (C.comp_idCell D)
  swap _ := eqToIso rfl
  idExpandL _ _ _ := eqToIso rfl
  idExpandR _ _ _ := eqToIso rfl
  flip _ _ _ := eqToIso rfl
  passL_source _ := isEqToHom_map _ _
  passL_target _ := isEqToHom_map _ _
  passR_source _ := isEqToHom_map _ _
  passR_target _ := isEqToHom_map _ _
  swap_source _ := isEqToHom_map _ _
  swap_target _ := isEqToHom_map _ _
  idExpandL_source D _ _ := isEqUpTo_of_isEqToHom (C.comp_congr (C.idCell_comp D).symm rfl _ _)
    (isEqToHom_map _ _) (isEqToHom_eqToIso _)
  idExpandL_target _ _ _ := isEqToHom_map _ _
  idExpandR_source _ E _ := isEqUpTo_of_isEqToHom (C.comp_congr rfl (C.comp_idCell E).symm _ _)
    (isEqToHom_map _ _) (isEqToHom_eqToIso _).isoInv
  idExpandR_target _ _ _ := isEqToHom_map _ _
  flip_source D _ _ := isEqUpTo_of_isEqToHom (C.comp_congr (C.comp_idCell D).symm rfl _ _)
    (isEqToHom_map _ _) (isEqToHom_eqToIso _)
  flip_target _ _ _ := isEqToHom_map _ _
  passL_isTwoIso := isTwoIso_of_eq C.passLSrc_eq fun _ => isEqToHom_eqToIso _
  passR_isTwoIso := isTwoIso_of_eq C.passRSrc_eq fun _ => isEqToHom_eqToIso _
  swap_isTwoIso := isTwoIso_of_eq rfl fun _ => isEqToHom_eqToIso _
  idExpandL_isTwoIso := isTwoIso_of_eq
    (by simp [Operations.idExpandLSrc, Cells.rSource, comp_lift_assoc, lift_fst_snd])
    fun _ => isEqToHom_eqToIso _
  idExpandR_isTwoIso := isTwoIso_of_eq
    (by simp [Operations.idExpandRSrc, Cells.lSource, comp_lift_assoc, lift_fst_snd])
    fun _ => isEqToHom_eqToIso _
  flip_isTwoIso := isTwoIso_of_eq C.flipSrc_eq fun _ => isEqToHom_eqToIso _

instance (a) : IsEqToHom ((C.transformations h).topId a).hom :=
  isEqToHom_eqToIso _

instance (a) : IsEqToHom ((C.transformations h).bottomId a).hom :=
  isEqToHom_eqToIso _

instance (a b c d e) : IsEqToHom ((C.transformations h).vassoc a b c d e).hom :=
  isEqToHom_eqToIso _

instance (a b c) : IsEqToHom ((C.transformations h).expandR a b c).hom :=
  isEqToHom_eqToIso _

instance (a b c) : IsEqToHom ((C.transformations h).expandL a b c).hom :=
  isEqToHom_eqToIso _

instance (a b c d e) : IsEqToHom ((C.transformations h).dewhiskerR a b c d e).hom :=
  isEqToHom_eqToIso _

instance (a b c d e) : IsEqToHom ((C.transformations h).dewhiskerL a b c d e).hom :=
  isEqToHom_eqToIso _

instance (a b c) : IsEqToHom ((C.transformations h).switch a b c).hom :=
  isEqToHom_eqToIso _

instance (a b c d e) : IsEqToHom ((C.transformations h).whiskerAssocR a b c d e).hom :=
  isEqToHom_eqToIso _

instance (a b c d e) : IsEqToHom ((C.transformations h).whiskerAssocL a b c d e).hom :=
  isEqToHom_eqToIso _

instance (a b c d e) : IsEqToHom ((C.transformations h).whiskerAssocM a b c d e).hom :=
  isEqToHom_eqToIso _

instance (a b c d e) : IsEqToHom ((C.transformations h).hassoc a b c d e).hom :=
  isEqToHom_eqToIso _

instance (a) : IsEqToHom ((C.transformations h).passL a).hom :=
  isEqToHom_eqToIso _

instance (a) : IsEqToHom ((C.transformations h).passR a).hom :=
  isEqToHom_eqToIso _

instance (a) : IsEqToHom ((C.transformations h).swap a).hom :=
  isEqToHom_eqToIso _

instance (a b c) : IsEqToHom ((C.transformations h).idExpandL a b c).hom :=
  isEqToHom_eqToIso _

instance (a b c) : IsEqToHom ((C.transformations h).idExpandR a b c).hom :=
  isEqToHom_eqToIso _

instance (a b c) : IsEqToHom ((C.transformations h).flip a b c).hom :=
  isEqToHom_eqToIso _

theorem verticalCoherence : VerticalCoherence (C.transformations h) := by
  constructor <;> (repeat intro _) <;> exact agree_of_isEqToHom _ _ _ _

theorem compositionCoherence : CompositionCoherence (C.transformations h) := by
  constructor <;> (repeat intro _) <;> exact agree_of_isEqToHom _ _ _ _

theorem associatorCoherence : AssociatorCoherence (C.transformations h) := by
  constructor <;> (repeat intro _) <;> exact agree_of_isEqToHom _ _ _ _

theorem pentagonCoherence : PentagonCoherence (C.transformations h) := by
  constructor <;> (repeat intro _) <;> exact agree_of_isEqToHom _ _ _ _

theorem passCoherence : PassCoherence (C.transformations h) := by
  constructor <;> (repeat intro _) <;> exact agree_of_isEqToHom _ _ _ _

theorem switchIdentityCoherence : SwitchIdentityCoherence (C.transformations h) := by
  constructor <;> (repeat intro _) <;> exact agree_of_isEqToHom _ _ _ _

theorem identityExpansionCoherence : IdentityExpansionCoherence (C.transformations h) := by
  constructor <;> (repeat intro _) <;> exact agree_of_isEqToHom _ _ _ _

/-- Identities of 1-cells are invertible. -/
theorem isInvertibleFamily_id : IsInvertibleFamily (C.transformations h) (𝟙 C.C₁) :=
  ⟨𝟙 C.C₁, rfl, rfl, fun _ => eqToIso rfl, fun _ => eqToIso rfl,
    isTwoIso_of_eq (by simp) fun _ => isEqToHom_eqToIso _,
    isTwoIso_of_eq (by simp) fun _ => isEqToHom_eqToIso _,
    fun _ => isEqToHom_map _ _, fun _ => isEqToHom_map _ _, fun _ => isEqToHom_map _ _,
    fun _ => isEqToHom_map _ _, fun _ => ⟨agree_of_isEqToHom _ _ _ _, agree_of_isEqToHom _ _ _ _⟩⟩

/-- A category object as a dicategory object whose 2-cells are the identities of its 1-cells. -/
def dicategory : Dicategory K where
  toTransformations := C.transformations h
  leftId_invertible := C.isInvertibleFamily_id h
  rightId_invertible := C.isInvertibleFamily_id h
  vertical := C.verticalCoherence h
  composition := C.compositionCoherence h
  associator := C.associatorCoherence h
  pentagon := C.pentagonCoherence h
  pass := C.passCoherence h
  switchIdentity := C.switchIdentityCoherence h
  identityExpansion := C.identityExpansionCoherence h

end CategoryObject

end FurtherNotions.CategoryObjects
