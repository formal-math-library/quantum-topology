/-
A bicategory of bordisms maps to the oriented bordism bicategory.
-/
import Canon.Bordism.Bicategory
import Canon.Bordism.CobBicat
import Canon.Lemmas.Bordism.BordismBicatCells
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.Bordism.Oriented.UnitorFibres

/-!
# The laws of a bicategory of bordisms give back the bordism bicategory

If the cells of a bicategory `C` are bordisms (`BordismB.BicategoryCells`), then reading each cell
as its manifold, bordism or class is a pseudofunctor to `Oriented.CobBicat m`: its comparisons of
composites and of identities are the mapping cylinders of the diffeomorphisms which respect the
two pieces, respectively the collars.  So a structure whose three assignments are bijective is
the bordism bicategory up to isomorphism of bicategories.

## Main definitions

* `FurtherTheory.toCobBicat K`: the pseudofunctor.

## Main results

* `FurtherTheory.toCobBicat_mapComp`: the comparison of composites respects the two pieces.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory Set BordismB Oriented Oriented.CobBicat

noncomputable section

namespace FurtherTheory

open TwoBordism (Class)

variable {m : ℕ} {C : Type 1} [Bicategory.{1, 1} C] {obj : C → ClosedOrientedManifold m}
  {hom : ∀ {a b : C}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : BicategoryCells m C obj hom hom₂) {a b c d : C}

/-- There is an isomorphism from the bordism of a composite onto the gluing which respects the
two pieces. -/
theorem exists_compDiffeo (f : a ⟶ b) (g : b ⟶ c) :
    ∃ p : CollarDiffeo (hom (f ≫ g)) (glue (hom f) (hom g)),
      (∀ w, p (K.inl f g w) = glueL (hom f) (hom g) w) ∧
        ∀ w, p (K.inr f g w) = glueR (hom f) (hom g) w :=
  (K.isGluing f g).exists_collarDiffeo (isGluing_glueL_glueR (hom f) (hom g))
    (CollarDiffeo.refl _) (CollarDiffeo.refl _)

/-- The isomorphism from the bordism of a composite onto the gluing. -/
def compDiffeo (f : a ⟶ b) (g : b ⟶ c) : CollarDiffeo (hom (f ≫ g)) (glue (hom f) (hom g)) :=
  (exists_compDiffeo K f g).choose

/-- The comparison of a composite is the identity on the first piece. -/
theorem compDiffeo_inl (f : a ⟶ b) (g : b ⟶ c) (w : (hom f).carrier) :
    compDiffeo K f g (K.inl f g w) = glueL (hom f) (hom g) w :=
  (exists_compDiffeo K f g).choose_spec.1 w

/-- The comparison of a composite is the identity on the second piece. -/
theorem compDiffeo_inr (f : a ⟶ b) (g : b ⟶ c) (w : (hom g).carrier) :
    compDiffeo K f g (K.inr f g w) = glueR (hom f) (hom g) w :=
  (exists_compDiffeo K f g).choose_spec.2 w

include K in
/-- There is an isomorphism from the bordism of an identity onto the cylinder which is the
identity in the coordinates of the products. -/
theorem exists_idDiffeo (a : C) :
    ∃ p : CollarDiffeo (hom (𝟙 a)) (cylinder (obj a)),
      (∀ q, p ((hom (𝟙 a)).inCollar q) = (cylinder (obj a)).inCollar q) ∧
        ∀ q, p ((hom (𝟙 a)).outCollar q) = (cylinder (obj a)).outCollar q := by
  obtain ⟨k, hk⟩ := K.hom_id a
  have h := isProduct_cylinderChart (obj a)
  have hi : ∀ q, (k.symm.trans (cylinderDiffeomorph (obj a)).symm) ((hom (𝟙 a)).inCollar q) =
      (cylinder (obj a)).inCollar q := fun q => by
    rw [hk.collars_eq.1, h.collars_eq.1]
    exact congrArg (cylinderDiffeomorph (obj a)).symm (k.symm_apply_apply _)
  have ho : ∀ q, (k.symm.trans (cylinderDiffeomorph (obj a)).symm) ((hom (𝟙 a)).outCollar q) =
      (cylinder (obj a)).outCollar q := by
    rintro ⟨t, x⟩
    refine (congrArg _ (hk.collars_eq.2 t x)).trans (Eq.trans ?_ (h.collars_eq.2 t x).symm)
    exact congrArg (cylinderDiffeomorph (obj a)).symm (k.symm_apply_apply _)
  exact ⟨⟨k.symm.trans (cylinderDiffeomorph (obj a)).symm,
    hk.1.diffeomorph_symm.diffeomorph_trans h.1, ⟨1, one_pos, fun q _ => hi q⟩,
    ⟨1, one_pos, fun q _ => ho q⟩⟩, hi, ho⟩

/-- The isomorphism from the bordism of an identity onto the cylinder. -/
def idDiffeo (a : C) : CollarDiffeo (hom (𝟙 a)) (cylinder (obj a)) :=
  (exists_idDiffeo K a).choose

/-- The isomorphism of an identity carries the collars to the collars of the cylinder. -/
theorem idDiffeo_collars (a : C) :
    (∀ q, idDiffeo K a ((hom (𝟙 a)).inCollar q) = (cylinder (obj a)).inCollar q) ∧
      ∀ q, idDiffeo K a ((hom (𝟙 a)).outCollar q) = (cylinder (obj a)).outCollar q :=
  (exists_idDiffeo K a).choose_spec

/-- A whiskered 2-cell is read as the whiskered class, between the gluings. -/
theorem hom₂_hcomp {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    Class.vcomp (hom₂ ((η ▷ g) ≫ (f' ◁ θ))) (Class.ofDiffeo (compDiffeo K f' g')) =
      Class.vcomp (Class.ofDiffeo (compDiffeo K f g)) (Class.hglue (hom₂ η) (hom₂ θ)) := by
  refine Eq.trans (congrArg (Class.vcomp · _) ((K.isHComp η θ).eq_hcomp (K.isGluing f g)
    (K.isGluing f' g'))) ?_
  exact Class.hcomp_comm_ofDiffeo _ _ _ _ (compDiffeo K f g) (compDiffeo_inl K f g)
    (compDiffeo_inr K f g) (compDiffeo K f' g') (compDiffeo_inl K f' g') (compDiffeo_inr K f' g')
    _ _

/-- The associator is read as the associator of the gluings. -/
theorem hom₂_associator (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Class.vcomp (hom₂ (α_ f g h).hom) (Class.vcomp (Class.ofDiffeo (compDiffeo K f (g ≫ h)))
      (Class.hglue (Class.id (hom f)) (Class.ofDiffeo (compDiffeo K g h)))) =
    Class.vcomp (Class.ofDiffeo (compDiffeo K (f ≫ g) h))
      (Class.vcomp (Class.hglue (Class.ofDiffeo (compDiffeo K f g)) (Class.id (hom h)))
        (Class.ofDiffeo (assocDiffeo (hom f) (hom g) (hom h)))) := by
  obtain ⟨Θ, hΘ, h₁, h₂, h₃⟩ := K.associator f g h
  obtain ⟨P, hP, hc⟩ := hΘ.exists_eq_ofDiffeo
  rw [hc, ← Class.ofDiffeo_refl, ← Class.ofDiffeo_refl, Class.hglue_ofDiffeo,
    Class.hglue_ofDiffeo]
  simp only [Class.vcomp_ofDiffeo]
  refine congrArg Class.ofDiffeo ((K.isGluing (f ≫ g) h).collarDiffeo_ext (fun p => ?_)
    fun r => ?_)
  · rcases (K.isGluing f g).exists_eq p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · simp [hP, h₁, compDiffeo_inl]
    · simp [hP, h₂, compDiffeo_inl, compDiffeo_inr]
  · simp [hP, h₃, compDiffeo_inr]

/-- The left unitor is read as the unitor which pushes the cylinder into the incoming collar. -/
theorem hom₂_leftUnitor (f : a ⟶ b) :
    hom₂ (λ_ f).hom = Class.vcomp (Class.ofDiffeo (compDiffeo K (𝟙 a) f))
      (Class.vcomp (Class.hglue (Class.ofDiffeo (idDiffeo K a)) (Class.id (hom f)))
        (Class.ofDiffeo (leftUnitDiffeo (hom f) 1 one_pos))) := by
  obtain ⟨Θ, hΘ, ⟨ε, -, hfix⟩, hline⟩ := K.leftUnitor f
  obtain ⟨P, hP, hc⟩ := hΘ.exists_eq_ofDiffeo
  rw [hc, ← Class.ofDiffeo_refl, Class.hglue_ofDiffeo]
  simp only [Class.vcomp_ofDiffeo]
  obtain ⟨σ, β, b₁, b₂, b₃⟩ := exists_leftUnitDiffeo_form (M := obj a) (N := obj b) (hom f) one_pos
  obtain ⟨k, hk⟩ := K.hom_id a
  have hi := idDiffeo_collars K a
  have hC : ∀ t x,
      (∃ u, cylinderDiffeomorph (obj a) ((cylinder (obj a)).inCollar (t, x)) = (u, x)) ∧
      ∃ u, cylinderDiffeomorph (obj a) ((cylinder (obj a)).outCollar (t, x)) = (u, x) := fun t x =>
    ⟨⟨_, (congrArg _ ((isProduct_cylinderChart (obj a)).collars_eq.1 (t, x))).trans
        ((cylinderDiffeomorph (obj a)).apply_symm_apply _)⟩,
      ⟨_, (congrArg _ ((isProduct_cylinderChart (obj a)).collars_eq.2 t x)).trans
        ((cylinderDiffeomorph (obj a)).apply_symm_apply _)⟩⟩
  set Q := (compDiffeo K (𝟙 a) f).trans
    ((glueDiffeo (idDiffeo K a) (CollarDiffeo.refl (hom f))).trans
      (leftUnitDiffeo (hom f) 1 one_pos))
  have hQl : ∀ t x,
      (∃ t', Q (K.inl (𝟙 a) f ((hom (𝟙 a)).inCollar (t, x))) = (hom f).inCollar (t', x)) ∧
      (∃ t', Q (K.inl (𝟙 a) f ((hom (𝟙 a)).outCollar (t, x))) = (hom f).inCollar (t', x)) ∧
      ∃ t', Q (K.inr (𝟙 a) f ((hom f).inCollar (t, x))) = (hom f).inCollar (t', x) := by
    intro t x
    obtain ⟨⟨u, hu⟩, v, hv⟩ := hC t x
    exact ⟨⟨β u, by simp [Q, compDiffeo_inl, hi.1, b₁, hu]⟩,
      ⟨β v, by simp [Q, compDiffeo_inl, hi.2, b₁, hv]⟩,
      ⟨σ t, by simp [Q, compDiffeo_inr, b₂]⟩⟩
  have hl : ∀ t x,
      (∃ t', P (K.inl (𝟙 a) f ((hom (𝟙 a)).inCollar (t, x))) = (hom f).inCollar (t', x)) ∧
      (∃ t', P (K.inl (𝟙 a) f ((hom (𝟙 a)).outCollar (t, x))) = (hom f).inCollar (t', x)) ∧
      ∃ t', P (K.inr (𝟙 a) f ((hom f).inCollar (t, x))) = (hom f).inCollar (t', x) :=
    fun t x => by simpa only [hP] using hline t x
  have h := exists_fibres_of_squeezes (T := 1) (T' := ε) (hom f).isOpenEmbedding_inCollar
    (K.isGluing (𝟙 a) f).continuous_left
    ((union_comm _ _).trans (K.isGluing (𝟙 a) f).range_union)
    (dense_range_collars_of_chart k hk.2.1 hk.2.2) Q.toDiffeomorph.toEquiv P.toDiffeomorph.toEquiv
    Q.toDiffeomorph.continuous P.toDiffeomorph.continuous
    (by
      rintro _ (⟨⟨t, x⟩, rfl⟩ | ⟨⟨t, x⟩, rfl⟩)
      · exact ⟨x, (hQl t x).1, (hl t x).1⟩
      · exact ⟨x, (hQl t x).2.1, (hl t x).2.1⟩)
    (fun t x => (hQl t x).2.2) (fun w hw => by simp [Q, compDiffeo_inr, b₃ w hw])
    (fun t x => (hl t x).2.2) fun w hw => (hP _).trans (hfix w hw)
  exact Class.ofDiffeo_eq_of_inFibres Q P h.1 h.2

/-- The right unitor is read as the unitor which pushes the cylinder into the outgoing collar. -/
theorem hom₂_rightUnitor (f : a ⟶ b) :
    hom₂ (ρ_ f).hom = Class.vcomp (Class.ofDiffeo (compDiffeo K f (𝟙 b)))
      (Class.vcomp (Class.hglue (Class.id (hom f)) (Class.ofDiffeo (idDiffeo K b)))
        (Class.ofDiffeo (rightUnitDiffeo (hom f) 1 one_pos))) := by
  obtain ⟨Θ, hΘ, ⟨ε, -, hfix⟩, hline⟩ := K.rightUnitor f
  obtain ⟨P, hP, hc⟩ := hΘ.exists_eq_ofDiffeo
  rw [hc, ← Class.ofDiffeo_refl, Class.hglue_ofDiffeo]
  simp only [Class.vcomp_ofDiffeo]
  obtain ⟨σ, β, a₁, a₂, a₃⟩ :=
    exists_rightUnitDiffeo_form (M := obj a) (N := obj b) (hom f) one_pos
  obtain ⟨k, hk⟩ := K.hom_id b
  have hi := idDiffeo_collars K b
  have hC : ∀ t x,
      (∃ u, cylinderDiffeomorph (obj b) ((cylinder (obj b)).inCollar (t, x)) = (u, x)) ∧
      ∃ u, cylinderDiffeomorph (obj b) ((cylinder (obj b)).outCollar (t, x)) = (u, x) := fun t x =>
    ⟨⟨_, (congrArg _ ((isProduct_cylinderChart (obj b)).collars_eq.1 (t, x))).trans
        ((cylinderDiffeomorph (obj b)).apply_symm_apply _)⟩,
      ⟨_, (congrArg _ ((isProduct_cylinderChart (obj b)).collars_eq.2 t x)).trans
        ((cylinderDiffeomorph (obj b)).apply_symm_apply _)⟩⟩
  set Q := (compDiffeo K f (𝟙 b)).trans
    ((glueDiffeo (CollarDiffeo.refl (hom f)) (idDiffeo K b)).trans
      (rightUnitDiffeo (hom f) 1 one_pos))
  have hQl : ∀ t y,
      (∃ t', Q (K.inl f (𝟙 b) ((hom f).outCollar (t, y))) = (hom f).outCollar (t', y)) ∧
      (∃ t', Q (K.inr f (𝟙 b) ((hom (𝟙 b)).inCollar (t, y))) = (hom f).outCollar (t', y)) ∧
      ∃ t', Q (K.inr f (𝟙 b) ((hom (𝟙 b)).outCollar (t, y))) = (hom f).outCollar (t', y) := by
    intro t y
    obtain ⟨⟨u, hu⟩, v, hv⟩ := hC t y
    exact ⟨⟨σ t, by simp [Q, compDiffeo_inl, a₂]⟩,
      ⟨β u, by simp [Q, compDiffeo_inr, hi.1, a₁, hu]⟩,
      ⟨β v, by simp [Q, compDiffeo_inr, hi.2, a₁, hv]⟩⟩
  have hl : ∀ t y,
      (∃ t', P (K.inl f (𝟙 b) ((hom f).outCollar (t, y))) = (hom f).outCollar (t', y)) ∧
      (∃ t', P (K.inr f (𝟙 b) ((hom (𝟙 b)).inCollar (t, y))) = (hom f).outCollar (t', y)) ∧
      ∃ t', P (K.inr f (𝟙 b) ((hom (𝟙 b)).outCollar (t, y))) = (hom f).outCollar (t', y) :=
    fun t y => by simpa only [hP] using hline t y
  have h := exists_fibres_of_squeezes (T := 1) (T' := ε) (hom f).isOpenEmbedding_outCollar
    (K.isGluing f (𝟙 b)).continuous_right (K.isGluing f (𝟙 b)).range_union
    (dense_range_collars_of_chart k hk.2.1 hk.2.2) Q.toDiffeomorph.toEquiv P.toDiffeomorph.toEquiv
    Q.toDiffeomorph.continuous P.toDiffeomorph.continuous
    (by
      rintro _ (⟨⟨t, y⟩, rfl⟩ | ⟨⟨t, y⟩, rfl⟩)
      · exact ⟨y, (hQl t y).2.1, (hl t y).2.1⟩
      · exact ⟨y, (hQl t y).2.2, (hl t y).2.2⟩)
    (fun t y => (hQl t y).1) (fun w hw => by simp [Q, compDiffeo_inl, a₃ w hw])
    (fun t y => (hl t y).1) fun w hw => (hP _).trans (hfix w hw)
  exact Class.ofDiffeo_eq_of_outFibres Q P h.1 h.2

/-- The pseudofunctor which reads each cell as its manifold, bordism or class. -/
def toCobBicat : C ⥤ᵖ CobBicat m where
  obj a := of (obj a)
  map f := hom f
  map₂ η := hom₂ η
  map₂_id f := K.hom₂_id f
  map₂_comp η θ := (K.isVComp η θ).eq_vcomp
  mapId a := mapCyl (X := of (obj a)) (Y := of (obj a)) (idDiffeo K a)
  mapComp {a b c} f g := mapCyl (X := of (obj a)) (Y := of (obj c)) (compDiffeo K f g)
  map₂_whisker_left {a b c} f {g h} η := by
    refine TwoBordism.Class.eq_vcomp_vcomp_ofDiffeo_symm ?_
    refine Eq.trans ?_ ((hom₂_hcomp K (𝟙 f) η).trans ?_)
    · rw [id_whiskerRight, Category.id_comp]
    · rw [K.hom₂_id]
      rfl
  map₂_whisker_right {a b c} {f g} η h := by
    refine TwoBordism.Class.eq_vcomp_vcomp_ofDiffeo_symm ?_
    refine Eq.trans ?_ ((hom₂_hcomp K η (𝟙 h)).trans ?_)
    · rw [Bicategory.whiskerLeft_id, Category.comp_id]
    · rw [K.hom₂_id]
      rfl
  map₂_associator {a b c d} f g h := by
    change hom₂ (α_ f g h).hom = Class.vcomp (Class.ofDiffeo (compDiffeo K (f ≫ g) h))
      (Class.vcomp (Class.hglue (Class.ofDiffeo (compDiffeo K f g)) (Class.id (hom h)))
        (Class.vcomp (Class.ofDiffeo (assocDiffeo (hom f) (hom g) (hom h)))
          (Class.vcomp (Class.hglue (Class.id (hom f)) (Class.ofDiffeo (compDiffeo K g h).symm))
            (Class.ofDiffeo (compDiffeo K f (g ≫ h)).symm))))
    simp only [← Class.vcomp_assoc]
    rw [Class.vcomp_assoc (Class.ofDiffeo (compDiffeo K (f ≫ g) h)) _ _, ← hom₂_associator K f g h]
    simp only [Class.vcomp_assoc]
    rw [← Class.vcomp_assoc (Class.hglue (Class.id (hom f)) _), ← Class.hglue_vcomp,
      Class.vcomp_id, Class.vcomp_ofDiffeo_symm, Class.hglue_id_id, Class.id_vcomp,
      Class.vcomp_ofDiffeo_symm, Class.vcomp_id]
  map₂_left_unitor f := hom₂_leftUnitor K f
  map₂_right_unitor f := hom₂_rightUnitor K f

/-- The comparison of composites of `FurtherTheory.toCobBicat` is the mapping cylinder of the
diffeomorphism onto the gluing which respects the two pieces. -/
theorem toCobBicat_mapComp (f : a ⟶ b) (g : b ⟶ c) :
    ∃ Θ : (hom (f ≫ g)).carrier → (glue (hom f) (hom g)).carrier,
      TwoBordism.Class.IsMappingCylinder (M := obj a) (N := obj c)
        ((toCobBicat K).mapComp f g).hom Θ ∧
      (∀ p, Θ (K.inl f g p) = glueL (hom f) (hom g) p) ∧
      ∀ q, Θ (K.inr f g q) = glueR (hom f) (hom g) q :=
  ⟨compDiffeo K f g, isMappingCylinder_ofDiffeo (compDiffeo K f g), compDiffeo_inl K f g,
    compDiffeo_inr K f g⟩

end FurtherTheory
