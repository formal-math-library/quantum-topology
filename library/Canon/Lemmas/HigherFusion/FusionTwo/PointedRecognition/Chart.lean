/-
Objects with coordinates and the bicategory that they form.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Legs
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Realisation
import Canon.Lemmas.Semisimple.AdditiveExtension

/-!
# Charts

A chart is an object of a linear bicategory with legs over a graded 2-vector space, its shape.
For a member `X g` of the family the 1-morphisms `X g ⟶ a` are then the functors from the point
in degree `g` to the shape. A lift between charts is a 1-morphism with a functor between the
shapes that acts in the same way on these, and a cell is a pair of compatible 2-morphisms. Charts,
lifts and cells form a bicategory, and a cell is determined by either of its two parts.

## Main definitions and results

* `HigherFusion.Chart`, `HigherFusion.Chart.Lift`, `HigherFusion.Chart.Cell`: the data.
* `HigherFusion.Chart.Cell.exists_of_shape`, `HigherFusion.Chart.Cell.exists_of_hom`: each part
  extends uniquely.
* `HigherFusion.Chart.instBicategory`: the bicategory.
-/

universe z w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion

variable {k : Type z} [Field k] {G : Type}

namespace GradedTwoVect

/-- The graded 2-vector space with one summand, in degree `g`. -/
@[implicit_reducible]
def point (g : G) : GradedTwoVect k G := ⟨Unit, fun _ => g⟩

variable {A B : GradedTwoVect k G}

/-- The place in `A` of a summand of degree `g`, seen from the point in degree `g`. -/
@[implicit_reducible]
def pointPlace (x : A.ι) {g : G} (h : A.deg x = g) : Place (point g) A := ⟨((), x), h⟩

/-- A natural transformation is determined by its whiskerings with the summands. -/
theorem eq_of_whiskerLeft_point {φ ψ : A ⟶ B} {η θ : φ ⟶ ψ}
    (h : ∀ x, single (pointPlace x rfl) ◁ η = single (pointPlace x rfl) ◁ θ) : η = θ := by
  ext b c
  by_cases hs : φ.src b = ψ.src c
  · have h' := congrArg (fun t => t.mat
      (Meet.mk (f := single (pointPlace (φ.src b) rfl)) (g := φ) () b rfl)
      (Meet.mk (f := single (pointPlace (φ.src b) rfl)) (g := ψ) () c hs)) (h (φ.src b))
    simp only [whiskerLeft_mat] at h'
    simpa using h'
  · rw [η.mat_eq_zero b c (fun e => hs e.1), θ.mat_eq_zero b c (fun e => hs e.1)]

/-- Natural transformations on the summands assemble to one. -/
theorem exists_whiskerLeft_point {φ ψ : A ⟶ B}
    (m : ∀ x, single (pointPlace x rfl) ≫ φ ⟶ single (pointPlace x rfl) ≫ ψ) :
    ∃ η : φ ⟶ ψ, ∀ x, single (pointPlace x rfl) ◁ η = m x := by
  refine ⟨⟨fun b c => if h : φ.src b = ψ.src c then
      (m (φ.src b)).mat (Meet.mk (f := single (pointPlace (φ.src b) rfl)) (g := φ) () b rfl)
        (Meet.mk (f := single (pointPlace (φ.src b) rfl)) (g := ψ) () c h) else 0,
    fun b c hne => ?_⟩, fun x => hom₂_ext fun p q => ?_⟩
  · dsimp only
    split_ifs with h
    · exact (m (φ.src b)).mat_eq_zero _ _ fun e => hne ⟨h, e.2⟩
    · rfl
  · obtain ⟨⟨u, b⟩, hb⟩ := p
    obtain ⟨⟨u', c⟩, hc⟩ := q
    change x = φ.src b at hb
    change x = ψ.src c at hc
    subst hb
    rw [whiskerLeft_mat, if_pos (Subsingleton.elim (α := Unit) u u')]
    change dite _ _ _ = _
    rw [dif_pos hc]
    rfl

end GradedTwoVect

open GradedTwoVect

variable {D : Type u} [Bicategory.{w, v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)]

variable (k) in
/-- An object with legs over a graded 2-vector space. -/
structure Chart (X : G → D) where
  /-- The graded 2-vector space. -/
  shape : GradedTwoVect k G
  /-- The object. -/
  obj : D
  /-- The legs. -/
  legs : Legs X shape obj

namespace Chart

variable {X : G → D} [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] (A B C : Chart k X)

/-- The 1-morphism from a member given by a functor from the point of its degree. -/
@[implicit_reducible]
def eval (g : G) : (point g ⟶ A.shape) ⥤ (X g ⟶ A.obj) :=
  realisation fun p : Place (point g) A.shape => A.legs.legAt p.1.2 p.2

/-- The value at a single vector is the leg. -/
def evalSingle (x : A.shape.ι) {g : G} (h : A.shape.deg x = g) :
    (A.eval g).obj (single (pointPlace x h)) ≅ A.legs.legAt x h :=
  realisationSingle _ (pointPlace x h)

/-- The value at the vector of a summand is its leg. -/
def evalLeg (x : A.shape.ι) :
    (A.eval (A.shape.deg x)).obj (single (pointPlace x rfl)) ≅ A.legs.leg x :=
  A.evalSingle x rfl

/-- A 1-morphism of charts with a functor between the shapes acting in the same way. -/
structure Lift where
  /-- The 1-morphism. -/
  hom : A.obj ⟶ B.obj
  /-- The functor between the shapes. -/
  shape : A.shape ⟶ B.shape
  /-- The two actions agree at a functor out of a point. -/
  sq : ∀ {g : G} (u : point g ⟶ A.shape),
    (A.eval g).obj u ≫ hom ≅ (B.eval g).obj (u ≫ shape)
  /-- The agreement is natural. -/
  sq_natural : ∀ {g : G} {u u' : point g ⟶ A.shape} (ζ : u ⟶ u'),
    (A.eval g).map ζ ▷ hom ≫ (sq u').hom = (sq u).hom ≫ (B.eval g).map (ζ ▷ shape)

instance (g : G) : (A.eval g).Additive := inferInstanceAs (realisation _).Additive

variable {A B C}

/-- A pair of compatible 2-morphisms between lifts. -/
@[ext]
structure Cell (p q : Lift A B) where
  /-- The 2-morphism. -/
  hom : p.hom ⟶ q.hom
  /-- The natural transformation between the functors of shapes. -/
  shape : p.shape ⟶ q.shape
  /-- The two agree. -/
  over (g : G) (u : point g ⟶ A.shape) :
    (A.eval g).obj u ◁ hom ≫ (q.sq u).hom = (p.sq u).hom ≫ (B.eval g).map (u ◁ shape)

section Unique

variable [LocallyLinear k D] (hX : IsSimpleFamily k X)
include hX

variable (A) in
theorem isEquivalence_eval (g : G) : (A.eval g).IsEquivalence := by
  refine isEquivalence_realisation (fun p q hpq => ?_) (fun p => A.legs.id_legAt_ne_zero hX _ _)
    (fun p φ => A.legs.exists_smul_legAt hX _ _ φ) fun u => ?_
  · exact A.legs.homOrthogonal_legAt g
      (show (⟨p.1.2, p.2⟩ : {x // A.shape.deg x = g}) ≠ ⟨q.1.2, q.2⟩ from fun h =>
        hpq (Subtype.ext (Prod.ext rfl (congrArg Subtype.val h))))
  · obtain ⟨d⟩ := A.legs.nonempty_decomposition hX u
    exact ⟨⟨d.n, fun j => pointPlace (d.idx j).1 (d.idx j).2, d.ι, d.π, d.ι_π, d.ι_π_ne,
      d.total⟩⟩

/-- A cell is determined by its 2-morphism. -/
theorem Cell.ext_hom {p q : Lift A B} {η θ : Cell p q} (h : η.hom = θ.hom) : η = θ := by
  refine Cell.ext h (eq_of_whiskerLeft_point fun x => ?_)
  have := B.isEquivalence_eval hX (A.shape.deg x)
  refine (B.eval _).map_injective ((cancel_epi (p.sq (single (pointPlace x rfl))).hom).1 ?_)
  rw [← η.over, ← θ.over, h]

omit hX in
/-- A cell is determined by the natural transformation between the functors of shapes. -/
theorem Cell.ext_shape {p q : Lift A B} {η θ : Cell p q} (h : η.shape = θ.shape) : η = θ := by
  refine Cell.ext (A.legs.eq_of_whiskerLeft fun x => ?_) h
  have h' : (A.eval _).obj (single (pointPlace x rfl)) ◁ η.hom =
      (A.eval _).obj (single (pointPlace x rfl)) ◁ θ.hom := by
    rw [← cancel_mono (q.sq (single (pointPlace x rfl))).hom, η.over, θ.over, h]
  rw [← cancel_epi ((A.evalLeg x).hom ▷ p.hom)]
  exact (whisker_exchange _ _).symm.trans
    ((congrArg (· ≫ _) h').trans (whisker_exchange _ _))

/-- Every natural transformation between the functors of shapes is part of a cell. -/
theorem Cell.exists_of_shape (p q : Lift A B) (ξ : p.shape ⟶ q.shape) :
    ∃ η : Cell p q, η.shape = ξ := by
  obtain ⟨η, hη⟩ := A.legs.exists_whiskerLeft hX fun x =>
    (A.evalLeg x).inv ▷ p.hom ≫ (p.sq (single (pointPlace x rfl))).hom ≫
      (B.eval _).map (single (pointPlace x rfl) ◁ ξ) ≫ (q.sq (single (pointPlace x rfl))).inv ≫
      (A.evalLeg x).hom ▷ q.hom
  refine ⟨⟨η, ξ, fun g u => ?_⟩, rfl⟩
  have hs : ∀ P : Place (point g) A.shape, (A.eval g).obj (single P) ◁ η ≫ (q.sq (single P)).hom =
      (p.sq (single P)).hom ≫ (B.eval g).map (single P ◁ ξ) := by
    intro P
    obtain ⟨⟨⟨⟩, x⟩, h⟩ := P
    change A.shape.deg x = g at h
    subst h
    have h' : (A.eval _).obj (single (pointPlace x rfl)) ◁ η =
        (A.evalLeg x).hom ▷ p.hom ≫ A.legs.leg x ◁ η ≫
          (A.evalLeg x).inv ▷ q.hom := by
      rw [← whisker_exchange_assoc]
      rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
    change (A.eval _).obj (single (pointPlace x rfl)) ◁ η ≫
        (q.sq (single (pointPlace x rfl))).hom =
      (p.sq (single (pointPlace x rfl))).hom ≫ (B.eval _).map (single (pointPlace x rfl) ◁ ξ)
    rw [h', hη]
    simp
  obtain ⟨d⟩ := nonempty_decomposition u
  have := postcomp_additive k (X g) p.hom
  refine d.hom_ext_of_map_ι (P := A.eval g ⋙ postcomp (X g) p.hom) fun j => ?_
  change (A.eval g).map (d.ι j) ▷ p.hom ≫ _ = (A.eval g).map (d.ι j) ▷ p.hom ≫ _
  rw [← whisker_exchange_assoc, q.sq_natural, reassoc_of% (hs (d.idx j)),
    reassoc_of% (p.sq_natural (d.ι j)), ← Functor.map_comp, ← Functor.map_comp,
    whisker_exchange]

/-- Every 2-morphism between lifts is part of a cell. -/
theorem Cell.exists_of_hom (p q : Lift A B) (η : p.hom ⟶ q.hom) :
    ∃ θ : Cell p q, θ.hom = η := by
  have := fun g => B.isEquivalence_eval hX g
  obtain ⟨ξ, hξ⟩ := exists_whiskerLeft_point fun x => (B.eval _).preimage
    ((p.sq (single (pointPlace x rfl))).inv ≫ (A.eval _).obj (single (pointPlace x rfl)) ◁ η ≫
      (q.sq (single (pointPlace x rfl))).hom)
  obtain ⟨θ, rfl⟩ := Cell.exists_of_shape hX p q ξ
  refine ⟨θ, A.legs.eq_of_whiskerLeft fun x => ?_⟩
  have h' : (A.eval _).obj (single (pointPlace x rfl)) ◁ θ.hom =
      (A.eval _).obj (single (pointPlace x rfl)) ◁ η := by
    rw [← cancel_mono (q.sq (single (pointPlace x rfl))).hom, θ.over, hξ, Functor.map_preimage,
      Iso.hom_inv_id_assoc]
  rw [← cancel_epi ((A.evalLeg x).hom ▷ p.hom)]
  exact (whisker_exchange _ _).symm.trans
    ((congrArg (· ≫ _) h').trans (whisker_exchange _ _))

end Unique

/-! ### The bicategory -/

/-- The identity lift. -/
@[implicit_reducible]
def Lift.id (A : Chart k X) : Lift A A where
  hom := 𝟙 A.obj
  shape := 𝟙 A.shape
  sq {g} u := ρ_ _ ≪≫ (A.eval g).mapIso (ρ_ u).symm
  sq_natural {g u u'} ζ := by simp [← Functor.map_comp]

/-- The composite of two lifts. -/
@[implicit_reducible]
def Lift.comp (p : Lift A B) (q : Lift B C) : Lift A C where
  hom := p.hom ≫ q.hom
  shape := p.shape ≫ q.shape
  sq {g} u := (α_ _ _ _).symm ≪≫ whiskerRightIso (p.sq u) q.hom ≪≫
    q.sq (u ≫ p.shape) ≪≫ (C.eval g).mapIso (α_ u p.shape q.shape)
  sq_natural {g u u'} ζ := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Functor.mapIso_hom]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, p.sq_natural,
      comp_whiskerRight_assoc, reassoc_of% (q.sq_natural (ζ ▷ p.shape)), Category.assoc,
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      associator_naturality_left]

instance : CategoryStruct (Chart k X) where
  Hom := Lift
  id := Lift.id
  comp := Lift.comp

@[simp] theorem id_hom (A : Chart k X) : (𝟙 A : A ⟶ A).hom = 𝟙 A.obj := rfl
@[simp] theorem id_shape (A : Chart k X) : (𝟙 A : A ⟶ A).shape = 𝟙 A.shape := rfl
@[simp] theorem comp_hom (p : A ⟶ B) (q : B ⟶ C) : (p ≫ q).hom = p.hom ≫ q.hom := rfl
@[simp] theorem comp_shape (p : A ⟶ B) (q : B ⟶ C) : (p ≫ q).shape = p.shape ≫ q.shape := rfl

theorem comp_sq (p : A ⟶ B) (q : B ⟶ C) {g : G} (u : point g ⟶ A.shape) :
    (Lift.sq (p ≫ q) u).hom = (α_ _ _ _).inv ≫ (p.sq u).hom ▷ q.hom ≫
      (q.sq (u ≫ p.shape)).hom ≫ (C.eval g).map (α_ u p.shape q.shape).hom :=
  rfl

theorem id_sq (A : Chart k X) {g : G} (u : point g ⟶ A.shape) :
    (Lift.sq (𝟙 A : A ⟶ A) u).hom = (ρ_ _).hom ≫ (A.eval g).map (ρ_ u).inv :=
  rfl

instance homCategory (A B : Chart k X) : Category (A ⟶ B) where
  Hom := Cell
  id p := ⟨𝟙 _, 𝟙 _, fun g u => by simp⟩
  comp η θ := ⟨η.hom ≫ θ.hom, η.shape ≫ θ.shape, fun g u => by
    rw [whiskerLeft_comp, Category.assoc, θ.over, reassoc_of% (η.over g u), ← Functor.map_comp,
      whiskerLeft_comp]⟩
  id_comp η := Cell.ext (Category.id_comp _) (Category.id_comp _)
  comp_id η := Cell.ext (Category.comp_id _) (Category.comp_id _)
  assoc η θ κ := Cell.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

@[simp] theorem id₂_hom (p : A ⟶ B) : Cell.hom (𝟙 p) = 𝟙 p.hom := rfl
@[simp] theorem id₂_shape (p : A ⟶ B) : Cell.shape (𝟙 p) = 𝟙 p.shape := rfl

@[simp] theorem comp₂_hom {p q r : A ⟶ B} (η : p ⟶ q) (θ : q ⟶ r) :
    Cell.hom (η ≫ θ) = η.hom ≫ θ.hom := rfl
@[simp] theorem comp₂_shape {p q r : A ⟶ B} (η : p ⟶ q) (θ : q ⟶ r) :
    Cell.shape (η ≫ θ) = η.shape ≫ θ.shape := rfl

/-- An isomorphism of lifts from its two parts. -/
@[implicit_reducible]
def isoMk {p q : A ⟶ B} (e : p.hom ≅ q.hom) (f : p.shape ≅ q.shape)
    (h : ∀ g (u : point g ⟶ A.shape), (A.eval g).obj u ◁ e.hom ≫ (q.sq u).hom =
      (p.sq u).hom ≫ (B.eval g).map (u ◁ f.hom)) : p ≅ q where
  hom := ⟨e.hom, f.hom, h⟩
  inv := ⟨e.inv, f.inv, fun g u => by
    rw [← cancel_epi ((A.eval g).obj u ◁ e.hom), whiskerLeft_hom_inv_assoc, reassoc_of% (h g u),
      ← Functor.map_comp, whiskerLeft_hom_inv, CategoryTheory.Functor.map_id, Category.comp_id]⟩
  hom_inv_id := Cell.ext e.hom_inv_id f.hom_inv_id
  inv_hom_id := Cell.ext e.inv_hom_id f.inv_hom_id

instance instBicategory : Bicategory (Chart k X) where
  homCategory := homCategory
  whiskerLeft {A B C} r {p q} η := ⟨r.hom ◁ η.hom, r.shape ◁ η.shape, fun g u => by
    change _ ≫ (α_ _ _ _).inv ≫ (r.sq u).hom ▷ q.hom ≫ (q.sq (u ≫ r.shape)).hom ≫ _ =
      ((α_ _ _ _).inv ≫ (r.sq u).hom ▷ p.hom ≫ (p.sq (u ≫ r.shape)).hom ≫ _) ≫ _
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      reassoc_of% (η.over g (u ≫ r.shape))]
    simp only [Category.assoc, Functor.mapIso_hom, ← Functor.map_comp,
      associator_naturality_right]⟩
  whiskerRight {A B C} {p q} η r := ⟨η.hom ▷ r.hom, η.shape ▷ r.shape, fun g u => by
    change _ ≫ (α_ _ _ _).inv ≫ (q.sq u).hom ▷ r.hom ≫ (r.sq (u ≫ q.shape)).hom ≫ _ =
      ((α_ _ _ _).inv ≫ (p.sq u).hom ▷ r.hom ≫ (r.sq (u ≫ p.shape)).hom ≫ _) ≫ _
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, η.over,
      comp_whiskerRight_assoc, reassoc_of% (r.sq_natural (u ◁ η.shape))]
    simp only [Category.assoc, Functor.mapIso_hom, ← Functor.map_comp,
      associator_naturality_middle]⟩
  associator {A B C E} p q r := isoMk (α_ _ _ _) (α_ _ _ _) fun g u => by
    simp only [comp_hom, comp_shape, comp_sq, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% (r.sq_natural (α_ u p.shape q.shape).hom)]
    simp only [← Functor.map_comp, pentagon]
    simp
  leftUnitor {A B} p := isoMk (λ_ _) (λ_ _) fun g u => by
    simp only [comp_hom, comp_shape, id_hom, id_shape, comp_sq, id_sq, comp_whiskerRight,
      Category.assoc]
    rw [reassoc_of% (p.sq_natural (ρ_ u).inv)]
    simp only [← Functor.map_comp]
    simp
  rightUnitor {A B} p := isoMk (ρ_ _) (ρ_ _) fun g u => by
    simp only [comp_hom, comp_shape, id_hom, id_shape, comp_sq, id_sq, Category.assoc,
      ← Functor.map_comp]
    simp
  whiskerLeft_id _ _ := Cell.ext (whiskerLeft_id _ _) (whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ _ _ := Cell.ext (whiskerLeft_comp _ _ _) (whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := Cell.ext (id_whiskerLeft _) (id_whiskerLeft _)
  comp_whiskerLeft _ _ _ _ _ := Cell.ext (comp_whiskerLeft _ _ _) (comp_whiskerLeft _ _ _)
  id_whiskerRight _ _ := Cell.ext (id_whiskerRight _ _) (id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := Cell.ext (comp_whiskerRight _ _ _) (comp_whiskerRight _ _ _)
  whiskerRight_id _ := Cell.ext (whiskerRight_id _) (whiskerRight_id _)
  whiskerRight_comp _ _ _ := Cell.ext (whiskerRight_comp _ _ _) (whiskerRight_comp _ _ _)
  whisker_assoc := by intros; exact Cell.ext (whisker_assoc _ _ _) (whisker_assoc _ _ _)
  whisker_exchange _ _ := Cell.ext (whisker_exchange _ _) (whisker_exchange _ _)
  pentagon _ _ _ _ := Cell.ext (pentagon _ _ _ _) (pentagon _ _ _ _)
  triangle _ _ := Cell.ext (triangle _ _) (triangle _ _)

end Chart

end HigherFusion

end
