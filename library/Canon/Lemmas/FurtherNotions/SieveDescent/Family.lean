import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-!
# Descent data on a sieve

Let `F` be a pseudofunctor on `Cᵒᵖ` and `R` a sieve on an object `S`. Descent data of `F` relative
to all arrows of `R` are the same as an object of `F` over the source of each arrow of `R`, with an
isomorphism `F(g) (M b) ⟶ M a` for each map `g : a ⟶ b` over `S`, compatible with composition.

## Main definitions

* `FurtherNotions.SieveDescent.descentData`: the descent data of a compatible family.
* `FurtherNotions.SieveDescent.comparison`: the isomorphisms given by descent data.
* `FurtherNotions.SieveDescent.comparisonIso`: descent data are those of their isomorphisms.
-/

noncomputable section

universe v' v u' u

open CategoryTheory Opposite Pseudofunctor LocallyDiscreteOpToCat
open scoped Bicategory

namespace FurtherNotions.SieveDescent

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

section Coherence

variable {X Y Z : C}

/-- The two forms of the comparison along a composite. -/
theorem mapComp'_op_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (M : F.obj (.mk (op Z))) :
    (F.mapComp' g.op.toLoc f.op.toLoc (f ≫ g).op.toLoc rfl).hom.toNatTrans.app M =
      (F.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M :=
  congrArg (fun e => e.hom.toNatTrans.app M) (F.mapComp'_eq_mapComp g.op.toLoc f.op.toLoc)

variable (F) in
/-- The inverse image along an identity. -/
def idIso (M : F.obj (.mk (op X))) : (F.map (𝟙 X).op.toLoc).toFunctor.obj M ≅ M :=
  (Cat.Hom.toNatIso (F.mapId (.mk (op X)))).app M

/-- The comparison of the inverse image along an identity and a map with the inverse image along the
map, on an object. -/
theorem mapComp'_inv_app_id (g : X ⟶ Y) (M : F.obj (.mk (op Y))) :
    (F.mapComp' (𝟙 Y).op.toLoc g.op.toLoc g.op.toLoc).inv.toNatTrans.app M =
      (F.map g.op.toLoc).toFunctor.map (idIso F M).hom :=
  mapComp'_id_comp_inv_app F g.op.toLoc M

/-- The isomorphism between an object and its inverse image along an identity is natural. -/
theorem idIso_naturality {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    (F.map (𝟙 X).op.toLoc).toFunctor.map f ≫ (idIso F N).hom = (idIso F M).hom ≫ f :=
  (F.mapId (.mk (op X))).hom.toNatTrans.naturality f

end Coherence

variable {S : C} {R : Sieve S}

/-- An arrow to `S` that factors through an arrow of the sieve, as an arrow of the sieve. -/
abbrev point {Y : C} (q : Y ⟶ S) {i : R.arrows.category} (f : Y ⟶ i.obj.left)
    (hf : f ≫ i.obj.hom = q) : R.arrows.category :=
  ⟨Over.mk q, by simpa [← hf] using R.downward_closed i.property f⟩

/-- A map over `S`, as a map between arrows of the sieve. -/
abbrev arrow {a b : R.arrows.category} (f : a.obj.left ⟶ b.obj.left)
    (hf : f ≫ b.obj.hom = a.obj.hom) : a ⟶ b :=
  ObjectProperty.homMk (Over.homMk f hf)

section Family

variable {M N : ∀ a : R.arrows.category, F.obj (.mk (op a.obj.left))}
  (θ : ∀ {a b : R.arrows.category} (g : a ⟶ b),
    (F.map g.hom.left.op.toLoc).toFunctor.obj (M b) ⟶ M a)
  [∀ {a b : R.arrows.category} (g : a ⟶ b), IsIso (θ g)]
  (η : ∀ {a b : R.arrows.category} (g : a ⟶ b),
    (F.map g.hom.left.op.toLoc).toFunctor.obj (N b) ⟶ N a)
  [∀ {a b : R.arrows.category} (g : a ⟶ b), IsIso (η g)]

/-- The isomorphism between the inverse images along two maps with the same source. -/
def transition {a b c : R.arrows.category} (g : a ⟶ b) (h : a ⟶ c) :
    (F.map g.hom.left.op.toLoc).toFunctor.obj (M b) ⟶
      (F.map h.hom.left.op.toLoc).toFunctor.obj (M c) :=
  θ g ≫ inv (θ h)

/-- The transition from a map to itself is the identity. -/
theorem transition_self {a b : R.arrows.category} (g : a ⟶ b) : transition θ g g = 𝟙 _ := by
  simp [transition]

/-- Two transitions compose to the third one. -/
theorem transition_comp {a b c d : R.arrows.category} (g : a ⟶ b) (h : a ⟶ c) (k : a ⟶ d) :
    transition θ g h ≫ transition θ h k = transition θ g k := by
  simp [transition]

/-- A map of families respects the isomorphisms between inverse images. -/
theorem map_transition (φ : ∀ a, M a ⟶ N a)
    (hφ : ∀ {a b : R.arrows.category} (g : a ⟶ b),
      (F.map g.hom.left.op.toLoc).toFunctor.map (φ b) ≫ η g = θ g ≫ φ a)
    {a b c : R.arrows.category} (g : a ⟶ b) (h : a ⟶ c) :
    (F.map g.hom.left.op.toLoc).toFunctor.map (φ b) ≫ transition η g h =
      transition θ g h ≫ (F.map h.hom.left.op.toLoc).toFunctor.map (φ c) := by
  rw [← cancel_mono (η h)]
  simp [transition, hφ]

variable (hθ : ∀ {a b c : R.arrows.category} (g : a ⟶ b) (h : b ⟶ c),
  θ (g ≫ h) = (F.mapComp' h.hom.left.op.toLoc g.hom.left.op.toLoc
      (g ≫ h).hom.left.op.toLoc rfl).hom.toNatTrans.app (M c) ≫
    (F.map g.hom.left.op.toLoc).toFunctor.map (θ h) ≫ θ g)

include hθ

/-- The law of an identity follows from the law of composites. -/
theorem apply_id (a : R.arrows.category) : θ (𝟙 a) = (idIso F (M a)).hom := by
  have h (g h : a ⟶ a) (w : 𝟙 a ≫ g = h) :
      (F.mapComp' g.hom.left.op.toLoc (𝟙 a.obj.left).op.toLoc h.hom.left.op.toLoc
        (by subst w; rfl)).inv.toNatTrans.app (M a) ≫ θ h =
      (F.map (𝟙 a.obj.left).op.toLoc).toFunctor.map (θ g) ≫ θ (𝟙 a) := by
    subst w
    rw [hθ]
    exact Cat.Hom.inv_hom_id_toNatTrans_app_assoc _ _ _
  have e : (F.map (𝟙 a.obj.left).op.toLoc).toFunctor.map (idIso F (M a)).hom =
      (F.map (𝟙 a.obj.left).op.toLoc).toFunctor.map (θ (𝟙 a)) :=
    (cancel_mono (θ (𝟙 a))).mp ((congrArg (· ≫ θ (𝟙 a))
      (mapComp'_inv_app_id (F := F) (𝟙 a.obj.left) (M a))).symm.trans
        (h (𝟙 a) (𝟙 a) (Category.comp_id _)))
  have := congrArg (· ≫ (idIso F (M a)).hom) e
  rw [idIso_naturality] at this
  exact ((cancel_epi _).mp (this.trans (idIso_naturality (θ (𝟙 a))))).symm

/-- Inverse images of the isomorphisms between inverse images. -/
theorem pullHom_transition {a' a b c : R.arrows.category} (t : a' ⟶ a) (g : a ⟶ b) (h : a ⟶ c) :
    pullHom (transition θ g h) t.hom.left (t ≫ g).hom.left (t ≫ h).hom.left =
      transition θ (t ≫ g) (t ≫ h) := by
  rw [transition, transition, ← cancel_mono (θ (t ≫ h))]
  simp [hθ, pullHom]

/-- The descent data of a compatible family. -/
def descentData : F.DescentData (fun a : R.arrows.category => a.obj.hom) where
  obj := M
  hom Y q a b f g hf hg :=
    transition θ (arrow (a := point q f hf) f hf) (arrow (a := point q f hf) g hg)
  pullHom_hom Y' Y t q q' hq a b f g hf hg tf tg htf htg := by
    subst htf htg hq
    exact pullHom_transition θ hθ
      (arrow (a := point (t ≫ q) (t ≫ f) (by rw [Category.assoc, hf])) (b := point q f hf) t rfl)
      (arrow (a := point q f hf) f hf) (arrow (a := point q f hf) g hg)
  hom_self Y q a g hg := transition_self θ _
  hom_comp Y q a b c f g h hf hg hh := transition_comp θ _ _ _

end Family

section Comparison

variable {D D' : F.DescentData (fun a : R.arrows.category => a.obj.hom)}

variable (D) in
/-- The comparison maps given by descent data. -/
def comparison {a b : R.arrows.category} (g : a ⟶ b) :
    (F.map g.hom.left.op.toLoc).toFunctor.obj (D.obj b) ⟶ D.obj a :=
  D.hom a.obj.hom g.hom.left (𝟙 a.obj.left) (Over.w g.hom) (Category.id_comp _) ≫
    (idIso F (D.obj a)).hom

instance isIso_comparison {a b : R.arrows.category} (g : a ⟶ b) : IsIso (comparison D g) := by
  unfold comparison
  infer_instance

/-- A map of descent data respects the comparison maps. -/
theorem comparison_naturality (ψ : D ⟶ D') {a b : R.arrows.category} (g : a ⟶ b) :
    (F.map g.hom.left.op.toLoc).toFunctor.map (ψ.hom b) ≫ comparison D' g =
      comparison D g ≫ ψ.hom a := by
  rw [comparison, comparison, Category.assoc, ← idIso_naturality,
    ψ.comm_assoc _ _ _ (Over.w g.hom) (Category.id_comp _)]

/-- The comparison map of a composite is the composite. -/
theorem comparison_comp {a b c : R.arrows.category} (g : a ⟶ b) (h : b ⟶ c) :
    comparison D (g ≫ h) = (F.mapComp' h.hom.left.op.toLoc g.hom.left.op.toLoc
        (g ≫ h).hom.left.op.toLoc rfl).hom.toNatTrans.app (D.obj c) ≫
      (F.map g.hom.left.op.toLoc).toFunctor.map (comparison D h) ≫ comparison D g := by
  have h₁ := D.pullHom_hom g.hom.left b.obj.hom a.obj.hom (Over.w g.hom) h.hom.left (𝟙 _)
    (Over.w h.hom) (Category.id_comp _) (g ≫ h).hom.left g.hom.left rfl (Category.comp_id _)
  have h₂ := D.hom_comp a.obj.hom (g ≫ h).hom.left g.hom.left (𝟙 _) (Over.w (g ≫ h).hom)
    (Over.w g.hom) (Category.id_comp _)
  rw [comparison, ← h₂, ← h₁, pullHom, mapComp'_inv_app_id]
  simp only [comparison, Functor.map_comp, Category.assoc]

/-- The comparison maps of the descent data of a family are those of the family. -/
theorem comparison_descentData {M : ∀ a : R.arrows.category, F.obj (.mk (op a.obj.left))}
    (θ : ∀ {a b : R.arrows.category} (g : a ⟶ b),
      (F.map g.hom.left.op.toLoc).toFunctor.obj (M b) ⟶ M a)
    [∀ {a b : R.arrows.category} (g : a ⟶ b), IsIso (θ g)]
    (hθ : ∀ {a b c : R.arrows.category} (g : a ⟶ b) (h : b ⟶ c),
      θ (g ≫ h) = (F.mapComp' h.hom.left.op.toLoc g.hom.left.op.toLoc
          (g ≫ h).hom.left.op.toLoc rfl).hom.toNatTrans.app (M c) ≫
        (F.map g.hom.left.op.toLoc).toFunctor.map (θ h) ≫ θ g)
    {a b : R.arrows.category} (g : a ⟶ b) : comparison (descentData θ hθ) g = θ g := by
  have e : θ (𝟙 a) = (idIso F (M a)).hom := apply_id θ hθ a
  change transition θ g (𝟙 a) ≫ (idIso F (M a)).hom = θ g
  rw [← e, transition, Category.assoc]
  exact (congrArg (θ g ≫ ·) (IsIso.inv_hom_id (θ (𝟙 a)))).trans (Category.comp_id _)

/-- The transitions that belong to descent data are the isomorphisms of the descent data. -/
theorem transition_comparison {a b c : R.arrows.category} (g : a ⟶ b) (h : a ⟶ c) :
    transition (comparison D) g h =
      D.hom a.obj.hom g.hom.left h.hom.left (Over.w g.hom) (Over.w h.hom) := by
  rw [transition, ← cancel_mono (comparison D h), Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, comparison, comparison, D.hom_comp_assoc]

variable (D) in
/-- Descent data are those of their comparison maps. -/
def comparisonIso : descentData (comparison D) comparison_comp ≅ D :=
  DescentData.isoMk (fun a => Iso.refl (D.obj a)) fun Y q a b f g hf hg => by
    refine (congrArg (· ≫ D.hom q f g hf hg) ((F.map f.op.toLoc).toFunctor.map_id (D.obj a))).trans
      ((Category.id_comp _).trans ?_)
    exact (transition_comparison (arrow (a := point q f hf) f hf)
      (arrow (a := point q f hf) g hg)).symm.trans ((Category.comp_id _).symm.trans
        (congrArg (transition (comparison D) (arrow (a := point q f hf) f hf)
          (arrow (a := point q f hf) g hg) ≫ ·)
            ((F.map g.op.toLoc).toFunctor.map_id (D.obj b)).symm))

end Comparison

end FurtherNotions.SieveDescent
