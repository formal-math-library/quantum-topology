import Canon.InfinityCat.Collage.Proofs.Filtered
import Canon.InfinityCat.Collage.Proofs.Homotopy
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.InfinityCat.MappingSpaces.FibrePassage
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.IsConnected

/-!
# The cone space of a tower

Let `M` be a presheaf on `ℕᵒᵖ`, that is a sequence of simplicial sets, over a simplicial set `C`.
The functors `n ↦ max n j` retract the tower onto its part from `j` on, so they induce homotopy
equivalences of cone spaces; in the colimit over `j` the presheaf becomes constant at the colimit
`Q` of the sequence, and a constant presheaf on a category with a terminal object has the cone
space of a point. So the cone space of `M` is that of `Q` at a point, and maps to that of `C` by a
weak homotopy equivalence when `Q ⟶ C` is a trivial fibration.

## Main definitions and results

* `LanglandsSpectral.LiftedShape J`: a small category in the universes of coherent nerves.
* `LanglandsSpectral.isWeakEquivalence_coneMap_toPoint`: the equivalence.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  CoherentNerve.Collage InfinityCat

noncomputable section

namespace LanglandsSpectral

attribute [local instance] uliftCategory

/-- A small category, with objects one universe up and maps in the universe `u`. -/
abbrev LiftedShape (J : Type) : Type (u + 1) :=
  ULiftHom.{u} (ULift.{u + 1} J)

namespace LiftedShape

variable {J J' : Type} [SmallCategory J] [SmallCategory J']

/-- The functor to the small category. -/
abbrev down : LiftedShape.{u} J ⥤ J :=
  ULiftHom.down ⋙ ULift.downFunctor

/-- The functor from the small category. -/
abbrev up : J ⥤ LiftedShape.{u} J :=
  ULift.upFunctor ⋙ ULiftHom.up

/-- A functor between small categories, lifted. -/
abbrev map (φ : J ⥤ J') : LiftedShape.{u} J ⥤ LiftedShape.{u} J' :=
  down ⋙ φ ⋙ up

instance [Quiver.IsThin J] : Quiver.IsThin (LiftedShape.{u} J) := fun _ _ =>
  ⟨fun f g => ULift.ext _ _ (Subsingleton.elim f.down g.down)⟩

end LiftedShape

/-- The category `ℕᵒᵖ`, in the universes of coherent nerves. -/
abbrev TowerShape : Type (u + 1) :=
  LiftedShape.{u} ℕᵒᵖ

/-- The terminal category, in the universes of coherent nerves. -/
abbrev PointShape : Type (u + 1) :=
  LiftedShape.{u} (Discrete PUnit.{1})

namespace TowerShape

/-- The stage with a given number. -/
abbrev stage (n : ℕ) : TowerShape.{u} :=
  LiftedShape.up.obj (op n)

/-- The number of a stage. -/
abbrev number (a : TowerShape.{u}) : ℕ :=
  (LiftedShape.down.obj a).unop

/-- The functor `n ↦ max n j`. -/
abbrev shiftBy (j : ℕ) : TowerShape.{u} ⥤ TowerShape.{u} :=
  LiftedShape.map (Monotone.functor (f := fun n => max n j)
    (fun _ _ h => max_le_max_right j h)).op

/-- A larger lower bound gives later stages. -/
def shiftHom {j j' : ℕ} (h : j ≤ j') : shiftBy.{u} j' ⟶ shiftBy j where
  app a := LiftedShape.up.map (homOfLE (max_le_max_left (number a) h)).op
  naturality _ _ _ := Subsingleton.elim _ _

/-- The later stages map to the stages. -/
def fromShift (j : ℕ) : shiftBy.{u} j ⟶ 𝟭 _ where
  app a := LiftedShape.up.map (homOfLE (le_max_left (number a) j)).op
  naturality _ _ _ := Subsingleton.elim _ _

/-- Every stage maps to the stage `0`. -/
def toBottom : 𝟭 TowerShape.{u} ⟶ (Functor.const _).obj (stage 0) where
  app a := LiftedShape.up.map (homOfLE (Nat.zero_le (number a))).op
  naturality _ _ _ := Subsingleton.elim _ _

end TowerShape

/-- The functor to the terminal category. -/
abbrev toPoint : TowerShape.{u} ⥤ PointShape.{u} :=
  (Functor.const _).obj (LiftedShape.up.obj ⟨⟨⟩⟩)

variable {M : TowerShape.{u}ᵒᵖ ⥤ SSet.{u}}

variable (M) in
/-- The sequence of values of a presheaf on the tower. -/
abbrev values : ℕ ⥤ SSet.{u} :=
  (LiftedShape.up.{u} (J := ℕᵒᵖ)).rightOp ⋙ M

variable (M) in
/-- The presheaves `n ↦ M (max n j)`. -/
def shifted : ℕ ⥤ TowerShape.{u}ᵒᵖ ⥤ SSet.{u} where
  obj j := (TowerShape.shiftBy j).op ⋙ M
  map g := Functor.whiskerRight (NatTrans.op (TowerShape.shiftHom (leOfHom g))) M
  map_id j := by
    ext a : 2
    exact (congrArg (fun f => M.map f) (Subsingleton.elim (α := _ ⟶ _) _ (𝟙 _))).trans (M.map_id _)
  map_comp f g := by
    ext a : 2
    exact (congrArg (fun f => M.map f) (Subsingleton.elim (α := _ ⟶ _) _ (_ ≫ _))).trans
      (M.map_comp _ _)

instance (a : TowerShape.{u}) (b : TowerShape.{u}ᵒᵖ) : Subsingleton (op a ⟶ b) :=
  ⟨fun _ _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩

/-- A cocone on the values gives one on the shifted presheaves. -/
def shiftedCocone (c : Cocone (values M)) : Cocone (shifted M) where
  pt := (Functor.const _).obj c.pt
  ι :=
    { app := fun j =>
        { app := fun a => c.ι.app (max (TowerShape.number a.unop) j)
          naturality := fun a b f =>
            (c.w (homOfLE (max_le_max_right j
              (leOfHom (LiftedShape.down.map f.unop).unop)))).trans (Category.comp_id _).symm }
      naturality := fun j j' g => by
        ext a : 2
        exact (c.w (homOfLE (max_le_max_left (TowerShape.number a.unop) (leOfHom g)))).trans
          (Category.comp_id _).symm }

/-- The shifted presheaves become constant at the colimit. -/
def isColimitShiftedCocone {c : Cocone (values M)} (hc : IsColimit c) :
    IsColimit (shiftedCocone c) :=
  evaluationJointlyReflectsColimits _ fun a =>
    let φ : ℕ ⥤ ℕ := Monotone.functor (f := fun j => max (TowerShape.number a.unop) j)
      (fun _ _ h => max_le_max_left _ h)
    have : φ.Final := Functor.final_of_exists_of_isFiltered φ
      (fun d => ⟨d, ⟨homOfLE (le_max_right _ d)⟩⟩)
      (fun {_ c} _ _ => ⟨c, 𝟙 c, Subsingleton.elim _ _⟩)
    IsColimit.ofIsoColimit ((Functor.Final.isColimitWhiskerEquiv φ c).symm hc)
      (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _)

/-- A natural transformation of endofunctors makes two maps of cone spaces homotopic. -/
theorem mk_coneMap_eq_of_natTrans {E E' : Type (u + 1)} [Category.{u} E] [Category.{u} E']
    {N : Eᵒᵖ ⥤ SSet.{u}} {N' : E'ᵒᵖ ⥤ SSet.{u}} {T₀ T₁ : E ⥤ E'} (ν : T₀ ⟶ T₁)
    (α : N ⟶ T₁.op ⋙ N') {β : N ⟶ T₀.op ⋙ N'}
    (hβ : ∀ a, α.app a ≫ N'.map (ν.app a.unop).op = β.app a) :
    HigherCat.HomotopyClass.mk (coneMap T₀ β) = HigherCat.HomotopyClass.mk (coneMap T₁ α) := by
  obtain rfl : restrictNatTrans ν α = β := NatTrans.ext (funext fun a => hβ a)
  exact HigherCat.HomotopyClass.mk_eq_of_homotopy
    (InfinityCat.homotopyOfCylinder (coneHomotopy ν α) (ι₀_coneHomotopy ν α)
      (ι₁_coneHomotopy ν α))

/-- The identity of a cone space. -/
theorem coneMap_id {E : Type (u + 1)} [Category.{u} E] (N : Eᵒᵖ ⥤ SSet.{u}) :
    coneMap (𝟭 E) (show N ⟶ (𝟭 E).op ⋙ N from 𝟙 N) = 𝟙 (coneSpace N : SSet.{u + 1}) :=
  (coneDiagram ((Functor.const ℕ).obj N)).map_id 0

variable (M) in
/-- The map of a presheaf to a shifted one. -/
abbrev toShifted (j : ℕ) : M ⟶ (𝟭 TowerShape.{u}).op ⋙ (shifted M).obj j :=
  Functor.whiskerRight (NatTrans.op (TowerShape.fromShift j)) M

variable (M) in
/-- **Shifting is a homotopy equivalence of cone spaces.** -/
theorem isWeakEquivalence_coneMap_toShifted (j : ℕ) :
    HigherCat.IsWeakEquivalence (coneMap (𝟭 _) (toShifted M j)) := by
  let F := (shifted M).obj j
  let T := TowerShape.shiftBy.{u} j
  have hM : ∀ {x y : TowerShape.{u}ᵒᵖ} (f g : x ⟶ y), M.map f = M.map g := fun f g =>
    congrArg (fun h => M.map h) (Quiver.Hom.unop_inj (Subsingleton.elim f.unop g.unop))
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _
    (coneMap T (show F ⟶ T.op ⋙ M from 𝟙 F)) ?_ ?_
  · rw [coneMap_comp (M' := F) (𝟭 _) (toShifted M j) T (show F ⟶ T.op ⋙ M from 𝟙 F) T rfl
      (show M ⟶ T.op ⋙ M from toShifted M j) fun a => heq_of_eq (Category.comp_id _),
      ← coneMap_id M]
    exact mk_coneMap_eq_of_natTrans (TowerShape.fromShift j) _ fun a => Category.id_comp _
  · let β : F ⟶ T.op ⋙ F :=
      (show F ⟶ T.op ⋙ M from 𝟙 F) ≫ Functor.whiskerLeft T.op (toShifted M j)
    rw [coneMap_comp (M' := M) T (show F ⟶ T.op ⋙ M from 𝟙 F) (𝟭 _) (toShifted M j) T rfl β
      fun a => HEq.rfl, ← coneMap_id F]
    refine mk_coneMap_eq_of_natTrans (TowerShape.fromShift j) _ fun a => ?_
    exact (Category.id_comp _).trans ((hM _ _).trans (Category.id_comp _).symm)

/-- **The cone space of a tower is that of the colimit at a point**: if the colimit of the values
maps to `C` by a trivial fibration, the cone space of the tower maps to that of `C` at a point by a
weak homotopy equivalence. -/
theorem isWeakEquivalence_coneMap_toPoint {r c : Cocone (values M)} (hc : IsColimit c)
    (hr : (MorphismProperty.monomorphisms SSet.{u}).rlp (hc.desc r))
    (α : M ⟶ toPoint.{u}.op ⋙ (Functor.const PointShape.{u}ᵒᵖ).obj r.pt)
    (hα : ∀ a, α.app a = r.ι.app (TowerShape.number a.unop)) :
    HigherCat.IsWeakEquivalence (coneMap toPoint α) := by
  let C' : PointShape.{u}ᵒᵖ ⥤ SSet.{u} := (Functor.const _).obj r.pt
  let CT : TowerShape.{u}ᵒᵖ ⥤ SSet.{u} := (Functor.const _).obj r.pt
  let QT := (shiftedCocone c).pt
  -- to the colimit of the shifts
  let a : M ⟶ (𝟭 _).op ⋙ QT := toShifted M 0 ≫ (shiftedCocone c).ι.app 0
  let η : (Functor.const ℕ).obj (coneSpace M : SSet.{u + 1}) ⟶ coneDiagram (shifted M) :=
    { app := fun j => coneMap (𝟭 _) (toShifted M j)
      naturality := fun i j g => (Category.id_comp _).trans
        (coneMap_comp (M' := (shifted M).obj i) (𝟭 _) (toShifted M i) (𝟭 _)
          (show (shifted M).obj i ⟶ (𝟭 _).op ⋙ (shifted M).obj j from (shifted M).map g) (𝟭 _)
          rfl (toShifted M j) fun a => heq_of_eq ((M.map_comp _ _).symm.trans
            (congrArg (fun h => M.map h) (Subsingleton.elim (α := op a ⟶ _) _ _)))).symm }
  have ha : HigherCat.IsWeakEquivalence (coneMap (𝟭 _) a) := by
    refine CobordismProgram.isWeakEquivalence_of_isColimit η
      (fun j => isWeakEquivalence_coneMap_toShifted M j) (isColimitConstCocone ℕ _)
      (isColimitConeCocone (isColimitShiftedCocone hc)) _ fun n => ?_
    refine (Category.id_comp _).trans (Eq.symm ?_)
    refine coneMap_comp (M' := (shifted M).obj n) (𝟭 _) (toShifted M n) (𝟭 _)
      (show (shifted M).obj n ⟶ (𝟭 _).op ⋙ QT from (shiftedCocone c).ι.app n) (𝟭 _) rfl a
      fun x => heq_of_eq ?_
    have hstage : ∀ m (h : TowerShape.number x ≤ m),
        M.map (LiftedShape.up.map (homOfLE h).op).op ≫ c.ι.app m =
          c.ι.app (TowerShape.number x) := fun m h => c.w (homOfLE h)
    exact (hstage _ (le_max_left _ n)).trans (hstage _ (le_max_left _ 0)).symm
  -- to the constant presheaf at `C`
  let b : QT ⟶ (𝟭 _).op ⋙ CT :=
    { app := fun _ => hc.desc r
      naturality := fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }
  have hb : HigherCat.IsWeakEquivalence (coneMap (𝟭 _) b) :=
    HigherCat.isWeakEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_coneMap (𝟭 _) b (fun x => ⟨x, rfl⟩) (Functor.FullyFaithful.id _)
        fun _ => hr)
  -- to the point
  let π : CT ⟶ toPoint.{u}.op ⋙ C' :=
    { app := fun _ => 𝟙 r.pt
      naturality := fun _ _ _ => rfl }
  have hπ : HigherCat.IsWeakEquivalence (coneMap toPoint π) := by
    let σ : C' ⟶ ((Functor.const PointShape.{u}).obj (TowerShape.stage 0)).op ⋙ CT :=
      { app := fun _ => 𝟙 r.pt
        naturality := fun _ _ _ => rfl }
    refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (coneMap _ σ) ?_ ?_
    · let γ : CT ⟶ ((Functor.const TowerShape.{u}).obj (TowerShape.stage 0)).op ⋙ CT :=
        { app := fun _ => 𝟙 r.pt
          naturality := fun _ _ _ => rfl }
      rw [coneMap_comp (M' := C') toPoint π _ σ
        ((Functor.const TowerShape.{u}).obj (TowerShape.stage 0)) rfl γ
        fun _ => heq_of_eq (Category.id_comp _), ← coneMap_id CT]
      exact (mk_coneMap_eq_of_natTrans TowerShape.toBottom γ fun _ => Category.id_comp _).symm
    · refine congrArg HigherCat.HomotopyClass.mk ?_
      rw [coneMap_comp (M' := CT) _ σ toPoint π (𝟭 PointShape.{u})
        (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _) (𝟙 C')
        fun _ => heq_of_eq (Category.id_comp _), coneMap_id C']
  have key : coneMap toPoint α =
      coneMap (𝟭 _) a ≫ coneMap (𝟭 _) b ≫ coneMap toPoint π := by
    rw [← Category.assoc, coneMap_comp (M' := QT) (𝟭 _) a (𝟭 _) b (𝟭 _) rfl
      (show M ⟶ (𝟭 _).op ⋙ CT from a ≫ b) fun _ => HEq.rfl]
    refine (coneMap_comp (M' := CT) (𝟭 _) _ toPoint π toPoint rfl α fun x => heq_of_eq ?_).symm
    refine (Category.comp_id _).trans (Eq.trans ?_ (hα (op x)).symm)
    have h₁ : M.map ((TowerShape.fromShift 0).app x).op ≫ c.ι.app (max (TowerShape.number x) 0) =
        c.ι.app (TowerShape.number x) :=
      c.w (homOfLE (le_max_left (TowerShape.number x) 0))
    exact (congrArg (· ≫ hc.desc r) h₁).trans (hc.fac _ _)
  rw [key]
  exact ha.comp (hb.comp hπ)

end LanglandsSpectral

end
