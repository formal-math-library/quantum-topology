import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionOperad

/-!
# The map that drops positions as a composite of stages

Chains of stages that avoid the inserted stage are chains in the given category along the map
that drops positions, with the same positions.  So a map from the points over their operations to
those over the operations of stages pulls sections over stages back to the given family.

## Main definitions and results

* `LanglandsTheory.InsertionData.toForget`: the stages along the map that drops positions.
* `LanglandsTheory.InsertionData.fromForgetPoints`: the points over parts of such a chain to those
  over the parts of the chain of stages.
* `LanglandsTheory.InsertionData.isCorrespondenceSection_fromForgetPoints`: sections pull back.
-/

universe w

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace LanglandsTheory

namespace InsertionData

open InsertionStage

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} (D : InsertionData π)

/-- The map of a pair of stages, along the map that drops positions. -/
def forgetMap : ∀ {x y : InsertionStage.{w}}, (x ⟶ y) → (D.baseObj x ⟶ D.baseObj y)
  | .lower _, .lower _, _ => 𝟙 D.source
  | .lower _, .target, _ => D.forget
  | .target, .target, _ => 𝟙 D.target
  | .target, .lower a, f => absurd f.down (by cases a <;> simp [rank])

/-- The stages in the given category, along the map that drops positions. -/
def toForget : InsertionStage.{w} ⥤ O where
  obj := D.baseObj
  map := D.forgetMap
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    rcases x with ⟨_ | _⟩ | _ <;> rcases y with ⟨_ | _⟩ | _ <;> rcases z with ⟨_ | _⟩ | _ <;>
      first
        | exact (Category.id_comp _).symm
        | exact (Category.comp_id _).symm
        | (obtain ⟨h⟩ := f; simp [rank] at h; done)
        | (obtain ⟨h⟩ := g; simp [rank] at h)

/-- Away from the inserted stage the positions are those along the map that drops some. -/
theorem positions_map_eq_forget : ∀ {x y : InsertionStage.{w}}, x ≠ .lower true →
    y ≠ .lower true → ∀ f : x ⟶ y, D.positions.map f = π.map (D.toForget.map f)
  | .lower false, .lower false, _, _, _ => (π.map_id _).symm
  | .lower false, .target, _, _, _ => rfl
  | .target, .target, _, _, _ => (π.map_id _).symm
  | .lower true, _, h, _, _ => absurd rfl h
  | _, .lower true, _, h, _ => absurd rfl h
  | .target, .lower false, _, _, f => absurd f.down (by simp [rank])

/-- The operations of stages away from the inserted one. -/
abbrev AvoidsInsertion : ObjectProperty (Operation D.positions) := fun ρ =>
  ρ.src ≠ .lower true ∧ ρ.tgt ≠ .lower true

/-- They are operations of the given category, along the map that drops positions. -/
def toForgetOperation : D.AvoidsInsertion.FullSubcategory ⥤ Operation π where
  obj ρ := ⟨D.toForget.obj ρ.obj.src, D.toForget.obj ρ.obj.tgt, D.toForget.map ρ.obj.hom,
    ρ.obj.root⟩
  map {ρ ρ'} f := ⟨D.toForget.map f.hom.pre, D.toForget.map f.hom.post,
    by rw [← D.toForget.map_comp, ← D.toForget.map_comp, f.hom.fac],
    (congrArg (fun u : Fin _ → Option _ => u ρ'.obj.root)
      (D.positions_map_eq_forget ρ'.property.2 ρ.property.2 f.hom.post)).symm.trans
        f.hom.map_root⟩
  map_id _ := Operation.Hom.ext (D.toForget.map_id _) (D.toForget.map_id _)
  map_comp _ _ := Operation.Hom.ext (D.toForget.map_comp _ _) (D.toForget.map_comp _ _)

variable {n m : ℕ} (τ : ComposableArrows InsertionStage.{w} n) (hτ : ∀ i, τ.obj i ≠ .lower true)

/-- The parts along the map that drops positions as parts of the chain of stages. -/
def fromForgetParts : SubOperation π (τ ⋙ D.toForget) ⥤ SubOperation D.positions τ where
  obj x := ⟨x.first, x.level, x.last, x.first_le, x.le_last, x.root⟩
  map {x y} f := ⟨f.first_le, f.level_le, f.last_le,
    (congrArg (fun u : Fin _ → Option _ => u y.root)
      (D.positions_map_eq_forget (hτ y.last) (hτ x.last) (τ.map (homOfLE f.last_le)))).trans
        f.map_root⟩

/-- The operations of the parts of such a chain avoid the inserted stage. -/
def forgetPartsOperation :
    SubOperation π (τ ⋙ D.toForget) ⥤ D.AvoidsInsertion.FullSubcategory :=
  D.AvoidsInsertion.lift (D.fromForgetParts τ hτ ⋙ SubOperation.toOperation τ)
    fun x => ⟨hτ x.first, hτ x.last⟩

/-- Such parts keep their operations. -/
theorem forgetPartsOperation_toForgetOperation :
    D.forgetPartsOperation τ hτ ⋙ D.toForgetOperation = SubOperation.toOperation _ :=
  rfl

variable {B E W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {ω' : W' ⟶ nerve (Operation D.positions)}

/-- The points over the operations along the map that drops positions. -/
abbrev forgetPoints (ω : W ⟶ nerve (Operation π)) : SSet.{w} :=
  pullback (nerveMap D.toForgetOperation) ω

variable (U : D.forgetPoints ω ⟶ W')
  (hU : U ≫ ω' = pullback.fst _ _ ≫ nerveMap D.AvoidsInsertion.ι)

/-- The points over parts of a chain along the map that drops positions, with their operations. -/
def toForgetPoints : partPoints ω (τ ⋙ D.toForget) ⟶ D.forgetPoints ω :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (D.forgetPartsOperation τ hτ)) (pullback.snd _ _) (by
    rw [Category.assoc]
    exact pullback.condition)

/-- The operation of a point. -/
theorem toForgetPoints_fst :
    D.toForgetPoints τ hτ ≫ pullback.fst (nerveMap D.toForgetOperation) ω =
      pullback.fst _ _ ≫ nerveMap (D.forgetPartsOperation τ hτ) :=
  pullback.lift_fst _ _ _

/-- **The points over parts along the map that drops positions to those over stages.** -/
def fromForgetPoints : partPoints ω (τ ⋙ D.toForget) ⟶ partPoints ω' τ :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (D.fromForgetParts τ hτ))
    (D.toForgetPoints τ hτ ≫ U) (by
      rw [Category.assoc, Category.assoc, hU]
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap D.AvoidsInsertion.ι)
        (D.toForgetPoints_fst τ hτ (ω := ω))).trans (Category.assoc _ _ _))).symm)

/-- The part of a point. -/
theorem fromForgetPoints_fst :
    D.fromForgetPoints τ hτ U hU ≫ pullback.fst (nerveMap (SubOperation.toOperation τ)) ω' =
      pullback.fst _ _ ≫ nerveMap (D.fromForgetParts τ hτ) :=
  pullback.lift_fst _ _ _

/-- The operations of points of restricted chains. -/
theorem restrict_toForgetPoints (θ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict ω (τ ⋙ D.toForget) θ ≫ D.toForgetPoints τ hτ =
      D.toForgetPoints (τ.whiskerLeft θ.monotone.functor) (fun i => hτ (θ i)) := by
  refine pullback.hom_ext (f := nerveMap D.toForgetOperation) (g := ω) ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (partPoints.restrict ω (τ ⋙ D.toForget) θ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ nerveMap (D.forgetPartsOperation τ hτ)) (pullback.lift_fst _ _ _)).trans ?_
    exact (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (partPoints.restrict ω (τ ⋙ D.toForget) θ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- It commutes with restriction. -/
theorem restrict_fromForgetPoints (θ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict ω (τ ⋙ D.toForget) θ ≫ D.fromForgetPoints τ hτ U hU =
      D.fromForgetPoints (τ.whiskerLeft θ.monotone.functor) (fun i => hτ (θ i)) U hU ≫
        partPoints.restrict ω' τ θ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation τ)) (g := ω') ?_ ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (partPoints.restrict ω (τ ⋙ D.toForget) θ ≫ ·)
      (D.fromForgetPoints_fst τ hτ U hU)).trans ?_
    refine Eq.trans ?_ (congrArg (D.fromForgetPoints (τ.whiskerLeft θ.monotone.functor)
      (fun i => hτ (θ i)) U hU ≫ ·) (pullback.lift_fst _ _ _)).symm
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine (congrArg (· ≫ nerveMap (D.fromForgetParts τ hτ)) (pullback.lift_fst _ _ _)).trans ?_
    exact (congrArg (· ≫ nerveMap (SubOperation.restrict τ θ))
      (D.fromForgetPoints_fst (τ.whiskerLeft θ.monotone.functor) (fun i => hτ (θ i)) U hU)).symm
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (partPoints.restrict ω (τ ⋙ D.toForget) θ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ U) (D.restrict_toForgetPoints τ hτ θ)).trans ?_
    refine Eq.trans ?_ (congrArg (D.fromForgetPoints (τ.whiskerLeft θ.monotone.functor)
      (fun i => hτ (θ i)) U hU ≫ ·) (pullback.lift_snd _ _ _)).symm
    exact (pullback.lift_snd _ _ _).symm

include hτ in
/-- Such chains lose no positions. -/
theorem fromForgetParts_toFinPtd :
    D.fromForgetParts τ hτ ⋙ SubOperation.toFinPtd τ = SubOperation.toFinPtd _ := by
  have hmap := fun (i j : Fin (n + 1)) (h : i ≤ j) =>
    D.positions_map_eq_forget (hτ i) (hτ j) (τ.map (homOfLE h))
  have hleaves : ∀ x : SubOperation π (τ ⋙ D.toForget),
      ((D.fromForgetParts τ hτ).obj x).leaves = x.leaves := fun x =>
    Finset.ext fun a => SubOperation.mem_leaves.trans (Iff.trans
      (iff_of_eq (congrArg (fun u : Fin _ → Option _ => u a = some x.root)
        (hmap _ _ x.le_last))) (SubOperation.mem_leaves (x := x)).symm)
  refine CategoryTheory.Functor.hext
    (fun x => congrArg (fun s => FinPtd.of (Finset.card s)) (hleaves x)) fun x y f => ?_
  exact heq_leavesMap (hleaves x) (hleaves y) _ _ fun c _ =>
    congrArg (fun u : Fin _ → Option _ => u c) (hmap _ _ f.level_le)

variable (hU' : U ≫ β' = pullback.snd _ _ ≫ β)

include hU' in
/-- **Sections over stages pull back along the map that drops positions.** -/
theorem isCorrespondenceSection_fromForgetPoints {s : partPoints ω' τ ⟶ E}
    (hs : IsCorrespondenceSection ω' β' p τ s) :
    IsCorrespondenceSection ω β p (τ ⋙ D.toForget) (D.fromForgetPoints τ hτ U hU ≫ s) := by
  refine ⟨?_, fun e he => hs.2 _ ?_⟩
  · rw [Category.assoc, hs.1, partPoints.base, partPoints.base, comp_lift]
    refine congrArg₂ lift ?_ ?_
    · refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg (D.toForgetPoints τ hτ ≫ ·) hU').trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ β) (pullback.lift_snd _ _ _))
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (SubOperation.toFinPtd τ))
        (D.fromForgetPoints_fst τ hτ U hU)).trans ((Category.assoc _ _ _).trans ?_))
      exact congrArg (pullback.fst _ _ ≫ ·)
        (congrArg nerveMap (D.fromForgetParts_toFinPtd τ hτ))
  · have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (D.fromForgetPoints_fst τ hτ U hU) (op ⦋1⦌)) e
    rw [NatTrans.comp_app_apply] at h
    exact (congrArg SubOperation.IsLevelEdge h).mpr he

end InsertionData

end LanglandsTheory
