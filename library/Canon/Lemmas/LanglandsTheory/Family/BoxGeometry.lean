import Canon.InfinityCat.CorrespondenceFibre
import Canon.Lemmas.LanglandsTheory.Family.PartValueFamilies
import Canon.Lemmas.LanglandsTheory.Family.RaisedValues

/-!
# The points over the parts of one output

Over an edge of operators an output has three parts with last level one: from the first level at
level zero and at level one, and the part at the end.  The first two have one operation, so the
points over them are the space of that operation times an interval; the points over the last two
have constant positions.

## Main definitions

* `LanglandsTheory.raisedPart`: the part from the first level at level one.
* `LanglandsTheory.sourcePoints`, `LanglandsTheory.toSource`: the identification of the points over
  the parts from the first level.
* `LanglandsTheory.outputPoints`: the points over the parts at level one.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {σ : ComposableArrows O 1}

/-- The part of an output from the first level, at level one. -/
abbrev raisedPart (c : Fin (π.obj (σ.obj 1)).card) : SubOperation π σ :=
  ⟨0, 1, 1, Fin.zero_le _, le_rfl, c⟩

/-- The map raising the level. -/
def crossHom (c : Fin (π.obj (σ.obj 1)).card) : startPart c ⟶ raisedPart c :=
  ⟨le_rfl, Fin.zero_le _, le_rfl, positionMap_map_self _ _⟩

/-- The parts of an output from the first level. -/
abbrev sourceOf (c : Fin (π.obj (σ.obj 1)).card) : Set (SubOperation π σ) :=
  {startPart c, raisedPart c}

/-- The parts of an output at level one. -/
abbrev outputOf (c : Fin (π.obj (σ.obj 1)).card) : Set (SubOperation π σ) :=
  {raisedPart c, endPart c}

/-- A chain of parts of one output from the first level has a constant operation. -/
theorem toOperation_of_sourceOf (c : Fin (π.obj (σ.obj 1)).card) {m : ℕ}
    (F : ComposableArrows (SubOperation π σ) m) (hF : ∀ i, F.obj i ∈ sourceOf c) :
    F ⋙ SubOperation.toOperation σ =
      (Functor.const _).obj ((SubOperation.toOperation σ).obj (startPart c)) := by
  refine CategoryTheory.Functor.hext (fun i => ?_) fun i j h => ?_
  · rcases hF i with e | e <;> exact (congrArg (SubOperation.toOperation σ).obj e).trans rfl
  · have key : ∀ (x y : SubOperation π σ) (f : x ⟶ y), x ∈ sourceOf c → y ∈ sourceOf c →
        (SubOperation.toOperation σ).map f ≍
          𝟙 ((SubOperation.toOperation σ).obj (startPart c)) := by
      rintro x y f (rfl | rfl) (rfl | rfl) <;>
        exact heq_of_eq (Operation.Hom.ext (σ.map_id _) (σ.map_id _))
    exact key _ _ (F.map h) (hF i) (hF j)

variable {B E W : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B)

/-- The map raising the level keeps the operation. -/
theorem crossHom_toOperation (c : Fin (π.obj (σ.obj 1)).card) :
    (fst (partSpace ω (startPart c)) (Δ[1] : SSet.{w}) ≫ pullback.snd _ _) ≫ ω =
      snd _ _ ≫ partEdge (crossHom c) ≫ nerveMap (SubOperation.toOperation σ) := by
  rw [Category.assoc, ← pullback.condition]
  ext d x
  refine Eq.trans ?_ (toOperation_of_sourceOf c _ fun i => ?_).symm
  · rfl
  · change (ComposableArrows.mk₁ (crossHom c)).obj (stdSimplex.asOrderHom x.2 i) ∈ _
    generalize stdSimplex.asOrderHom x.2 i = a
    obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) a
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The space of an operation times the interval, over the parts from the first level. -/
abbrev sourcePoints (c : Fin (π.obj (σ.obj 1)).card) :
    partSpace ω (startPart c) ⊗ (Δ[1] : SSet.{w}) ⟶ partPoints ω σ :=
  partsPoints (partEdge (crossHom c)) (fst _ _ ≫ pullback.snd _ _) (crossHom_toOperation ω c)

/-- The parts of these points. -/
theorem partAt_sourcePoints (c : Fin (π.obj (σ.obj 1)).card) {d : SimplexCategoryᵒᵖ}
    (x : (partSpace ω (startPart c) ⊗ (Δ[1] : SSet.{w})).obj d) (i : Fin (d.unop.len + 1)) :
    partAt ω σ ((sourcePoints ω c).app d x) i =
      if stdSimplex.asOrderHom x.2 i = 0 then startPart c else raisedPart c := by
  refine (congrArg (fun F => F.obj i) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_fst (f := nerveMap (SubOperation.toOperation σ)) (g := ω)
      (snd _ _ ≫ partEdge (crossHom c)) (fst _ _ ≫ pullback.snd _ _) _) d) x)).trans ?_
  change (ComposableArrows.mk₁ (crossHom c)).obj (stdSimplex.asOrderHom x.2 i) = _
  generalize stdSimplex.asOrderHom x.2 i = a
  obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) a <;> rfl

/-- They lie over the parts from the first level. -/
theorem sourcePoints_mem (c : Fin (π.obj (σ.obj 1)).card) {d : SimplexCategoryᵒᵖ}
    (x : (partSpace ω (startPart c) ⊗ (Δ[1] : SSet.{w})).obj d) :
    (sourcePoints ω c).app d x ∈ ((partsIn σ (sourceOf c)).preimage (pullback.fst _ ω)).obj d :=
  fun i => by
    change partAt ω σ _ i ∈ _
    rw [partAt_sourcePoints]
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]

/-- Points over the parts from the first level, as points of the operation and a level. -/
def toSource (c : Fin (π.obj (σ.obj 1)).card) :
    (((partsIn σ (sourceOf c)).preimage (pullback.fst _ ω) :
        (partPoints ω σ).Subcomplex) : SSet.{w}) ⟶
      partSpace ω (startPart c) ⊗ (Δ[1] : SSet.{w}) :=
  lift (pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
      (Subfunctor.ι _ ≫ pullback.snd _ _) (by
        rw [Category.assoc, ← pullback.condition]
        ext d z
        exact (toOperation_of_sourceOf c _ z.2).symm))
    (Subfunctor.ι _ ≫ pullback.fst _ ω ≫ SubOperation.levelMap σ)

/-- It is a section of the points from the space of the operation. -/
theorem toSource_sourcePoints (c : Fin (π.obj (σ.obj 1)).card) :
    toSource ω c ≫ sourcePoints ω c = Subfunctor.ι _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst]
    ext d z
    refine chain_ext fun i => ?_
    change (ComposableArrows.mk₁ (crossHom c)).obj
      (((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z.1).obj i).level =
      ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z.1).obj i
    rcases z.2 i with e | e
    · exact (congrArg (fun y => (ComposableArrows.mk₁ (crossHom c)).obj y) (congrArg
        SubOperation.level e)).trans e.symm
    · exact (congrArg (fun y => (ComposableArrows.mk₁ (crossHom c)).obj y) (congrArg
        SubOperation.level e)).trans e.symm
  · rw [Category.assoc, pullback.lift_snd, toSource, lift_fst_assoc, pullback.lift_snd]

/-- The points over the parts of an output at level one. -/
abbrev outputPoints (c : Fin (π.obj (σ.obj 1)).card) : (partPoints ω σ).Subcomplex :=
  (partsIn σ (outputOf c)).preimage (pullback.fst _ ω)

/-- Their base. -/
abbrev outputBase (c : Fin (π.obj (σ.obj 1)).card) : (outputPoints ω c : SSet.{w}) ⟶ B :=
  (outputPoints ω c).ι ≫ pullback.snd _ _ ≫ β

/-- The space of the operation at level one. -/
def toOutput (c : Fin (π.obj (σ.obj 1)).card) :
    partSpace ω (startPart c) ⟶ (outputPoints ω c : SSet.{w}) :=
  Subcomplex.lift (ι₁ ≫ sourcePoints ω c) (by
    rintro d _ ⟨v, rfl⟩ i
    refine Or.inl ((partAt_sourcePoints ω c ((ι₁ : _ ⟶ _ ⊗ (Δ[1] : SSet.{w})).app d v) i).trans ?_)
    exact if_neg (show (1 : Fin 2) ≠ 0 by decide))

/-- It keeps the base. -/
theorem toOutput_base (c : Fin (π.obj (σ.obj 1)).card) :
    toOutput ω c ≫ outputBase ω β c = partSpace.base ω β (startPart c) := by
  refine (Subcomplex.lift_ι_assoc _ _ _).trans ?_
  rw [Category.assoc, pullback.lift_snd_assoc, Category.assoc, ι₁_fst_assoc]

/-- A point over both sets of parts comes from the space at level one. -/
theorem eq_toOutput_of_mem (c : Fin (π.obj (σ.obj 1)).card) {d : SimplexCategoryᵒᵖ}
    {z : (partPoints ω σ).obj d}
    (hs : z ∈ ((partsIn σ (sourceOf c)).preimage (pullback.fst _ ω)).obj d)
    (ho : z ∈ (outputPoints ω c).obj d) :
    ((toSource ω c).app d ⟨z, hs⟩).2 =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : partPoints ω σ ⟶ Δ[1]).app d z ∧
      ((toOutput ω c).app d ((toSource ω c).app d ⟨z, hs⟩).1).1 = z := by
  have hl : ((toSource ω c).app d ⟨z, hs⟩).2 =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : partPoints ω σ ⟶ Δ[1]).app d z := by
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    rcases ho i with e | e <;> exact congrArg SubOperation.level e
  refine ⟨hl, Eq.trans ?_ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (toSource_sourcePoints ω c) d) ⟨z, hs⟩)⟩
  exact congrArg ((sourcePoints ω c).app d) (Prod.ext rfl hl.symm)

/-- Their positions are constant. -/
theorem outputPoints_base (c : Fin (π.obj (σ.obj 1)).card) :
    (outputPoints ω c).ι ≫ partPoints.base ω β σ =
      lift (outputBase ω β c) (SSet.const (positionsVertex (raisedPart c))) := by
  rw [partPoints.base, comp_lift]
  refine congrArg (lift _) ?_
  ext d z
  let F := (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z.1
  have h1 : ∀ i, (F.obj i).level = 1 ∧ (F.obj i).last = 1 := fun i => by
    rcases z.2 i with e | e <;> exact ⟨congrArg SubOperation.level e, congrArg SubOperation.last e⟩
  have hobj : ∀ i, (SubOperation.toFinPtd σ).obj (F.obj i) =
      (SubOperation.toFinPtd σ).obj (raisedPart c) := fun i => by
    rcases z.2 i with e | e <;> exact (congrArg (SubOperation.toFinPtd σ).obj e).trans rfl
  refine CategoryTheory.Functor.ext hobj fun i j h => ?_
  obtain ⟨e, he⟩ := toFinPtd_map_of_eq (F.map h) ((h1 i).1.trans (h1 j).1.symm)
    ((h1 i).2.trans (h1 j).2.symm)
  change (SubOperation.toFinPtd σ).map (F.map h) =
    eqToHom (hobj i) ≫ (positionsVertex (raisedPart c)).map (𝟙 _) ≫ eqToHom (hobj j).symm
  refine he.trans (Eq.trans ?_ (congrArg (fun m => eqToHom (hobj i) ≫ m ≫ eqToHom (hobj j).symm)
    ((positionsVertex (raisedPart c)).map_id _)).symm)
  exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm

end LanglandsTheory

end
