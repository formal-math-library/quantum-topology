/-
Transport to the free sections over the intervals with a marked last vertex.
-/
import Canon.Lemmas.InfinityCat.Monadicity.FamilyCalculus
import Canon.Lemmas.InfinityCat.Monadicity.TopDelta

/-!
# Maps out of free sections

Let `q : N ⟶ N(Δᵒᵖ)` be an inner fibration with a chart `N(TopDeltaᵒᵖ) ⊗ C ⟶ N` over the maps
that preserve the greatest element: for the modules over a monad, these are the maps along which
the action does nothing to the marked entry.  A section `M` of `q` over `Z` receives, for every
map `η' : x ⟶ M₀` to its value at `[0]`, a transport from the marked intervals labelled by `x`,
and this transport is unique.  So the transport that defines the free sections is the one
attached to its unit, which is what makes free sections free (compare Lurie, *Higher algebra*,
Proposition 4.2.4.2).

## Main definitions and results

* `InfinityCat.Monadicity.IsTransport`: the transport attached to a map to the value at `[0]`.
* `InfinityCat.Monadicity.exists_isTransport`: it exists.
* `InfinityCat.Monadicity.exists_unit`, `InfinityCat.Monadicity.isTransport_of_isUnit`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Monadicity

noncomputable section

variable {E E' : Type u} [Category.{0} E] [Category.{0} E'] {Z W : SSet.{u}}

/-- Giving the ends of a family by equal maps keeps its map. -/
theorem FamilyArrow.copy_map {X : SSet.{u}} {a b a' b' : Z ⟶ X} (f : FamilyArrow a b)
    (ha : a = a') (hb : b = b') : (f.copy ha hb).map = f.map :=
  rfl

/-- The map of a transformation of functors on `Δ¹ᵒᵖ`, with a parameter. -/
def homotopyAt {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ E} (h : F ⟶ F') :
    (NDelta.{u} 1 ⊗ Z) ⊗ Δ[1] ⟶ nerve E :=
  fst _ _ ▷ Δ[1] ≫ nerveHomotopy h

/-- The map of a composable pair of transformations, with a parameter. -/
def prismAt {F F' F'' : (DeltaN.{u} 1)ᵒᵖ ⥤ E} (h : F ⟶ F') (h' : F' ⟶ F'') :
    (NDelta.{u} 1 ⊗ Z) ⊗ Δ[2] ⟶ nerve E :=
  fst _ _ ▷ Δ[2] ≫ nervePrism h h'

theorem ι₀_homotopyAt {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ E} (h : F ⟶ F') :
    ι₀ ≫ homotopyAt (Z := Z) h = fst _ _ ≫ nerveMap F :=
  congrArg (fst (NDelta.{u} 1) Z ≫ ·) (ι₀_nerveHomotopy h)

theorem ι₁_homotopyAt {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ E} (h : F ⟶ F') :
    ι₁ ≫ homotopyAt (Z := Z) h = fst _ _ ≫ nerveMap F' :=
  congrArg (fst (NDelta.{u} 1) Z ≫ ·) (ι₁_nerveHomotopy h)

theorem homotopyAt_comp_nerveMap {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ E} (h : F ⟶ F') (P : E ⥤ E') :
    homotopyAt (Z := Z) h ≫ nerveMap P = homotopyAt (Functor.whiskerRight h P) :=
  (Category.assoc _ _ _).trans
    (congrArg (fst (NDelta.{u} 1) Z ▷ Δ[1] ≫ ·) (nerveHomotopy_comp_nerveMap_eq_whiskerRight h P))

theorem homotopyAt_id (F : (DeltaN.{u} 1)ᵒᵖ ⥤ E) :
    homotopyAt (Z := Z) (𝟙 F) = fst _ _ ≫ fst _ _ ≫ nerveMap F :=
  (congrArg (fst (NDelta.{u} 1) Z ▷ Δ[1] ≫ ·) (nerveHomotopy_id F)).trans
    (whiskerRight_fst_assoc _ _ _)

theorem δ_two_prismAt {F F' F'' : (DeltaN.{u} 1)ᵒᵖ ⥤ E} (h : F ⟶ F') (h' : F' ⟶ F'') :
    (NDelta.{u} 1 ⊗ Z) ◁ stdSimplex.δ 2 ≫ prismAt h h' = homotopyAt h :=
  (whisker_exchange_assoc _ _ _).trans
    (congrArg (fst (NDelta.{u} 1) Z ▷ Δ[1] ≫ ·) (δ_two_nervePrism h h'))

theorem δ_zero_prismAt {F F' F'' : (DeltaN.{u} 1)ᵒᵖ ⥤ E} (h : F ⟶ F') (h' : F' ⟶ F'') :
    (NDelta.{u} 1 ⊗ Z) ◁ stdSimplex.δ 0 ≫ prismAt h h' = homotopyAt h' :=
  (whisker_exchange_assoc _ _ _).trans
    (congrArg (fst (NDelta.{u} 1) Z ▷ Δ[1] ≫ ·) (δ_zero_nervePrism h h'))

theorem δ_one_prismAt {F F' F'' : (DeltaN.{u} 1)ᵒᵖ ⥤ E} (h : F ⟶ F') (h' : F' ⟶ F'') :
    (NDelta.{u} 1 ⊗ Z) ◁ stdSimplex.δ 1 ≫ prismAt h h' = homotopyAt (h ≫ h') :=
  (whisker_exchange_assoc _ _ _).trans
    (congrArg (fst (NDelta.{u} 1) Z ▷ Δ[1] ≫ ·) (δ_one_nervePrism h h'))

/-- The map of the parameters that applies a functor to the interval. -/
def moveTo (F : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ) :
    NDelta.{u} 1 ⊗ Z ⟶ NDelta.{u} 1 ⊗ Z :=
  lift (fst _ _ ≫ nerveMap F) (snd _ _)

/-- Moving the parameters of a homotopy whiskers its transformation. -/
theorem moveTo_homotopyAt (A : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ)
    {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ E} (h : F ⟶ F') :
    moveTo A ▷ Δ[1] ≫ homotopyAt (Z := Z) h = homotopyAt (Functor.whiskerLeft A h) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveHomotopy h) ?_).trans
    ((Category.assoc _ _ _).trans (congrArg (fst (NDelta.{u} 1) Z ▷ Δ[1] ≫ ·)
      (whiskerRight_nerveMap_comp_nerveHomotopy A h))))
  ext d x <;> rfl

/-! ### Charts and sections -/

/-- Adjoining a marked greatest element, between opposite categories. -/
abbrev topOp : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ := TopDelta.addTop.op

/-- The constant functor at the order with one element. -/
abbrev baseOp : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ :=
  (Functor.const _).obj (op TopDelta.base)

/-- The transformation from the order with one element. -/
def fromBaseTo (F : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ) : baseOp ⟶ F where
  app X := (TopDelta.toBase (F.obj X).unop).op
  naturality _ _ _ := Quiver.Hom.unop_inj (Subsingleton.elim (α := _ ⟶ TopDelta.base.{u}) _ _)

theorem fromBaseTo_comp {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ} (h : F ⟶ F') :
    fromBaseTo F ≫ h = fromBaseTo F' :=
  NatTrans.ext (funext fun _ =>
    Quiver.Hom.unop_inj (Subsingleton.elim (α := _ ⟶ TopDelta.base.{u}) _ _))

/-- The intervals with a marked last vertex. -/
abbrev markedOp : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ := topOp ⋙ TopDelta.forget.op

/-- The constant functor at the interval with one vertex. -/
abbrev pointOp : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ := baseOp ⋙ TopDelta.forget.op

/-- Forgetting the marked vertex. -/
def skipTop : markedOp.{u} ⟶ 𝟭 _ where
  app X := (DeltaN.skipMarked.app X.unop).op
  naturality _ _ f := (NatTrans.op DeltaN.skipMarked).naturality f

/-- Merging two marked vertices. -/
def mergeOp : topOp.{u} ⟶ markedOp ⋙ topOp where
  app X := (TopDelta.mergeTop.app X.unop).op
  naturality _ _ f := (NatTrans.op TopDelta.mergeTop).naturality f

theorem mergeOp_skipTop :
    Functor.whiskerRight mergeOp.{u} TopDelta.forget.op ≫ Functor.whiskerLeft markedOp skipTop =
      𝟙 markedOp :=
  NatTrans.ext (funext fun X =>
    Quiver.Hom.unop_inj (TopDelta.skipMarked_mergeTop X.unop))

theorem mergeOp_topOp_skipTop :
    mergeOp.{u} ≫ Functor.whiskerRight skipTop topOp = 𝟙 topOp :=
  NatTrans.ext (funext fun X =>
    Quiver.Hom.unop_inj (TopDelta.addTop_skipMarked_mergeTop X.unop))

variable {N C : SSet.{u}} {q : N ⟶ NDelta.{u} 1}
variable (chart : nerve TopDelta.{u}ᵒᵖ ⊗ C ⟶ N)

/-- The family of objects given in the chart. -/
def chartVertex (F : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ) (b : NDelta.{u} 1 ⊗ Z ⟶ C) :
    NDelta.{u} 1 ⊗ Z ⟶ N :=
  lift (fst _ _ ≫ nerveMap F) b ≫ chart

/-- The map of a family of edges given in the chart. -/
def chartMap {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ} (h : F ⟶ F')
    (b : (NDelta.{u} 1 ⊗ Z) ⊗ Δ[1] ⟶ C) : (NDelta.{u} 1 ⊗ Z) ⊗ Δ[1] ⟶ N :=
  lift (homotopyAt h) b ≫ chart

/-- A family of edges given in the chart. -/
def chartArrow {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ} (h : F ⟶ F')
    {β β' : NDelta.{u} 1 ⊗ Z ⟶ C} (b : FamilyArrow β β') :
    FamilyArrow (chartVertex chart F β) (chartVertex chart F' β') where
  map := chartMap chart h b.map
  src := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) ((comp_lift _ _ _).trans
    (congrArg₂ lift (ι₀_homotopyAt h) b.src)))
  tgt := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) ((comp_lift _ _ _).trans
    (congrArg₂ lift (ι₁_homotopyAt h) b.tgt)))

/-- The map of the edges of a section along a transformation. -/
def sectionMap (M : NDelta.{u} 1 ⊗ Z ⟶ N) {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ}
    (h : F ⟶ F') : (NDelta.{u} 1 ⊗ Z) ⊗ Δ[1] ⟶ N :=
  lift (homotopyAt h) (fst _ _ ≫ snd _ _) ≫ M

/-- The edges of a section along a transformation. -/
def sectionArrow (M : NDelta.{u} 1 ⊗ Z ⟶ N) {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ}
    (h : F ⟶ F') : FamilyArrow (moveTo F ≫ M) (moveTo F' ≫ M) where
  map := sectionMap M h
  src := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) ((comp_lift _ _ _).trans
    (congrArg₂ lift (ι₀_homotopyAt h) (ι₀_fst_assoc _ _))))
  tgt := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) ((comp_lift _ _ _).trans
    (congrArg₂ lift (ι₁_homotopyAt h) (ι₁_fst_assoc _ _))))

variable {chart}

theorem fst_nerveMap_nerveForget (F : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ) :
    (fst (NDelta.{u} 1) Z ≫ nerveMap F) ≫ TopDelta.nerveForget =
      fst (NDelta.{u} 1) Z ≫ nerveMap (F ⋙ TopDelta.forget.op) :=
  rfl

/-- Families of edges in the chart compose. -/
theorem chartArrow_comp [Quasicategory C] {F F' F'' : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ}
    (h : F ⟶ F') (h' : F' ⟶ F'') {β β' β'' : NDelta.{u} 1 ⊗ Z ⟶ C} {b : FamilyArrow β β'}
    {b' : FamilyArrow β' β''} {b'' : FamilyArrow β β''} (e : b.hom ≫ b'.hom = b''.hom) :
    (chartArrow chart h b).hom ≫ (chartArrow chart h' b').hom =
      (chartArrow chart (h ≫ h') b'').hom := by
  obtain ⟨T, h₂, h₀, h₁⟩ := FamilyArrow.exists_triangle b b' b'' e
  refine FamilyArrow.hom_comp (lift (prismAt h h') T ≫ chart) _ _ _ ?_ ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) ((comp_lift _ _ _).trans
      (congrArg₂ lift (δ_two_prismAt h h') h₂)))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) ((comp_lift _ _ _).trans
      (congrArg₂ lift (δ_zero_prismAt h h') h₀)))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) ((comp_lift _ _ _).trans
      (congrArg₂ lift (δ_one_prismAt h h') h₁)))

/-- The edges of a section compose. -/
theorem sectionArrow_comp (M : NDelta.{u} 1 ⊗ Z ⟶ N)
    {F F' F'' : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ} (h : F ⟶ F') (h' : F' ⟶ F'') :
    (sectionArrow M h).hom ≫ (sectionArrow M h').hom = (sectionArrow M (h ≫ h')).hom := by
  refine FamilyArrow.hom_comp (lift (prismAt h h') (fst _ _ ≫ snd _ _) ≫ M) _ _ _ ?_ ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) ((comp_lift _ _ _).trans
      (congrArg₂ lift (δ_two_prismAt h h') (whiskerLeft_fst_assoc _ _ _))))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) ((comp_lift _ _ _).trans
      (congrArg₂ lift (δ_zero_prismAt h h') (whiskerLeft_fst_assoc _ _ _))))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) ((comp_lift _ _ _).trans
      (congrArg₂ lift (δ_one_prismAt h h') (whiskerLeft_fst_assoc _ _ _))))

/-- In the chart the class of a family depends only on the class of its part in `C`. -/
theorem chartArrow_hom_congr [Quasicategory C] {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ}
    (h : F ⟶ F') {β β' : NDelta.{u} 1 ⊗ Z ⟶ C} {b b' : FamilyArrow β β'}
    (e : b.hom = b'.hom) : (chartArrow chart h b).hom = (chartArrow chart h b').hom := by
  have e₁ := chartArrow_comp (chart := chart) h (𝟙 F') (b := b) (b' := FamilyArrow.id β')
    (b'' := b') (by rw [FamilyArrow.hom_id, Category.comp_id, e])
  have e₂ : (chartArrow chart (𝟙 F') (FamilyArrow.id β')).hom =
      (FamilyArrow.id (chartVertex chart F' β')).hom := by
    refine FamilyArrow.hom_congr _ _ ?_
    change chartMap chart _ _ = fst _ _ ≫ chartVertex chart F' β'
    rw [chartMap, chartVertex, homotopyAt_id, ← Category.assoc (fst (NDelta.{u} 1 ⊗ Z) Δ[1]),
      comp_lift]
    rfl
  rw [e₂, FamilyArrow.hom_id, Category.comp_id] at e₁
  rw [e₁]
  exact FamilyArrow.hom_congr _ _ (congrArg (fun g => chartMap chart g b'.map) (Category.comp_id h))

theorem moveTo_chartMap (A : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ)
    {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ} (h : F ⟶ F')
    (b : (NDelta.{u} 1 ⊗ Z) ⊗ Δ[1] ⟶ C) :
    moveTo A ▷ Δ[1] ≫ chartMap chart h b =
      chartMap chart (Functor.whiskerLeft A h) (moveTo A ▷ Δ[1] ≫ b) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) ((comp_lift _ _ _).trans
    (congrArg (lift · _) (moveTo_homotopyAt A h))))

theorem moveTo_sectionMap (A : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ)
    (M : NDelta.{u} 1 ⊗ Z ⟶ N) {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ} (h : F ⟶ F') :
    moveTo A ▷ Δ[1] ≫ sectionMap M h = sectionMap M (Functor.whiskerLeft A h) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) ((comp_lift _ _ _).trans
    (congrArg₂ lift (moveTo_homotopyAt A h) (by ext d a; rfl))))

variable (Z) in
/-- The inclusion of the parameters at the interval with one vertex. -/
def atPoint : Z ⟶ NDelta.{u} 1 ⊗ Z :=
  lift (const (nerveEquiv.symm (op (TopDelta.forget.obj TopDelta.base)))) (𝟙 Z)

theorem atPoint_snd : atPoint Z ≫ snd _ _ = 𝟙 Z :=
  lift_snd _ _

theorem snd_atPoint : snd (NDelta.{u} 1) Z ≫ atPoint Z = moveTo pointOp := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      ((comp_const _ _).trans ?_))
    exact ((lift_fst _ _).trans ((congrArg (fst (NDelta.{u} 1) Z ≫ ·)
      (nerveMap_const (op (TopDelta.forget.obj TopDelta.base)))).trans (comp_const _ _))).symm
  · rw [Category.assoc, atPoint_snd, Category.comp_id, moveTo, lift_snd]

variable (hchart : IsPullback chart (fst _ _) q TopDelta.nerveForget)
include hchart

theorem chartVertex_comp (F : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ) (b : NDelta.{u} 1 ⊗ Z ⟶ C) :
    chartVertex chart F b ≫ q = fst _ _ ≫ nerveMap (F ⋙ TopDelta.forget.op) := by
  rw [chartVertex, Category.assoc, hchart.w, lift_fst_assoc]
  exact fst_nerveMap_nerveForget F

theorem chartMap_comp {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ} (h : F ⟶ F')
    (b : (NDelta.{u} 1 ⊗ Z) ⊗ Δ[1] ⟶ C) :
    chartMap chart h b ≫ q = homotopyAt (Functor.whiskerRight h TopDelta.forget.op) := by
  rw [chartMap, Category.assoc, hchart.w, lift_fst_assoc]
  exact homotopyAt_comp_nerveMap h TopDelta.forget.op

/-- Two maps into the chart with the same projection and the same image are equal. -/
theorem chart_hom_ext {Y : SSet.{u}} {a : Y ⟶ nerve TopDelta.{u}ᵒᵖ} {b b' : Y ⟶ C}
    (h : lift a b ≫ chart = lift a b' ≫ chart) : b = b' := by
  simpa using congrArg (· ≫ snd _ _)
    (hchart.hom_ext h (by rw [lift_fst, lift_fst]))

/-- A family over the image of a functor to the chart lies in the chart. -/
theorem exists_eq_chartVertex (F : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ)
    (a : NDelta.{u} 1 ⊗ Z ⟶ N) (ha : a ≫ q = fst _ _ ≫ nerveMap (F ⋙ TopDelta.forget.op)) :
    ∃ b, a = chartVertex chart F b := by
  let l := hchart.lift a (fst _ _ ≫ nerveMap F) (ha.trans (fst_nerveMap_nerveForget F).symm)
  refine ⟨l ≫ snd _ _, ?_⟩
  rw [chartVertex]
  refine (hchart.lift_fst _ _ (ha.trans (fst_nerveMap_nerveForget F).symm)).symm.trans
    (congrArg (· ≫ chart) ?_)
  exact CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst]; exact hchart.lift_snd _ _ _)
    (by rw [lift_snd])

/-- A family of edges over a transformation in the chart lies in the chart. -/
theorem exists_eq_chartArrow {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ} (h : F ⟶ F')
    {β β' : NDelta.{u} 1 ⊗ Z ⟶ C}
    (f : FamilyArrow (chartVertex chart F β) (chartVertex chart F' β'))
    (hf : f.map ≫ q = homotopyAt (Functor.whiskerRight h TopDelta.forget.op)) :
    ∃ b : FamilyArrow β β', f.map = (chartArrow chart h b).map := by
  let l := hchart.lift f.map (homotopyAt h) (hf.trans (homotopyAt_comp_nerveMap h _).symm)
  have hl : l = lift (homotopyAt h) (l ≫ snd _ _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst]; exact hchart.lift_snd _ _ _)
      (by rw [lift_snd])
  have hm : f.map = lift (homotopyAt h) (l ≫ snd _ _) ≫ chart := by
    rw [← hl]
    exact (hchart.lift_fst _ _ _).symm
  refine ⟨⟨l ≫ snd _ _, ?_, ?_⟩, hm⟩
  · refine chart_hom_ext hchart (a := fst _ _ ≫ nerveMap F) ?_
    refine Eq.trans ?_ f.src
    exact (((congrArg (· ≫ chart) ((comp_lift _ _ _).trans (congrArg (lift · _)
      (ι₀_homotopyAt h)))).symm.trans (Category.assoc _ _ _))).trans (congrArg (ι₀ ≫ ·) hm.symm)
  · refine chart_hom_ext hchart (a := fst _ _ ≫ nerveMap F') ?_
    refine Eq.trans ?_ f.tgt
    exact (((congrArg (· ≫ chart) ((comp_lift _ _ _).trans (congrArg (lift · _)
      (ι₁_homotopyAt h)))).symm.trans (Category.assoc _ _ _))).trans (congrArg (ι₁ ≫ ·) hm.symm)

/-- In the chart a family with invertible part in the nerve has the class of its part in `C`. -/
theorem hom_eq_of_chartArrow_hom_eq [Quasicategory C] [Quasicategory N]
    {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ} (h : F ⟶ F') {β β' : NDelta.{u} 1 ⊗ Z ⟶ C}
    {b b' : FamilyArrow β β'} (e : (chartArrow chart h b).hom = (chartArrow chart h b').hom) :
    b.hom = b'.hom := by
  obtain ⟨T, h₂, h₀, h₁⟩ := FamilyArrow.exists_triangle (chartArrow chart h b)
    (FamilyArrow.id _) (chartArrow chart h b') (by rw [FamilyArrow.hom_id, Category.comp_id, e])
  have hT : T ≫ q = prismAt h (𝟙 F') ≫ nerveMap TopDelta.forget.op := by
    refine nerve_prism_hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) h₂).trans ?_)
      refine (chartMap_comp hchart h b.map).trans ?_
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap TopDelta.forget.op)
        (δ_two_prismAt h (𝟙 F'))).trans (homotopyAt_comp_nerveMap h TopDelta.forget.op))).symm
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) h₀).trans ?_)
      refine ((Category.assoc (fst _ _) (chartVertex chart F' β') q).trans
        (congrArg (fst _ _ ≫ ·) (chartVertex_comp hchart F' β'))).trans ?_
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap TopDelta.forget.op)
        ((δ_zero_prismAt h (𝟙 F')).trans (homotopyAt_id F')))).symm
  let l := hchart.lift T (prismAt h (𝟙 F')) hT
  have hl : ∀ (i : Fin 3) {a : (NDelta.{u} 1 ⊗ Z) ⊗ Δ[1] ⟶ nerve TopDelta.{u}ᵒᵖ}
      {c : (NDelta.{u} 1 ⊗ Z) ⊗ Δ[1] ⟶ C},
      (NDelta.{u} 1 ⊗ Z) ◁ stdSimplex.δ i ≫ prismAt h (𝟙 F') = a →
      (NDelta.{u} 1 ⊗ Z) ◁ stdSimplex.δ i ≫ T = lift a c ≫ chart →
        (NDelta.{u} 1 ⊗ Z) ◁ stdSimplex.δ i ≫ l ≫ snd _ _ = c := by
    intro i a c ha hc
    refine chart_hom_ext hchart (a := a) ?_
    refine Eq.trans ?_ (((congrArg (_ ≫ ·) (hchart.lift_fst T _ hT)).trans hc))
    refine Eq.trans (congrArg (· ≫ chart) ?_) (Category.assoc _ _ _)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (lift_fst _ _).trans (ha.symm.trans ((congrArg (_ ≫ ·)
        (hchart.lift_snd T _ hT).symm).trans (Category.assoc _ _ _).symm))
    · exact (lift_snd _ _).trans (Category.assoc _ _ _).symm
  have e' := FamilyArrow.hom_comp (l ≫ snd _ _) b (FamilyArrow.id β') b'
    (hl 2 (δ_two_prismAt _ _) h₂)
    (hl 0 ((δ_zero_prismAt _ _).trans (homotopyAt_id F')) (h₀.trans
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ chart) (comp_lift (fst (NDelta.{u} 1 ⊗ Z) Δ[1]) _ _))))))
    (hl 1 (δ_one_prismAt _ _) (h₁.trans (congrArg (fun g => chartMap chart g b'.map)
      (Category.comp_id h).symm)))
  rwa [FamilyArrow.hom_id, Category.comp_id] at e'

/-! ### The transport attached to a map to the value at `[0]` -/

omit hchart

variable (chart) in
/-- A family `ρ` of edges from the marked intervals labelled by `x` to a section `M` is the
*transport* attached to `η' : x ⟶ M₀` if it is `η'` followed by the edge to the marked interval,
read in the chart, and then by the edge of `M` that forgets the mark. -/
def IsTransport {x M₀ : Z ⟶ C} (M : NDelta.{u} 1 ⊗ Z ⟶ N) (η' : FamilyArrow x M₀)
    (ρ : FamilyArrow (chartVertex chart topOp (snd _ _ ≫ x)) M) : Prop :=
  ∃ (y : NDelta.{u} 1 ⊗ Z ⟶ C) (β : FamilyArrow (snd _ _ ≫ x) y)
    (μ : FamilyArrow (snd _ _ ≫ M₀) y) (t : FamilyArrow (chartVertex chart topOp y) M),
    t.map = sectionMap M skipTop ∧
    chartMap chart (fromBaseTo topOp) μ.map =
      sectionMap M (Functor.whiskerRight (fromBaseTo topOp) TopDelta.forget.op) ∧
    (η'.pre (snd _ _)).hom ≫ μ.hom = β.hom ∧
    (chartArrow chart (𝟙 topOp) β).hom ≫ t.hom = ρ.hom

theorem moveTo_id : moveTo (Z := Z) (𝟭 (DeltaN.{u} 1)ᵒᵖ) = 𝟙 _ := by
  ext d x <;> rfl

theorem moveTo_fst (F : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ) :
    moveTo (Z := Z) F ≫ fst _ _ = fst _ _ ≫ nerveMap F :=
  lift_fst _ _

theorem moveTo_section (F : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ)
    (M : NDelta.{u} 1 ⊗ Z ⟶ N) (hM : M ≫ q = fst _ _) :
    (moveTo F ≫ M) ≫ q = fst _ _ ≫ nerveMap F := by
  rw [Category.assoc, hM]
  exact moveTo_fst F

theorem sectionMap_comp (M : NDelta.{u} 1 ⊗ Z ⟶ N) (hM : M ≫ q = fst _ _)
    {F F' : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ} (h : F ⟶ F') :
    sectionMap M h ≫ q = homotopyAt h :=
  (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) hM).trans (lift_fst _ _))

include hchart

/-- Every map to the value at `[0]` of a section has a transport. -/
theorem exists_isTransport [InnerFibration q] [Quasicategory C] [Quasicategory N] {x M₀ : Z ⟶ C}
    (M : NDelta.{u} 1 ⊗ Z ⟶ N) (hM : M ≫ q = fst _ _)
    (hM₀ : moveTo pointOp ≫ M = chartVertex chart baseOp (snd _ _ ≫ M₀))
    (η' : FamilyArrow x M₀) :
    ∃ ρ : FamilyArrow (chartVertex chart topOp (snd _ _ ≫ x)) M,
      ρ.map ≫ q = homotopyAt skipTop ∧ IsTransport chart M η' ρ := by
  obtain ⟨y, hy⟩ := exists_eq_chartVertex hchart topOp (moveTo markedOp ≫ M)
    (moveTo_section markedOp M hM)
  let t : FamilyArrow (chartVertex chart topOp y) M :=
    (sectionArrow M skipTop).copy hy (by rw [moveTo_id, Category.id_comp])
  obtain ⟨μ, hμ⟩ := exists_eq_chartArrow hchart (fromBaseTo topOp)
    ((sectionArrow M (Functor.whiskerRight (fromBaseTo topOp) TopDelta.forget.op)).copy hM₀ hy)
    (sectionMap_comp M hM _)
  obtain ⟨β, hβ⟩ := (η'.pre (snd _ _)).exists_comp μ
  obtain ⟨ρ, hρq, hρ⟩ := (chartArrow chart (𝟙 topOp) β).exists_comp_over (p := q) t
    (prismAt (𝟙 markedOp) skipTop)
    ((chartMap_comp hchart _ _).trans (δ_two_prismAt (𝟙 markedOp) skipTop).symm)
    ((sectionMap_comp M hM skipTop).trans (δ_zero_prismAt (𝟙 markedOp) skipTop).symm)
  refine ⟨ρ, hρq.trans ((δ_one_prismAt (𝟙 markedOp) skipTop).trans ?_), y, β, μ, t, rfl, hμ.symm,
    hβ, hρ⟩
  rw [Category.id_comp]

/-! ### Units -/

section Free

variable [InnerFibration q] [Quasicategory C] [Quasicategory N]
variable {x : Z ⟶ C} {F : NDelta.{u} 1 ⊗ Z ⟶ N}
  (G : FamilyArrow (chartVertex chart topOp (snd _ _ ≫ x)) F)
  (hG : G.map ≫ q = homotopyAt skipTop)

variable (chart) in
/-- The family `η` is a unit of the transport `G`: the transport at the interval with one vertex,
after the edge to it, is `η` in the chart. -/
def IsUnit {F₀ : Z ⟶ C} (η : FamilyArrow x F₀) : Prop :=
  ∀ (u : FamilyArrow (chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ x))
      (moveTo pointOp ≫ chartVertex chart topOp (snd (NDelta.{u} 1) Z ≫ x)))
    (e : FamilyArrow (chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ x))
      (moveTo pointOp ≫ F)),
    u.map = chartMap chart (fromBaseTo (pointOp ⋙ topOp)) (fst _ _ ≫ snd _ _ ≫ x) →
    e.map = chartMap chart (𝟙 baseOp) (η.pre (snd (NDelta.{u} 1) Z)).map →
      u.hom ≫ (G.pre (moveTo pointOp)).hom = e.hom

omit [InnerFibration q] [Quasicategory C] [Quasicategory N] hchart in
theorem moveTo_chartVertex (A : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ)
    (F : (DeltaN.{u} 1)ᵒᵖ ⥤ TopDelta.{u}ᵒᵖ) (z : Z ⟶ C) :
    moveTo A ≫ chartVertex chart F (snd _ _ ≫ z) = chartVertex chart (A ⋙ F) (snd _ _ ≫ z) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) (by ext d a <;> rfl))

include hG

omit [InnerFibration q] [Quasicategory C] [Quasicategory N] hchart in
/-- The end of the transport is a section. -/
theorem free_comp : F ≫ q = fst _ _ := by
  rw [← G.tgt, Category.assoc, hG]
  exact ι₁_homotopyAt skipTop

omit [InnerFibration q] [Quasicategory C] [Quasicategory N] hchart in
theorem pre_moveTo_comp (A : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ) :
    (G.pre (moveTo A)).map ≫ q = homotopyAt (Functor.whiskerLeft A skipTop) :=
  (Category.assoc _ _ _).trans ((congrArg (moveTo A ▷ Δ[1] ≫ ·) hG).trans
    (moveTo_homotopyAt A skipTop))

omit [Quasicategory C] in
/-- A transport has a unit. -/
theorem exists_unit :
    ∃ (F₀ : Z ⟶ C) (η : FamilyArrow x F₀),
      moveTo pointOp ≫ F = chartVertex chart baseOp (snd _ _ ≫ F₀) ∧ IsUnit chart G η := by
  let u : FamilyArrow (chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ x))
      (moveTo pointOp ≫ chartVertex chart topOp (snd (NDelta.{u} 1) Z ≫ x)) :=
    (chartArrow chart (fromBaseTo (pointOp ⋙ topOp)) (FamilyArrow.id _)).copy rfl
      (moveTo_chartVertex pointOp topOp x).symm
  obtain ⟨k, hkq, hk⟩ := u.exists_comp_over (p := q) (G.pre (moveTo pointOp))
    (prismAt (Functor.whiskerRight (fromBaseTo (pointOp ⋙ topOp)) TopDelta.forget.op)
      (Functor.whiskerLeft pointOp skipTop))
    ((chartMap_comp hchart _ _).trans (δ_two_prismAt _ _).symm)
    ((pre_moveTo_comp G hG pointOp).trans (δ_zero_prismAt _ _).symm)
  obtain ⟨b₁, hb₁⟩ := exists_eq_chartVertex hchart baseOp (moveTo pointOp ≫ F)
    (moveTo_section pointOp F (free_comp G hG))
  have hid : Functor.whiskerRight (fromBaseTo (pointOp ⋙ topOp)) TopDelta.forget.op ≫
      Functor.whiskerLeft pointOp skipTop =
        Functor.whiskerRight (𝟙 (baseOp.{u})) TopDelta.forget.op :=
    NatTrans.ext (funext fun _ =>
      Quiver.Hom.unop_inj (Subsingleton.elim (α := _ ⟶ DeltaN.point.{u}) _ _))
  obtain ⟨b, hb⟩ := exists_eq_chartArrow hchart (𝟙 baseOp) (k.copy rfl hb₁)
    (((congrArg (· ≫ q) (FamilyArrow.copy_map _ _ _)).trans hkq).trans
      ((δ_one_prismAt _ _).trans (congrArg homotopyAt hid)))
  let P : Z ⟶ NDelta.{u} 1 ⊗ Z := atPoint Z
  have hP : snd (NDelta.{u} 1) Z ≫ P = moveTo pointOp := snd_atPoint
  let η : FamilyArrow x (P ≫ b₁) :=
    (b.pre P).copy (by rw [← Category.assoc, atPoint_snd, Category.id_comp]) rfl
  have hpre : (η.pre (snd (NDelta.{u} 1) Z)).map = moveTo pointOp ▷ Δ[1] ≫ b.map := by
    change snd _ _ ▷ Δ[1] ≫ P ▷ Δ[1] ≫ b.map = _
    rw [← comp_whiskerRight_assoc, hP]
  refine ⟨P ≫ b₁, η, ?_, fun u' e hu' he => ?_⟩
  · refine Eq.trans ?_ (congrArg (chartVertex chart baseOp)
      (show moveTo pointOp ≫ b₁ = snd _ _ ≫ P ≫ b₁ by rw [← Category.assoc, hP]))
    refine Eq.trans ?_ ((congrArg (moveTo pointOp ≫ ·) hb₁).trans ?_)
    · exact (congrArg (· ≫ F) (show moveTo pointOp = moveTo pointOp ≫ moveTo pointOp by
        ext d a <;> rfl)).trans (Category.assoc _ _ _)
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) (by ext d a <;> rfl))
  · refine FamilyArrow.hom_comp_congr (FamilyArrow.pre_hom_comp (moveTo pointOp) hk) _ _ _
      ?_ ?_ ?_
    · refine hu'.trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) ?_)).symm
      refine (comp_lift _ _ _).trans (congrArg₂ lift ((moveTo_homotopyAt pointOp _).trans ?_)
        (by ext d a; rfl))
      exact congrArg homotopyAt (show Functor.whiskerLeft pointOp (fromBaseTo (pointOp ⋙ topOp)) =
        fromBaseTo (pointOp ⋙ topOp) from NatTrans.ext (funext fun _ => rfl))
    · exact (congrArg (· ≫ G.map) (show moveTo pointOp ▷ Δ[1] = moveTo pointOp ▷ Δ[1] ≫
        moveTo pointOp ▷ Δ[1] by ext d a <;> rfl)).trans (Category.assoc _ _ _)
    · refine he.trans ((congrArg (chartMap chart (𝟙 baseOp)) hpre).trans ?_)
      refine (((congrArg (moveTo pointOp ▷ Δ[1] ≫ ·)
        ((FamilyArrow.copy_map k rfl hb₁).symm.trans hb)).trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ chart) ?_)).symm
      refine (comp_lift _ _ _).trans (congrArg (lift · _) ((moveTo_homotopyAt pointOp _).trans ?_))
      exact congrArg homotopyAt (show Functor.whiskerLeft pointOp (𝟙 baseOp) = 𝟙 baseOp from
        NatTrans.ext (funext fun _ => rfl))

omit [InnerFibration q] hchart hG in
/-- The transport at an interval, after the edge to it, is the unit followed by the edge of the
free section. -/
theorem comp_pre_eq_of_isUnit {F₀ : Z ⟶ C} {η : FamilyArrow x F₀} (hη : IsUnit chart G η)
    (hF₀ : moveTo pointOp ≫ F = chartVertex chart baseOp (snd _ _ ≫ F₀))
    (A : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ) (φ : pointOp ⟶ A)
    (v : FamilyArrow (chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ x))
      (moveTo A ≫ chartVertex chart topOp (snd (NDelta.{u} 1) Z ≫ x)))
    (e : FamilyArrow (chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ x))
      (chartVertex chart baseOp (snd _ _ ≫ F₀)))
    (t : FamilyArrow (chartVertex chart baseOp (snd _ _ ≫ F₀)) (moveTo A ≫ F))
    (hv : v.map = chartMap chart (fromBaseTo (A ⋙ topOp)) (fst _ _ ≫ snd _ _ ≫ x))
    (he : e.map = chartMap chart (𝟙 baseOp) (η.pre (snd (NDelta.{u} 1) Z)).map)
    (ht : t.map = sectionMap F φ) :
    v.hom ≫ (G.pre (moveTo A)).hom = e.hom ≫ t.hom := by
  let u : FamilyArrow (chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ x))
      (moveTo pointOp ≫ chartVertex chart topOp (snd (NDelta.{u} 1) Z ≫ x)) :=
    (chartArrow chart (fromBaseTo (pointOp ⋙ topOp)) (FamilyArrow.id _)).copy rfl
      (moveTo_chartVertex pointOp topOp x).symm
  let e' : FamilyArrow (chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ x))
      (moveTo pointOp ≫ F) := e.copy rfl hF₀.symm
  let a : FamilyArrow (moveTo pointOp ≫ chartVertex chart topOp (snd _ _ ≫ x))
      (moveTo A ≫ chartVertex chart topOp (snd (NDelta.{u} 1) Z ≫ x)) :=
    (chartArrow chart (Functor.whiskerRight φ topOp) (FamilyArrow.id _)).copy
      (moveTo_chartVertex pointOp topOp x).symm (moveTo_chartVertex A topOp x).symm
  let t' : FamilyArrow (moveTo pointOp ≫ F) (moveTo A ≫ F) := sectionArrow F φ
  have sq : a.hom ≫ (G.pre (moveTo A)).hom = (G.pre (moveTo pointOp)).hom ≫ t'.hom := by
    refine FamilyArrow.hom_comp_eq_of_square
      (lift (homotopyAt φ) (fst _ _ ≫ snd _ _) ▷ Δ[1] ≫ G.map) _ _ _ _ ?_ ?_ ?_ ?_
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map) (ι₀_comp _)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) G.src).trans ?_)))
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) ?_)
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
          ((lift_fst_assoc _ _ _).trans ((homotopyAt_comp_nerveMap φ topOp).trans
            (lift_fst _ _).symm)))
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
          ((lift_snd_assoc _ _ _).trans ((Category.assoc _ _ _).trans (lift_snd _ _).symm)))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map) (ι₁_comp _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) G.tgt)))
    · exact (comp_whiskerRight_assoc _ _ _ _).symm.trans (congrArg (fun ψ => ψ ▷ Δ[1] ≫ G.map)
        ((comp_lift _ _ _).trans (congrArg₂ lift (ι₀_homotopyAt φ) (ι₀_fst_assoc _ _))))
    · exact (comp_whiskerRight_assoc _ _ _ _).symm.trans (congrArg (fun ψ => ψ ▷ Δ[1] ≫ G.map)
        ((comp_lift _ _ _).trans (congrArg₂ lift (ι₁_homotopyAt φ) (ι₁_fst_assoc _ _))))
  have hua : u.hom ≫ a.hom = v.hom := by
    refine FamilyArrow.hom_comp_congr (chartArrow_comp (chart := chart)
      (fromBaseTo (pointOp ⋙ topOp)) (Functor.whiskerRight φ topOp)
      (b := FamilyArrow.id (snd (NDelta.{u} 1) Z ≫ x)) (b' := FamilyArrow.id _)
      (b'' := FamilyArrow.id _) (FamilyArrow.hom_comp_id _)) _ _ _
      (FamilyArrow.copy_map _ _ _) (FamilyArrow.copy_map _ _ _) ?_
    rw [fromBaseTo_comp]
    exact hv
  obtain ⟨k, hk⟩ := e'.exists_comp t'
  rw [FamilyArrow.hom_comp_congr hk e t k (FamilyArrow.copy_map e _ _).symm ht rfl, ← hk,
    ← hη u e' (FamilyArrow.copy_map _ _ _) ((FamilyArrow.copy_map e _ _).trans he),
    Category.assoc, ← sq, ← Category.assoc, hua]

/-- A family over the edges that forget the mark is the transport attached to its unit. -/
theorem isTransport_of_isUnit {F₀ : Z ⟶ C} {η : FamilyArrow x F₀} (hη : IsUnit chart G η)
    (hF₀ : moveTo pointOp ≫ F = chartVertex chart baseOp (snd _ _ ≫ F₀)) :
    IsTransport chart F η G := by
  have hF := free_comp G hG
  obtain ⟨y, hy⟩ := exists_eq_chartVertex hchart topOp (moveTo markedOp ≫ F)
    (moveTo_section markedOp F hF)
  let t : FamilyArrow (chartVertex chart topOp y) F :=
    (sectionArrow F skipTop).copy hy (by rw [moveTo_id, Category.id_comp])
  let s : FamilyArrow (chartVertex chart baseOp (snd _ _ ≫ F₀)) (chartVertex chart topOp y) :=
    (sectionArrow F (Functor.whiskerRight (fromBaseTo topOp) TopDelta.forget.op)).copy hF₀ hy
  obtain ⟨μ, hμ⟩ := exists_eq_chartArrow hchart (fromBaseTo topOp) s (sectionMap_comp F hF _)
  obtain ⟨β, hβ⟩ := (η.pre (snd (NDelta.{u} 1) Z)).exists_comp μ
  -- the transport at the marked interval, after merging the marks
  let R : NDelta.{u} 1 ⊗ Z ⟶ N :=
    moveTo markedOp ≫ chartVertex chart topOp (snd (NDelta.{u} 1) Z ≫ x)
  have hR : R = chartVertex chart (markedOp ⋙ topOp) (snd (NDelta.{u} 1) Z ≫ x) :=
    moveTo_chartVertex markedOp topOp x
  let m : FamilyArrow (chartVertex chart topOp (snd (NDelta.{u} 1) Z ≫ x)) R :=
    (chartArrow chart mergeOp (FamilyArrow.id _)).copy rfl hR.symm
  let g : FamilyArrow R (chartVertex chart topOp y) := (G.pre (moveTo markedOp)).copy rfl hy
  obtain ⟨k, hkq, hk⟩ := m.exists_comp_over (p := q) g
    (prismAt (Functor.whiskerRight mergeOp TopDelta.forget.op)
      (Functor.whiskerLeft markedOp skipTop))
    (((congrArg (· ≫ q) (FamilyArrow.copy_map _ _ _)).trans (chartMap_comp hchart _ _)).trans
      (δ_two_prismAt _ _).symm)
    (((congrArg (· ≫ q) (FamilyArrow.copy_map _ _ _)).trans (pre_moveTo_comp G hG markedOp)).trans
      (δ_zero_prismAt _ _).symm)
  obtain ⟨b, hb⟩ := exists_eq_chartArrow hchart (𝟙 topOp) k
    (hkq.trans ((δ_one_prismAt _ _).trans (congrArg homotopyAt
      (mergeOp_skipTop.trans (Functor.whiskerRight_id' _).symm))))
  have hb' : k.hom = (chartArrow chart (𝟙 topOp) b).hom := FamilyArrow.hom_congr _ _ hb
  -- its part in `C` is the unit followed by the edge to the marked interval
  have key : b.hom = β.hom := by
    refine hom_eq_of_chartArrow_hom_eq hchart (fromBaseTo topOp) ?_
    let e : FamilyArrow (chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ x))
        (chartVertex chart baseOp (snd _ _ ≫ F₀)) :=
      chartArrow chart (𝟙 baseOp) (η.pre (snd _ _))
    let v : FamilyArrow (chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ x)) R :=
      (chartArrow chart (fromBaseTo (markedOp ⋙ topOp)) (FamilyArrow.id _)).copy rfl hR.symm
    let v₀ := chartArrow chart (fromBaseTo topOp)
      (FamilyArrow.id (snd (NDelta.{u} 1) Z ≫ x))
    have hv₀ : v₀.hom ≫ m.hom = v.hom := by
      refine FamilyArrow.hom_comp_congr (chartArrow_comp (chart := chart) (fromBaseTo topOp) mergeOp
        (b := FamilyArrow.id (snd (NDelta.{u} 1) Z ≫ x)) (b' := FamilyArrow.id _)
        (b'' := FamilyArrow.id _) (FamilyArrow.hom_comp_id _)) _ _ _ rfl
        (FamilyArrow.copy_map _ _ _) ?_
      rw [fromBaseTo_comp]
      exact FamilyArrow.copy_map _ _ _
    obtain ⟨w, hw⟩ := e.exists_comp s
    have h₁ : v.hom ≫ g.hom = w.hom := by
      let s' : FamilyArrow (chartVertex chart baseOp (snd _ _ ≫ F₀)) (moveTo markedOp ≫ F) :=
        s.copy rfl hy.symm
      obtain ⟨w', hw'⟩ := e.exists_comp s'
      have h := (comp_pre_eq_of_isUnit G hη hF₀ markedOp
        (Functor.whiskerRight (fromBaseTo topOp) TopDelta.forget.op) v e s'
        (FamilyArrow.copy_map _ _ _) rfl
        ((FamilyArrow.copy_map s _ _).trans (FamilyArrow.copy_map _ _ _))).trans hw'
      refine (FamilyArrow.hom_comp_congr h v g (w'.copy rfl hy) rfl (FamilyArrow.copy_map _ _ _)
        (FamilyArrow.copy_map _ _ _)).trans ?_
      exact (FamilyArrow.hom_comp_congr hw' e s (w'.copy rfl hy) rfl
        (FamilyArrow.copy_map s _ _).symm (FamilyArrow.copy_map _ _ _)).symm.trans hw
    have e₁ : v₀.hom ≫ (chartArrow chart (𝟙 topOp) b).hom =
        (chartArrow chart (fromBaseTo topOp ≫ 𝟙 _) b).hom :=
      chartArrow_comp _ _ (FamilyArrow.id_comp_hom _)
    have e₂ : e.hom ≫ s.hom = (chartArrow chart (𝟙 baseOp ≫ fromBaseTo topOp) β).hom := by
      rw [FamilyArrow.hom_congr s _ hμ]
      exact chartArrow_comp _ _ hβ
    rw [← hb', ← hk, ← Category.assoc, hv₀, h₁, ← hw, e₂] at e₁
    refine ((FamilyArrow.hom_congr _ _ ?_).trans e₁.symm).trans (FamilyArrow.hom_congr _ _ ?_)
    · exact congrArg (fun h => chartMap chart h b.map) (Category.comp_id _).symm
    · exact congrArg (fun h => chartMap chart h β.map) (Category.id_comp _)
  refine ⟨y, β, μ, t, rfl, hμ.symm, hβ, ?_⟩
  -- the transport is the merge followed by the transport and the edge of the free section
  rw [← chartArrow_hom_congr (chart := chart) (𝟙 topOp) key, ← hb', ← hk, Category.assoc]
  let a : FamilyArrow R (chartVertex chart topOp (snd (NDelta.{u} 1) Z ≫ x)) :=
    (chartArrow chart (Functor.whiskerRight skipTop topOp) (FamilyArrow.id _)).copy hR.symm rfl
  have sq : a.hom ≫ G.hom = g.hom ≫ t.hom := by
    refine FamilyArrow.hom_comp_eq_of_square
      (lift (homotopyAt skipTop) (fst _ _ ≫ snd _ _) ▷ Δ[1] ≫ G.map) _ _ _ _ ?_ ?_ ?_ ?_
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map) (ι₀_comp _)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) G.src).trans ?_)))
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) ?_)
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
          ((lift_fst_assoc _ _ _).trans ((homotopyAt_comp_nerveMap skipTop topOp).trans
            (lift_fst _ _).symm)))
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
          ((lift_snd_assoc _ _ _).trans ((Category.assoc _ _ _).trans (lift_snd _ _).symm)))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map) (ι₁_comp _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) G.tgt)))
    · exact (comp_whiskerRight_assoc _ _ _ _).symm.trans (congrArg (fun ψ => ψ ▷ Δ[1] ≫ G.map)
        ((comp_lift _ _ _).trans (congrArg₂ lift (ι₀_homotopyAt skipTop) (ι₀_fst_assoc _ _))))
    · refine (comp_whiskerRight_assoc _ _ _ _).symm.trans
        ((congrArg (fun ψ => ψ ▷ Δ[1] ≫ G.map) ((?_ : _ = 𝟙 _))).trans ?_)
      · refine (comp_lift _ _ _).trans ((congrArg₂ lift (ι₁_homotopyAt skipTop)
          (ι₁_fst_assoc _ _)).trans ?_)
        exact moveTo_id
      · rw [id_whiskerRight, Category.id_comp]
  rw [← sq, ← Category.assoc]
  have hma : m.hom ≫ a.hom = (FamilyArrow.id (chartVertex chart topOp
      (snd (NDelta.{u} 1) Z ≫ x))).hom := by
    refine FamilyArrow.hom_comp_congr (chartArrow_comp (chart := chart) mergeOp
      (Functor.whiskerRight skipTop topOp) (b := FamilyArrow.id (snd (NDelta.{u} 1) Z ≫ x))
      (b' := FamilyArrow.id _) (b'' := FamilyArrow.id _)
      (FamilyArrow.hom_comp_id _)) _ _ _ (FamilyArrow.copy_map _ _ _)
      (FamilyArrow.copy_map _ _ _) ?_
    rw [mergeOp_topOp_skipTop]
    change fst _ _ ≫ chartVertex chart topOp _ = chartMap chart (𝟙 topOp) (fst _ _ ≫ _)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) ((comp_lift _ _ _).trans
      (congrArg (lift · _) (homotopyAt_id topOp).symm)))
  rw [hma, FamilyArrow.hom_id, Category.id_comp]

omit hG

omit [InnerFibration q] hchart in
/-- A transport has the map to the value at `[0]` as unit. -/
theorem IsTransport.isUnit {M₀ : Z ⟶ C} {η : FamilyArrow x M₀} (h : IsTransport chart F η G)
    (hF₀ : moveTo pointOp ≫ F = chartVertex chart baseOp (snd _ _ ≫ M₀)) :
    IsUnit chart G η := by
  obtain ⟨y, β, μ, t, ht, hμ, hβ, hρ⟩ := h
  intro v e hv he
  let mv : NDelta.{u} 1 ⊗ Z ⟶ NDelta.{u} 1 ⊗ Z := moveTo pointOp
  have hs : ∀ z : Z ⟶ C, mv ≫ snd _ _ ≫ z = snd _ _ ≫ z := fun z => lift_snd_assoc _ _ _
  have hy : mv ≫ chartVertex chart topOp y = chartVertex chart (pointOp ⋙ topOp) (mv ≫ y) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chart) (by ext d a <;> rfl))
  let β' : FamilyArrow (snd _ _ ≫ x) (mv ≫ y) := (β.pre mv).copy (hs x) rfl
  let μ' : FamilyArrow (snd _ _ ≫ M₀) (mv ≫ y) := (μ.pre mv).copy (hs M₀) rfl
  let Cβ := (chartArrow chart (𝟙 topOp) β).pre mv
  have hCβ : Cβ.map = chartMap chart (𝟙 (pointOp ⋙ topOp)) β'.map :=
    (moveTo_chartMap pointOp _ _).trans (congrArg (fun h => chartMap chart h β'.map)
      (Functor.whiskerLeft_id' _))
  have h₁ : v.hom ≫ Cβ.hom =
      ((chartArrow chart (fromBaseTo (pointOp ⋙ topOp)) β').copy rfl hy.symm).hom := by
    refine FamilyArrow.hom_comp_congr (chartArrow_comp (chart := chart)
      (fromBaseTo (pointOp ⋙ topOp)) (𝟙 _) (b := FamilyArrow.id _) (b' := β') (b'' := β')
      (FamilyArrow.id_comp_hom _)) _ _ _ hv hCβ ?_
    exact congrArg (fun h => chartMap chart h β'.map) (Category.comp_id _).symm
  have h₂ : (chartArrow chart (𝟙 baseOp) (η.pre (snd _ _))).hom ≫
      ((chartArrow chart (fromBaseTo (pointOp ⋙ topOp)) μ').copy rfl hy.symm).hom =
      ((chartArrow chart (fromBaseTo (pointOp ⋙ topOp)) β').copy rfl hy.symm).hom := by
    refine FamilyArrow.hom_comp_congr (chartArrow_comp (chart := chart) (𝟙 baseOp)
      (fromBaseTo (pointOp ⋙ topOp)) (b := η.pre (snd _ _)) (b' := μ') (b'' := β')
      (FamilyArrow.hom_comp_congr (FamilyArrow.pre_hom_comp mv hβ) _ _ _ ?_ rfl rfl)) _ _ _
      rfl rfl ?_
    · change snd _ _ ▷ Δ[1] ≫ η.map = mv ▷ Δ[1] ≫ snd _ _ ▷ Δ[1] ≫ η.map
      rw [← comp_whiskerRight_assoc, show mv ≫ snd _ _ = snd _ _ from lift_snd _ _]
    · exact congrArg (fun h => chartMap chart h β'.map) (Category.id_comp _).symm
  have h₃ : ((chartArrow chart (fromBaseTo (pointOp ⋙ topOp)) μ').copy rfl hy.symm).hom ≫
      (t.pre mv).hom =
        ((sectionArrow F (𝟙 pointOp)).copy hF₀ rfl).hom := by
    refine FamilyArrow.hom_comp_congr (sectionArrow_comp F
      (Functor.whiskerLeft pointOp (Functor.whiskerRight (fromBaseTo topOp) TopDelta.forget.op))
      (Functor.whiskerLeft pointOp skipTop)) _ _ _ ?_ ?_ ?_
    · refine Eq.trans ?_ ((congrArg (mv ▷ Δ[1] ≫ ·) hμ).trans (moveTo_sectionMap pointOp F _))
      refine Eq.trans ?_ (moveTo_chartMap pointOp _ _).symm
      exact congrArg (fun h => chartMap chart h μ'.map)
        (show fromBaseTo (pointOp ⋙ topOp) = Functor.whiskerLeft pointOp (fromBaseTo topOp) from
          NatTrans.ext (funext fun _ => rfl))
    · exact (congrArg (mv ▷ Δ[1] ≫ ·) ht).trans (moveTo_sectionMap pointOp F _)
    · exact congrArg (sectionMap F) (NatTrans.ext (funext fun _ =>
        Quiver.Hom.unop_inj (Subsingleton.elim (α := _ ⟶ DeltaN.point.{u}) _ _)))
  rw [← FamilyArrow.pre_hom_comp mv hρ, ← Category.assoc, h₁, ← h₂, Category.assoc, h₃]
  refine (FamilyArrow.hom_comp_congr (FamilyArrow.hom_comp_id
    (chartArrow chart (𝟙 baseOp) (η.pre (snd _ _)))) _ _ e rfl ?_ he)
  change sectionMap F (𝟙 pointOp) = fst _ _ ≫ chartVertex chart baseOp (snd _ _ ≫ M₀)
  rw [← hF₀, sectionMap, homotopyAt_id]
  exact (congrArg (· ≫ F) (comp_lift _ _ _).symm).trans (Category.assoc _ _ _)

omit [InnerFibration q] [Quasicategory C] hchart in
/-- Units restrict along maps of parameters. -/
theorem IsUnit.pre {M₀ : Z ⟶ C} {η : FamilyArrow x M₀} (h : IsUnit chart G η)
    (hF₀ : moveTo pointOp ≫ F = chartVertex chart baseOp (snd _ _ ≫ M₀))
    {W : SSet.{u}} (φ : W ⟶ Z)
    (G' : FamilyArrow (chartVertex chart topOp (snd _ _ ≫ φ ≫ x)) (NDelta.{u} 1 ◁ φ ≫ F))
    (hG' : G'.map = (NDelta.{u} 1 ◁ φ) ▷ Δ[1] ≫ G.map) :
    IsUnit chart G' (η.pre φ) := by
  let u : FamilyArrow (chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ x))
      (moveTo pointOp ≫ chartVertex chart topOp (snd (NDelta.{u} 1) Z ≫ x)) :=
    (chartArrow chart (fromBaseTo (pointOp ⋙ topOp)) (FamilyArrow.id _)).copy rfl
      (moveTo_chartVertex pointOp topOp x).symm
  let e : FamilyArrow (chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ x))
      (moveTo pointOp ≫ F) :=
    (chartArrow chart (𝟙 baseOp) (η.pre (snd _ _))).copy rfl hF₀.symm
  intro v' e' hv' he'
  refine FamilyArrow.hom_comp_congr (FamilyArrow.pre_hom_comp (NDelta.{u} 1 ◁ φ)
    (h u e rfl rfl)) _ _ _ ?_ ?_ ?_
  · exact hv'.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ chart) (by ext d a <;> rfl))).symm
  · refine (congrArg (moveTo pointOp ▷ Δ[1] ≫ ·) hG').trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map) (by ext d a <;> rfl)).trans
      (Category.assoc _ _ _))
  · exact he'.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ chart) (by ext d a <;> rfl))).symm

omit [InnerFibration q] in
/-- A unit is unique. -/
theorem IsUnit.hom_unique {M₀ : Z ⟶ C} {η η' : FamilyArrow x M₀} (h : IsUnit chart G η)
    (h' : IsUnit chart G η')
    (hF₀ : moveTo pointOp ≫ F = chartVertex chart baseOp (snd _ _ ≫ M₀)) : η.hom = η'.hom := by
  let u : FamilyArrow (chartVertex chart baseOp (snd (NDelta.{u} 1) Z ≫ x))
      (moveTo pointOp ≫ chartVertex chart topOp (snd (NDelta.{u} 1) Z ≫ x)) :=
    (chartArrow chart (fromBaseTo (pointOp ⋙ topOp)) (FamilyArrow.id _)).copy rfl
      (moveTo_chartVertex pointOp topOp x).symm
  have e : ((chartArrow chart (𝟙 baseOp) (η.pre (snd _ _))).copy rfl hF₀.symm).hom =
      ((chartArrow chart (𝟙 baseOp) (η'.pre (snd _ _))).copy rfl hF₀.symm).hom :=
    (h u _ rfl rfl).symm.trans (h' u _ rfl rfl)
  have hs : (η.pre (snd (NDelta.{u} 1) Z)).hom = (η'.pre (snd (NDelta.{u} 1) Z)).hom := by
    refine hom_eq_of_chartArrow_hom_eq hchart (𝟙 baseOp) ?_
    refine (FamilyArrow.hom_comp_id _).symm.trans ?_
    exact FamilyArrow.hom_comp_congr ((FamilyArrow.hom_comp_id _).trans e) _ _ _ rfl
      (congrArg (fst _ _ ≫ ·) hF₀.symm) rfl
  have hp := FamilyArrow.pre_hom_congr (atPoint Z) hs
  refine (FamilyArrow.hom_comp_id η).symm.trans (FamilyArrow.hom_comp_congr
    ((FamilyArrow.hom_comp_id _).trans hp) _ _ _ ?_ ?_ ?_)
  · exact ((comp_whiskerRight_assoc _ _ _ _).symm.trans (by
      rw [atPoint_snd, id_whiskerRight, Category.id_comp])).symm
  · exact congrArg (fst _ _ ≫ ·) (by rw [← Category.assoc, atPoint_snd, Category.id_comp])
  · exact ((comp_whiskerRight_assoc _ _ _ _).symm.trans (by
      rw [atPoint_snd, id_whiskerRight, Category.id_comp])).symm

end Free

end

end InfinityCat.Monadicity
