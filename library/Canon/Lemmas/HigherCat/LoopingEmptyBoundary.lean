import Canon.Lemmas.HigherCat.LoopingLift
import Canon.Lemmas.HigherCat.ClosedCellsUnit

/-!
# The cells with empty boundary of a Γ-object

For a functor `A` out of Segal's category `Γ` the composite `⟨m⟩ → ⟨0⟩ → ⟨m⟩` acts on `A⟨m⟩` by
forgetting all entries. The simplices all of whose faces in the first `k` directions are fixed
by it, those with empty boundary, form a sub-`Γ`-object. Its cells of multi-index
`(1, …, 1, K)` lift naturally to its `k`-fold looping at the images of an object `e` of `A⟨0⟩`,
as soon as `A⟨0⟩` contracts to `e`.

## Main definitions and results

* `HigherCat.noEntries A m`: the map that forgets all entries.
* `HigherCat.emptyBoundary k A`, `HigherCat.emptyBoundaryIncl k A`: the sub-`Γ`-object.
* `HigherCat.cellLift k A P`: the natural lift, with `cellLift_comp_cells`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- Any two morphisms to `⟨0⟩` are equal. -/
theorem SegalGamma.hom_to_zero_ext {m : SegalGamma} (f g : @Quiver.Hom SegalGamma _ m (0 : ℕ)) :
    f = g := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  exact Subsingleton.elim (α := Fin 1) _ _

/-- Forgetting all entries: the action of `⟨m⟩ → ⟨0⟩ → ⟨m⟩`. -/
def noEntries (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (m : SegalGamma) :
    A.obj m ⟶ A.obj m :=
  A.map (SegalGamma.zeroHom m) ≫ A.map (SegalGamma.unitHom m)

/-- Forgetting all entries commutes with the maps of the `Γ`-object. -/
theorem map_comp_noEntries (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {m m' : SegalGamma}
    (f : m ⟶ m') : A.map f ≫ noEntries A m' = noEntries A m ≫ A.map f := by
  unfold noEntries
  rw [← A.map_comp_assoc, Category.assoc, ← A.map_comp, ← A.map_comp, ← A.map_comp,
    SegalGamma.hom_to_zero_ext (f ≫ SegalGamma.zeroHom m') (SegalGamma.zeroHom m),
    SegalGamma.hom_zero_ext (SegalGamma.unitHom m ≫ f) (SegalGamma.unitHom m')]

/-- At `⟨0⟩` there are no entries to forget. -/
theorem noEntries_zero (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    noEntries A (0 : ℕ) = 𝟙 _ := by
  unfold noEntries
  rw [← A.map_comp, SegalGamma.hom_zero_ext (_ ≫ _) (𝟙 _), A.map_id]

variable (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))

/-- A simplex has empty boundary when its faces in the first `k` directions have no entries. -/
def HasEmptyBoundary (m : SegalGamma) (M : (Fin (n + k) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (p : ((A.obj m).obj M).obj L) : Prop :=
  ∀ (M' : (Fin (n + k) → SimplexCategory)ᵒᵖ) (φ : M ⟶ M') (i : Fin (n + k)), (i : ℕ) < k →
    (∀ a b, (φ.unop i).toOrderHom a = (φ.unop i).toOrderHom b) →
      ((noEntries A m).app M').app L (((A.obj m).map φ).app L p) = ((A.obj m).map φ).app L p

variable {k A}

/-- Empty boundary passes to degenerations and faces in the simplex. -/
theorem HasEmptyBoundary.spatial {m : SegalGamma} {M : (Fin (n + k) → SimplexCategory)ᵒᵖ}
    {L L' : SimplexCategoryᵒᵖ} {p : ((A.obj m).obj M).obj L} (h : HasEmptyBoundary k A m M L p)
    (σ : L ⟶ L') : HasEmptyBoundary k A m M L' (((A.obj m).obj M).map σ p) := by
  intro M' φ i hi hφ
  rw [NatTrans.naturality_apply ((A.obj m).map φ) σ p,
    NatTrans.naturality_apply ((noEntries A m).app M') σ]
  exact congrArg _ (h M' φ i hi hφ)

/-- Empty boundary passes along the structure maps. -/
theorem HasEmptyBoundary.map {m : SegalGamma} {M M₁ : (Fin (n + k) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {p : ((A.obj m).obj M).obj L} (h : HasEmptyBoundary k A m M L p)
    (ψ : M ⟶ M₁) : HasEmptyBoundary k A m M₁ L (((A.obj m).map ψ).app L p) := by
  intro M' φ i hi hφ
  have e : ((A.obj m).map φ).app L (((A.obj m).map ψ).app L p) =
      ((A.obj m).map (ψ ≫ φ)).app L p := by rw [Functor.map_comp]; rfl
  rw [e]
  refine h M' (ψ ≫ φ) i hi fun a b => ?_
  exact congrArg (ψ.unop i).toOrderHom (hφ a b)

/-- Empty boundary passes along the maps of `Γ`. -/
theorem HasEmptyBoundary.gamma {m m' : SegalGamma} {M : (Fin (n + k) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {p : ((A.obj m).obj M).obj L} (h : HasEmptyBoundary k A m M L p)
    (f : m ⟶ m') : HasEmptyBoundary k A m' M L (((A.map f).app M).app L p) := by
  intro M' φ i hi hφ
  have e : ((A.obj m').map φ).app L (((A.map f).app M).app L p) =
      ((A.map f).app M').app L (((A.obj m).map φ).app L p) :=
    (congrArg (fun t => t.app L p) ((A.map f).naturality φ)).symm
  rw [e]
  refine (congrArg (fun t => (t.app M').app L (((A.obj m).map φ).app L p))
    (map_comp_noEntries A f)).trans ?_
  exact congrArg (((A.map f).app M').app L) (h M' φ i hi hφ)

variable (k A)

/-- The sub-`Γ`-object of the simplices with empty boundary. -/
def emptyBoundary : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k) where
  obj m :=
    { obj := fun M =>
        { obj := fun L => {p : ((A.obj m).obj M).obj L // HasEmptyBoundary k A m M L p}
          map := fun σ => TypeCat.ofHom fun p => ⟨_, p.2.spatial σ⟩
          map_id := fun L => by
            ext p : 3
            exact Subtype.ext (congrArg (fun t => t p.1) (((A.obj m).obj M).map_id L))
          map_comp := fun σ τ => by
            ext p : 3
            exact Subtype.ext (congrArg (fun t => t p.1) (((A.obj m).obj M).map_comp σ τ)) }
      map := fun φ =>
        { app := fun L => TypeCat.ofHom fun p => ⟨_, p.2.map φ⟩
          naturality := fun L L' σ => ConcreteCategory.hom_ext _ _
            fun (p : {p : ((A.obj m).obj _).obj L // HasEmptyBoundary k A m _ L p}) =>
              Subtype.ext (NatTrans.naturality_apply ((A.obj m).map φ) σ p.1) }
      map_id := fun M => by
        ext L p : 4
        exact Subtype.ext (congrArg (fun t => t.app L p.1) ((A.obj m).map_id M))
      map_comp := fun φ ψ => by
        ext L p : 4
        exact Subtype.ext (congrArg (fun t => t.app L p.1) ((A.obj m).map_comp φ ψ)) }
  map f :=
    { app := fun M =>
        { app := fun L => TypeCat.ofHom fun p => ⟨_, p.2.gamma f⟩
          naturality := fun L L' σ => ConcreteCategory.hom_ext _ _
            fun (p : {p : ((A.obj _).obj M).obj L // HasEmptyBoundary k A _ M L p}) =>
              Subtype.ext (NatTrans.naturality_apply ((A.map f).app M) σ p.1) }
      naturality := fun M M' φ => by
        ext L p : 4
        exact Subtype.ext (congrArg (fun t => t.app L p.1) ((A.map f).naturality φ)) }
  map_id m := by
    ext M L p : 6
    exact Subtype.ext (congrArg (fun t => (t.app M).app L p.1) (A.map_id m))
  map_comp f g := by
    ext M L p : 6
    exact Subtype.ext (congrArg (fun t => (t.app M).app L p.1) (A.map_comp f g))

/-- The inclusion of the simplices with empty boundary. -/
def emptyBoundaryIncl : emptyBoundary k A ⟶ A where
  app m :=
    { app := fun M => { app := fun L => TypeCat.ofHom fun p => p.1 } }

/-- At `⟨0⟩` every simplex has empty boundary. -/
theorem hasEmptyBoundary_zero (M : (Fin (n + k) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (p : ((A.obj (0 : ℕ)).obj M).obj L) : HasEmptyBoundary k A (0 : ℕ) M L p := by
  intro M' φ i hi hφ
  rw [noEntries_zero]
  rfl

/-- The simplices without entries, in the simplices with empty boundary. -/
def emptyBoundaryUnit (m : SegalGamma) : A.obj (0 : ℕ) ⟶ (emptyBoundary k A).obj m where
  app M :=
    { app := fun L => TypeCat.ofHom fun p =>
        ⟨((A.map (SegalGamma.unitHom m)).app M).app L p,
          (hasEmptyBoundary_zero k A M L p).gamma (SegalGamma.unitHom m)⟩
      naturality := fun L L' σ => ConcreteCategory.hom_ext _ _
        fun (p : ((A.obj (0 : ℕ)).obj M).obj L) => Subtype.ext
          (NatTrans.naturality_apply ((A.map (SegalGamma.unitHom m)).app M) σ p) }
  naturality M M' φ := by
    ext L p : 4
    exact Subtype.ext
      (congrArg (fun t => t.app L p) ((A.map (SegalGamma.unitHom m)).naturality φ))

/-- The simplices without entries are natural in `Γ`. -/
theorem emptyBoundaryUnit_comp_map {m m' : SegalGamma} (f : m ⟶ m') :
    emptyBoundaryUnit k A m ≫ (emptyBoundary k A).map f = emptyBoundaryUnit k A m' := by
  ext M L p : 6
  refine Subtype.ext ?_
  show ((A.map f).app M).app L (((A.map (SegalGamma.unitHom m)).app M).app L p) =
    ((A.map (SegalGamma.unitHom m')).app M).app L p
  rw [← SegalGamma.hom_zero_ext (SegalGamma.unitHom m ≫ f) (SegalGamma.unitHom m'), A.map_comp]
  rfl

/-- An object of `A⟨0⟩`, as an object of the sub-`Γ`-object. -/
def emptyBoundaryObj (e : (A.obj (0 : ℕ)).Obj) : ((emptyBoundary k A).obj (0 : ℕ)).Obj :=
  ⟨e, hasEmptyBoundary_zero k A _ _ e⟩

/-- The images of `e` without entries are those in the sub-`Γ`-object. -/
theorem objMap_emptyBoundaryUnit (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) :
    objMap (emptyBoundaryUnit k A m) e =
      gammaBase (emptyBoundary k A) (emptyBoundaryObj k A e) m :=
  rfl

/-- Forgetting the entries of the cells. -/
def emptyBoundaryForget (m : SegalGamma) :
    loopSlice k ((emptyBoundary k A).obj m) ⟶ loopSlice k (A.obj (0 : ℕ)) :=
  loopSliceMap k ((emptyBoundaryIncl k A).app m ≫ A.map (SegalGamma.zeroHom m))

/-- The cells with empty boundary have the faces of cells without entries. -/
theorem sameFaces_emptyBoundaryForget (m : SegalGamma) :
    SameFaces k (emptyBoundaryUnit k A m) (𝟙 (loopSlice k ((emptyBoundary k A).obj m)))
      (emptyBoundaryForget k A m) := by
  intro K M φ i hi hφ
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun (p : {p :
    ((A.obj m).obj (op (loopIndex k K))).obj L //
      HasEmptyBoundary k A m (op (loopIndex k K)) L p}) => Subtype.ext ?_
  exact (p.2 (op M) φ.op i hi hφ).symm.trans
    (congrArg (fun t => t.app L p.1) ((noEntries A m).naturality φ.op))

/-- The lift of the cells with empty boundary to the looping, for a contraction of `A⟨0⟩`. -/
noncomputable def cellLift {e : (A.obj (0 : ℕ)).Obj} (P : Contraction (A.obj (0 : ℕ)) e) :
    emptyBoundary k A ⋙ (Functor.whiskeringLeft _ _ _).obj (loopIndexFunctor k).op ⟶
      loopGamma k (emptyBoundary k A) (emptyBoundaryObj k A e) where
  app m := loopLift k (emptyBoundaryUnit k A m) P (objMap_emptyBoundaryUnit k A e m)
    (𝟙 (loopSlice k ((emptyBoundary k A).obj m))) (emptyBoundaryForget k A m)
    (sameFaces_emptyBoundaryForget k A m)
  naturality m m' f := by
    refine (comp_loopLift k _ P _ (loopSliceMap k ((emptyBoundary k A).map f)) _ _ _).trans ?_
    refine Eq.trans ?_ (loopLift_comp_iteratedLoopingMap k _ P _ _
      (emptyBoundaryUnit_comp_map k A f) (objMap_map_gammaBase _ _ f)
      (objMap_emptyBoundaryUnit k A e m') _ _ _).symm
    refine loopLift_congr k rfl P _ _ ?_ ?_ _ _
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine NatTrans.ext (funext fun K => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
        fun p => ?_)
      refine (congrArg (fun t => (t.app (op (loopIndex k K.unop))).app L p.1)
        (A.map_comp f (SegalGamma.zeroHom m'))).symm.trans ?_
      rw [SegalGamma.hom_to_zero_ext (f ≫ SegalGamma.zeroHom m') (SegalGamma.zeroHom m)]
      rfl

/-- The cells under the lift are the cells. -/
theorem cellLift_comp_cells {e : (A.obj (0 : ℕ)).Obj} (P : Contraction (A.obj (0 : ℕ)) e)
    (m : SegalGamma) :
    (cellLift k A P).app m ≫
        loopCells k ((emptyBoundary k A).obj m)
          (gammaBase (emptyBoundary k A) (emptyBoundaryObj k A e) m) = 𝟙 _ :=
  loopLift_comp_cells k (emptyBoundaryUnit k A m) P _ _ _ _

end HigherCat
