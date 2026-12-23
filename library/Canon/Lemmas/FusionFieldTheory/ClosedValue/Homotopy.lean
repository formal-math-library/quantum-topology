/-
Homotopic coherent maps of Γ-objects have the same values at closed cells.
-/
import Canon.Lemmas.HigherCat.ClosedValue
import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Values at closed cells along paths of field theories

An edge of the space of homotopy coherent maps from `F` to `A` is a coherent family with one
parameter in `Δ[1]`. Read as a coherent map out of the cylinder on `F`, its transpose is a
natural transformation from `F` to the paths in the resolution of `A` whose two ends are the
strict models of the two ends of the edge. So these strict models act in the same way on the
path components of closed cells.

## Main definitions and results

* `FusionFieldTheory.cylinderFamily`: a family with parameter `Δ[1]`, read on the cylinder.
* `FusionFieldTheory.exists_strictify_homotopy`: the homotopy of strict models.
* `FusionFieldTheory.isClosedValue_iff_of_edge`: the two ends of an edge have the same values.
* `FusionFieldTheory.isLoopValue_iff_of_π₀_mk_eq`: the values depend on the path component only.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace FusionFieldTheory

section Cylinder

variable {D : Type} [SmallCategory D]

/-- The cylinder on a diagram of simplicial sets, the interval being the first factor. -/
noncomputable abbrev cylinderDiagram (F : D ⥤ SSet.{u}) : D ⥤ SSet.{u} :=
  (Functor.const D).obj Δ[1] ⊗ F

/-- The inclusion of a diagram in its cylinder at the end `i`. -/
noncomputable def cylinderIncl (F : D ⥤ SSet.{u}) (i : Fin 2) : F ⟶ cylinderDiagram F where
  app d := pathSpace.incl (F.obj d) i
  naturality d d' f := by
    change F.map f ≫ pathSpace.incl _ i = pathSpace.incl _ i ≫ (Δ[1] ◁ F.map f)
    ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]

/-- The coherent family on the cylinder of a diagram given by a family with parameter the
interval: the coordinate of the interval becomes the parameter. -/
noncomputable def cylinderFamily {F G : D ⥤ SSet.{u}} (φ : CoherentFamily F G Δ[1]) :
    CoherentFamily (cylinderDiagram F) G Δ[0] :=
  fun n σ => lift (fst _ _ ≫ snd Δ[1] (F.obj σ.left))
    (lift (snd _ _ ≫ fst Δ[n] Δ[0]) (fst _ _ ≫ fst Δ[1] (F.obj σ.left))) ≫ φ n σ

/-- The family on the cylinder of a coherent family is coherent. -/
theorem cylinderFamily_isCoherent {F G : D ⥤ SSet.{u}} {φ : CoherentFamily F G Δ[1]}
    (h : φ.IsCoherent) : (cylinderFamily φ).IsCoherent := by
  intro k n θ σ
  have e := congrArg (fun t => lift (fst ((cylinderDiagram F).obj σ.left) (Δ[k] ⊗ Δ[0]) ≫
    snd Δ[1] (F.obj σ.left)) (lift (snd _ _ ≫ fst Δ[k] Δ[0]) (fst _ _ ≫ fst Δ[1] (F.obj σ.left)))
      ≫ t) (h k n θ σ)
  exact e

/-- The end `i` of the family on the cylinder is the end `i` of the family. -/
theorem precomp_cylinderFamily {F G : D ⥤ SSet.{u}} (φ : CoherentFamily F G Δ[1]) (i : Fin 2) :
    (cylinderFamily φ).precomp (cylinderIncl F i) =
      φ.comap (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) := by
  funext n σ
  change (cylinderIncl F i).app σ.left ▷ (Δ[n] ⊗ Δ[0]) ≫ _ ≫ φ n σ =
    F.obj σ.left ◁ (Δ[n] ◁ _) ≫ φ n σ
  rw [← Category.assoc]
  congr 1

/-- The coherent transformation out of the cylinder given by a 1-simplex of the coherent
transformations. -/
noncomputable def cylinderTrans {F G : D ⥤ SSet.{u}} (ω : coherentNat F G _⦋1⦌) :
    coherentNat (cylinderDiagram F) G _⦋0⦌ :=
  ⟨cylinderFamily ω.1, cylinderFamily_isCoherent ω.2⟩

/-- The transpose of the transformation out of the cylinder restricts at the end `i` to the
transpose of the vertex `i` of the 1-simplex. -/
theorem cylinderIncl_comp_transpose {F G : D ⥤ SSet.{u}} (ω : coherentNat F G _⦋1⦌) (i : Fin 2) :
    cylinderIncl F i ≫ cobar.transpose (cylinderTrans ω) =
      cobar.transpose ((coherentNat F G).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ω) := by
  rw [← cobar.transpose_precomp]
  exact congrArg cobar.transpose (Subtype.ext (precomp_cylinderFamily ω.1 i))

/-- A natural transformation out of the cylinder as one into the paths of the target. -/
noncomputable def cylinderCurry {F G : D ⥤ SSet.{u}} (h : cylinderDiagram F ⟶ G) :
    F ⟶ G ⋙ ihom Δ[1] where
  app d := MonoidalClosed.curry (h.app d)
  naturality d d' f := by
    apply MonoidalClosed.uncurry_injective
    exact (MonoidalClosed.uncurry_natural_left _ _).trans
      ((congrArg (Δ[1] ◁ F.map f ≫ ·) (MonoidalClosed.uncurry_curry _)).trans
        ((h.naturality f).trans (((congrArg (· ≫ G.map f) (MonoidalClosed.uncurry_curry _)).symm).trans
          (MonoidalClosed.uncurry_natural_right _ _).symm)))

/-- The end `i` of the transformation into paths is the restriction to that end. -/
theorem cylinderCurry_app_comp_ev {F G : D ⥤ SSet.{u}} (h : cylinderDiagram F ⟶ G) (d : D)
    (i : Fin 2) :
    (cylinderCurry h).app d ≫ pathSpace.ev (G.obj d) i = (cylinderIncl F i ≫ h).app d := by
  exact (pathSpace.comp_ev _ i).trans
    (congrArg (pathSpace.incl (F.obj d) i ≫ ·) (MonoidalClosed.uncurry_curry (h.app d)))

/-- The inclusion at an end of the cylinder is natural in the diagram. -/
theorem cylinderIncl_naturality {F F' : D ⥤ SSet.{u}} (η : F ⟶ F') (i : Fin 2) :
    cylinderIncl F i ≫ (_ ◁ η) = η ≫ cylinderIncl F' i := by
  refine NatTrans.ext (funext fun d => ?_)
  change lift _ _ ≫ (Δ[1] ◁ η.app d) = η.app d ≫ lift _ _
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [SSet.comp_const]
  · simp

/-- A 1-simplex of coherent transformations gives, after transposing, a transformation into
paths whose ends are the transposes of its two vertices. -/
theorem exists_transpose_homotopy {F₀ F G H : D ⥤ SSet.{u}} (η : F₀ ⟶ F) (κ : cobar G ⟶ H)
    (ω : coherentNat F G _⦋1⦌) :
    ∃ β : F₀ ⟶ H ⋙ ihom Δ[1], ∀ d i, β.app d ≫ pathSpace.ev (H.obj d) i =
      (η ≫ cobar.transpose
        ((coherentNat F G).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ω) ≫ κ).app d := by
  refine ⟨cylinderCurry ((_ ◁ η) ≫ cobar.transpose (cylinderTrans ω) ≫ κ), fun d i => ?_⟩
  rw [cylinderCurry_app_comp_ev, ← Category.assoc (cylinderIncl F₀ i), cylinderIncl_naturality,
    Category.assoc, ← Category.assoc (cylinderIncl F i), cylinderIncl_comp_transpose]

end Cylinder

open NUpleSimplicialSpace

variable {n k : ℕ}

/-- The strict models of the two ends of a 1-simplex of homotopy coherent maps of `Γ`-objects
are the two ends of one natural transformation into the paths of the resolution. -/
theorem exists_strictify_homotopy {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (ω : ((symmMonoidalFun F A).obj (op (zeroIndex n))) _⦋1⦌) :
    ∃ β : F ⟶ pathGamma (symmMonoidalFun.resolution A), ∀ i : Fin 2,
      β ≫ pathGamma.ev _ i = symmMonoidalFun.strictify
        (((symmMonoidalFun F A).obj (op (zeroIndex n))).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ω) := by
  obtain ⟨β, hβ⟩ := exists_transpose_homotopy (symmMonoidalFun.pointCell F)
    (Functor.whiskerLeft (cobar (Functor.uncurry.obj A)) kanReplacementUnit) ω
  refine ⟨
    { app := fun m =>
        { app := fun l => β.app (m, l)
          naturality := fun l l' f => by
            simpa [pathGamma, symmMonoidalFun.resolution, Functor.uncurry] using
              β.naturality ((𝟙 m, f) : (m, l) ⟶ (m, l')) }
      naturality := fun m m' g => NatTrans.ext (funext fun l => by
        simpa [pathGamma, symmMonoidalFun.resolution, Functor.uncurry] using
          β.naturality ((g, 𝟙 l) : (m, l) ⟶ (m', l))) }, fun i => ?_⟩
  exact NatTrans.ext (funext fun m => NatTrans.ext (funext fun l => hβ (m, l) i))

/-- The two evaluations of paths act in the same way on the path components of the closed
cells of a functor with Kan levels. -/
theorem mapπ₀_closedCellsMap_pathGamma_ev_eq (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.mapπ₀ ((closedCellsMap k (pathGamma.ev A 0)).app K) =
      SSet.mapπ₀ ((closedCellsMap k (pathGamma.ev A 1)).app K) := by
  let c : A ⟶ pathGamma A :=
    { app := fun m =>
        { app := fun M => pathSpace.const ((A.obj m).obj M)
          naturality := fun _ _ φ => (pathSpace.const_map ((A.obj m).map φ)).symm }
      naturality := fun _ _ f => by
        ext M : 2
        exact (pathSpace.const_map ((A.map f).app M)).symm }
  have hc : ∀ i, c ≫ pathGamma.ev A i = 𝟙 A := fun i => by
    ext m M : 4
    exact pathSpace.const_ev _ i
  have hi : ∀ i x, SSet.mapπ₀ ((closedCellsMap k (pathGamma.ev A i)).app K)
      (SSet.mapπ₀ ((closedCellsMap k c).app K) x) = x := fun i x => by
    rw [← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, ← closedCellsMap_comp, hc,
      closedCellsMap_id, NatTrans.id_app, SSet.mapπ₀_id_apply]
  have kP : ∀ (m : SegalGamma) M, SSet.KanComplex (((pathGamma A).obj m).obj M) := fun m M => by
    have := kA m M
    exact kanComplex_pathSpace _
  have hb := (isWeakEquivalence_closedCellsMap_app k c kA kP
    (fun m M => isWeakEquivalence_pathSpace_const _) K).bijective_mapπ₀
  funext y
  obtain ⟨x, rfl⟩ := hb.2 y
  rw [hi, hi]

/-- The two ends of a 1-simplex of homotopy coherent maps send a closed cell into one path
component of the closed cells of the resolution. -/
theorem π₀_mk_closedCellsMap_strictify_edge
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}
    (ω : ((symmMonoidalFun F A).obj (op (zeroIndex (0 + k)))) _⦋1⦌) (c : (closedCells k F).Obj) :
    SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.strictify
        (((symmMonoidalFun F A).obj (op (zeroIndex (0 + k)))).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ω))) c) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.strictify
        (((symmMonoidalFun F A).obj (op (zeroIndex (0 + k)))).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ω))) c) := by
  obtain ⟨β, hβ⟩ := exists_strictify_homotopy ω
  rw [← hβ 0, ← hβ 1, closedCellsMap_comp, closedCellsMap_comp]
  have e := congrFun (mapπ₀_closedCellsMap_pathGamma_ev_eq (k := k) (symmMonoidalFun.resolution A)
    (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M) (op (zeroIndex 0)))
    (SSet.π₀.mk (objMap (closedCellsMap k β) c))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e

/-- The two ends of an edge of homotopy coherent maps have the same values at closed cells. -/
theorem isClosedValue_iff_of_edge {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}
    {Z Z' : (symmMonoidalFun F A).Obj} (γ : SSet.Edge Z Z') (c : (closedCells k F).Obj)
    (ω : (closedCells k A).Obj) :
    symmMonoidalFun.IsClosedValue k Z c ω ↔ symmMonoidalFun.IsClosedValue k Z' c ω := by
  have e := π₀_mk_closedCellsMap_strictify_edge (k := k) γ.edge c
  have h0 : ((symmMonoidalFun F A).obj (op (zeroIndex (0 + k)))).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op γ.edge = Z := by
    have hd : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
    rw [hd]; exact γ.src_eq
  have h1 : ((symmMonoidalFun F A).obj (op (zeroIndex (0 + k)))).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op γ.edge = Z' := by
    have hd : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
    rw [hd]; exact γ.tgt_eq
  rw [h0, h1] at e
  rw [symmMonoidalFun.isClosedValue_iff, symmMonoidalFun.isClosedValue_iff, e]

/-- Homotopy coherent maps in one path component have the same values at closed cells. -/
theorem isClosedValue_iff_of_π₀_mk_eq {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}
    {Z Z' : (symmMonoidalFun F A).Obj} (h : SSet.π₀.mk Z = SSet.π₀.mk Z')
    (c : (closedCells k F).Obj) (ω : (closedCells k A).Obj) :
    symmMonoidalFun.IsClosedValue k Z c ω ↔ symmMonoidalFun.IsClosedValue k Z' c ω :=
  propext_iff.1 (congrArg (SSet.π₀.lift
    (fun X : (symmMonoidalFun F A).Obj => symmMonoidalFun.IsClosedValue k X c ω)
    fun _ _ γ => propext (isClosedValue_iff_of_edge γ c ω)) h)

/-- Homotopy coherent maps in one path component have the same loops as values. -/
theorem isLoopValue_iff_of_π₀_mk_eq {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}
    {Z Z' : (symmMonoidalFun F A).Obj} (h : SSet.π₀.mk Z = SSet.π₀.mk Z')
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌) {e : (A.obj (0 : ℕ)).Obj}
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    symmMonoidalFun.IsLoopValue k Z p e ℓ ↔ symmMonoidalFun.IsLoopValue k Z' p e ℓ :=
  exists_congr fun _ => isClosedValue_iff_of_π₀_mk_eq h _ _

end FusionFieldTheory
