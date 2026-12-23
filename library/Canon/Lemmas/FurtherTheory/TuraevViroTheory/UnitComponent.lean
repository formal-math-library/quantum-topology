/-
The fully dualizable part has one component of unit objects.
-/
import Canon.HigherCat.FullyDualizablePart
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.PiComponents
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridAdjoints

/-!
# The unit objects of a fully dualizable part

The unit objects of a symmetric monoidal 3-category, with the paths between them and no other
morphisms, are a symmetric monoidal 3-category in which everything is invertible.  So they have
duals.  Those that lie in the fully dualizable part lie in one component of it, as the part is a
union of path components.

* `FurtherTheory.UnitObjects.unitPart`: the sub-3-category of the unit objects.
* `FurtherTheory.UnitObjects.isSubcategory_unitι`: it is fully dualizable.
* `FurtherTheory.UnitObjects.π₀_mk_eq_of_isFullyDualizablePart`: objects of the fully dualizable
  part that are unit objects of the whole lie in one component of the part.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

open CobordismLow.DualLink (IsComponentInclusion isComponentInclusion_fullSubcomplex)

noncomputable section

namespace FurtherTheory.UnitObjects

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (e : (A.obj (0 : ℕ)).Obj)

/-- The unit objects of `A⟨m⟩`: those in the component of the image of an object of `A⟨0⟩`. -/
def units (m : SegalGamma) : Set (A.obj m).Obj :=
  {z | SSet.π₀.mk z = SSet.π₀.mk (gammaBase A e m)}

/-- The space of unit objects of `A⟨m⟩`. -/
abbrev unitLevel (m : SegalGamma) : ((A.obj m).obj (op (zeroIndex 3))).Subcomplex :=
  InfinityCat.fullSubcomplex _ (units e m)

/-- A morphism of Segal's category sends unit objects to unit objects. -/
theorem map_mem_units {m m' : SegalGamma} (g : m ⟶ m') {z : (A.obj m).Obj} (hz : z ∈ units e m) :
    objMap (A.map g) z ∈ units e m' :=
  (congrArg (SSet.mapπ₀ ((A.map g).app (op (zeroIndex 3)))) hz).trans
    (congrArg SSet.π₀.mk (objMap_map_gammaBase A e g))

/-- A morphism of Segal's category sends the space of unit objects to that of unit objects. -/
theorem range_unitLevel_le {m m' : SegalGamma} (g : m ⟶ m') :
    SSet.Subcomplex.range ((unitLevel e m).ι ≫ (A.map g).app (op (zeroIndex 3))) ≤
      unitLevel e m' := by
  rintro Δ _ ⟨⟨s, hs⟩, rfl⟩ v
  have h := map_mem_units e g (hs v)
  rwa [objMap, NatTrans.naturality_apply] at h

/-- The map of the spaces of unit objects under a morphism of Segal's category. -/
def unitMap {m m' : SegalGamma} (g : m ⟶ m') :
    (unitLevel e m : SSet.{0}) ⟶ (unitLevel e m' : SSet.{0}) :=
  SSet.Subcomplex.lift _ (range_unitLevel_le e g)

@[reassoc]
theorem unitMap_ι {m m' : SegalGamma} (g : m ⟶ m') :
    unitMap e g ≫ (unitLevel e m').ι = (unitLevel e m).ι ≫ (A.map g).app (op (zeroIndex 3)) :=
  SSet.Subcomplex.lift_ι _ _

/-- The spaces of unit objects, as a functor on Segal's category. -/
def unitSpace : SegalGamma ⥤ SSet.{0} where
  obj m := (unitLevel e m : SSet.{0})
  map g := unitMap e g
  map_id m := by
    rw [← cancel_mono (unitLevel e m).ι, unitMap_ι, A.map_id, NatTrans.id_app, Category.comp_id,
      Category.id_comp]
  map_comp {m m' m''} g g' := by
    rw [← cancel_mono (unitLevel e m'').ι, unitMap_ι, Category.assoc, unitMap_ι, unitMap_ι_assoc,
      A.map_comp, NatTrans.comp_app]

/-- The unit objects with the paths between them as their only morphisms. -/
def unitPart : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  unitSpace e ⋙ Functor.const _

/-- The unit objects as cells of any shape, by identity morphisms. -/
def unitCell (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    (unitLevel e m : SSet.{0}) ⟶ (A.obj m).obj K :=
  (unitLevel e m).ι ≫ (A.obj m).map (toZero K.unop).op

theorem unitCell_map (m : SegalGamma) {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (φ : K ⟶ K') :
    unitCell e m K ≫ (A.obj m).map φ = unitCell e m K' := by
  have h : toZero K'.unop = φ.unop ≫ toZero K.unop := funext fun _ => Subsingleton.elim _ _
  rw [unitCell, unitCell, h, op_comp, Functor.map_comp, Category.assoc, Quiver.Hom.op_unop]

theorem unitMap_unitCell {m m' : SegalGamma} (g : m ⟶ m') (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    unitMap e g ≫ unitCell e m' K = unitCell e m K ≫ (A.map g).app K := by
  have h := (A.map g).naturality (toZero K.unop).op
  rw [unitCell, unitCell, unitMap_ι_assoc, Category.assoc, ← h]

instance mono_unitCell (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    Mono (unitCell e m K) := by
  let v : zeroIndex 3 ⟶ K.unop := fun i => SimplexCategory.const ⦋0⦌ (K.unop i) 0
  have hv : (A.obj m).map (toZero K.unop).op ≫ (A.obj m).map v.op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, show v ≫ toZero K.unop = 𝟙 _ from
      funext fun _ => Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
  have : Mono ((A.obj m).map (toZero K.unop).op) := mono_of_mono_fac hv
  exact mono_comp _ _

/-- The inclusion of the unit objects, by identity morphisms. -/
def unitι : unitPart e ⟶ A where
  app m :=
    { app := unitCell e m
      naturality := fun _ _ φ => (Category.id_comp _).trans (unitCell_map e m φ).symm }
  naturality _ _ g := NatTrans.ext (funext fun K => unitMap_unitCell e g K)

instance mono_unitι : Mono (unitι e) := by
  have h : ∀ m K, Mono (((unitι e).app m).app K) := mono_unitCell e
  have h' : ∀ m, Mono ((unitι e).app m) := fun m => NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- The unit objects are a whole path component. -/
theorem isComponentInclusion_unitLevel (m : SegalGamma) :
    IsComponentInclusion (unitLevel e m).ι :=
  isComponentInclusion_fullSubcomplex _ fun _ _ h hx => h.symm.trans hx

theorem mem_range_unitLevel {m : SegalGamma} {z : (A.obj m).Obj} :
    z ∈ Set.range ((unitLevel e m).ι.app (op ⦋0⦌)) ↔ z ∈ units e m :=
  ⟨fun ⟨y, hy⟩ => hy ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.2,
    fun h => ⟨⟨z, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 h⟩, rfl⟩⟩

variable (hA : IsSymmetricMonoidalComplete A)

include hA

theorem kanComplex_unitLevel (m : SegalGamma) : SSet.KanComplex (unitLevel e m : SSet.{0}) :=
  have : SSet.KanComplex ((A.obj m).obj (op (zeroIndex 3))) := (hA.2 m).2.1 _
  (isComponentInclusion_unitLevel e m).kanComplex

/-- An object whose entries are unit objects is a unit object. -/
theorem mem_units_of_segal {m : ℕ} {z : (A.obj m).Obj}
    (hz : ∀ β, objMap (A.map (SegalGamma.segalMorphism m β)) z ∈ units e (1 : ℕ)) :
    z ∈ units e m := by
  refine (hA.1.2 m (op (zeroIndex 3))).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine π₀_mk_eq_of_forall_pi_π fun β => ?_
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, Pi.lift_π]
  exact (hz β).trans (congrArg SSet.π₀.mk (objMap_map_gammaBase A e _)).symm

/-- The unit objects are a symmetric monoidal 3-category. -/
theorem isSymmetricMonoidalComplete_unitPart : IsSymmetricMonoidalComplete (unitPart e) := by
  have k : ∀ m, SSet.KanComplex ((unitSpace e).obj m) := kanComplex_unitLevel e hA
  have k' : ∀ m, SSet.KanComplex ((A.obj m).obj (op (zeroIndex 3))) := fun m => (hA.2 m).2.1 _
  refine ⟨⟨fun m => isNFoldSegal_const 3 _, fun m K => ?_⟩,
    fun m => isCompleteNFoldSegal_const_of_kanComplex 3 _⟩
  refine IsComponentInclusion.isWeakEquivalence_pi_lift (isComponentInclusion_unitLevel e m)
    (fun _ => isComponentInclusion_unitLevel e (1 : ℕ)) (fun β => unitMap_ι e _) (fun w hw => ?_)
    (hA.1.2 m (op (zeroIndex 3)))
  exact (mem_range_unitLevel e).2
    (mem_units_of_segal e hA fun β => (mem_range_unitLevel e).1 (hw β))

/-- Any two unit objects are joined by a path of unit objects. -/
theorem nonempty_edge_unitLevel {m : SegalGamma} (x y : (unitLevel e m : SSet.{0}) _⦋0⦌) :
    Nonempty (SSet.Edge x y) := by
  have : SSet.KanComplex ((A.obj m).obj (op (zeroIndex 3))) := (hA.2 m).2.1 _
  have hi := isComponentInclusion_unitLevel e m
  have h : ∀ z : (unitLevel e m : SSet.{0}) _⦋0⦌, SSet.π₀.mk z.1 = SSet.π₀.mk (gammaBase A e m) :=
    fun z => (mem_range_unitLevel e).1 ⟨z, rfl⟩
  obtain ⟨p⟩ := nonempty_edge_of_π₀_mk_eq _ ((h x).trans (h y).symm)
  obtain ⟨q, hq⟩ := hi.mem_range p.edge (SimplexCategory.δ 1) ⟨x, p.src_eq.symm⟩
  exact ⟨SSet.Edge.mk q (Subtype.ext ((congrArg _ hq).trans p.src_eq))
    (Subtype.ext ((congrArg _ hq).trans p.tgt_eq))⟩

/-- The unit objects have duals: all of their morphisms are invertible. -/
theorem isFullyDualizableCategory_unitPart : IsFullyDualizableCategory (unitPart e) := by
  refine ⟨isSymmetricMonoidalComplete_unitPart e hA, fun _ f => ?_, fun j _ _ f => ?_⟩
  · let Y := ((delooping (unitPart e)).obj (1 : ℕ)).cells 1
    let x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌ := ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) f
    obtain ⟨p⟩ := nonempty_edge_unitLevel e hA f (degenerateSimplex Y 1 x)
    obtain ⟨u, hu, hs, ht⟩ := HigherFusion.exists_isIso_of_edge (Z := Y _⦋1⦌) p
    have hf : AdmitsAdjoints.IsAdjointPair Y f f :=
      ⟨degenerateSimplex Y 4 x, unitCounitCell_degenerateSimplex x,
        ⟨u, hu, hs, ht.trans (edgeOf_degenerateSimplex Y x 1 2).symm⟩,
        ⟨u, hu, hs, ht.trans (edgeOf_degenerateSimplex Y x 2 3).symm⟩⟩
    exact ⟨⟨f, hf⟩, ⟨f, hf⟩⟩
  · let Y := ((unitPart e).obj (1 : ℕ)).cells j
    have hf : AdmitsAdjoints.IsAdjointPair Y (degenerateSimplex Y 1 f) (degenerateSimplex Y 1 f) :=
      exists_simplex_edges_degenerateSimplex Y f
        (unitCounitCell_degenerateSimplex (Y := Y) f) 1 2 2 3
    exact ⟨⟨f, hf⟩, ⟨f, hf⟩⟩

/-- The unit objects have duals, and their map to the whole is a monomorphism. -/
theorem isSubcategory_unitι : Mono (unitι e) ∧ IsFullyDualizablePart.HasDuals (unitPart e) :=
  ⟨mono_unitι e, isFullyDualizableCategory_unitPart e hA⟩

omit hA in
/-- The inclusion of a union of path components is injective on path components. -/
theorem π₀_mk_eq_of_isPathComponentInclusion {X Y : SSet.{0}} [SSet.KanComplex Y] {f : X ⟶ Y}
    (hf : CobordismLurie.IsPathComponentInclusion f) {x y : X _⦋0⦌}
    (h : SSet.π₀.mk (f.app (op ⦋0⦌) x) = SSet.π₀.mk (f.app (op ⦋0⦌) y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨p⟩ := nonempty_edge_of_π₀_mk_eq _ h
  have hinj : Function.Injective (f.app (op ⦋0⦌)) := by
    first
    | exact hf.1 _
    | exact hf.1
    | exact (mono_iff_injective _).1 (hf.1 _)
    | exact fun _ _ hab => hf.1 _ _ _ hab
    | exact fun _ _ hab => hf.1 _ _ hab
  have hv : f.app (op ⦋0⦌) x = Y.δ 1 p.edge := p.src_eq.symm
  have hr : p.edge ∈ Set.range (f.app (op ⦋1⦌)) :=
    hf.2 p.edge (SimplexCategory.δ 1) ⟨x, hv⟩
  obtain ⟨q, hq⟩ := hr
  have hn (i : Fin 2) : f.app (op ⦋0⦌) (X.δ i q) = Y.δ i p.edge := by
    rw [← hq]
    first
    | exact NatTrans.naturality_apply f (SimplexCategory.δ i).op q
    | exact congrArg (fun g : X _⦋1⦌ ⟶ Y _⦋0⦌ => g q) (f.naturality (SimplexCategory.δ i).op)
  exact SSet.π₀.sound (SSet.Edge.mk q (hinj ((hn 1).trans p.src_eq))
    (hinj ((hn 0).trans p.tgt_eq)))

omit hA in
/-- Objects of the fully dualizable part that are unit objects of the whole lie in one component
of the part. -/
theorem π₀_mk_eq_of_isFullyDualizablePart {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {ι : D ⟶ A} (h : IsFullyDualizablePart ι) {x y : (D.obj (1 : ℕ)).Obj}
    (hx : objMap (ι.app (1 : ℕ)) x ∈ units e (1 : ℕ))
    (hy : objMap (ι.app (1 : ℕ)) y ∈ units e (1 : ℕ)) : SSet.π₀.mk x = SSet.π₀.mk y := by
  have : SSet.KanComplex ((A.obj (1 : ℕ)).obj (op (zeroIndex 3))) := (h.1.2 (1 : ℕ)).2.1 _
  have hx' : SSet.π₀.mk (objMap (ι.app (1 : ℕ)) x) = SSet.π₀.mk (gammaBase A e (1 : ℕ)) := hx
  have hy' : SSet.π₀.mk (objMap (ι.app (1 : ℕ)) y) = SSet.π₀.mk (gammaBase A e (1 : ℕ)) := hy
  exact π₀_mk_eq_of_isPathComponentInclusion (h.2.1.1 (1 : ℕ) (op (zeroIndex 3)))
    (hx'.trans hy'.symm)

end FurtherTheory.UnitObjects
