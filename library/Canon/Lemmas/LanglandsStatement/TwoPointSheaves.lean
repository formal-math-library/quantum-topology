import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Criterion
import Canon.Lemmas.LanglandsStatement.TwoPointMaps

/-!
# Sheaves supported over one of two points

A map from a prestack to the set of two points gives the sheaf that is the structure sheaf over one
of them and zero over the other; it is the sheaf of the same representations as the structure sheaf
if all frames lie over the first.
-/

namespace LanglandsStatement.RepresentationFamilyFixtures

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat
open CentralTwistFixtures
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

variable {k : Type u} [Field k] [CharZero k]

/-- At the point `b` of two the algebra as a module over itself, at the other one zero. -/
def supportSection (k : Type u) [Field k] (b : Bool) :
    DGAlgebra k ⊗ boolSet.{u} ⟶ moduleFamily k where
  app d := ↾fun x => (bif x.2.down == b then unitSection k else
    freeSection (fun _ : PEmpty.{u + 1} => 0)).app d x.1
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    NatTrans.naturality_apply (bif x.2.down == b then unitSection k else
      freeSection (fun _ : PEmpty.{u + 1} => 0)) θ x.1

omit [CharZero k] in
/-- It lies over its algebra. -/
theorem supportSection_toAlgebra (b : Bool) :
    supportSection k b ≫ moduleFamilyToAlgebra k = fst _ _ := by
  ext d ⟨A, c⟩
  change (moduleFamilyToAlgebra k).app d ((bif c.down == b then unitSection k else
    freeSection (fun _ : PEmpty.{u + 1} => 0)).app d A) = A
  cases c.down == b
  · rfl
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (unitSection_algebra k) d) A

omit [CharZero k] in
/-- It is one module. -/
theorem supportSection_toNFin (b : Bool) :
    supportSection k b ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  have h : ∀ c : Bool, (bif c then unitSection k else freeSection (fun _ : PEmpty.{u + 1} => 0)) ≫
      moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := fun c => by
    cases c
    exacts [freeSection_toNFin _, unitSection_toNFin k]
  ext d x
  exact (congrArg (fun f => f.app d x.1) (h (x.2.down == b)) :)

/-- Its edges are coCartesian. -/
theorem isCoCartesianEdge_supportSection (b : Bool) (e : (DGAlgebra k ⊗ boolSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (moduleFamilyProj k) ((supportSection k b).app _ e) := by
  obtain ⟨A, c⟩ := e
  change IsCoCartesianEdge (moduleFamilyProj k) ((bif c.down == b then unitSection k else
    freeSection (fun _ : PEmpty.{u + 1} => 0)).app (op ⦋1⦌) A)
  cases c.down == b
  · exact isCoCartesianEdge_freeSection _ _
  · exact isCoCartesianEdge_unitSection _

/-- The sheaf on a prestack that is the structure sheaf where `c` is `b` and zero elsewhere. -/
def supportSheaf (Y : Prestack k) (c : Y.points ⟶ boolSet.{u}) (b : Bool) :
    (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨_, Prestack.vertex_mem_QCohTensor Y
    (lift (Prestack.dgPoints.algebra Y) ((Prestack.dgPoints Y).ι ≫ fst _ _ ≫ c) ≫
      supportSection k b) (NFin.pt.{u + 1} 1)
    (by rw [Category.assoc, supportSection_toAlgebra, lift_fst])
    (by rw [Category.assoc, supportSection_toNFin, SSet.comp_const])
    fun _ => isCoCartesianEdge_supportSection b _⟩,
    (InfinityCat.vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- Its modules. -/
theorem sectionMap_supportSheaf (Y : Prestack k) (c : Y.points ⟶ boolSet.{u}) (b : Bool) :
    Prestack.sectionMap Y (supportSheaf Y c b) =
      lift (Prestack.dgPoints.algebra Y) ((Prestack.dgPoints Y).ι ≫ fst _ _ ≫ c) ≫
        supportSection k b :=
  (InfinityCat.homVertexEquiv _ _).symm_apply_apply _

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Being the sheaf of a representation depends on the values at the points with frames only. -/
theorem isRepresentationSheaf_congr {n : ℕ} {Y : Prestack k} {η : powerClassifying k H n ⟶ Y.obj}
    {V : PowerRepresentation k H n} {E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h₀ : ∀ y, Nonempty (TorsorFrame η y) →
      (Prestack.sectionMap Y E).app _ y = (Prestack.sectionMap Y E').app _ y)
    (h₁ : ∀ ε : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌,
      Nonempty (TorsorFrame η ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε)) →
        (Prestack.sectionMap Y E).app _ ε = (Prestack.sectionMap Y E').app _ ε)
    (h : IsRepresentationSheaf η V E') : IsRepresentationSheaf η V E := by
  obtain ⟨Φ, hΦ, hfree, hchange, hedge⟩ := LanglandsTheory.isRepresentationSheaf_iff.1 h
  refine LanglandsTheory.isRepresentationSheaf_iff.2
    ⟨fun y M hM j e => Φ y M ((congrArg tupleOf (h₀ y ⟨e⟩)).symm.trans hM) j e,
    fun y M hM j e => hΦ y M _ j e, fun y M hM j e => hfree y M _ j e,
    fun y M hM j e e' m hc c hs => hchange y M _ j e e' m hc c hs, fun ε => ?_⟩
  let y₁ := (Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε
  let y₀ := (Prestack.dgPoints Y : SSet.{u + 1}).δ 0 ε
  let P (S : (moduleFamily k) _⦋1⦌) : Prop :=
    ∀ (hM : tupleOf ((Prestack.sectionMap Y E').app _ y₁) = tupleOf ((moduleFamily k).δ 1 S))
      (hM' : tupleOf ((Prestack.sectionMap Y E').app _ y₀) = tupleOf ((moduleFamily k).δ 0 S))
      (i j), (moduleEdgeMap S).indexHom i = some j →
        ∀ o (e : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) y₁.1.1)
          (e' : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) y₀.1.1),
          Nonempty (SSet.Edge.CompStruct e (SSet.Edge.mk ε.1.1 rfl rfl) e') →
            ∀ v (x : (levelModule _ i).cycles 0) (x' : (levelModule _ j).cycles 0),
              QuotientAddGroup.mk x = Φ y₁ _ hM i ⟨o, e⟩ v →
              QuotientAddGroup.mk x' = Φ y₀ _ hM' j ⟨o, e'⟩ v →
                ((moduleEdgeMap S).maps j).single i 0 x.1 x.2.1 - x'.1 ∈
                  (levelModule _ j).boundaries 0
  by_cases hε : Nonempty (TorsorFrame η ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε))
  · have h : P ((Prestack.sectionMap Y E).app _ ε) := (h₁ ε hε).symm ▸ hedge ε
    exact fun hM hM' i j hij o e e' hc => h _ _ i j hij o e e' hc
  · exact fun _ _ _ _ _ o e => absurd ⟨⟨o, e⟩⟩ hε

omit [CharZero k] in
/-- At its point the section is the algebra as a module over itself. -/
theorem supportSection_app {b : Bool} {d : SimplexCategoryᵒᵖ}
    {x : (DGAlgebra k ⊗ boolSet.{u}).obj d} (h : x.2.down = b) :
    (supportSection k b).app d x = (unitSection k).app d x.1 := by
  change (bif x.2.down == b then unitSection k else
    freeSection (fun _ : PEmpty.{u + 1} => 0)).app d x.1 = _
  rw [h, beq_self_eq_true, cond_true]

omit [CharZero k] in
/-- At the other point it is zero. -/
theorem supportSection_app_of_ne {b : Bool} {d : SimplexCategoryᵒᵖ}
    {x : (DGAlgebra k ⊗ boolSet.{u}).obj d} (h : x.2.down ≠ b) :
    (supportSection k b).app d x = (freeSection (fun _ : PEmpty.{u + 1} => 0)).app d x.1 := by
  change (bif x.2.down == b then unitSection k else
    freeSection (fun _ : PEmpty.{u + 1} => 0)).app d x.1 = _
  rw [beq_false_of_ne h, cond_false]

/-- If all frames lie where `c` is `b`, the sheaf is that of each representation that has the
structure sheaf. -/
theorem isRepresentationSheaf_supportSheaf {n : ℕ} {Y : Prestack k}
    {η : powerClassifying k H n ⟶ Y.obj} {V : PowerRepresentation k H n}
    (h : IsRepresentationSheaf η V (Prestack.structureSheaf Y)) (c : Y.points ⟶ boolSet.{u})
    {b : Bool} (hc : ∀ o : PowerTorsor k H n,
      c.app _ (η.left.app (op ⦋0⦌) (ComposableArrows.mk₀ o)) = ⟨b⟩) :
    IsRepresentationSheaf η V (supportSheaf Y c b) := by
  have hs : Prestack.sectionMap Y (Prestack.structureSheaf Y) =
      Prestack.dgPoints.algebra Y ≫ unitSection k :=
    (InfinityCat.homVertexEquiv _ _).symm_apply_apply _
  have hv : ∀ y, Nonempty (TorsorFrame η y) → c.app _ y.1.1 = ⟨b⟩ := fun y ⟨o, e⟩ =>
    ((e.map c).tgt_eq.symm.trans (e.map c).src_eq).trans (hc o)
  refine isRepresentationSheaf_congr (fun y hy => ?_) (fun ε hε => ?_) h
  · rw [sectionMap_supportSheaf, hs]
    exact supportSection_app (congrArg ULift.down (hv y hy))
  · rw [sectionMap_supportSheaf, hs]
    exact supportSection_app (congrArg ULift.down
      ((SSet.δ_naturality_apply c 1 ε.1.1).symm.trans (hv _ hε)))

end

end LanglandsStatement.RepresentationFamilyFixtures
