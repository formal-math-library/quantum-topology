import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulPowers
import Canon.Lemmas.InfinityCat.TowerSlices
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SieveTower
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# The nilpotence sieve of one cycle is the colimit of the Koszul slices

Let `f` be a cycle of degree zero of a semifree algebra `R`. The slices under the Koszul algebras
`R[eₙ]`, `d eₙ = fⁿ`, map to the slice under `R` and land in the sieve of the vertices at which `f`
is nilpotent in homology. The map from their colimit to the sieve is a trivial fibration.

## Main definitions and results

* `LanglandsSpectral.koszulSlices`, `LanglandsSpectral.koszulSlicesCocone`: the slices.
* `LanglandsSpectral.range_koszulSlice_le`: they land in the sieve.
* `LanglandsSpectral.rlp_monomorphisms_koszulSlices`: the trivial fibration.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  SimplicialCategory CoherentNerve InfinityCat DerivedGeometry HomotopicalAlgebra
  SSet.modelCategoryQuillen
open CommDGAlgCat (zeroCycles zeroCyclesMap toAdjoinOdd)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] uliftCategory

section sequences

variable {F : ℕ ⥤ SSet.{u}} {c : Cocone F}

variable (F) in
/-- The base changes of a sequence over `S`. -/
def baseChangeSequence (c : Cocone F) {S W : SSet.{u}} (ω : W ⟶ S) (q : c.pt ⟶ S) :
    ℕ ⥤ SSet.{u} where
  obj n := (SSet.baseChange.complex ω (c.ι.app n ≫ q) : SSet.{u})
  map g := SSet.baseChange.map ω (F.map g) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ q) (c.w g)))
  map_id n := by
    ext d z
    exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id n) d) _)
      rfl)
  map_comp g g' := by
    ext d z
    exact Subtype.ext (Prod.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp g g') d) _) rfl)

/-- The base changes of a sequence map to that of a cocone. -/
def baseChangeCocone (c : Cocone F) {S W : SSet.{u}} (ω : W ⟶ S) (q : c.pt ⟶ S) :
    Cocone (baseChangeSequence F c ω q) where
  pt := (SSet.baseChange.complex ω q : SSet.{u})
  ι :=
    { app := fun n => SSet.baseChange.map ω (c.ι.app n) rfl
      naturality := fun m n g => by
        ext d z
        exact Subtype.ext (Prod.ext
          (ConcreteCategory.congr_hom (NatTrans.congr_app (c.w g) d) _) rfl) }

/-- **Base change preserves colimits of sequences.** -/
def isColimitBaseChangeCocone (hc : IsColimit c) {S W : SSet.{u}} (ω : W ⟶ S) (q : c.pt ⟶ S) :
    IsColimit (baseChangeCocone c ω q) :=
  evaluationJointlyReflectsColimits _ fun d => by
    have hd : IsColimit (((evaluation _ (Type u)).obj d).mapCocone c) :=
      isColimitOfPreserves _ hc
    refine Types.FilteredColimit.isColimitOf _ _ (fun z => ?_) fun i j a b h => ?_
    · obtain ⟨n, y, hy⟩ := Types.jointly_surjective _ hd z.1.1
      have hy' : (c.ι.app n).app d y = z.1.1 := hy
      refine ⟨n, ⟨(y, z.1.2), ?_⟩, Subtype.ext (Prod.ext hy'.symm rfl)⟩
      show q.app d ((c.ι.app n).app d y) = ω.app d z.1.2
      rw [hy']
      exact z.2
    · have h₁ : (c.ι.app i).app d a.1.1 = (c.ι.app j).app d b.1.1 := congrArg (fun z => z.1.1) h
      obtain ⟨l, g, g', hg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hd).1 h₁
      exact ⟨l, g, g', Subtype.ext (Prod.ext hg (congrArg (fun z => z.1.2) h :))⟩

end sequences

/-- The objects of the cone of the tower, with maps in the universe of slices. -/
abbrev ConeIndex : Type (u + 1) :=
  AsSmall.{u + 1, 0, 0} (WithInitial ℕᵒᵖ)

/-- The first `n + 1` stages, with maps in the universe of slices. -/
abbrev StageIndex (n : ℕ) : Type (u + 1) :=
  AsSmall.{u + 1, 0, 0} (Fin (n + 1))ᵒᵖ

instance (n : ℕ) : Quiver.IsThin (StageIndex.{u} n) :=
  fun _ _ => ⟨fun _ _ => ULift.ext _ _ (Subsingleton.elim _ _)⟩

/-- The stages with numbers at most `n` among the stages with numbers at most `m`. -/
abbrev stageStep {n m : ℕ} (h : n ≤ m) : StageIndex.{u} n ⥤ StageIndex.{u} m :=
  AsSmall.down ⋙ (Monotone.functor (f := Fin.castLE (Nat.succ_le_succ h))
    (fun _ _ h => h)).op ⋙ AsSmall.up

/-- The number of a stage. -/
abbrev stageNumber (n : ℕ) : StageIndex.{u} n ⥤ ℕᵒᵖ :=
  AsSmall.down ⋙ (Monotone.functor (f := Fin.val) (fun _ _ h => h)).op

/-- The first stages in the cone. -/
abbrev stageToCone (n : ℕ) : StageIndex.{u} n ⥤ ConeIndex.{u} :=
  stageNumber n ⋙ WithInitial.incl ⋙ AsSmall.up

/-- The first stages in the tower. -/
abbrev stageToTower (n : ℕ) : StageIndex.{u} n ⥤ TowerShape.{u} :=
  stageNumber n ⋙ LiftedShape.up

/-- The nerve of the first stages maps to that of the tower. -/
def stageNerveMap (n : ℕ) : nerve (StageIndex.{u} n) ⟶ nerve TowerShape.{u} where
  app _ := ↾fun σ => σ ⋙ stageToTower n
  naturality _ _ _ := rfl

/-- The nerve of the cone in the universe of slices. -/
def coneIndexMap : nerve ConeShape.{u} ⟶ nerve ConeIndex.{u} where
  app _ := ↾fun σ => σ ⋙ LiftedShape.down ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- The nerves of the finite towers. -/
def stageNerves : ℕ ⥤ SSet.{u + 1} where
  obj n := nerve (StageIndex.{u} n)
  map g := nerveMap (stageStep (leOfHom g))
  map_id n := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    nerve.ext_of_isThin (C := StageIndex.{u} n) (funext fun _ => rfl)
  map_comp {_ _ l} _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    nerve.ext_of_isThin (C := StageIndex.{u} l) (funext fun _ => rfl)

/-- They map to the nerve of the tower. -/
def stageNervesCocone : Cocone stageNerves.{u} where
  pt := nerve TowerShape.{u}
  ι :=
    { app := fun n => stageNerveMap.{u} n
      naturality := fun _ _ _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
        nerve.ext_of_isThin (C := TowerShape.{u}) (funext fun _ => rfl) }

/-- The map of nerves of the first stages to the tower is injective. -/
theorem injective_stageNerves (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (a b : (nerve (StageIndex.{u} n)).obj d)
    (h : (stageNerveMap.{u} n).app d a = (stageNerveMap.{u} n).app d b) :
    a = b :=
  nerve.ext_of_isThin (funext fun i => by
    have hi := congrArg (fun c : ComposableArrows TowerShape.{u} d.unop.len =>
      (LiftedShape.down.obj (c.obj i)).unop) h
    exact congrArg (fun j => AsSmall.up.obj (op j))
      (Fin.ext (hi : ((AsSmall.down.obj (a.obj i)).unop : ℕ) = (AsSmall.down.obj (b.obj i)).unop)))

/-- **The nerve of the tower is the union of those of its finite parts.** -/
def isColimitStageNervesCocone : IsColimit stageNervesCocone.{u} :=
  evaluationJointlyReflectsColimits _ fun d => by
    refine Types.FilteredColimit.isColimitOf _ _ (fun z => ?_) fun i j a b h => ?_
    · change (nerve TowerShape.{u}).obj d at z
      let z' : ComposableArrows TowerShape.{u} d.unop.len := z
      let num : Fin (d.unop.len + 1) → ℕ := fun i => (LiftedShape.down.obj (z'.obj i)).unop
      have hnum : ∀ {i j}, i ≤ j → num j ≤ num i := fun h =>
        leOfHom (LiftedShape.down.map (z'.map (homOfLE h))).unop
      let n := num 0
      have hle : ∀ i, num i < n + 1 := fun i => Nat.lt_succ_of_le (hnum (Fin.zero_le i))
      let y : ComposableArrows (StageIndex.{u} n) d.unop.len :=
        { obj := fun i => AsSmall.up.obj (op ⟨num i, hle i⟩)
          map := fun {i j} g => AsSmall.up.map
            (homOfLE (show (⟨num j, hle j⟩ : Fin (n + 1)) ≤ ⟨num i, hle i⟩ from
              hnum (leOfHom g))).op
          map_id := fun _ => Subsingleton.elim _ _
          map_comp := fun _ _ => Subsingleton.elim _ _ }
      exact ⟨n, y, (nerve.ext_of_isThin (funext fun i => rfl) :
        z = (stageNerveMap.{u} n).app d y)⟩
    · refine ⟨max i j, homOfLE (le_max_left i j), homOfLE (le_max_right i j),
        injective_stageNerves _ d _ _ ?_⟩
      change (stageNerveMap.{u} i).app d a = (stageNerveMap.{u} j).app d b at h
      exact (nerve.ext_of_isThin (funext fun _ => rfl)).trans
        (h.trans (nerve.ext_of_isThin (funext fun _ => rfl)))

/-- The greatest stage is initial. -/
theorem isStronglyInitial_stageTop (n : ℕ) :
    IsStronglyInitial (X := nerve (StageIndex.{u} n))
      (nerveEquiv.symm (AsSmall.up.obj (op (Fin.last n)))) := fun m σ hσ =>
  nerve_boundary_extension_of_isInitial
    (IsInitial.ofUniqueHom
      (fun a => AsSmall.up.map (homOfLE (Fin.le_last (AsSmall.down.obj a).unop)).op)
      fun _ _ => Subsingleton.elim _ _) m σ hσ

variable {k : Type u} [CommRing k] [Algebra ℚ k]

variable (R : (semifreeAlgebras k).Obj) (f : zeroCycles R.1)

/-- Restriction of mapping spaces to `R` from a stage is a Kan fibration. -/
theorem fibration_sPrecomp_koszulBase (n : ℕᵒᵖ) (Z : (semifreeAlgebras k).Obj) :
    Fibration (sPrecomp (homOfMap (X := R) (Y := koszulObj R f n) (koszulBase R f n)) Z) := by
  rw [sPrecomp_homOfMap_eq_mapsPrecomp (X := R) (Y := koszulObj R f n)]
  have h := fibration_mapsPrecomp_toAdjoinOdd
    (zeroCyclesMap ((CommDGAlgCat.koszulStage ([] : List (zeroCycles R.1))).base.app
      (op n.unop)) f ^ n.unop) Z.1
  rw [show koszulBase R f n = toAdjoinOdd _ from Category.id_comp _]
  exact h

/-- The slices under the stages. -/
def koszulSlices : ℕ ⥤ SSet.{u + 1} where
  obj n := underSlice (koszulObj R f (op n))
  map g := restrictSlice ((koszulTower R f).map g.op)
  map_id n := (congrArg (fun t : koszulObj R f (op n) ⟶ koszulObj R f (op n) => restrictSlice t)
    ((koszulTower R f).map_id (op n))).trans (restrictSlice_id _)
  map_comp g h := (congrArg (fun t => restrictSlice t)
    ((koszulTower R f).map_comp h.op g.op)).trans (restrictSlice_comp _ _).symm

/-- The slice under a stage maps to that under `R`. -/
abbrev koszulSliceMap (n : ℕ) : underSlice (koszulObj R f (op n)) ⟶ underSlice R :=
  restrictSlice (homOfMap (X := R) (Y := koszulObj R f (op n)) (koszulBase R f (op n)))

/-- These maps are left fibrations. -/
theorem leftFibrations_koszulSliceMap (n : ℕ) :
    SSet.leftFibrations (koszulSliceMap R f n) :=
  have := fibration_sPrecomp_koszulBase R f (op n)
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  leftFibrations_restrictSlice _

/-- The maps are compatible. -/
theorem koszulSlices_map_comp {n m : ℕ} (g : n ⟶ m) :
    (koszulSlices R f).map g ≫ koszulSliceMap R f m = koszulSliceMap R f n := by
  refine (restrictSlice_comp _ _).trans (congrArg (fun t => restrictSlice t) ?_)
  refine (homOfMap_comp (X := R) (Y := koszulObj R f (op m))
    (Z := koszulObj R f (op n)) _ _).symm.trans
    (congrArg (fun h : R.1 ⟶ (koszulObj R f (op n)).1 => homOfMap h) ?_)
  exact ((CommDGAlgCat.koszulStage [f]).base.naturality g.op).symm.trans (Category.id_comp _)

/-- The cone of the Koszul algebras, in the universe of slices. -/
abbrev coneIndexDiagram : ConeIndex.{u} ⥤ (semifreeAlgebras k).Obj :=
  AsSmall.down ⋙ koszulCone R f

/-- The maps out of `R`. -/
def coneFamily : (Functor.const ConeIndex.{u}).obj R ⟶ coneIndexDiagram R f where
  app a := (koszulCone R f).map (WithInitial.starInitial.to (AsSmall.down.obj a))
  naturality a b g := by
    refine (Category.id_comp _).trans ?_
    exact (congrArg (koszulCone R f).map (WithInitial.starInitial.hom_ext _ _)).trans
      ((koszulCone R f).map_comp _ _)

/-- The maps out of the last of the first stages. -/
def stageFamily (n : ℕ) : (Functor.const (StageIndex.{u} n)).obj (koszulObj R f (op n)) ⟶
    stageToCone n ⋙ coneIndexDiagram R f where
  app a := (koszulTower R f).map (homOfLE (AsSmall.down.obj a).unop.is_le).op
  naturality a b g := by
    refine (Category.id_comp _).trans (Eq.trans ?_ ((koszulTower R f).map_comp _
      ((stageNumber.{u} n).map g)))
    exact congrArg (fun t => (koszulTower R f).map t) (Subsingleton.elim _ _)

/-- The cone of the Koszul algebras in the slice under `R`. -/
def sliceTower : nerve ConeShape.{u} ⟶ underSlice R :=
  coneIndexMap ≫ toUnderSlice (coneFamily R f)

/-- The cone lies over the diagram of algebras. -/
theorem sliceTower_forget :
    sliceTower R f ≫ altSlice.forget _ = nerveMap (coneDiagramOfCycle R f) ≫ ofNerve _ := by
  rw [sliceTower, Category.assoc, toUnderSlice, altSlice.lift_forget']
  rfl

/-- The value of the cone at an object. -/
theorem sliceTower_vertex (a : ConeShape.{u}) :
    (sliceTower R f).app (op ⦋0⦌) (nerveEquiv.symm a) = sliceVertex
      ((koszulCone R f).map (WithInitial.starInitial.to (LiftedShape.down.obj a))) :=
  (congrArg ((toUnderSlice (coneFamily R f)).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
    (coneIndexMap.{u}).app (op ⦋0⦌) (nerveEquiv.symm a) =
      nerveEquiv.symm (AsSmall.up.obj (LiftedShape.down.obj a)))).trans
    (toUnderSlice_app_vertex (coneFamily R f) (AsSmall.up.obj (LiftedShape.down.obj a)))

/-- The cone starts at the identity. -/
theorem sliceTower_star :
    (sliceTower R f).app (op ⦋0⦌) (nerveEquiv.symm coneStar.{u}) = sliceVertex (𝟙 R) := by
  refine (sliceTower_vertex R f coneStar.{u}).trans (congrArg sliceVertex ?_)
  exact (congrArg (koszulCone R f).map (WithInitial.starInitial.hom_ext _ (𝟙 _))).trans
    ((koszulCone R f).map_id _)

/-- The first stages in the slice under the last of them. -/
def stageSlices : stageNerves.{u} ⟶ koszulSlices R f where
  app n := toUnderSlice (stageFamily R f n)
  naturality n m g := by
    refine (nerveMap_toUnderSlice (stageFamily R f m) (stageStep.{u} (leOfHom g))).trans
      (Eq.trans ?_ (toUnderSlice_restrictSlice (stageFamily R f n) _).symm)
    refine congrArg (toUnderSlice (G := stageToCone.{u} n ⋙ coneIndexDiagram R f)) ?_
    ext a
    exact (congrArg (fun t => (koszulTower R f).map t) (Subsingleton.elim _ _)).trans
      ((koszulTower R f).map_comp g.op (homOfLE (AsSmall.down.obj a).unop.is_le).op)

/-- The first stages in the slice under `R` are those of the cone. -/
theorem stageSlices_comp (n : ℕ) :
    (stageSlices R f).app n ≫ koszulSliceMap R f n =
      stageNerveMap.{u} n ≫ nerveMap coneIncl.{u} ≫ sliceTower R f := by
  refine (toUnderSlice_restrictSlice (stageFamily R f n) _).trans ?_
  have hcomp : nerveMap (stageToCone.{u} n) =
      stageNerveMap.{u} n ≫ nerveMap coneIncl.{u} ≫ coneIndexMap.{u} :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  refine Eq.trans ?_ (((congrArg (· ≫ toUnderSlice (coneFamily R f)) hcomp).trans
    (Category.assoc _ _ _)).trans
      (congrArg (stageNerveMap.{u} n ≫ ·) (Category.assoc _ _ _)))
  refine Eq.trans ?_ (nerveMap_toUnderSlice (coneFamily R f) (stageToCone.{u} n)).symm
  refine congrArg (toUnderSlice (G := stageToCone.{u} n ⋙ coneIndexDiagram R f)) ?_
  ext a
  refine (homOfMap_comp (X := R) (Y := koszulObj R f (op n))
    (Z := koszulObj R f ((stageNumber.{u} n).obj a)) _ _).symm.trans
      (congrArg (fun h : R.1 ⟶ (koszulObj R f ((stageNumber.{u} n).obj a)).1 => homOfMap h) ?_)
  exact ((CommDGAlgCat.koszulStage [f]).base.naturality _).symm.trans (Category.id_comp _)

variable {P : Set ((underSlice R) _⦋0⦌)}
  (hP : ∀ {y} (e : SSet.Edge (sliceVertex (𝟙 R)) y)
    (e' : SSet.Edge (dgVertex R) ((altSlice.forget _ : underSlice R ⟶ DGAlgebra k).app _ y)),
    e'.edge = (altSlice.forget _ : underSlice R ⟶ DGAlgebra k).app _ e.edge →
      (y ∈ P ↔ IsNilpotent ((edgeMap (dgAlgebraPiZero k) e').hom (cycleClassAt R f))))

include hP in
/-- **The slices under the stages lie in the sieve.** -/
theorem range_koszulSlice_le (n : ℕ) :
    SSet.Subcomplex.range (koszulSliceMap R f n) ≤ fullSubcomplex (underSlice R) P := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have hx := isStronglyInitial_sliceVertex_id R
  rintro d _ ⟨σ, rfl⟩ w
  rw [← NatTrans.naturality_apply]
  obtain ⟨Z, g, hg⟩ := exists_sliceVertex_eq ((underSlice (koszulObj R f (op n))).map w.op σ)
  obtain ⟨e, -⟩ := exists_edge_sliceVertex g
  refine mem_of_edge R f (v := altSlice.forget _) hx (forget_sliceVertex (𝟙 R)) hP
    ((e.ofEq rfl hg.symm).map (koszulSliceMap R f n)) ?_
  rw [restrictSlice_sliceVertex, Category.comp_id]
  exact (congrArg (· ∈ P) (sliceTower_vertex R f (coneIncl.{u}.obj (TowerShape.stage n)))).mp
    (mem_of_sieveTower R f hP (sliceTower R f) (sliceTower_forget R f) (sliceTower_star R f)
      (TowerShape.stage n))

/-- The slices under the stages, over the sieve. -/
def koszulSlicesCocone : Cocone (koszulSlices R f) where
  pt := (fullSubcomplex (underSlice R) P : SSet.{u + 1})
  ι :=
    { app := fun n => SSet.Subcomplex.lift (koszulSliceMap R f n) (range_koszulSlice_le R f hP n)
      naturality := fun n m g => by
        have : Mono (fullSubcomplex (underSlice R) P).ι := inferInstanceAs (Mono (Subfunctor.ι _))
        rw [← cancel_mono (fullSubcomplex (underSlice R) P).ι]
        exact koszulSlices_map_comp R f g }

/-- **The sieve is the colimit of the slices under the stages**: the colimit maps to it by a
trivial fibration. -/
theorem rlp_monomorphisms_koszulSlices {c : Cocone (koszulSlices R f)} (hc : IsColimit c) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (hc.desc (koszulSlicesCocone R f hP)) := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra (k := k)
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) :=
    quasicategory_dgAlgebra (k := k)
  let v : underSlice R ⟶ DGAlgebra k := altSlice.forget _
  let D := fullSubcomplex (underSlice R) P
  have hv : SSet.leftFibrations v := altSlice.leftFibrations_forget _
  have hx := isStronglyInitial_sliceVertex_id R
  have hvx : v.app _ (sliceVertex (𝟙 R)) = dgVertex R := forget_sliceVertex (𝟙 R)
  have hD : SSet.leftFibrations (D.ι ≫ v) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp D.ι v
      (leftFibrations_fullSubcomplex_ι P fun _ _ b => mem_of_edge R f hx hvx hP b) hv
  let π : c.pt ⟶ (D : SSet.{u + 1}) := hc.desc (koszulSlicesCocone R f hP)
  have hι : ∀ n, c.ι.app n ≫ π ≫ D.ι = koszulSliceMap R f n := fun n =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t : (koszulSlices R f).obj n ⟶ (D : SSet.{u + 1}) => t ≫ D.ι)
        (hc.fac (koszulSlicesCocone R f hP) n)).trans rfl)
  -- the colimit maps to the sieve by a left fibration
  have hπ : SSet.leftFibrations π := by
    have hK : SSet.leftFibrations (π ≫ D.ι) := SSet.leftFibrations_of_isColimit hc _ fun n =>
      (hι n).symm ▸ leftFibrations_koszulSliceMap R f n
    intro A B i hi
    refine ⟨fun {a b} sq => ?_⟩
    have : HasLiftingProperty i (π ≫ D.ι) := hK i hi
    have sq' : CommSq a i (π ≫ D.ι) (b ≫ D.ι) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    have : Mono D.ι := inferInstanceAs (Mono (Subfunctor.ι _))
    exact ⟨⟨{ l := sq'.lift
              fac_left := sq'.fac_left
              fac_right := (cancel_mono D.ι).1 (by rw [Category.assoc, sq'.fac_right]) }⟩⟩
  -- the tower maps to the colimit
  let i : nerve TowerShape.{u} ⟶ c.pt :=
    isColimitStageNervesCocone.desc ((Cocone.precompose (stageSlices R f)).obj c)
  have hi : ∀ n, stageNerveMap.{u} n ≫ i = (stageSlices R f).app n ≫ c.ι.app n := fun n =>
    isColimitStageNervesCocone.fac ((Cocone.precompose (stageSlices R f)).obj c) n
  have hτD : (i ≫ π) ≫ D.ι = nerveMap coneIncl.{u} ≫ sliceTower R f :=
    isColimitStageNervesCocone.hom_ext fun n => by
      refine Eq.trans ?_ (stageSlices_comp R f n)
      rw [← hι n, ← Category.assoc ((stageSlices R f).app n), ← hi n]
      simp only [Category.assoc]
      rfl
  have hτ := isWeakEquivalence_baseChange_sieveTower R f hx hvx hP (sliceTower R f)
    (sliceTower_forget R f) (sliceTower_star R f) (i ≫ π) hτD hv
  refine rlp_monomorphisms_of_isWeakEquivalence_baseChange hπ hD fun s => ?_
  let ω := SSet.overVertex.forget s
  -- the first map is an equivalence after base change
  have hi' : HigherCat.IsWeakEquivalence
      (SSet.baseChange.map ω i (rfl : i ≫ π ≫ D.ι ≫ v = _)) := by
    let q := π ≫ D.ι ≫ v
    let η : baseChangeSequence stageNerves.{u} stageNervesCocone.{u} ω (i ≫ q) ⟶
        baseChangeSequence _ c ω q :=
      { app := fun n => SSet.baseChange.map ω ((stageSlices R f).app n)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ q) (hi n).symm).trans (Category.assoc _ _ _)))
        naturality := fun n m g => by
          ext d z
          exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom
            (NatTrans.congr_app ((stageSlices R f).naturality g) d) _) rfl) }
    refine CobordismProgram.isWeakEquivalence_of_isColimit η (fun n => ?_)
      (isColimitBaseChangeCocone isColimitStageNervesCocone ω (i ≫ q))
      (isColimitBaseChangeCocone hc ω q) _ fun n => ?_
    · let top : (nerve (StageIndex.{u} n)) _⦋0⦌ :=
        nerveEquiv.symm (AsSmall.up.obj (op (Fin.last n)))
      have hh : (stageSlices R f).app n ≫ c.ι.app n ≫ q = stageNerveMap.{u} n ≫ i ≫ q := by
        rw [← Category.assoc, ← hi n]
        exact Category.assoc _ _ _
      have htop : SSet.yonedaEquiv.symm top ≫ (stageSlices R f).app n =
          SSet.yonedaEquiv.symm (sliceVertex (𝟙 (koszulObj R f (op n)))) := by
        refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ ?_)
        refine (toUnderSlice_app_vertex (stageFamily R f n) _).trans (congrArg sliceVertex ?_)
        exact (congrArg (fun t => (koszulTower R f).map t) (Subsingleton.elim _ (𝟙 _))).trans
          ((koszulTower R f).map_id _)
      have w₁ := SSet.isWeakEquivalence_of_leftAnodyne (SSet.leftAnodyne_baseChange_map
        (SSet.liftsHomotopiesFromOne_overVertex_forget s)
        ((isStronglyInitial_stageTop.{u} n).leftAnodyne)
        (rfl : SSet.yonedaEquiv.symm top ≫ stageNervesCocone.{u}.ι.app n ≫ i ≫ q = _))
      have w₂ := SSet.isWeakEquivalence_of_leftAnodyne (SSet.leftAnodyne_baseChange_map
        (SSet.liftsHomotopiesFromOne_overVertex_forget s)
        ((isStronglyInitial_sliceVertex_id (koszulObj R f (op n))).leftAnodyne)
        (show SSet.yonedaEquiv.symm (sliceVertex (𝟙 (koszulObj R f (op n)))) ≫ c.ι.app n ≫ q =
          SSet.yonedaEquiv.symm top ≫ stageNervesCocone.{u}.ι.app n ≫ i ≫ q by
            rw [← htop]
            exact (Category.assoc _ _ _).trans (congrArg (SSet.yonedaEquiv.symm top ≫ ·) hh)))
      refine w₁.of_comp_left (Eq.subst ?_ w₂)
      ext d z
      exact Subtype.ext (Prod.ext
        (ConcreteCategory.congr_hom (NatTrans.congr_app htop d) _).symm rfl)
    · ext d z
      exact Subtype.ext (Prod.ext
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hi n) d) _) rfl)
  refine hi'.of_comp_left (Eq.subst ?_ (hτ s))
  ext d z
  rfl

end LanglandsSpectral

end
