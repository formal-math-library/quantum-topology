import Canon.Lemmas.LanglandsStatement.GlobalNodeExamples
import Canon.Lemmas.LanglandsStatement.PositionPoints
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.UnitHomology
import Canon.Lemmas.LanglandsStatement.ReducedGround

/-!
# The restrictions of a sheaf with homology at one position

A sheaf on the global spaces over a tuple that is the ground field at one position and zero at the
others restricts to colours and scalars with homology at that position alone.

## Main results

* `LanglandsStatement.keepColours_slotSheaf_value`, `LanglandsStatement.keepScalars_slotSheaf_value`
* `LanglandsStatement.keepColours_unitAt_isZeroInDegree_iff`,
  `LanglandsStatement.keepScalars_unitAt_isZeroInDegree_iff`
* `LanglandsStatement.exists_keepColours_ne`, `LanglandsStatement.exists_keepScalars_ne`: the
  restrictions see the order of two colours and of two scalars.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad
  LanglandsStatement.GrassmannianValueFixtures
open LanglandsSpectral (partAt localOperations localAlgebras)

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- The homology of a vertex of the family of modules vanishes in a degree. -/
abbrev IsZeroInDegree (v : (moduleFamily k) _⦋0⦌) (n : ℤ) : Prop :=
  ∀ i, ((tupleOf v).obj i).toDGModule.HomologyVanishes n

/-- The zero modules have no homology. -/
theorem zeroModules_isZeroInDegree (R : (DGAlgebra k) _⦋0⦌) (n : ℤ) :
    IsZeroInDegree ((zeroModules k).map.app _ R) n := fun _ x _ => by
  rw [show x = 0 from Finsupp.ext fun (i : PEmpty.{u + 1}) => i.elim]
  exact zero_mem _

/-- The ground field has homology in degree zero. -/
theorem unitModules_not_isZeroInDegree :
    ¬ IsZeroInDegree ((unitModules k).map.app _ (algebraVertex (groundSemifree k))) 0 := fun h => by
  have : Nontrivial (groundSemifree k).1.zeroHomology :=
    (zeroHomologyGroundEquiv k).toEquiv.nontrivial
  exact not_unit_homologyVanishes (groundSemifree k).1 (h (0 : Fin 1))

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {Y : HeckeActionOperad.{u + 1}}

/-- **The restriction to the colours** has at a point the module of its colour. -/
theorem keepColours_slotSheaf_value {M : Slot Y → AlgebraSection k}
    (h : slotSheaf χ hχ Y M ∈ (globalAutomorphicFamily χ hχ).obj _)
    (w : (partPoints (localOperations k H X) (ComposableArrows.mk₀ Y ⋙ algebraPart)) _⦋0⦌) :
    ((globalAutomorphicFamily.keepColours χ hχ).app _ ⟨slotSheaf χ hχ Y M, h⟩).1.2.1.app _ w =
      (M (.colour (partAt _ _ w 0).root)).map.app _
        ((pullback.snd _ _ ≫ localAlgebras k H X).app _ w) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (keep_tupleSection algebraEmbedding
    (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    (ComposableArrows.mk₀ Y) fun _ p => M (Y.slot p)) _) w).trans
      (congrArg (fun s => (M s).map.app _ _) (slot_castAdd _))

/-- **The restriction to the scalars** has at a point the module of its scalar. -/
theorem keepScalars_slotSheaf_value {M : Slot Y → AlgebraSection k}
    (h : slotSheaf χ hχ Y M ∈ (globalAutomorphicFamily χ hχ).obj _)
    (w : (partPoints (scalarOperations k) (ComposableArrows.mk₀ Y ⋙ scalarPart)) _⦋0⦌) :
    ((globalAutomorphicFamily.keepScalars χ hχ).app _ ⟨slotSheaf χ hχ Y M, h⟩).2.1.app _ w =
      (M (.scalar (partAt _ _ w 0).root)).map.app _
        ((pullback.snd _ _ ≫ scalarAlgebras k).app _ w) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (keep_tupleSection scalarEmbedding
    (keptScalarDgPoints χ hχ) (keptScalarDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    (ComposableArrows.mk₀ Y) fun _ p => M (Y.slot p)) _) w).trans
      (congrArg (fun s => (M s).map.app _ _) ((slot_natAdd _).trans (Fin.lastCases_castSucc _)))

open Classical in
/-- The ground field at one position and zero at the others. -/
def unitAt (s t : Slot Y) : AlgebraSection k :=
  if t = s then unitModules k else zeroModules k

/-- It is zero at the other positions. -/
theorem unitAt_of_ne {s t : Slot Y} (h : t ≠ s) : unitAt s t = zeroModules k :=
  if_neg h

/-- At a colour of base kind it gives an object of the family. -/
theorem slotSheaf_unitAt_colour_mem {a : Fin Y.points.index.card}
    (ha : (Y.points.colour a).isHecke = false) :
    slotSheaf χ hχ Y (unitAt (.colour a)) ∈ (globalAutomorphicFamily χ hχ).obj _ :=
  slotSheaf_mem (unitAt_of_ne nofun) fun _ hb => unitAt_of_ne fun h =>
    Bool.false_ne_true (ha.symm.trans (Slot.colour.inj h ▸ hb))

/-- At a scalar it gives an object of the family. -/
theorem slotSheaf_unitAt_scalar_mem (i : Fin Y.scalars.card) :
    slotSheaf χ hχ Y (unitAt (.scalar i)) ∈ (globalAutomorphicFamily χ hχ).obj _ :=
  slotSheaf_mem (unitAt_of_ne nofun) fun _ _ => unitAt_of_ne nofun

/-- At the ground field it has homology in degree zero at its position alone. -/
theorem unitAt_isZeroInDegree_iff (s t : Slot Y) :
    IsZeroInDegree ((unitAt (k := k) s t).map.app _ (algebraVertex (groundSemifree k))) 0 ↔
      t ≠ s := by
  by_cases h : t = s
  · rw [unitAt, if_pos h]
    exact iff_of_false unitModules_not_isZeroInDegree (not_not_intro h)
  · rw [unitAt_of_ne h]
    exact iff_of_true (zeroModules_isZeroInDegree _ _) h

/-- **A sheaf at one colour of base kind restricts to the colours as a sheaf at this colour**: at
the points over the ground field it has homology over this colour alone. -/
theorem keepColours_unitAt_isZeroInDegree_iff {a : Fin Y.points.index.card}
    (ha : (Y.points.colour a).isHecke = false)
    {w : (partPoints (localOperations k H X) (ComposableArrows.mk₀ Y ⋙ algebraPart)) _⦋0⦌}
    (hw : (pullback.snd _ _ ≫ localAlgebras k H X).app _ w = algebraVertex (groundSemifree k)) :
    IsZeroInDegree (((globalAutomorphicFamily.keepColours χ hχ).app _
      ⟨slotSheaf χ hχ Y (unitAt (.colour a)), slotSheaf_unitAt_colour_mem ha⟩).1.2.1.app _ w) 0 ↔
        (partAt _ _ w 0).root ≠ a := by
  rw [keepColours_slotSheaf_value, hw, unitAt_isZeroInDegree_iff]
  exact not_congr ⟨Slot.colour.inj, congrArg Slot.colour⟩

/-- **A sheaf at one scalar restricts to the scalars as a sheaf at this scalar.** -/
theorem keepScalars_unitAt_isZeroInDegree_iff {i : Fin Y.scalars.card}
    {w : (partPoints (scalarOperations k) (ComposableArrows.mk₀ Y ⋙ scalarPart)) _⦋0⦌}
    (hw : (pullback.snd _ _ ≫ scalarAlgebras k).app _ w = algebraVertex (groundSemifree k)) :
    IsZeroInDegree (((globalAutomorphicFamily.keepScalars χ hχ).app _
      ⟨slotSheaf χ hχ Y (unitAt (.scalar i)), slotSheaf_unitAt_scalar_mem i⟩).2.1.app _ w) 0 ↔
        (partAt _ _ w 0).root ≠ i := by
  rw [keepScalars_slotSheaf_value, hw, unitAt_isZeroInDegree_iff]
  exact not_congr ⟨Slot.scalar.inj, congrArg Slot.scalar⟩

omit [CharZero k] in
/-- Equal sheaves with one module for each position have equal modules at the points. -/
theorem value_eq_of_tupleSheaf_eq {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
    {W : SSet.{u + 1}} {ω : W ⟶ nerve (InfinityCat.Operation π)} {β : W ⟶ DGAlgebra k}
    {σ : ComposableArrows O 0} {M M' : ∀ i, Fin (π.obj (σ.obj i)).card → AlgebraSection k}
    (h : tupleSheaf ω β σ M = tupleSheaf ω β σ M') (w : (partPoints ω σ) _⦋0⦌) :
    (M _ (partAt ω σ w 0).root).map.app _ ((pullback.snd _ _ ≫ β).app _ w) =
      (M' _ (partAt ω σ w 0).root).map.app _ ((pullback.snd _ _ ≫ β).app _ w) :=
  congrArg (fun s : partPoints ω σ ⟶ moduleFamily k => s.app _ w)
    (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2))

/-- Sheaves at different colours of base kind have different restrictions to the colours. -/
theorem keepColours_unitAt_ne {a b : Fin Y.points.index.card} (hab : a ≠ b)
    (ha : (Y.points.colour a).isHecke = false) (hb : (Y.points.colour b).isHecke = false)
    (hc : ∀ i j, (Y.points.colour a).cluster i j) (x : testScheme (reducedGround k) ⟶ X) :
    (globalAutomorphicFamily.keepColours χ hχ).app _
        ⟨slotSheaf χ hχ Y (unitAt (.colour a)), slotSheaf_unitAt_colour_mem ha⟩ ≠
      (globalAutomorphicFamily.keepColours χ hχ).app _
        ⟨slotSheaf χ hχ Y (unitAt (.colour b)), slotSheaf_unitAt_colour_mem hb⟩ := fun h => by
  obtain ⟨w, h₁, h₂⟩ := exists_point_baseColour (H := H) (ComposableArrows.mk₀ Y ⋙ algebraPart) a
    ha hc (algebraVertex (groundSemifree k)) x
  have h' := value_eq_of_tupleSheaf_eq ((keepColours_slotSheaf _).symm.trans
    ((congrArg Subtype.val h).trans (keepColours_slotSheaf _))) w
  rw [h₂, h₁] at h'
  refine (unitAt_isZeroInDegree_iff (k := k) (.colour a) (.colour a)).1 ?_ rfl
  exact (congrArg (IsZeroInDegree · 0) h').mpr
    ((unitAt_isZeroInDegree_iff _ _).2 fun e => hab (Slot.colour.inj e))

/-- Sheaves at different scalars have different restrictions to the scalars. -/
theorem keepScalars_unitAt_ne {i j : Fin Y.scalars.card} (hij : i ≠ j) :
    (globalAutomorphicFamily.keepScalars χ hχ).app _
        ⟨slotSheaf χ hχ Y (unitAt (.scalar i)), slotSheaf_unitAt_scalar_mem i⟩ ≠
      (globalAutomorphicFamily.keepScalars χ hχ).app _
        ⟨slotSheaf χ hχ Y (unitAt (.scalar j)), slotSheaf_unitAt_scalar_mem j⟩ := fun h => by
  obtain ⟨w, h₁, h₂⟩ := exists_point_scalar (ComposableArrows.mk₀ Y ⋙ scalarPart) i
    (algebraVertex (groundSemifree k))
  have h' := value_eq_of_tupleSheaf_eq ((keepScalars_slotSheaf _).symm.trans
    (h.trans (keepScalars_slotSheaf _))) w
  rw [h₂, h₁] at h'
  refine (unitAt_isZeroInDegree_iff (k := k) (.scalar i) (.scalar i)).1 ?_ rfl
  exact (congrArg (IsZeroInDegree · 0) h').mpr
    ((unitAt_isZeroInDegree_iff _ _).2 fun e => hij (Slot.scalar.inj e))

variable (χ hχ)

/-- **The restriction to the colours sees the order of two colours**, when the curve has a point
over the ground field. -/
theorem exists_keepColours_ne (x : testScheme (reducedGround k) ⟶ X) :
    ∃ s t : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋0⦌,
      (globalAutomorphicFamily.proj χ hχ).app _ s = (globalAutomorphicFamily.proj χ hχ).app _ t ∧
        (globalAutomorphicFamily.keepColours χ hχ).app _ s ≠
          (globalAutomorphicFamily.keepColours χ hχ).app _ t := by
  refine ⟨_, _, ?_, keepColours_unitAt_ne (Y := HeckeExamples.obj 2 false 0 0) (a := (0 : Fin 2))
    (b := (1 : Fin 2)) (zero_ne_one' (Fin 2)) rfl rfl (fun _ _ => trivial) x⟩
  rfl

/-- **The restriction to the scalars sees the order of two scalars.** -/
theorem exists_keepScalars_ne :
    ∃ s t : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋0⦌,
      (globalAutomorphicFamily.proj χ hχ).app _ s = (globalAutomorphicFamily.proj χ hχ).app _ t ∧
        (globalAutomorphicFamily.keepScalars χ hχ).app _ s ≠
          (globalAutomorphicFamily.keepScalars χ hχ).app _ t := by
  refine ⟨_, _, ?_, keepScalars_unitAt_ne (Y := HeckeExamples.obj 0 false 2 0) (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (zero_ne_one' (Fin 2))⟩
  rfl

end LanglandsStatement

end
