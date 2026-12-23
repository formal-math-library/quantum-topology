/-
Algebras on the line are associative algebras.
-/
import Canon.Lemmas.InfinityCat.RelativeLocalization.EquivalentOver
import Canon.Lemmas.FurtherNotions.LineAlgebras.InvertedInclusions
import Canon.Lemmas.FurtherNotions.LineAlgebras.Models.BoxLocalization
import Canon.Lemmas.FurtherNotions.LineAlgebras.Uniqueness

/-!
# Algebras on the line are associative algebras

On the families of intervals an algebra on the line inverts the inclusions of every interval in an
interval, so it factors through the associative ∞-operad, equivalently through the little intervals.
Algebras on the line, and algebras over the little intervals, are determined by their values on the
families of boxes.

## Main results

* `FurtherNotions.LineAlgebras.exists_intervalsOrders_comp`
* `FurtherNotions.LineAlgebras.exists_littleIntervalsAlgebra`
* `FurtherNotions.LineAlgebras.areNaturallyEquivalentOver_of_boxes`
* `FurtherNotions.LineAlgebras.areNaturallyEquivalentOver_of_boxTupleToCubes`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp FurtherNotions.GluedExcision
open FurtherTheory

noncomputable section

namespace FurtherNotions.LineAlgebras

/-- The inclusion of an interval of the line in another is an isotopy equivalence. -/
theorem isIsotopyEquivalence_of_subset {I I' : Set ℝ} (hI : IsBasic univ I) (hI' : IsBasic univ I')
    (h : I ⊆ I') : IsIsotopyEquivalence univ I I' := by
  refine ⟨1, fun _ => I, fun _ => I', fun _ => ⟨hI, hI', h, fun x _ hx => ?_⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, (iUnion_const _).symm,
    (iUnion_const _).symm⟩
  rcases hx with hx | hx
  · exact absurd (hx.2 (mem_univ (x - 1))) (by linarith)
  · exact absurd (hx.2 (mem_univ (x + 1))) (by linarith)

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {B B' : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶ V}

/-- The edge of a morphism of families of intervals is that of the morphism of disks. -/
theorem intervals_mk₁ {X Y : IntervalFam} (f : X ⟶ Y) :
    intervals.{u}.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f)) =
      (nerve.edgeMk (inclusion.map f)).edge :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An algebra on the line inverts the morphisms of families of intervals that keep their number and
their order. -/
theorem isInvertibleEdge_intervals (hB : IsAlgebra univ q B) {e : intervalFamilies.{u + 1} _⦋1⦌}
    (he : nerveEdges (vertical orders) e.down) :
    V.IsInvertibleEdge ((intervals.{u} ≫ B).app _ e) := by
  obtain ⟨e⟩ := e
  obtain ⟨⟨m, I⟩, ⟨n, I'⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨h, hf⟩ : vertical orders f := he
  obtain rfl : m = n := h
  obtain ⟨α, hα⟩ := f
  obtain rfl : α = some := funext fun i => congrArg
    (fun φ : Ass.Hom m m => φ.toFinPointed.hom.toFun (some i)) hf
  refine (congrArg (fun e => V.IsInvertibleEdge (B.app _ e)) (intervals_mk₁ _)).mpr ?_
  exact isInvertibleEdge_homMk_some hB
    (fun i => isIsotopyEquivalence_of_subset (I i).2 (I' i).2 (hα.2 i i rfl)) _

/-- The order of the intervals lies over pointed finite sets. -/
theorem intervalsOrders_comp_forgetMap :
    intervalsOrders.{u + 1} ≫ AssociativeCut.forgetMap = intervals ≫ (IntervalOp univ).2 :=
  rfl

/-- **An algebra on the line is an associative algebra** on the families of intervals. -/
theorem exists_intervalsOrders_comp (hB : IsAlgebra univ q B) :
    ∃ T : assNerve.{u + 1} ⟶ V, T ≫ q = AssociativeCut.forgetMap ∧
      AreNaturallyEquivalentOver q (intervalsOrders ≫ T) (intervals ≫ B) := by
  have : Quasicategory intervalFamilies.{u + 1} :=
    inferInstanceAs (Quasicategory (SSet.uliftFunctor.{u + 1, 0}.obj (nerve IntervalFam)))
  have : Quasicategory assNerve.{u + 1} :=
    inferInstanceAs (Quasicategory (SSet.uliftFunctor.{u + 1, 0}.obj (nerve Assoc)))
  exact exists_extension_over_of_isLocalizationAt hB.1.isCoCartesianFibration
    isLocalizationAt_intervalsOrders (fun _ => isInvertibleEdge_intervals hB)
      (intervalsOrders_comp_forgetMap.trans (congrArg (intervals ≫ ·) hB.2.1.1.symm))

/-- Every inert morphism of the associative ∞-operad is the order of the intervals of a coCartesian
morphism. -/
theorem exists_isCoCartesianEdge_intervals {e : assNerve.{u + 1} _⦋1⦌}
    (he : NFin.IsInertEdge (AssociativeCut.forgetMap.app _ e)) :
    ∃ d : intervalFamilies.{u + 1} _⦋1⦌, intervalsOrders.app _ d = e ∧
      IsCoCartesianEdge (IntervalOp.{u} (univ : Set ℝ)).2 (intervals.app _ d) := by
  obtain ⟨e⟩ := e
  obtain ⟨m, n, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  let α (i : Fin m) : Option (Fin n) := (Ass.Hom.toFinPointed φ).hom.toFun (some i)
  have hα (j : Fin n) : ∃! i, α i = some j := he j
  let U : {I : Set ℝ // IsBasic univ I} :=
    ⟨univ, isBasic_univ_iff.2 ⟨univ_nonempty, ordConnected_univ, isOpen_univ⟩⟩
  let f : IntervalFam.mk m (fun _ => U) ⟶ IntervalFam.mk n fun _ => U :=
    ⟨α, fun a a' b h h' hne => absurd ((hα b).unique h h') hne, fun _ _ _ => subset_rfl⟩
  have hf : orders.map f = φ :=
    (IntervalFam.eq_orderMap f φ (fun _ => rfl) fun j =>
      (φ.nodup j).imp_of_mem fun {a a'} h h' hne =>
        absurd ((hα j).unique ((φ.mem_fibre a j).1 h) ((φ.mem_fibre a' j).1 h')) hne).symm
  refine ⟨ULift.up (ComposableArrows.mk₁ f), congrArg ULift.up ((nerveMap_app_mk₁ orders f).trans
    (congrArg ComposableArrows.mk₁ hf)), (congrArg (IsCoCartesianEdge _) (intervals_mk₁ f)).mpr
      (Fam.isCoCartesianEdge_of_mem_eq _ fun j => subset_antisymm ?_ (subset_univ _))⟩
  obtain ⟨i, hi, -⟩ := hα j
  exact Fam.subset_pushMem (inclusion.{u}.obj ⟨m, fun _ => U⟩) α hi

/-- **An algebra on the line is an algebra over the little intervals**: on the families of boxes it
is equivalent to one. -/
theorem exists_littleIntervalsAlgebra (hB : IsAlgebra univ q B) :
    ∃ A : LittleCubesOperad.lift.{u + 1} 1 ⟶ V, IsOperadMap (LittleCubesOperad.liftProj 1) q A ∧
      AreNaturallyEquivalentOver q (boxTupleToCubes 1 ≫ A) (boxes ≫ B) := by
  obtain ⟨T, hTq, hT⟩ := exists_intervalsOrders_comp hB
  have hA : (toAssNerve ≫ T) ≫ q = LittleCubesOperad.liftProj 1 :=
    (congrArg (toAssNerve ≫ ·) hTq).trans toAssNerve_comp_forgetMap
  refine ⟨toAssNerve ≫ T, ⟨hA, fun e he => ⟨?_, ?_⟩⟩, ?_⟩
  · exact (congrArg (fun φ => NFin.IsInertEdge (φ.app _ e)) hA).mpr he.1
  · obtain ⟨d, hd, hd'⟩ := exists_isCoCartesianEdge_intervals (e := toAssNerve.app _ e)
      ((congrArg (fun φ => NFin.IsInertEdge (φ.app _ e)) toAssNerve_comp_forgetMap).mpr he.1)
    have := (hT.isCoCartesianEdge_app_iff hB.1.isCoCartesianFibration d).2 (hB.2.1.2 _ hd')
    exact (congrArg (fun e => IsCoCartesianEdge q (T.app _ e)) hd).mp this
  · exact (congrArg (fun F => AreNaturallyEquivalentOver q (F ≫ T) (boxes ≫ B))
      boxTupleToCubes_comp_toAssNerve).mpr
        (CatTransfer.areNaturallyEquivalentOver_comp_left boxesToIntervals hT)

/-- Maps over pointed finite sets from the associative ∞-operad are equivalent when they are on the
families of boxes. -/
theorem areNaturallyEquivalentOver_of_boxesOrders (hq : IsCoCartesianFibration q)
    {T T' : assNerve.{u + 1} ⟶ V} (hT : T ≫ q = T' ≫ q)
    (h : AreNaturallyEquivalentOver q (boxesOrders ≫ T) (boxesOrders ≫ T')) :
    AreNaturallyEquivalentOver q T T' := by
  have := hq.1
  have hN : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (boxTuples.{u + 1} 1) :=
    inferInstanceAs (Quasicategory (SSet.uliftFunctor.{u + 1, 0}.obj (nerve (BoxTuple 1))))
  have : Quasicategory assNerve.{u + 1} :=
    inferInstanceAs (Quasicategory (SSet.uliftFunctor.{u + 1, 0}.obj (nerve Assoc)))
  exact areNaturallyEquivalentOver_of_isLocalizationAt isLocalizationAt_boxesOrders hT h

/-- Maps that are equivalent to equivalent maps are equivalent. -/
theorem areNaturallyEquivalentOver_of_equivalent (hq : IsCoCartesianFibration q) {X : SSet.{u + 1}}
    {F F' G G' : X ⟶ V} (h : AreNaturallyEquivalentOver q F G)
    (h' : AreNaturallyEquivalentOver q F' G') (e : AreNaturallyEquivalentOver q F F') :
    AreNaturallyEquivalentOver q G G' :=
  CatTransfer.areNaturallyEquivalentOver_trans hq (CatTransfer.areNaturallyEquivalentOver_symm hq h)
    (CatTransfer.areNaturallyEquivalentOver_trans hq e h')

/-- **Algebras on the line that agree on the families of boxes are equivalent.** -/
theorem areNaturallyEquivalentOver_of_boxes (hB : IsAlgebra univ q B) (hB' : IsAlgebra univ q B')
    (h : AreNaturallyEquivalentOver q (boxes ≫ B) (boxes ≫ B')) :
    AreNaturallyEquivalentOver q B B' := by
  have hq := hB.1.isCoCartesianFibration
  obtain ⟨T, hTq, hT⟩ := exists_intervalsOrders_comp hB
  obtain ⟨T', hTq', hT'⟩ := exists_intervalsOrders_comp hB'
  have e : ∀ {T : assNerve.{u + 1} ⟶ V} {B : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶ V},
      AreNaturallyEquivalentOver q (intervalsOrders ≫ T) (intervals ≫ B) →
        AreNaturallyEquivalentOver q (boxes ≫ B) (boxesOrders ≫ T) := fun h =>
    CatTransfer.areNaturallyEquivalentOver_symm hq
      (CatTransfer.areNaturallyEquivalentOver_comp_left boxesToIntervals h)
  exact areNaturallyEquivalentOver_of_intervals hB hB' (areNaturallyEquivalentOver_of_equivalent hq
    hT hT' (CatTransfer.areNaturallyEquivalentOver_comp_left intervalsOrders
      (areNaturallyEquivalentOver_of_boxesOrders hq (hTq.trans hTq'.symm)
        (areNaturallyEquivalentOver_of_equivalent hq (e hT) (e hT') h))))

/-- **Algebras over the little intervals that agree on the families of boxes are equivalent.** -/
theorem areNaturallyEquivalentOver_of_boxTupleToCubes (hq : IsCoCartesianFibration q)
    {A A' : LittleCubesOperad.lift.{u + 1} 1 ⟶ V}
    (hA : IsOperadMap (LittleCubesOperad.liftProj 1) q A)
    (hA' : IsOperadMap (LittleCubesOperad.liftProj 1) q A')
    (h : AreNaturallyEquivalentOver q (boxTupleToCubes 1 ≫ A) (boxTupleToCubes 1 ≫ A')) :
    AreNaturallyEquivalentOver q A A' := by
  obtain ⟨T, hTq, hT⟩ := exists_associative_extension hq hA
  obtain ⟨T', hTq', hT'⟩ := exists_associative_extension hq hA'
  have e : ∀ {T : assNerve.{u + 1} ⟶ V} {A : LittleCubesOperad.lift.{u + 1} 1 ⟶ V},
      AreNaturallyEquivalentOver q (toAssNerve ≫ T) A →
        AreNaturallyEquivalentOver q (boxTupleToCubes 1 ≫ A) (boxesOrders ≫ T) := fun {T A} h =>
    CatTransfer.areNaturallyEquivalentOver_symm hq ((congrArg (fun F =>
      AreNaturallyEquivalentOver q (F ≫ T) (boxTupleToCubes 1 ≫ A))
        boxTupleToCubes_comp_toAssNerve).mp
          (CatTransfer.areNaturallyEquivalentOver_comp_left (boxTupleToCubes 1) h))
  exact areNaturallyEquivalentOver_of_equivalent hq hT hT'
    (CatTransfer.areNaturallyEquivalentOver_comp_left toAssNerve
      (areNaturallyEquivalentOver_of_boxesOrders hq (hTq.1.trans hTq'.1.symm)
        (areNaturallyEquivalentOver_of_equivalent hq (e hT) (e hT') h)))

end FurtherNotions.LineAlgebras

end
