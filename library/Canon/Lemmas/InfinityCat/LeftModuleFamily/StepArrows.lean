import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ArrowEnds
import Canon.Lemmas.InfinityCat.LeftModuleFamily.Parts
import Canon.Lemmas.InfinityCat.ModuleUnit.ArrowsEndInner
import Canon.Lemmas.InfinityCat.Straightening.ExtensionAlong

/-!
# Forgetting a set, step by step

For a module `(s, r)` over `q` and `n : ℕ`, the coCartesian edges of `s` that forget `{1, …, n}`
out of its disjoint union with the steps of `[k]`, together with a coCartesian edge out of the
image of their start that keeps `{1, …, n}` alone, form a coCartesian fibration over `N(Δᵒᵖ)`, and
its map to the pairs of the two ends preserves coCartesian edges.

## Main definitions and results

* `InfinityCat.StepArrows`, `InfinityCat.StepArrows.toPair`
* `InfinityCat.StepArrows.isCoCartesianFibration_toBase`,
  `InfinityCat.StepArrows.isCoCartesianEdge_toBase_iff`
* `InfinityCat.StepArrows.isCoCartesianEdge_toPair`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace MarkedFin

/-- The constant functor at `{1, …, n}` with the identity of the intervals. -/
abbrev withSteps (n : ℕ) : (DeltaN.{u} 1)ᵒᵖ ⥤ MarkedFin.{u} Unit × (DeltaN.{u} 1)ᵒᵖ :=
  ((Functor.const _).obj (of n)).prod' (𝟭 _)

/-- The disjoint unions of `{1, …, n}` with the steps of the intervals. -/
abbrev stepsOver (n : ℕ) : (DeltaN.{u} 1)ᵒᵖ ⥤ MarkedFin.{u} Unit :=
  withSteps n ⋙ addSteps ()

/-- Forget `{1, …, n}` from the disjoint unions. -/
def forgetSet (n : ℕ) : stepsOver.{u} n ⟶ stepsOver 0 :=
  Functor.whiskerRight
    (NatTrans.prod' ((Functor.const _).map
      (fun _ => MarkedPos.base : of.{u} (ι := Unit) n ⟶ of 0)) (𝟙 (𝟭 _)))
    (addSteps ())

/-- Keep `{1, …, n}` alone of the disjoint unions. -/
def keepSet (n : ℕ) :
    stepsOver.{u} n ⋙ collapse ⟶ withSteps n ⋙ CategoryTheory.Prod.fst _ _ ⋙ collapse :=
  Functor.whiskerLeft (withSteps n) (forgetSteps ())

/-- Forgetting `{1, …, n}` at one interval forgets the first part of a disjoint union. -/
theorem forgetSet_app (n : ℕ) (X : (DeltaN.{u} 1)ᵒᵖ) :
    (forgetSet n).app X = forgetFirst n (cut.obj X).card := by
  change (sumInto.{u} ()).map (X := (of.{u} n, cut.obj X)) (Y := (of.{u} 0, cut.obj X))
    (fun _ => MarkedPos.base, cut.map (𝟙 X)) = _
  rw [cut.map_id]
  rfl

/-- The map of nerves to a constant functor is constant. -/
theorem nerveMap_withSteps_collapse (n : ℕ) :
    nerveMap (withSteps.{u} n ⋙ CategoryTheory.Prod.fst _ _ ⋙ collapse) =
      (SSet.const (nerveEquiv.symm (FinPtd.of.{u} n)) :
        nerve (DeltaN.{u} 1)ᵒᵖ ⟶ nerve FinPtd.{u}) := by
  rw [show withSteps.{u} n ⋙ CategoryTheory.Prod.fst _ _ ⋙ collapse =
      (Functor.const _).obj (FinPtd.of n) from
    CategoryTheory.Functor.ext (fun X => rfl) fun X Y f =>
      (collapse.map_id _).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm]
  refine SSet.hom_ext fun m => ?_
  ext x
  exact CategoryTheory.Functor.ext (fun i => rfl) fun i j f => by simp; rfl

end MarkedFin

variable {V M : SSet.{u}} {q : V ⟶ nerve FinPtd.{u}} {s : M ⟶ nerve (MarkedFin.{u} Unit)}
  {r : M ⟶ V}

/-- The ends of edges that keep `{1, …, n}` lie over it. -/
theorem keepSetEnd_comp (n : ℕ) :
    (TransformationArrows.arrow q (MarkedFin.keepSet.{u} n) ≫ arrowEnd V 1) ≫ q =
      SSet.const (nerveEquiv.symm (FinPtd.of.{u} n)) := by
  rw [← TransformationArrows.finish_fst, Category.assoc, pullback.condition]
  exact (congrArg (fun g => TransformationArrows.finish q (MarkedFin.keepSet.{u} n) ≫
    pullback.snd q _ ≫ g) (MarkedFin.nerveMap_withSteps_collapse n)).trans
    ((congrArg _ (comp_const _ _)).trans (comp_const _ _))

/-- The start in `V` of an edge of the module that forgets `{1, …, n}`. -/
noncomputable def forgetSetStart (h : r ≫ q = s ≫ nerveMap MarkedFin.collapse) (n : ℕ) :
    TransformationArrows s (MarkedFin.forgetSet.{u} n) ⟶
      pullback q (nerveMap (MarkedFin.stepsOver.{u} n ⋙ MarkedFin.collapse)) :=
  pullback.lift
    (TransformationArrows.arrow s (MarkedFin.forgetSet n) ≫ arrowEnd M 0 ≫ r)
    (TransformationArrows.toBase s (MarkedFin.forgetSet n)) (by
      have e : (TransformationArrows.arrow s (MarkedFin.forgetSet.{u} n) ≫ arrowEnd M 0) ≫ s =
          TransformationArrows.toBase s (MarkedFin.forgetSet n) ≫
            nerveMap (MarkedFin.stepsOver n) := by
        rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, TransformationArrows.arrow_comp,
          Category.assoc, transformationArrow_arrowEnd_zero]
      rw [Category.assoc, Category.assoc, h, ← Category.assoc, ← Category.assoc, e]
      rfl)

variable (hcomp : r ≫ q = s ≫ nerveMap MarkedFin.collapse) (n : ℕ)

/-- An edge of the module that forgets `{1, …, n}` with an edge out of the image of its start that
keeps `{1, …, n}` alone. -/
noncomputable abbrev StepArrows : SSet.{u} :=
  pullback (forgetSetStart hcomp n)
    (TransformationArrows.start (p := q) (α := MarkedFin.keepSet n))

namespace StepArrows

/-- The edge of the module. -/
noncomputable def forgetArrow :
    StepArrows hcomp n ⟶ TransformationArrows s (MarkedFin.forgetSet.{u} n) :=
  pullback.fst _ _

/-- The edge of `q`. -/
noncomputable def keepArrow :
    StepArrows hcomp n ⟶ TransformationArrows q (MarkedFin.keepSet.{u} n) :=
  pullback.snd _ _

/-- The interval. -/
noncomputable def toBase : StepArrows hcomp n ⟶ nerve (DeltaN.{u} 1)ᵒᵖ :=
  forgetArrow hcomp n ≫ TransformationArrows.toBase s (MarkedFin.forgetSet n)

/-- The two edges lie over one interval. -/
theorem keepArrow_toBase :
    keepArrow hcomp n ≫ TransformationArrows.toBase q (MarkedFin.keepSet n) = toBase hcomp n := by
  have h := (pullback.condition (f := forgetSetStart hcomp n)
    (g := TransformationArrows.start (p := q) (α := MarkedFin.keepSet n))) =≫ pullback.snd _ _
  simp only [forgetSetStart, TransformationArrows.start, Category.assoc, pullback.lift_snd] at h
  exact h.symm

/-- The edge of `q` starts at the image of the start of the edge of the module. -/
theorem keepArrow_start :
    keepArrow hcomp n ≫ TransformationArrows.arrow q (MarkedFin.keepSet n) ≫ arrowEnd V 0 =
      forgetArrow hcomp n ≫ TransformationArrows.arrow s (MarkedFin.forgetSet n) ≫
        arrowEnd M 0 ≫ r := by
  have h := (pullback.condition (f := forgetSetStart hcomp n)
    (g := TransformationArrows.start (p := q) (α := MarkedFin.keepSet n))) =≫ pullback.fst _ _
  simp only [forgetSetStart, TransformationArrows.start, Category.assoc, pullback.lift_fst] at h
  exact h.symm

/-- The end of the edge of `q`. -/
noncomputable def coefficient :
    StepArrows hcomp n ⟶ (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}) :=
  Subcomplex.lift (keepArrow hcomp n ≫ TransformationArrows.arrow q (MarkedFin.keepSet n) ≫
    arrowEnd V 1) (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (keepSetEnd_comp n)).trans (comp_const _ _))))

/-- The end of the edge of `q`, in the total space. -/
@[reassoc (attr := simp)]
theorem coefficient_ι : coefficient hcomp n ≫ (fibre q (nerveEquiv.symm (FinPtd.of.{u} n))).ι =
    keepArrow hcomp n ≫ TransformationArrows.arrow q (MarkedFin.keepSet n) ≫ arrowEnd V 1 :=
  Subcomplex.lift_ι _ _

/-- The two ends. -/
noncomputable def toPair : StepArrows hcomp n ⟶
    (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}) ⊗
      pullback s (nerveMap (MarkedFin.stepsOver.{u} 0)) :=
  lift (coefficient hcomp n) (forgetArrow hcomp n ≫ TransformationArrows.finish s _)

/-- The base of a pair of ends. -/
noncomputable abbrev pairBase (q : V ⟶ nerve FinPtd.{u}) (s : M ⟶ nerve (MarkedFin.{u} Unit))
    (n : ℕ) : (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}) ⊗
      pullback s (nerveMap (MarkedFin.stepsOver.{u} 0)) ⟶ nerve (DeltaN.{u} 1)ᵒᵖ :=
  snd _ _ ≫ pullback.snd _ _

/-- The ends lie over the interval. -/
theorem toPair_comp : toPair hcomp n ≫ pairBase q s n = toBase hcomp n := by
  rw [toPair, lift_snd_assoc, Category.assoc, TransformationArrows.finish_snd]
  rfl

/-- The edge of the module alone is a trivial fibration. -/
theorem rlp_forgetArrow (hq : IsCoCartesianFibration q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (forgetArrow hcomp n) :=
  MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    (IsPullback.of_hasPullback _ _).flip (TransformationArrows.rlp_start hq)

/-- The pairs of edges form a coCartesian fibration. -/
theorem isCoCartesianFibration_toBase (hq : IsCoCartesianFibration q)
    (hs : IsCoCartesianFibration s) : IsCoCartesianFibration (toBase hcomp n) :=
  Straightening.isCoCartesianFibration_comp_of_rlp (rlp_forgetArrow hcomp n hq)
    (TransformationArrows.isCoCartesianFibration_toBase hs)

/-- An edge of pairs is coCartesian exactly when the start of its edge of the module is. -/
theorem isCoCartesianEdge_toBase_iff (hq : IsCoCartesianFibration q)
    (hs : IsCoCartesianFibration s) (e : (StepArrows hcomp n) _⦋1⦌) :
    IsCoCartesianEdge (toBase hcomp n) e ↔ IsCoCartesianEdge s
      ((forgetArrow hcomp n ≫ TransformationArrows.arrow s (MarkedFin.forgetSet n) ≫
        arrowEnd M 0).app _ e) := by
  rw [toBase, isCoCartesianEdge_comp_iff_of_rlp (rlp_forgetArrow hcomp n hq),
    TransformationArrows.isCoCartesianEdge_toBase_iff hs]
  rfl

/-- An edge of pairs of ends is coCartesian if its object is invertible and its end is
coCartesian. -/
theorem isCoCartesianEdge_pairBase [InnerFibration q]
    {e : ((fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}) ⊗
      pullback s (nerveMap (MarkedFin.stepsOver.{u} 0)) : SSet.{u}) _⦋1⦌}
    (h₁ : (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}).IsInvertibleEdge e.1)
    (h₂ : IsCoCartesianEdge (pullback.snd s (nerveMap (MarkedFin.stepsOver.{u} 0))) e.2) :
    IsCoCartesianEdge (pairBase q s n) e := by
  have := quasicategory_fibre q (nerveEquiv.symm (FinPtd.of.{u} n))
  have : Quasicategory (⊤_ SSet.{u}) := by
    rw [quasicategory_iff_innerFibration, innerFibration_iff,
      Subsingleton.elim (Limits.terminal.from (⊤_ SSet.{u})) (𝟙 _)]
    exact innerFibrations.id_mem _
  have hc := isCoCartesianEdge_of_isInvertibleEdge
    ((quasicategory_iff_of_isTerminal
      (terminal.from (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}))
      terminalIsTerminal).1 inferInstance) (Edge.mk' e.1) h₁
  intro m σ₀ τ w hd
  obtain ⟨σ₁, hσ₁, -⟩ := hc m (σ₀ ≫ fst _ _) (terminal.from _) (terminal.hom_ext _ _)
    (congrArg Prod.fst hd)
  obtain ⟨σ₂, hσ₂, hσ₂'⟩ := h₂ m (σ₀ ≫ snd _ _) τ ((Category.assoc _ _ _).trans w)
    (congrArg Prod.snd hd)
  exact ⟨lift σ₁ σ₂, CartesianMonoidalCategory.hom_ext _ _ (by simp [hσ₁]) (by simp [hσ₂]),
    by rw [lift_snd_assoc, hσ₂']⟩

/-- The pairs of ends form a coCartesian fibration. -/
theorem isCoCartesianFibration_pairBase [InnerFibration q] (hs : IsCoCartesianFibration s) :
    IsCoCartesianFibration (pairBase q s n) := by
  have hp := hs.of_isPullback
    (IsPullback.of_hasPullback s (nerveMap (MarkedFin.stepsOver.{u} 0)))
  have := hp.1
  have := quasicategory_fibre q (nerveEquiv.symm (FinPtd.of.{u} n))
  refine ⟨⟨?_⟩, fun x f hf => ?_⟩
  · refine innerFibrations.comp_mem _ _ ?_ hp.1.mem
    have hF : InnerFibration
        (terminal.from (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u})) :=
      (quasicategory_iff_of_isTerminal _ terminalIsTerminal).1 inferInstance
    intro A B i hi
    have := hF.mem i hi
    refine ⟨fun {a b} sq => ?_⟩
    have sq' : CommSq (a ≫ fst _ _) i (terminal.from _) (terminal.from B) :=
      ⟨terminal.hom_ext _ _⟩
    exact ⟨⟨⟨lift sq'.lift b, CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp [sq.w]), by simp⟩⟩⟩
  · obtain ⟨e, he₁, he₂, he⟩ := hp.2 x.2 f hf
    refine ⟨((fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}).σ 0 x.1, e),
      Prod.ext (δ_comp_σ_succ_apply (0 : Fin 1) x.1) he₁, he₂,
      isCoCartesianEdge_pairBase n ?_ he⟩
    exact ⟨(Edge.InvStruct.invStructId x.1).ofEq rfl⟩

/-- The ends of a coCartesian edge of pairs form a coCartesian edge. -/
theorem isCoCartesianEdge_toPair (hq : IsCoCartesianFibration q) (hs : IsCoCartesianFibration s)
    (hr : ∀ e : M _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge q (r.app _ e))
    (e : (StepArrows hcomp n) _⦋1⦌) (he : IsCoCartesianEdge (toBase hcomp n) e) :
    IsCoCartesianEdge (pairBase q s n) ((toPair hcomp n).app _ e) := by
  have := hq.1
  have := hs.1
  rw [isCoCartesianEdge_toBase_iff hcomp n hq hs] at he
  refine isCoCartesianEdge_pairBase n ?_ ?_
  · have hk : IsCoCartesianEdge q ((TransformationArrows.arrow q (MarkedFin.keepSet n) ≫
        arrowEnd V 0).app _ ((keepArrow hcomp n).app _ e)) :=
      (congrArg (fun φ : StepArrows hcomp n ⟶ V => IsCoCartesianEdge q (φ.app _ e))
        (keepArrow_start hcomp n)).mpr (hr _ he)
    rw [← TransformationArrows.ι₀_homotopy] at hk
    have hk₁ := isCoCartesianEdge_app_end hq.1 _ _ hk
      (TransformationArrows.isCoCartesianEdge_homotopy q (MarkedFin.keepSet n))
    rw [TransformationArrows.ι₁_homotopy] at hk₁
    have hc : IsCoCartesianEdge q ((coefficient hcomp n).app _ e).1 :=
      (congrArg (fun φ : StepArrows hcomp n ⟶ V => IsCoCartesianEdge q (φ.app _ e))
        (coefficient_ι hcomp n)).mpr hk₁
    exact IsCoCartesianEdge.invStruct_fibre (Edge.mk' ((coefficient hcomp n).app _ e)) hc
  · refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
    have he' : IsCoCartesianEdge s ((ι₀ ≫ TransformationArrows.homotopy s
        (MarkedFin.forgetSet n)).app _ ((forgetArrow hcomp n).app _ e)) := by
      rw [TransformationArrows.ι₀_homotopy]
      exact he
    have h₁ := isCoCartesianEdge_app_end hs.1 _ _ he'
      (TransformationArrows.isCoCartesianEdge_homotopy s (MarkedFin.forgetSet n))
    rw [TransformationArrows.ι₁_homotopy] at h₁
    exact (congrArg (fun φ : TransformationArrows s (MarkedFin.forgetSet.{u} n) ⟶ M =>
      IsCoCartesianEdge s (φ.app _ ((forgetArrow hcomp n).app _ e)))
        (TransformationArrows.finish_fst s _)).mpr h₁

end StepArrows

end InfinityCat
