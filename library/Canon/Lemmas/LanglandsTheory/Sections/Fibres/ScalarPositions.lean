import Canon.LanglandsStatement.LocalSystemFamily
import Canon.LanglandsStatement.PointFamily
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.Positions
import Canon.Lemmas.LanglandsTheory.Tori.TwistNatural

/-!
# The spectral spaces at scalar positions

Over an operation with a scalar output a point of the spectral spaces is its algebra alone: the
tuple is empty and nothing supports a map to the prestack.  So at a scalar position of a tuple
pullback from the point is restriction along an isomorphism, and has a right adjoint with
invertible counit.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.Sections.isIso_mapPosition_scalar`: the points at a scalar position agree.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory SSet
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {K : SSet.{u + 1}}

/-- Over an operation with scalar output there is at most one tuple. -/
theorem subsingleton_scalarTuple {κ : ScalarOperation.{u + 1}} {p : HeckeOperationWithAlgebra k}
    (h : p.1 = (KeptOperation.toWhole scalarEmbedding).obj κ) :
    Subsingleton ((heckeTupleFunctor X).obj p) := by
  obtain ⟨ρ, R⟩ := p
  subst h
  exact ⟨fun _ _ => congrArg ULift.up (Subtype.ext (funext fun j =>
    (Fin.cast (congrArg Slot.labels (outputSlot_scalar κ)) j).elim0))⟩

/-- The tuples over an operation with scalar output are the empty ones. -/
theorem eq_scalarTuples (κ : ScalarOperation.{u + 1}) (f : K ⟶ (heckeTuples X).left)
    (hf : f ≫ (heckeTuples X).hom ≫ fst _ _ =
      SSet.const (nerveEquiv.symm ((KeptOperation.toWhole scalarEmbedding).obj κ))) :
    f = lift (SSet.const (nerveEquiv.symm κ) : K ⟶ nerve ScalarOperation.{u + 1})
      (f ≫ heckeTuples.toAlgebras X) ≫ scalarTuples X := by
  have h₁ : f ≫ (heckeTuples X).hom =
      lift (SSet.const (nerveEquiv.symm ((KeptOperation.toWhole scalarEmbedding).obj κ)))
        (f ≫ heckeTuples.toAlgebras X) :=
    CartesianMonoidalCategory.hom_ext _ _
      (((Category.assoc _ _ _).trans hf).trans (lift_fst _ _).symm)
      ((Category.assoc _ _ _).trans (lift_snd _ _).symm)
  have h₂ : (lift (SSet.const (nerveEquiv.symm κ)) (f ≫ heckeTuples.toAlgebras X) ≫
      scalarTuples X) ≫ (heckeTuples X).hom = f ≫ (heckeTuples X).hom := by
    rw [Category.assoc, scalarTuples_hom, lift_whiskerRight, h₁]
    refine congrArg (lift · _) ((SSet.const_comp _ _).trans ?_)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  refine pullback.hom_ext h₂.symm (nerveElements_hom_ext ?_ fun d s i => ?_)
  · exact ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) pullback.condition.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ reducedHeckeChains) h₂.symm)))).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm))
  · refine subsingleton_scalarTuple X (κ := κ) ?_
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) pullback.condition.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ reducedHeckeChains) h₁))) :
        (f ≫ pullback.snd _ _) ≫ nerveMap (CategoryOfElements.π (heckeTupleFunctor X)) = _) d) s
    exact congrArg
      (fun c : ComposableArrows (HeckeOperationWithAlgebra k) d.unop.len => (c.obj i).1) e

/-- **A point with scalar output is its algebra.** -/
theorem eq_scalarToLocalSystemPoints (κ : ScalarOperation.{u + 1})
    (f : K ⟶ (localSystemPoints X W).left)
    (hf : f ≫ localSystemPoints.toOperation X W =
      SSet.const (nerveEquiv.symm ((KeptOperation.toWhole scalarEmbedding).obj κ))) :
    f = lift (SSet.const (nerveEquiv.symm κ) : K ⟶ nerve ScalarOperation.{u + 1})
        (f ≫ localSystemPoints.toAlgebras X W) ≫ scalarToLocalSystemPoints X W := by
  let l := lift (SSet.const (nerveEquiv.symm κ) : K ⟶ nerve ScalarOperation.{u + 1})
    (f ≫ localSystemPoints.toAlgebras X W)
  have hb : f ≫ (localSystemPoints X W).hom = l ≫ scalarTuples X :=
    eq_scalarTuples X κ _ ((Category.assoc _ _ _).trans hf)
  have h : ∀ (e : (heckeTuples X).left _⦋1⦌) (t : K _⦋0⦌) (z : (heckeSupport X).left _⦋0⦌),
      vertexOf e (0 : Fin 2) = (l ≫ scalarTuples X).app _ t →
      vertexOf e (1 : Fin 2) = (heckeSupport X).hom.app _ z → False :=
    fun e t z h₀ h₁ => no_support_of_scalar X e (l.app _ t) z h₀ h₁
  let a : Over.mk (l ≫ scalarTuples X) ⟶ localSystemPoints X W := Over.homMk f hb
  let b : Over.mk (l ≫ scalarTuples X) ⟶ localSystemPoints X W :=
    Over.homMk (l ≫ scalarToLocalSystemPoints X W)
      ((Category.assoc _ _ _).trans (congrArg (l ≫ ·) (scalarToLocalSystemPoints_hom X W)))
  exact congrArg (fun c : Over.mk (l ≫ scalarTuples X) ⟶ localSystemPoints X W => c.left)
    ((ofNoSupport_unique _ h a).trans (ofNoSupport_unique _ h b).symm)

variable (σ₀ : ComposableArrows HeckeActionOperad.{u + 1} 0)

/-- **At a scalar position the points of the spectral spaces are those of the point.** -/
theorem isIso_mapPosition_scalar
    (hω : dgPointsOverMap (a := (snd _ _ : pointSpaces k ⟶ animatedAlgebras k))
        (localSystemPoints.toPointSpaces X W) (lift_snd _ _) ≫
        pullback.fst (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ≫ fst _ _ =
      pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
        localSystemPoints.toOperation X W)
    (r : Fin (HeckeActionOperad.toFinPtd.obj (σ₀.obj 0)).card) (κ : ScalarOperation.{u + 1})
    (hr : positionOperation σ₀ r = (KeptOperation.toWhole scalarEmbedding).obj κ) :
    IsIso (mapPosition σ₀ (dgPointsOverMap (a := (snd _ _ : pointSpaces k ⟶ animatedAlgebras k))
      (localSystemPoints.toPointSpaces X W) (lift_snd _ _)) hω r) := by
  let ω₁ := pullback.fst (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ≫ fst _ _
  let A : positionPoints ω₁ σ₀ r ⟶ animatedAlgebras k :=
    pullback.snd _ _ ≫ pullback.fst _ _ ≫ snd _ _
  let z := lift (SSet.const (nerveEquiv.symm κ)) A ≫ scalarToLocalSystemPoints X W
  have hκ : ∀ {T : SSet.{u + 1}}, (SSet.const (nerveEquiv.symm κ) : T ⟶ _) ≫
      nerveMap (KeptOperation.toWhole scalarEmbedding) =
        SSet.const (nerveEquiv.symm (positionOperation σ₀ r)) := fun {T} =>
    (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ hr.symm))
  have hzA : z ≫ localSystemPoints.toAlgebras X W = A := by
    rw [localSystemPoints.toAlgebras, heckeTuples.toAlgebras, Category.assoc,
      reassoc_of% scalarToLocalSystemPoints_hom, reassoc_of% scalarTuples_hom, whiskerRight_snd,
      lift_snd]
  have hzO : z ≫ localSystemPoints.toOperation X W =
      SSet.const (nerveEquiv.symm (positionOperation σ₀ r)) := by
    rw [localSystemPoints.toOperation, Category.assoc, reassoc_of% scalarToLocalSystemPoints_hom,
      reassoc_of% scalarTuples_hom, whiskerRight_fst, lift_fst_assoc, hκ]
  let inv : positionPoints ω₁ σ₀ r ⟶ positionPoints _ σ₀ r :=
    pullback.lift (pullback.fst _ _)
      (pullback.lift z (pullback.snd _ _ ≫ pullback.snd _ _) (by
        rw [hzA, Category.assoc, ← pullback.condition]))
      (by rw [pullback.lift_fst_assoc, hzO]; exact SSet.comp_const _ _)
  refine ⟨inv, ?_, ?_⟩
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (pullback.hom_ext ?_ ?_)
    · simp only [inv, mapPosition, Category.assoc, Category.id_comp, pullback.lift_snd,
        pullback.lift_fst]
      rw [eq_scalarToLocalSystemPoints X W κ (pullback.snd _ _ ≫ pullback.fst _ _) (by
        rw [Category.assoc, ← pullback.condition, ← hr]; exact SSet.comp_const _ _)]
      simp only [z, comp_lift_assoc]
      refine congrArg (fun f => f ≫ scalarToLocalSystemPoints X W)
        (congrArg₂ lift (SSet.comp_const _ _) ?_)
      simp only [A, dgPointsOverMap, Category.assoc]
      erw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_fst_assoc, Category.assoc,
        lift_snd]
    · simp only [inv, mapPosition, dgPointsOverMap, Category.assoc, Category.id_comp,
        pullback.lift_snd]
      erw [pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd]
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (pullback.hom_ext ?_ ?_)
    · simp only [inv, mapPosition, dgPointsOverMap, Category.assoc, Category.id_comp,
        pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, hzO, Category.assoc, ← pullback.condition]
        exact (SSet.comp_const _ _).symm
      · rw [Category.assoc, lift_snd, hzA, Category.assoc]
    · simp only [inv, mapPosition, dgPointsOverMap, Category.assoc, Category.id_comp,
        pullback.lift_snd, pullback.lift_snd_assoc]
      rfl

end LanglandsTheory.Sections

end
