import Canon.Lemmas.InfinityCat.LeftModuleFamily.StepTrivialFibration
import Canon.Lemmas.SSet.IsofibrationExamples

/-!
# Extending the edges that forget a set

A homotopy of a module over the maps that forget `{1, …, n}`, with the arrows that keep it, extends
from a simplicial subset as soon as its end and the objects over `{1, …, n}` do.

## Main results

* `InfinityCat.StepArrows.exists_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace StepArrows

variable {V M X Y : SSet.{u}} {q : V ⟶ nerve FinPtd.{u}} {s : M ⟶ nerve (MarkedFin.{u} Unit)}
  {r : M ⟶ V}

/-- A homotopy over the maps that forget a set, with its arrows that keep it, extends along a
monomorphism from its end and the objects over the set; an edge of its start is coCartesian if
the edge of ends is and the edge of objects is degenerate. -/
theorem exists_extension (hcomp : r ≫ q = s ≫ nerveMap MarkedFin.collapse) (n : ℕ)
    (hmod : IsCommutativeModule q s r) (i : Y ⟶ X) [Mono i] (g : X ⟶ nerve (DeltaN.{u} 1)ᵒᵖ)
    (v : Y ⊗ Δ[1] ⟶ M) (hv : v ≫ s = (i ≫ g) ▷ Δ[1] ≫ nerveHomotopy (MarkedFin.forgetSet.{u} n))
    (hvc : ∀ y : Y _⦋0⦌,
      IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ v)))
    (e : Y ⟶ (coCartesianArrows q : SSet.{u}))
    (he₀ : e ≫ (coCartesianArrows q).ι ≫ arrowEnd V 0 = ι₀ ≫ v ≫ r)
    (heq : e ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q =
      i ≫ g ≫ transformationArrow (MarkedFin.keepSet n))
    (c : X ⟶ V) (hc : c ≫ q = SSet.const (nerveEquiv.symm (FinPtd.of.{u} n)))
    (he₁ : e ≫ (coCartesianArrows q).ι ≫ arrowEnd V 1 = i ≫ c)
    (w : X ⟶ M) (hw : w ≫ s = g ≫ nerveMap (MarkedFin.stepsOver 0)) (hvw : ι₁ ≫ v = i ≫ w) :
    ∃ (G : X ⊗ Δ[1] ⟶ M) (β : X ⟶ (coCartesianArrows q : SSet.{u})),
      G ≫ s = g ▷ Δ[1] ≫ nerveHomotopy (MarkedFin.forgetSet.{u} n) ∧
      i ▷ Δ[1] ≫ G = v ∧ ι₁ ≫ G = w ∧
      (∀ x : X _⦋0⦌,
        IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G))) ∧
      (∀ z : X _⦋1⦌, c.app _ z = V.σ 0 (c.app _ (X.δ 1 z)) → IsCoCartesianEdge s (w.app _ z) →
        IsCoCartesianEdge s ((ι₀ ≫ G).app _ z)) ∧
      β ≫ (coCartesianArrows q).ι ≫ arrowEnd V 0 = ι₀ ≫ G ≫ r ∧
      β ≫ (coCartesianArrows q).ι ≫ arrowEnd V 1 = c ∧
      β ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q =
        g ≫ transformationArrow (MarkedFin.keepSet n) ∧
      i ≫ β = e := by
  have hs := hmod.isCoCartesianFibration
  have hq : IsCoCartesianFibration q := hmod.isSymmetricMonoidal.isCoCartesianFibration
  have : InnerFibration q := hq.1
  let TAs := TransformationArrows.mk v (i ≫ g) hv hvc
  let TAk : Y ⟶ TransformationArrows q (MarkedFin.keepSet.{u} n) :=
    pullback.lift e (i ≫ g) (by simpa only [Category.assoc] using heq)
  have hTAk : TAk ≫ TransformationArrows.arrow q _ = e ≫ (coCartesianArrows q).ι := by
    rw [TransformationArrows.arrow, pullback.lift_fst_assoc]
  have hTAs₀ : TAs ≫ TransformationArrows.arrow s _ ≫ arrowEnd M 0 = ι₀ ≫ v := by
    rw [← TransformationArrows.ι₀_homotopy, ← ι₀_comp_assoc, TransformationArrows.mk_homotopy]
  have hTAs₁ : TAs ≫ TransformationArrows.arrow s _ ≫ arrowEnd M 1 = ι₁ ≫ v := by
    rw [← TransformationArrows.ι₁_homotopy, ← ι₁_comp_assoc, TransformationArrows.mk_homotopy]
  let σ₀ : Y ⟶ StepArrows hcomp n := pullback.lift TAs TAk (by
    refine pullback.hom_ext ?_ ?_
    · simp only [forgetSetStart, TransformationArrows.start, Category.assoc, pullback.lift_fst]
      rw [reassoc_of% hTAk, reassoc_of% hTAs₀, he₀]
    · simp only [forgetSetStart, TransformationArrows.start, Category.assoc, pullback.lift_snd]
      exact (TransformationArrows.mk_toBase _ _ _ _).trans (pullback.lift_snd _ _ _).symm)
  have hσ₀s : σ₀ ≫ forgetArrow hcomp n = TAs := pullback.lift_fst _ _ _
  have hσ₀k : σ₀ ≫ keepArrow hcomp n = TAk := pullback.lift_snd _ _ _
  let c' : X ⟶ (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}) :=
    Subcomplex.lift c (range_le_fibre _ _ _ hc)
  let P : X ⟶ (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}) ⊗
      pullback s (nerveMap (MarkedFin.stepsOver.{u} 0)) := lift c' (pullback.lift w g hw)
  have hP : σ₀ ≫ toPair hcomp n = i ≫ P := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [toPair, P, Category.assoc, lift_fst]
      rw [← cancel_mono (fibre q (nerveEquiv.symm (FinPtd.of.{u} n))).ι]
      simp only [Category.assoc, coefficient_ι, c', Subcomplex.lift_ι]
      rw [reassoc_of% hσ₀k, reassoc_of% hTAk, he₁]
    · simp only [toPair, P, Category.assoc, lift_snd]
      rw [reassoc_of% hσ₀s]
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, TransformationArrows.finish_fst, pullback.lift_fst]
        rw [hTAs₁, hvw]
      · simp only [Category.assoc, TransformationArrows.finish_snd, pullback.lift_snd]
        exact TransformationArrows.mk_toBase _ _ _ _
  obtain ⟨σ, hσ, hσP⟩ := exists_lift_of_rlp_mono (rlp_toPair hcomp n hmod) i σ₀ P hP
  have hσb : σ ≫ toBase hcomp n = g := by
    rw [← toPair_comp, reassoc_of% hσP]
    simp only [P, lift_snd_assoc, pullback.lift_snd]
  have hσc : σ ≫ coefficient hcomp n = c' := by
    have := hσP =≫ fst _ _
    simpa only [toPair, P, Category.assoc, lift_fst] using this
  have hσw : σ ≫ forgetArrow hcomp n ≫ TransformationArrows.finish s _ = pullback.lift w g hw := by
    have := hσP =≫ snd _ _
    simpa only [toPair, P, Category.assoc, lift_snd] using this
  let G : X ⊗ Δ[1] ⟶ M := (σ ≫ forgetArrow hcomp n) ▷ Δ[1] ≫
    TransformationArrows.homotopy s (MarkedFin.forgetSet n)
  have hG₀ : ι₀ ≫ G =
      σ ≫ forgetArrow hcomp n ≫ TransformationArrows.arrow s _ ≫ arrowEnd M 0 := by
    rw [ι₀_comp_assoc, TransformationArrows.ι₀_homotopy, Category.assoc]
  refine ⟨G, σ ≫ keepArrow hcomp n ≫ pullback.fst _ _, ?_, ?_, ?_, fun x => ?_,
    fun z hz hwz => ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, TransformationArrows.homotopy_comp, ← comp_whiskerRight_assoc,
      Category.assoc]
    exact congrArg (fun φ => φ ▷ Δ[1] ≫ _) hσb
  · rw [← comp_whiskerRight_assoc, reassoc_of% hσ, hσ₀s, TransformationArrows.mk_homotopy]
  · rw [ι₁_comp_assoc, TransformationArrows.ι₁_homotopy, ← TransformationArrows.finish_fst,
      Category.assoc, reassoc_of% hσw, pullback.lift_fst]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact TransformationArrows.isCoCartesianEdge_homotopy s _ _
  · rw [hG₀]
    refine (isCoCartesianEdge_toBase_iff hcomp n hq hs (σ.app _ z)).1 ?_
    refine isCoCartesianEdge_of_toPair hcomp n hmod ?_
    rw [show (toPair hcomp n).app _ (σ.app _ z) = P.app _ z from
      congrArg (fun φ : X ⟶ _ => φ.app _ z) hσP]
    refine isCoCartesianEdge_pairBase n ?_ ?_
    · change SSet.IsInvertibleEdge _ (c'.app _ z)
      have hd : c'.app _ z = (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}).σ 0
          (c'.app _ (X.δ 1 z)) := Subtype.ext hz
      rw [hd]
      exact isInvertibleEdge_degenerateEdge _ _
    · refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
      exact (congrArg (fun φ : X ⟶ M => IsCoCartesianEdge s (φ.app _ z))
        (pullback.lift_fst w g hw)).mpr hwz
  · rw [reassoc_of% hG₀, Category.assoc, Category.assoc]
    exact congrArg (σ ≫ ·) (keepArrow_start hcomp n)
  · have h : σ ≫ coefficient hcomp n ≫ (fibre q (nerveEquiv.symm (FinPtd.of.{u} n))).ι = c := by
      rw [reassoc_of% hσc]
      exact Subcomplex.lift_ι _ _
    rw [coefficient_ι] at h
    simpa only [Category.assoc, TransformationArrows.arrow] using h
  · rw [Category.assoc, Category.assoc, pullback.condition]
    exact (congrArg (σ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ transformationArrow _)
        ((congrArg (σ ≫ ·) (keepArrow_toBase hcomp n)).trans hσb)))
  · rw [reassoc_of% hσ, reassoc_of% hσ₀k]
    exact pullback.lift_fst _ _ _

end StepArrows

end InfinityCat
