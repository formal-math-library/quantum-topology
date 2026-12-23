/-
Systems of orientations of a diagram and of the model of a long neck that correspond.
-/
import Canon.HeegaardFloer.Invariance.Proofs.NeckSigns
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.CarriedFrames
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.CrossedSystems

/-!
# Corresponding systems of orientations of a long neck

The systems of orientations of the product framings of a diagram and of the model of a long neck
correspond: they orient alike what adding the crossing of the two new circles carries.  They give
each regular disc of the diagram in the domain of the map of the neck the sign of its image.

## Main results

* `FurtherProofs.ContactClass.exists_systems_neck`: the systems.
-/

open Set Metric SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.Stab FloerAnalysis.Orientation HeegaardFloer.NeckSigns
open Supplements.ContactIndependence (OrientsImages)
open FarFloer.Signs

open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J} {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))} [Fact (1 ≤ (3 : ℝ≥0∞))]

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Gluing a fixed point is smooth, with the derivative of gluing along the first factor. -/
theorem contMDiffAt_gluePoint_left {x : SymmetricProductSpace D.Surface D.d} {p : ModelSurface c}
    (hx : (x, p) ∈ piece D.d (oldPiece c) (torusBand c)) :
    ContMDiffAt 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞
        (fun y => gluePoint (oldPiece c) (y, p)) x ∧
      ∀ v : Fin D.d → ℂ, mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
          (fun y => gluePoint (oldPiece c) (y, p)) x v =
        mfderiv ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
          (gluePoint (d := D.d) (oldPiece c)) (x, p) ((v, 0) : (Fin D.d → ℂ) × ℂ) := by
  have h1 := contMDiffAt_gluePoint (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2 hx
  have h2 : ContMDiffAt 𝓘(ℝ, Fin D.d → ℂ) ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
      (fun y : SymmetricProductSpace D.Surface D.d => (y, p)) x :=
    contMDiffAt_id.prodMk contMDiffAt_const
  refine ⟨ContMDiffAt.comp (g := gluePoint (d := D.d) (oldPiece c)) x h1 h2, fun v => ?_⟩
  have h3 := mfderiv_comp (g := gluePoint (d := D.d) (oldPiece c)) x
    (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))
  rw [mfderiv_prod_left] at h3
  exact congrArg (fun L => L v) h3

/-- **Corresponding systems on a long neck.**  They orient alike what adding the crossing carries,
and each regular disc of the diagram that is in the domain of the map has the sign of its image. -/
theorem exists_systems_neck (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)
    (hG : IsGluedNeckMap S t c Θ) :
    ∃ (o : TamedOrientations D) (o' : TamedOrientations (modelDiagram D c hc hdis)),
      OrientsImages (addCrossing hc hdis) (complexStructurePath _) (complexStructurePath _) o o' ∧
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1)
        (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (ε : ℤ),
        u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          x.1 y.1 φ →
        TR.IsRegularDisc 3 J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u →
        (∀ z, sumTuple (u z) (AngleTorus.mk 1 1) ∈ Θ.source) →
        sumTuple x.1 (AngleTorus.mk 1 1) ∈ Θ.source →
        sumTuple y.1 (AngleTorus.mk 1 1) ∈ Θ.source →
        neckImage Θ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
          (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 ψ →
        o.HasDiskSign J φ {f | IsTranslate u f} ε →
          o'.HasDiskSign (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y) J' ψ
            {g | IsTranslate (neckImage Θ u) g} ε := by
  obtain ⟨ξ, η, ξ', η', φc, hflat', hflat, hφ, hφd, hdir, -⟩ := exists_neckCrossings hc hdis
  obtain ⟨sgn, hsys, hins⟩ := exists_isSignSystem_insertion (D.d + 1)
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper
  obtain ⟨F', hF', hFα, hFβ, hangle⟩ := hflat'.exists_framedTori hF
  obtain ⟨P, hP, hPc, hP1, hP0, hPcar⟩ := exists_neckHomotopy hM hG
  let 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))) :=
    {L | Orientation.IsTamedPath
      (show Set (SymmetricProductSpace (ModelSurface c) (D.d + 1)) from
        torus (range ∘ (modelDiagram D c hc hdis).lower))
      (show Set (SymmetricProductSpace (ModelSurface c) (D.d + 1)) from
        torus (range ∘ (modelDiagram D c hc hdis).upper)) L}
  let o : TamedOrientations D := orientationOfSigns (isSignSystem_restrictSigns D.d_pos hsys)
    (isNormalised_restrictSigns D.d_pos hins) hF fun _ h => h
  let o' : TamedOrientations (modelDiagram D c hc hdis) :=
    orientationOfSigns hsys hins (P := 𝒥') hF' fun _ h => h
  have hlo : ∀ i s, D.lower i s ∉ (S.coord.coord 0).source := fun i s hq =>
    Set.disjoint_left.1 S.disjoint hq (Or.inl (Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)))
  have hup : ∀ i s, D.upper i s ∉ (S.coord.coord 0).source := fun i s hq =>
    Set.disjoint_left.1 S.disjoint hq (Or.inl (Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩)))
  refine ⟨o, o', ?_, fun x y φ ψ u ε hu hreg hs hxs hys hw h => ?_⟩
  · have hcirc := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
    have hnew := newMap_mem_torusBand c hc (mk_notMem_torusCoord_source 1).1
    have hlow : ∀ x ∈ torus (range ∘ D.lower), (x, newMap c (AngleTorus.mk 1 1)) ∈
        piece D.d (oldPiece c) (torusBand c) := fun x hx => mem_piece_of_mem_torus hcirc.1 hx hnew
    have hupp : ∀ x ∈ torus (range ∘ D.upper), (x, newMap c (AngleTorus.mk 1 1)) ∈
        piece D.d (oldPiece c) (torusBand c) := fun x hx => mem_piece_of_mem_torus hcirc.2.1 hx hnew
    refine orientsImages_of_frames D.d_pos isGeneric_crossAngle hsys hins hF hF'
      (fun _ h => h) (fun _ h => h)
      (isTamedPath_of_isPath A.toNearlySymmetricData.isPath_complexStructurePath)
      (isTamedPath_of_isPath A'.toNearlySymmetricData.isPath_complexStructurePath)
      (fun x hx => (contMDiffAt_gluePoint_left (hlow x hx.1)).1) hangle (fun x hx v => ?_)
      fun x hx v => ?_
    · refine (hFα x hx (newMap c (AngleTorus.mk 1 1)) ⟨1, rfl⟩ _).trans
        (Eq.trans ?_ ((contMDiffAt_gluePoint_left (hlow x hx)).2 (F.frameα x v)).symm)
      rw [glueDeriv_apply, fst_blockMap, snd_blockMap]
      simp
      rfl
    · refine (hFβ x hx (newMap c (AngleTorus.mk 1 1)) ⟨1, rfl⟩ _).trans
        (Eq.trans ?_ ((contMDiffAt_gluePoint_left (hupp x hx)).2 (F.frameβ x v)).symm)
      rw [glueDeriv_apply, fst_blockMap, snd_blockMap]
      simp
      rfl
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hJ := S.good.1
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y ⟨J, hJ⟩ u
    ((TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu).1
  have hy₀ := (torusCircles_subset_crossNbhd (η := 1) one_pos).1 ⟨1, rfl⟩
  have hout : ∀ {z}, z ∈ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper) →
      z ∈ outerTuples (d := D.d) S.coord (t ^ 5) := fun hz =>
    hz.elim (mem_outerTuples_of_mem_torus hM hlo) (mem_outerTuples_of_mem_torus hM hup)
  have hval : ∀ {z}, z ∈ outerTuples (d := D.d) S.coord (t ^ 5) →
      Θ (gluePoint (sumOld D.Surface) (z, Sum.inr (AngleTorus.mk 1 1))) =
        gluePoint (oldPiece c) (z, newMap c (AngleTorus.mk 1 1)) := fun hz =>
    (hG.eq_glue _ hz _ hy₀).2
  have hθ : ∀ τ, Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  exact hasDiskSign_crossed (d := D.d) (Y := SymmetricProductSpace (ModelSurface c) (D.d + 1))
    (J' := (show EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (SymmetricProductSpace (ModelSurface c) (D.d + 1)) from J'))
    (P := P) (θ := Real.smoothTransition) (T := 0) (T' := 0) (F := F) (F' := F')
    D.d_pos hp ENNReal.ofNat_ne_top hsys hflat hφ hφd hM.contMDiffOn hM.contMDiffOn_symm
    hM.lower_iff hM.upper_iff hF hF'
    (fun z hz _ v => by
      rw [hval (hout (Or.inl hz)), hFα z hz (newMap c (AngleTorus.mk 1 1)) ⟨1, rfl⟩ v]
      exact pushDeriv_glueDeriv_eq hM hG (fun a ha => (hdir a ha).1) (hout (Or.inl hz)) _ v)
    (fun z hz _ v => by
      rw [hval (hout (Or.inr hz)), hFβ z hz (newMap c (AngleTorus.mk 1 1)) ⟨1, rfl⟩ v]
      exact pushDeriv_glueDeriv_eq hM hG (fun a ha => (hdir a ha).2) (hout (Or.inr hz)) _ v)
    (fun z hz _ => by rw [hval (hout (Or.inl hz.1))]; exact hangle z hz)
    (isStraightJoining_const A.toNearlySymmetricData hJ 0)
    (isStraightJoining_const A'.toNearlySymmetricData hM.isPath 0)
    (isTamedPath_of_isPath hM.isPath) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun τ hτ => isTamedPath_of_isPath (hP τ hτ)) hPc.continuousOn hP1 hP0
    Real.smoothTransition.contDiff hθ Real.smoothTransition.zero Real.smoothTransition.one
    (carriesCrossed_sumPath hJ hM.intertwines)
    (fun τ hτ => carriesCrossed_sumPath (A.toNearlySymmetricData.isPath_scaledPath hJ (hθ τ))
      (hPcar τ hτ))
    hu hsm hends hreg (fun z => ⟨fun _ _ => mem_sumOld_source _, hs z⟩) hxs hys
    (hM.map_generator x).symm (hM.map_generator y).symm hw (fun z => neckImage_apply hs z)
    h (IsTranslate.refl u) ⟨_, hw, rfl⟩ (IsTranslate.refl _)

end FurtherProofs.ContactClass

end
