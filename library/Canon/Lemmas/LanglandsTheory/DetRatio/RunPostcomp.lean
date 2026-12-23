import Canon.Lemmas.LanglandsTheory.DetRatio.LiftedRatio
import Canon.Lemmas.LanglandsTheory.DetRatio.PostcompReading
import Canon.Lemmas.LanglandsTheory.DetRatio.PushedRatio
import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedLine
import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedPowerStage
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap

/-!
# Ratios along runs commute with morphisms of chains on discs

The image of the stage of a power of the ideal of the graphs of a run is the stage of the power of
the image ideal.  In the square with that ideal the ratio of a map of values is the base change of
the ratio above, and reduction to the square of the run below carries it to the ratio there.  So
the ratio of the values pulled back is the pullback of the ratio.

## Main results

* `LanglandsTheory.isRunPushed_iff_of_isRunRatio`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open LanglandsStatement.ChainPoint

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {A : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}
  {Lb : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}
  {hcov : U₀.1 ⊔ U₁.1 = ⊤} {ev : DetEval Lb U₀ U₁} (f : CrossChain A B) (h : B ⟶ B')
  {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
  (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')

include hD in
set_option maxHeartbeats 800000 in -- stages and squares over two algebras
/-- **At one exponent the square ratios of carried maps are pushed into each other.** -/
theorem relates_pushed (hH : IsReductive k H) {e r M M' : ℕ}
    (hs : IsStage B.chain.algebra (B.chain.graphsSumIdeal D.labels)
      (B.chain.agreeing D.agreesOff_before_after)
      (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e) r)
    (hfst : (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e).map (LinearMap.fst _ _ _) =
      B.chain.graphsSumIdeal D.labels ^ e • ⊤)
    {r' : ℕ} (hs' : IsStage B'.chain.algebra (B'.chain.graphsSumIdeal D'.labels)
      (B'.chain.agreeing D'.agreesOff_before_after)
      (powerStage (B'.chain.graphsSumIdeal D'.labels)
        (B'.chain.agreeing D'.agreesOff_before_after) e) r')
    (hfst' : (powerStage (B'.chain.graphsSumIdeal D'.labels)
        (B'.chain.agreeing D'.agreesOff_before_after) e).map (LinearMap.fst _ _ _) =
      B'.chain.graphsSumIdeal D'.labels ^ e • ⊤)
    (hl : (beforeSide f D).IsLattice (afterSide f D) (adjointComodule k H) e M)
    (hl' : (beforeSide (f.postcomp h) D').IsLattice (afterSide (f.postcomp h) D')
      (adjointComodule k H) e M')
    {a : Lb.module (sideObj (beforeSide f D)) →ₗ[B.chain.algebra]
      Lb.module (sideObj (afterSide f D))}
    {a' : Lb.module (sideObj (beforeSide (f.postcomp h) D')) →ₗ[B'.chain.algebra]
      Lb.module (sideObj (afterSide (f.postcomp h) D'))}
    (haa : Lb.Carries
      (sideMap (postcompSideHom f h hD.image_labels_subset (hL := D.labels_nonempty)
        (hL' := D'.labels_nonempty) (agreesOff_refl D.before D.labels)
        (agreesOff_refl D'.before D'.labels) hD.before_le_lift))
      (sideMap (postcompSideHom f h hD.image_labels_subset (hL := D.labels_nonempty)
        (hL' := D'.labels_nonempty) (agreesOff_symm D.agreesOff_before_after)
        (agreesOff_symm D'.agreesOff_before_after) hD.after_le_lift)) a a')
    {ω : B.chain.RunDet D} {ω' : B'.chain.RunDet D'}
    (hω : IsSquareRatio hcov ev (isLattice_self (beforeSide f D) (adjointComodule k H) e) hl
      (runReadingFst f D.labels_nonempty (agreesOff_refl D.before D.labels)
        D.agreesOff_before_after e)
      (runReading f D.labels_nonempty (agreesOff_refl D.before D.labels)
        (agreesOff_symm D.agreesOff_before_after) D.agreesOff_before_after e)
      r a (ChainPoint.RunDet.family ω ⟨(_, r), hs⟩))
    (hω' : IsSquareRatio hcov ev (isLattice_self (beforeSide (f.postcomp h) D')
        (adjointComodule k H) e) hl'
      (runReadingFst (f.postcomp h) D'.labels_nonempty (agreesOff_refl D'.before D'.labels)
        D'.agreesOff_before_after e)
      (runReading (f.postcomp h) D'.labels_nonempty (agreesOff_refl D'.before D'.labels)
        (agreesOff_symm D'.agreesOff_before_after) D'.agreesOff_before_after e)
      r' a' (ChainPoint.RunDet.family ω' ⟨(_, r'), hs'⟩)) :
    ChainPoint.IsRunPushed (ColourChain.Hom.chain h) hD ω ω' := by
  let d := pushDiscHom (ColourChain.Hom.chain h) hD.image_labels_subset
  have hd := testHom_comp_mem_points (ColourChain.Hom.chain h) (labels_eq_image hD)
  have hn := agreesOff_refl D.before D.labels
  have hn₁ := agreesOff_symm D.agreesOff_before_after
  have hn' := agreesOff_refl D'.before D'.labels
  have hn₁' := agreesOff_symm D'.agreesOff_before_after
  let _ := (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom.toRingHom.toAlgebra
  have hpc := isParamChange_pushSections hH (ColourChain.Hom.chain h) (L := D.labels)
    (L' := D'.labels)
    (m := D.before) (m' := D.after) (n := D'.before) (n' := D'.after) (labels_eq_image hD)
    D.agreesOff_before_after D'.agreesOff_before_after hD.before_le_lift hD.after_le_lift
  refine (isRunPushed_iff_family hH (ColourChain.Hom.chain h) hD ω ω').2
    ((hpc.isPushedBy_iff_pushedAt (ω := ⟨_, isCompatible_family hH B.chain ω⟩)
      (z := ⟨_, isCompatible_family hH B'.chain ω'⟩) ⟨(_, r), hs⟩).2 ?_)
  suffices key : ∀ (K) (hK : IsStage B'.chain.algebra (B'.chain.graphsSumIdeal D'.labels)
      (B'.chain.agreeing D'.agreesOff_before_after) K r),
      K = powerStage ((B.chain.graphsSumIdeal D.labels).map (functionsRingHom d))
        (B'.chain.agreeing D'.agreesOff_before_after) e →
      ∀ x y, Relates (ChainPoint.RunDet.family ω) ⟨(_, r), hs⟩ x y →
        Relates (ChainPoint.RunDet.family ω') ⟨(K, r), hK⟩
          (semilinearMap _ _ (pushBefore (ColourChain.Hom.chain h) hD) x)
          (semilinearMap _ _ (pushAfter (ColourChain.Hom.chain h) hD) y) from
    key _ (hpc.isStage_imageStage ⟨(_, r), hs⟩) (hpc.imageStage_powerStage_eq hfst)
  rintro K ht rfl
  have hfstT := hpc.map_fst_powerStage_map hfst
  have hK := hpc.imageStage_powerStage_eq hfst
  refine ht.2.2.2.elim fun N hN => ?_
  have hlT := isLattice_pushedSide d hd f (f.postcomp h) D.before
    (hL' := D'.labels_nonempty) hn' hn₁' D'.agreesOff_before_after hfstT (e'' := N) hN.2
  have hψ := isSquareRatio_pushed (hcov := hcov) (ev := ev) d hd f (f.postcomp h) D.before hH hs'
    hfst' ht hfstT hl' hlT hω'
  refine hs.2.2.2.elim fun E hE => ?_
  refine (hpc.exists_quotient_change E).elim fun θ hθ => ?_
  refine (exists_quotientMap hpc.map_algebraMap θ hθ.1 hθ.2
    (pushBefore (ColourChain.Hom.chain h) hD) hpc.isBaseChangeMap₀ hE.1
    ((congrArg (Submodule.map (LinearMap.fst _ _ _)) hK).symm.trans
      (map_fst_imageStage _))).elim fun π hπ => hπ.elim fun Λ hΛ => ?_
  refine (exists_quotientMap hpc.map_algebraMap θ hθ.1 hθ.2
    (pushAfter (ColourChain.Hom.chain h) hD) hpc.isBaseChangeMap₁ hE.2
    ((congrArg (Submodule.map (LinearMap.snd _ _ _)) hK).symm.trans
      (map_snd_imageStage _))).elim fun π₁ hπ₁ => hπ₁.elim fun Λ₁ hΛ₁ => ?_
  have := hs.2.1.1
  have := hs.2.1.2.1
  have := hs.2.2.1.1
  have := hs.2.2.1.2.1
  have := ht.2.1.1
  have := ht.2.1.2.1
  have := ht.2.2.1.1
  have := ht.2.2.1.2.1
  intro x y hxy
  have key := IsSquareRatio.semilinearMap_eq_lift
    (ν := ChainPoint.Hom.map (ColourChain.Hom.chain h)) (π := π) (π₁ := π₁) (hI := isDiscAlong_pushedIdeal d hd)
    (hs := compl_support_pushedIdeal d hd) (hle₀ := le_rfl)
    (isLatticeHom_postcompSideHom f h hD.image_labels_subset (labels_eq_image hD) hn
      hn' hD.before_le_lift hn hn' hD.before_le_lift hD.before_le_lift
      (hL := D.labels_nonempty) (hL' := D'.labels_nonempty)
      (isLattice_self _ _ e) (isLattice_self _ _ e))
    (isLatticeHom_postcompSideHom f h hD.image_labels_subset (labels_eq_image hD) hn
      hn' hD.before_le_lift hn₁ hn₁' hD.after_le_lift hD.before_le_lift
      (hL := D.labels_nonempty) (hL' := D'.labels_nonempty) hl hl')
    hs.2.1.2.2 hs.2.2.1.2.2 ht.2.1.2.2 ht.2.2.1.2.2
    (isClassReading_runReadingFst f D.labels_nonempty hn _ hH hfst)
    (isClassReading_runReading f D.labels_nonempty hn hn₁ _)
    (isClassReading_pushedReadingFst d hd f (f.postcomp h) D.before
      D'.labels_nonempty hn' D'.agreesOff_before_after hH e hfstT)
    (isClassReading_pushedReading d hd f (f.postcomp h) D.before
      D'.labels_nonempty hn' hn₁' D'.agreesOff_before_after e)
    (isReadingMap_pushed f h hD.image_labels_subset hd hD.before_le_lift
      (hL := D.labels_nonempty) (hL' := D'.labels_nonempty) (hn := hn) (hn₁ := hn)
      (hn' := hn') (hn₁' := hn')
      (q := runReadingFst f D.labels_nonempty hn D.agreesOff_before_after e)
      (q' := pushedReadingFst d hd f (f.postcomp h) D.before
        D'.labels_nonempty hn' D'.agreesOff_before_after e)
      (mk := fun z => Submodule.Quotient.mk z) (mk' := fun z => Submodule.Quotient.mk z)
      (isClassReading_runReadingFst f D.labels_nonempty hn _ hH hfst).bijective.1
      (fun z => runReadingFst_top f hn D.agreesOff_before_after e z)
      (fun z => pushedReadingFst_top d hd f (f.postcomp h) D.before
        D'.labels_nonempty hn' D'.agreesOff_before_after e z) π fun z => hΛ.1 z)
    (isReadingMap_pushed f h hD.image_labels_subset hd hD.after_le_lift
      (hL := D.labels_nonempty) (hL' := D'.labels_nonempty) (hn := hn) (hn₁ := hn₁)
      (hn' := hn') (hn₁' := hn₁')
      (q := runReading f D.labels_nonempty hn hn₁ D.agreesOff_before_after e)
      (q' := pushedReading d hd f (f.postcomp h) D.before
        D'.labels_nonempty hn' hn₁' D'.agreesOff_before_after e)
      (mk := fun z => Submodule.Quotient.mk z) (mk' := fun z => Submodule.Quotient.mk z)
      (isClassReading_runReading f D.labels_nonempty hn hn₁ _).bijective.1
      (fun z => runReading_top f hn hn₁ D.agreesOff_before_after e z)
      (fun z => pushedReading_top d hd f (f.postcomp h) D.before
        D'.labels_nonempty hn' hn₁' D'.agreesOff_before_after e z) π₁ fun z => hΛ₁.1 z)
    (span_range_of_bijective Λ hΛ.2.1 hΛ.2.2) (span_range_of_bijective Λ₁ hΛ₁.2.1 hΛ₁.2.2)
    haa hω hψ
  exact ((congrArg _ (map_semilinearMap_comm _ _ _ π hΛ.1 x)).trans (key _)).trans
    ((congrArg _ hxy).trans (map_semilinearMap_comm _ _ _ π₁ hΛ₁.1 y).symm)

include hD in
set_option maxHeartbeats 800000 in -- runs and squares over two algebras
/-- **Ratios along runs commute with morphisms of chains on discs**: base changes of maps of
values carried along such a morphism have as ratios an element and its pullback. -/
theorem isRunPushed_iff_of_isRunRatio (hH : IsReductive k H)
    {a : f.LineRatio Lb D.before D.after rfl rfl}
    {a' : (f.postcomp h).LineRatio Lb D'.before D'.after rfl rfl}
    {b : Lb.module (baseCutPoint f D.before rfl) →ₗ[B.chain.algebra]
      Lb.module (baseCutPoint f D.after rfl)}
    {b' : Lb.module (baseCutPoint (f.postcomp h) D'.before rfl) →ₗ[B'.chain.algebra]
      Lb.module (baseCutPoint (f.postcomp h) D'.after rfl)}
    {ω : B.chain.RunDet D} {ω' : B'.chain.RunDet D'}
    (hab : Lb.Carries (toBaseCut f D.before rfl) (toBaseCut f D.after rfl) a b)
    (hab' : Lb.Carries (toBaseCut (f.postcomp h) D'.before rfl)
      (toBaseCut (f.postcomp h) D'.after rfl) a' b')
    (hω : IsRunRatio hcov ev f D b ω) (hω' : IsRunRatio hcov ev (f.postcomp h) D' b' ω')
    (haa : Lb.Carries (f.postcompCutMap h hD.before_le_lift D'.labels_nonempty rfl rfl)
      (f.postcompCutMap h hD.after_le_lift D'.labels_nonempty rfl rfl) a a')
    (z : B'.chain.RunDet D') :
    ChainPoint.IsRunPushed (ColourChain.Hom.chain h) hD ω z ↔ z = ω' := by
  have hp : ChainPoint.IsRunPushed (ColourChain.Hom.chain h) hD ω ω' := by
    refine hω.elim fun e₁ he₁ => hω'.elim fun e₂ he₂ =>
      (exists_runExponent f D hH).elim fun e₃ he₃ =>
      (exists_runExponent (f.postcomp h) D' hH).elim fun e₄ he₄ => ?_
    refine (he₃ (e₁ + e₂ + e₃ + e₄) (by omega)).1.elim fun r hs => ?_
    refine (he₃ (e₁ + e₂ + e₃ + e₄) (by omega)).2.1.elim fun M hl => ?_
    refine (he₄ (e₁ + e₂ + e₃ + e₄) (by omega)).1.elim fun r' hs' => ?_
    refine (he₄ (e₁ + e₂ + e₃ + e₄) (by omega)).2.1.elim fun M' hl' => ?_
    exact relates_pushed f h hD hH hs (he₃ _ (by omega)).2.2 hs' (he₄ _ (by omega)).2.2 hl hl'
      (carries_postcompSideHom f h hD.image_labels_subset (hL := D.labels_nonempty)
        (hL' := D'.labels_nonempty) (agreesOff_refl D.before D.labels)
        (agreesOff_refl D'.before D'.labels) hD.before_le_lift
        (agreesOff_symm D.agreesOff_before_after) (agreesOff_symm D'.agreesOff_before_after)
        hD.after_le_lift hab hab' haa)
      (he₁ _ (by omega) r M hs hl) (he₂ _ (by omega) r' M' hs' hl')
  refine (exists_runPushMap hH (ColourChain.Hom.chain h) hD).elim fun p hp' => ?_
  rw [hp'.2, ← (hp'.2 ω ω').1 hp]

end LanglandsTheory

end
