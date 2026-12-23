import Canon.Lemmas.LanglandsTheory.DetRatio.NestedRatio
import Canon.Lemmas.LanglandsTheory.DetRatio.PushedReading
import Canon.Lemmas.LanglandsTheory.DetRatio.RunPrecomp
import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedLine
import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedPowerStage
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscQuotientChange

/-!
# Ratios in the square with a pulled back ideal

Along a map of the discs of two runs the stage of a power of the image of the ideal of the graphs
lies in the stage of the power of the ideal below.  Reduction from one to the other carries the
ratio in the square with the pulled back ideal to the ratio of the run below.

## Main results

* `LanglandsTheory.isSquareRatio_pushed`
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
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}
  {Lb : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}
  {hcov : U₀.1 ⊔ U₁.1 = ⊤} {ev : DetEval Lb U₀ U₁}
  {L : Set (FactorisationOperation.Label B.chain.operation)} {D : RootSet B'.chain.operation}
  (d : runDisc B.chain L ⟶ runDisc B'.chain D.labels)
  (hd : ∀ p ∈ (runDisc B.chain L).points, testHom d.map ≫ p ∈ (runDisc B'.chain D.labels).points)
  (f : CrossChain A B) (f' : CrossChain A' B') (n₀ : ChainNode B.chain.operation)

section Reading

variable {n n' n₀' : ChainNode B'.chain.operation} {hL : D.labels.Nonempty}
  {hn : ChainNode.AgreesOff n n₀' D.labels} {hn' : ChainNode.AgreesOff n' n₀' D.labels} {e : ℕ}

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A map keeping sections follows the identity from the square with the pulled back ideal to
that of the run. -/
theorem isReadingMap_factor {T : Type u} [AddCommGroup T] [Module B'.chain.algebra T] {T' : Type u}
    [AddCommGroup T'] [Module B'.chain.algebra T']
    {q : ∀ W : (testScheme B'.chain.algebra).left.affineOpens, T →ₛₗ[openParam B'.chain.algebra W]
      ClassModule (pushedSquare d hd f' n₀') (pushedSide d hd f' hL hn) (pushedSide d hd f' hL hn')
        (adjointComodule k H) e W}
    {q' : ∀ W : (testScheme B'.chain.algebra).left.affineOpens,
      T' →ₛₗ[openParam B'.chain.algebra W]
        ClassModule (runDiscSquare f' D.labels n₀') (runSide f' hL hn) (runSide f' hL hn')
          (adjointComodule k H) e W}
    {mk : B'.chain.SectionsOn D.labels n' → T} {mk' : B'.chain.SectionsOn D.labels n' → T'}
    (hq : Function.Injective (q (runBase B')))
    (hmk : ∀ z, q (runBase B') (mk z) = pushedClass d hd f' hL hn hn' e z)
    (hmk' : ∀ z, q' (runBase B') (mk' z) = runClass f' hL hn hn' e z)
    (π : T →ₗ[B'.chain.algebra] T') (hπ : ∀ z, π (mk z) = mk' z) :
    IsReadingMap (sideOfWithIdeal (isDiscAlong_pushedIdeal d hd) (compl_support_pushedIdeal d hd)
      (comap_graphsIdeal_le d) (runSide f' hL hn')) q q' π := fun t x ht => by
  obtain ⟨z, rfl⟩ := surjective_runGlobal f' (hL := hL) hn' x
  obtain rfl : t = mk z := hq (ht.trans (hmk z).symm)
  rw [hπ]
  exact (hmk' _).trans (congrArg (classMk _ _ _ _ e (runBase B'))
    (discSections_sideOfWithIdeal _ _ _ (runSide f' hL hn') _).symm)

end Reading

include f n₀ in
set_option maxHeartbeats 800000 in -- stages and squares over two ideals
/-- **Below the stage of an image the square ratio of the run carries to that in the square with
the pulled back ideal.** -/
theorem isSquareRatio_pushed (hH : IsReductive k H) {e r M N : ℕ}
    (hs : IsStage B'.chain.algebra (B'.chain.graphsSumIdeal D.labels)
      (B'.chain.agreeing D.agreesOff_before_after)
      (powerStage (B'.chain.graphsSumIdeal D.labels)
        (B'.chain.agreeing D.agreesOff_before_after) e) r)
    (hfst : (powerStage (B'.chain.graphsSumIdeal D.labels)
        (B'.chain.agreeing D.agreesOff_before_after) e).map (LinearMap.fst _ _ _) =
      B'.chain.graphsSumIdeal D.labels ^ e • ⊤)
    {r' : ℕ} (ht : IsStage B'.chain.algebra (B'.chain.graphsSumIdeal D.labels)
      (B'.chain.agreeing D.agreesOff_before_after)
      (powerStage ((B.chain.graphsSumIdeal L).map (functionsRingHom d))
        (B'.chain.agreeing D.agreesOff_before_after) e) r')
    (hfst' : (powerStage ((B.chain.graphsSumIdeal L).map (functionsRingHom d))
        (B'.chain.agreeing D.agreesOff_before_after) e).map (LinearMap.fst _ _ _) =
      (B.chain.graphsSumIdeal L).map (functionsRingHom d) ^ e • ⊤)
    (hl : (beforeSide f' D).IsLattice (afterSide f' D) (adjointComodule k H) e M)
    (hl' : (pushedSide d hd f' D.labels_nonempty (agreesOff_refl D.before D.labels)).IsLattice
      (pushedSide d hd f' D.labels_nonempty (agreesOff_symm D.agreesOff_before_after))
      (adjointComodule k H) e N)
    {a : Lb.module (sideObj (beforeSide f' D)) →ₗ[B'.chain.algebra]
      Lb.module (sideObj (afterSide f' D))} {ω : B'.chain.RunDet D}
    (hω : IsSquareRatio hcov ev (isLattice_self (beforeSide f' D) (adjointComodule k H) e) hl
      (runReadingFst f' D.labels_nonempty (agreesOff_refl D.before D.labels)
        D.agreesOff_before_after e)
      (runReading f' D.labels_nonempty (agreesOff_refl D.before D.labels)
        (agreesOff_symm D.agreesOff_before_after) D.agreesOff_before_after e)
      r a (ChainPoint.RunDet.family ω ⟨(_, r), hs⟩)) :
    IsSquareRatio hcov ev (isLattice_self (pushedSide d hd f' D.labels_nonempty
        (agreesOff_refl D.before D.labels)) (adjointComodule k H) e) hl'
      (pushedReadingFst d hd f f' n₀ D.labels_nonempty (agreesOff_refl D.before D.labels)
        D.agreesOff_before_after e)
      (pushedReading d hd f f' n₀ D.labels_nonempty (agreesOff_refl D.before D.labels)
        (agreesOff_symm D.agreesOff_before_after) D.agreesOff_before_after e)
      r' a (ChainPoint.RunDet.family ω ⟨(_, r'), ht⟩) := by
  have := hs.2.1.1
  have := hs.2.1.2.1
  have := hs.2.2.1.1
  have := hs.2.2.1.2.1
  have := ht.2.1.1
  have := ht.2.1.2.1
  have := ht.2.2.1.1
  have := ht.2.2.1.2.1
  have hn := agreesOff_refl D.before D.labels
  have hn' := agreesOff_symm D.agreesOff_before_after
  have hL := D.labels_nonempty
  have hq := isClassReading_pushedReadingFst d hd f f' n₀ hL hn D.agreesOff_before_after hH e hfst'
  have hq₁ := isClassReading_pushedReading d hd f f' n₀ hL hn hn' D.agreesOff_before_after e
  have hex := existsUnique_squareRatio (hF := isLattice_self _ _ e) (hG := hl') hcov ev hq hq₁
    ht.2.1.2.2 ht.2.2.1.2.2 a
  refine hex.exists.elim fun ψ hψ => ?_
  have hle : powerStage ((B.chain.graphsSumIdeal L).map (functionsRingHom d))
      (B'.chain.agreeing D.agreesOff_before_after) e ≤
      powerStage (B'.chain.graphsSumIdeal D.labels)
        (B'.chain.agreeing D.agreesOff_before_after) e :=
    inf_le_inf_left _ (Submodule.comap_mono (Submodule.smul_mono_left
      (Ideal.pow_right_mono (map_graphsFunctionsIdeal_le d) e)))
  suffices key : ChainPoint.RunDet.family ω ⟨(_, r'), ht⟩ = ψ by
    rw [key]
    exact hψ
  refine eq_of_carries (eq_zero_of_mem_agreeing hH B'.chain _).1
    (eq_zero_of_mem_agreeing hH B'.chain _).2 (isCompatible_family hH B'.chain ω)
    (s := ⟨(_, r), hs⟩) (t := ⟨(_, r'), ht⟩) hle rfl fun m hm => ?_
  subst hm
  have hx := exists_kerEquiv_carries hs ht (eq_zero_of_mem_agreeing hH B'.chain _).1
    (eq_zero_of_mem_agreeing hH B'.chain _).2 hle
  refine hx.elim fun ε hε => hε.2 _ _ fun x y w hxy => ?_
  refine hψ.wedgeRight_eq hcov ev
    (reflectsPartners_sideOfWithIdeal (isDiscAlong_pushedIdeal d hd)
      (compl_support_pushedIdeal d hd) (comap_graphsIdeal_le d) (beforeSide f' D) (afterSide f' D))
    hq hq₁ (isClassReading_runReadingFst f' hL hn _ hH hfst)
    (isClassReading_runReading f' hL hn hn' _)
    ht.2.1.2.2 ht.2.2.1.2.2 hs.2.1.2.2 hs.2.2.1.2.2
    (factor_restrictScalars_surjective _) (factor_restrictScalars_surjective _)
    (isReadingMap_factor d hd f' (hL := hL) (hn := hn) (hn' := hn)
      (q := pushedReadingFst d hd f f' n₀ hL hn D.agreesOff_before_after e)
      (q' := runReadingFst f' hL hn D.agreesOff_before_after e)
      (mk := fun z => Submodule.Quotient.mk z) (mk' := fun z => Submodule.Quotient.mk z)
      hq.bijective.1
      (fun z => pushedReadingFst_top d hd f f' n₀ hL hn D.agreesOff_before_after e z)
      (fun z => runReadingFst_top f' hn D.agreesOff_before_after e z) _ fun z => rfl)
    (isReadingMap_factor d hd f' (hL := hL) (hn := hn) (hn' := hn')
      (q := pushedReading d hd f f' n₀ hL hn hn' D.agreesOff_before_after e)
      (q' := runReading f' hL hn hn' D.agreesOff_before_after e)
      (mk := fun z => Submodule.Quotient.mk z) (mk' := fun z => Submodule.Quotient.mk z)
      hq₁.bijective.1
      (fun z => pushedReading_top d hd f f' n₀ hL hn hn' D.agreesOff_before_after e z)
      (fun z => runReading_top f' hn hn' D.agreesOff_before_after e z) _ fun z => rfl)
    (carries_sideOfWithIdeal _ _ _ a) hω (fun i => ((w i).1, (ε (w i)).1))
    (fun i => (w i).2) (fun i => ?_) x y hxy
  refine (Submodule.Quotient.mk_surjective _ (w i).1).elim fun z hz => ?_
  refine (Submodule.mem_map.1 (mem_of_mk_mem_ker_factor _ (hz.symm ▸ (w i).2))).elim fun p hp => ?_
  have hp₂ : (w i).1 = Submodule.Quotient.mk p.1 :=
    hz.symm.trans (congrArg Submodule.Quotient.mk hp.2.symm)
  refine ⟨runBaseSection f' hL hn p.1, runBaseSection f' hL hn' p.2,
    (runGlobal_mem_partners_iff f' (hL := hL) hn hn' D.agreesOff_before_after p.1 p.2).2 hp.1.1,
    ?_, ?_⟩
  · exact (congrArg (pushedReadingFst d hd f f' n₀ hL hn D.agreesOff_before_after e (runBase B'))
      hp₂).trans (pushedReadingFst_top d hd f f' n₀ hL hn D.agreesOff_before_after e p.1)
  · exact (congrArg (pushedReading d hd f f' n₀ hL hn hn' D.agreesOff_before_after e (runBase B'))
      (hε.1 p hp.1 (w i) hp₂)).trans
      (pushedReading_top d hd f f' n₀ hL hn hn' D.agreesOff_before_after e p.2)

end LanglandsTheory

end
