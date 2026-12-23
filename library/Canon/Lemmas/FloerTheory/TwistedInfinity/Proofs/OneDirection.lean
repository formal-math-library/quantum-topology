/-
Coordinate systems act trivially on the lines of windings in one direction.
-/
import Canon.Lemmas.FloerApplications.Signs.DiagramCoordinates
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.EvenPairs
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.WindingBetti
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.CanonicalOfLines
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.PlusCharacter
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.TrivialLines
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.WoundOverlay
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.RegularPaths
import Canon.Lemmas.MonopoleFloer.Reducible.Towers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.GenericDiagram

/-!
# Trivial lines for windings in one direction

The manifold of a winding in one direction has the first Betti number one. There the “to” homology
is finitely generated or has towers. So if it is the plus homology of the diagram, with the signs of
coordinate frames, then these signs act trivially on the line with twisted coefficients. The
windings of an even frame are even, so even diagrams are enough here.

## Main definition

* `FloerTheory.TwistedInfinity.HasCheckHomology`: diagrams whose plus homology is the “to” homology.

## Main result

* `FloerTheory.TwistedInfinity.hasCoordinateLines_one`
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.TorsionNonvanishing MonopoleFloer SeibergWitten.HeegaardPlug
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FarFloer.Signs (IsCoordinateSystem IsCoordinateOrientation restrictPaths)
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open FloerAnalysis.FlavourLevels (IsImageSet)

noncomputable section

namespace FloerTheory.TwistedInfinity

section Generic

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- With the signs of coordinate frames the plus homology of the diagram `E` is the “to”
homology. -/
def HasCheckHomology (E : AnalyticDiagram o) : Prop :=
  ∀ {or : E.Orientations}, IsCoordinateOrientation or → ∀ s, IsCheckHomology o s
    (E.integralHomology or (complexStructurePath E.SymProduct) .plus (E.spinGenerators s))

/-- **Coordinate systems act trivially** on the line of a torsion part of a generic diagram, if the
first Betti number is one. -/
theorem map_laurentUnit_eq_one_of_isGenericDiagram (hb : AlgebraicTopology.bettiNumber 1 Y = 1)
    {E : AnalyticDiagram o} (hE : IsGenericDiagram E) (hC : HasCheckHomology E)
    (hd : 0 < E.genus + 1 - 1)
    {os : TamedSystem (pointed E hd)} (hos : IsCoordinateSystem os) {y : E.Generator}
    (hy : IsTorsionAt (pointed E hd) y) {q : Fin (1 + 1) → E.Surface}
    (hq : ∀ i, q i ∈ offCurves (range ∘ E.lower) (range ∘ E.upper)) {χ : Laurent 1 →+* ℤ}
    (h : HasLineOn os χ (part (pointed E hd) y) q (laurentTurns 1)) :
    χ (laurentUnit 0 : (Laurent 1)ˣ) = 1 := by
  have hJ := GenericPaths.isRegular_of_mem hd hE.mem_genericPaths
  have := (pointed E hd).finite_generator
  have := Fintype.ofFinite (part (pointed E hd) y)
  refine map_laurentUnit_eq_one_of_plus (P := pointed E hd) rfl hy (0 : Fin 1)
    (AnalyticBridge.isAdmissible_pointed E hd hE.isAdmissible) hJ os hq (h _ _ hJ) fun hfin => ?_
  obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators E y
  have hpart : part (pointed E hd) y = E.spinGenerators s := Set.ext fun x =>
    (mem_part_iff rfl).trans (SpinClass.mem_spinGenerators_iff_joined E hs).symm
  have hT : {J | (data E hd).IsPath J} ⊆ {J | FloerAnalysis.Orientation.IsTamedPath
      (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) J} :=
    fun _ h => FarFloer.Signs.isTamedPath_of_isPath h
  have hcount := integralHomology_eq_tamedCount (f := .plus) (restrictPaths os hT) os
    (fun _ _ _ _ _ _ _ _ _ => rfl) hJ (AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible
      (AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hE.isAdmissible s)
      (AnalyticBridge.hasIndexPairing E (subset_refl (E.spinGenerators s))))
  rw [hpart, ← hcount] at hfin ⊢
  exact not_hasNoTowers_of_isCheckHomology hb (hC ⟨os, hos, rfl⟩ s) hfin

end Generic

/-- Corresponding sets of generators correspond along the inverse diffeomorphism. -/
theorem isImageSet_symm {P P' : PointedDiagram} {e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P'.Surface}
    {S : Set P.Generator} {S' : Set P'.Generator} (h : IsImageSet e S S') :
    IsImageSet e.symm S' S := fun hdd y x q hy hx =>
  (h hdd.symm x y _ hx (hy.trans (congrArg _ (funext fun i => by simp)))).symm

/-- **Torsion parts follow pointed diffeomorphisms.** -/
theorem exists_isImageSet_part {P P' : PointedDiagram}
    {e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P'.Surface} (he : P.IsPointedDiffeomorphism P' e)
    (hdd : P'.d = P.d) {x : P.Generator} (hx : IsTorsionAt P x) :
    ∃ y : P'.Generator, IsTorsionAt P' y ∧ IsImageSet e (part P x) (part P' y) := by
  obtain ⟨G, hG, hGq⟩ := exists_generatorMap he hdd
  obtain ⟨r, hr⟩ := SymmetricProductSpace.mk_surjective x.1
  exact ⟨G x, fun m hm => hx m ((hG _ _ _).1 hm), fun h a b q ha hb => exists_congr fun m =>
    (AbsoluteGrading.hasDegreeDifference_iff_of_isPointedDiffeomorphism he h hr.symm
      (hGq x r hr.symm) ha hb m).symm⟩

section Base

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} (F : WindFrame X d k) (hd : 0 < d) (hF : IsEvenPair F.lower F.core)
  (hC : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [ConnectedSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}, IsGenericDiagram E →
      IsEvenPair E.lower E.upper → HasCheckHomology E)

include hF hC

/-- **Coordinate systems act trivially** on the lines of windings of an even frame in one
direction. -/
theorem hasCoordinateLines_one (e : Fin 1 ↪ Fin k) : HasCoordinateLines F hd e := by
  classical
  refine (hasIntegralLines F hd e).mono fun N h hw hN H Δ => ?_
  let P := windDiagram hd (Finset.univ.map e) hw
  have hh := hw.isSmallTranslate
  have hadm : P.IsAdmissible := hw.isAdmissible hd (by omega) _
  -- the manifold of the winding, and a generic diagram
  obtain ⟨Y, _, _, _, _, _, _, o, D, hD, -⟩ := GradingAgreement.exists_realisation F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower) (hw.isAttachingFamily (Finset.univ.map e))
    (isTransversePair_of_crosses (hh.crosses_lower_family (Finset.univ.map e))) (ε := 1) (.inl rfl)
  have hb : AlgebraicTopology.bettiNumber 1 Y = 1 := by
    rw [hw.bettiNumber_one_eq hD, Finset.card_map, Finset.card_univ, Fintype.card_fin,
      Nat.cast_one]
  obtain ⟨rfl, e₁, he₁, hl₁, hu₁, hz₁⟩ := hD
  have hw₁ : e₁ '' range P.w = {D.basepoint} := by
    rw [← hz₁, ← image_singleton]
    exact congrArg _ (range_const (ι := Fin 1))
  obtain ⟨E, e₂, hE, h₂⟩ := exists_isGenericDiagram_over D (by omega)
    (isAdmissible_of_homeomorph (P := P) hadm e₁.toHomeomorph hl₁ hu₁ hw₁)
  have hdE : 0 < E.genus + 1 - 1 := by have := hE.genus_pos; omega
  let f : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (pointed E hdE).Surface := e₁.trans e₂
  have hf : P.IsPointedDiffeomorphism (pointed E hdE) f := by
    refine ⟨fun x _ => BP.det_mfderiv_comp_pos (f := e₁) (g := e₂)
      (e₁.contMDiff.mdifferentiable (by simp) x) (e₂.contMDiff.mdifferentiable (by simp) _)
      (by simpa using he₁ x) (h₂.isOrientationPreservingOn _ trivial),
      range_range_comp hl₁ h₂.range_lower, range_range_comp hu₁ h₂.range_upper, ?_⟩
    exact (image_comp e₂ e₁ _).trans ((congrArg (e₂ '' ·) hw₁).trans (image_singleton.trans
      ((congrArg _ h₂.apply_basepoint).trans (range_const (ι := Fin 1)).symm)))
  have hf' := MOV.isPointedDiffeomorphism_symm hf
  obtain ⟨W, hW, hWd, hreg⟩ := FlavourLevels.holdsForGenericPath_isPlusRegular Δ
  refine ⟨W, hW, hWd, fun J hJ os' hos' x' hx' _ => ?_⟩
  obtain ⟨y, hy, himg⟩ := exists_isImageSet_part hf (by
    show E.genus + 1 - 1 = D.genus
    rw [h₂.genus_eq, Nat.add_sub_cancel]) hx'
  have hV := isClassClosed_part (D := pointed E hdE) rfl y
  have hs := hasStrongDomainAntichain_of_isGradedSet (D := pointed E hdE) rfl
    (AnalyticBridge.isAdmissible_pointed E hdE hE.isAdmissible) (isGradedSet_part hy)
  have hq := windPoints_notMem hw (by omega) (Finset.univ.map e) e
  have hqE (i) : (f ∘ windPoints F e) i ∈ offCurves (range ∘ E.lower) (range ∘ E.upper) :=
    (mem_offCurves_iff f hf.2.1 hf.2.2.1 _).2 (hq i)
  obtain ⟨os, hos, hline⟩ := exists_hasLineOn_of_diffeomorph (P := pointed E hdE) (P' := P) rfl rfl
    f.symm hf'.1 hf'.2.1 hf'.2.2.1 (isImageSet_symm himg) hV hs hqE (laurentTurns 1)
    os'
  obtain ⟨χ, hχ⟩ := exists_forall_hasOneLine (P := P) (P' := pointed E hdE) rfl rfl hadm f hf.1
    hf.2.1 hf.2.2.1 hq _ (H Δ) hx' himg (data E hdE) os
  obtain ⟨K, hK, hχ⟩ := (data E hdE).toNearlySymmetricData.exists_of_holdsForGenericPath
    (FlavourLevels.holdsForGenericPath_isPlusRegular (data E hdE)) hχ
  have hχ := HasLineOn.of_path (D := pointed E hdE) rfl hV hs hqE hK hχ
  obtain ⟨-, hEl, hEu, -⟩ := GradingAgreement.isAttachingFamily_diagram E
  have := F.isOfType.compactSpace
  have heven := (hw.isEvenPair hF (Finset.univ.map e)).of_homeomorph f.toHomeomorph
    (F.isAttachingFamily_lower F.z_notMem_lower) (hw.isAttachingFamily _) hEl hEu hf.2.1 hf.2.2.1
  have h1 := map_laurentUnit_eq_one_of_isGenericDiagram hb hE (hC hE heven) hdE (hos hos') hy hqE hχ
  have h2 := hline χ hχ Δ J.1 (hreg J hJ)
  rw [show f.symm ∘ f ∘ windPoints F e = windPoints F e from
    funext fun i => f.symm_apply_apply _] at h2
  exact ⟨χ, map_laurentTurns (Fin.forall_fin_one.2 h1), h2⟩

end Base

end FloerTheory.TwistedInfinity
