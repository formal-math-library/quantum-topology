import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedZero
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Degeneration.Proofs.PushedSigns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Degeneration.Proofs.SignedPath
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Marked.Proofs.SameData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Sutured.BiholomorphismHomology

/-!
# The signed count of full pairs and biholomorphisms

The signed count sees neither the basepoint nor the parametrisations and numberings of the
circles.  A biholomorphism of surfaces carries data, regular paths, systems of orientations and
the signed counts of classes, so every system on the image has one on the source with the same
signed count of full pairs at corresponding generators.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.signedFull_eq_of_atPoint`: the basepoint
  does not matter.
* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.exists_signedFull_eq_of_biholomorph`:
  biholomorphisms.
-/

open scoped Manifold ContDiff Topology ENNReal

open Set Function HeegaardFloer HeegaardFloer.ModuliTransport

open FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

open _root_.FarFloer.Signs _root_.FarFloer.Signs.Degeneration

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The signed count does not see the basepoint.** -/
theorem signedFull_eq_of_atPoint {D : PointedDiagram} (hk : D.k = 1) (A : AnalyticData D)
    {q : D.Surface} {hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)}
    (A' : AnalyticData (D.atPoint hk hq)) (s : TamedSystem D.lower D.upper)
    {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J) (hJ' : A'.IsPath J')
    (hr' : (D.atPoint hk hq).IsMinusRegular 3 J') (x : D.Generator) :
    signedFull D.lower D.upper s J x = signedFull D.lower D.upper s J' x := by
  obtain ⟨B, hBm, -, -, -⟩ := A.exists_refinement_union
    { marked := A'.marked
      nearDiagonal := A'.nearDiagonal
      metric := A'.metric
      isData := A'.isData
      meetsEveryRegion := A'.meetsEveryRegion } A'.disjoint_closure
  let B₂ : AnalyticData (D.atPoint hk hq) :=
    { marked := B.marked
      nearDiagonal := B.nearDiagonal
      metric := B.metric
      isData := B.isData
      meetsEveryRegion := B.meetsEveryRegion
      disjoint_closure := B.disjoint_closure
      w_mem := fun m => hBm ▸ Or.inr (A'.w_mem m) }
  obtain ⟨L, hL, -⟩ := B.toNearlySymmetricData.exists_of_holdsForGenericPath
    (D.holdsForGenericPath_isMinusRegular hk B) (D.holdsForGenericPath_isMinusRegular hk B)
  exact (signedFull_eq_of_two_data hk A B s hJ hr hL.1 hL.2 x).trans
    (signedFull_eq_of_two_data (D := D.atPoint hk hq) hk B₂ A' s hL.1 hL.2 hJ' hr' x)

/-- **Biholomorphisms keep the signed count**: every system on the image has one on the source
with the same count. -/
theorem exists_signedFull_eq_of_biholomorph {D D' : PointedDiagram} (hk : D.k = 1)
    (hk' : D'.k = 1) (σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hl : range (fun i => range (σ ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (σ ∘ D.upper i)) = range (range ∘ D'.upper))
    (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J) (A' : AnalyticData D')
    {J' : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ) (SymmetricProductSpace D'.Surface D'.d)}
    (hJ' : A'.IsPath J') (hr' : D'.IsMinusRegular 3 J') (hd : D'.d = D.d)
    (x : D.Generator) (x' : D'.Generator)
    (hx : ∀ p : Fin D.d → D.Surface, SymmetricProductSpace.mk p = x.1 →
      SymmetricProductSpace.mk (σ ∘ p ∘ Fin.cast hd) = x'.1)
    (s' : TamedSystem D'.lower D'.upper) :
    ∃ s : TamedSystem D.lower D.upper,
      signedFull D'.lower D'.upper s' J' x' = signedFull D.lower D.upper s J x := by
  classical
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo, up, w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  dsimp only at hd
  subst hd
  have hσ : Injective (⇑σ) := σ.injective
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq hσ D.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq hσ D.upper_disjoint hud' hu
  have hoff : ∀ p, σ p ∈ offCurves (range ∘ lo) (range ∘ up) ↔
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun p => by
    have hU : ∀ {c : Fin D.d → Set D.Surface} {c' : Fin D.d → Set S'} {τ : Equiv.Perm (Fin D.d)},
        (∀ k, c' k = σ '' c (τ k)) → curveUnion c' = σ '' curveUnion c := fun {c c' τ} h => by
      simp only [curveUnion, image_iUnion, h]
      exact τ.surjective.iUnion_comp fun k => σ '' c k
    simp only [offCurves, mem_compl_iff, hU ha, hU hb, ← image_union, hσ.mem_set_image]
  have hm : (0 : ℕ) < D.k := by omega
  set q := σ (D.w ⟨0, hm⟩) with hq
  have hqoff : q ∈ offCurves (range ∘ lo) (range ∘ up) := (hoff _).2 (D.w_notMem _)
  obtain ⟨g, hdata, hmeet, hdis, hpath⟩ := Transport.exists_image_data ha hb A
  let D'' : PointedDiagram := PointedDiagram.atPoint ⟨g', k', D.d, hd1', hd0', S', hS', lo, up, w',
    hls', hus', hld', hud', htr', hwi', hwn', hlc', huc'⟩ hk' hqoff
  let A'' : AnalyticData D'' :=
    { marked := σ '' A.marked
      nearDiagonal := Transport.symMap σ '' A.nearDiagonal
      metric := g
      isData := hdata.elim fun _ h => h.1
      meetsEveryRegion := hmeet
      disjoint_closure := hdis
      w_mem := fun _ => mem_image_of_mem σ (A.w_mem _) }
  set Φ := realDiffeomorph (Transport.symMap (d := D.d) σ)
  set K := pullbackPath Φ.symm J
  have hKr : D''.IsMinusRegular 3 K := fun a b φ u hu hnc =>
    Transport.isRegularDisc_image ha hb hr hu hnc
  rw [signedFull_eq_of_atPoint hk' A' A'' s' hJ' hr' (hpath J hJ) hKr x']
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
  obtain rfl : x' = Transport.generatorMap ha hb x := Subtype.ext (by
    refine (hx p hp).symm.trans ?_
    show _ = Transport.symMap σ x.1
    rw [← hp, Transport.symMap_mk]
    rfl)
  have hp3 : (2 : ℝ≥0∞) < 3 := by norm_num
  -- the system pulled back to the paths of the data, extended to all tamed paths
  have hα := Sutured.image_torus_symMap (σ := σ) ha
  have hβ := Sutured.image_torus_symMap (σ := σ) hb
  have hP : MapsTo (pullbackPath Φ.symm) {J | A.IsPath J}
      {L | Orientation.IsTamedPath (torus (range ∘ lo)) (torus (range ∘ up)) L} :=
    fun L hL => isTamedPath_of_isPath (A := A'') (hpath L hL)
  have hPc : ContinuousOn (pullbackPath Φ.symm) {J | A.IsPath J} := fun L hL =>
    (tendsto_pullbackPath Φ.symm hL.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hPi : ∀ L ∈ {J | A.IsPath J}, Intertwines Φ L (pullbackPath Φ.symm L) :=
    fun L _ => (intertwines_pullbackPath Φ.symm L).symm
  obtain ⟨s, hs⟩ :=
    exists_tamed_extension_pointed (Sutured.pullbackOrientation hα hβ hP hPc hPi s')
  refine ⟨s, ?_⟩
  have : Finite (FullPairs D.lower D.upper J x) :=
    finite_fullPairs hk A hp3 ENNReal.ofNat_ne_top hJ hr x
  have : Finite (FullPairs lo up K (Transport.generatorMap ha hb x)) :=
    finite_fullPairs (D := D'') hk' A'' hp3 ENNReal.ofNat_ne_top (hpath J hJ) hKr _
  have hsum : ∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
      ∑ᶠ O ∈ Orbits (x := Transport.generatorMap ha hb a) (y := Transport.generatorMap ha hb b)
          lo up K (Transport.classMap ha hb a.1 b.1 φ),
          s'.diskSign (x := Transport.generatorMap ha hb a) (y := Transport.generatorMap ha hb b) K
            (Transport.classMap ha hb a.1 b.1 φ) O =
        ∑ᶠ O ∈ Orbits D.lower D.upper J φ, s.diskSign (x := a) (y := b) J φ O := fun a b φ =>
    (finsum_diskSign_pullbackOrientation hα hβ hP hPc hPi s' hJ (x := a) (y := b)
      (x' := Transport.generatorMap ha hb a) (y' := Transport.generatorMap ha hb b) rfl rfl φ
      (φ' := Transport.classMap ha hb a.1 b.1 φ) rfl).trans
      (finsum_mem_congr rfl fun O _ => (hs J hJ a b φ O).symm)
  exact signedFull_eq_of_matches s s' (Transport.generatorMap ha hb)
    (fun a b => Transport.classMap ha hb a.1 b.1) σ.surjective hoff
    (fun a b φ => Transport.isMaslovIndex_classMap_iff ha hb φ 1)
    (fun r _ a b φ n => Transport.isClassMultiplicity_classMap_iff ha hb r φ n) x
    (fun y φ ψ _ _ _ => congrArg₂ (· * ·) (hsum x y φ) (hsum y x ψ))

end FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

end
