/-
The degeneration parity does not change under diffeomorphisms of the surface.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Transport
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Parity.Deformation

/-!
# The parity and diffeomorphisms

The parity sees neither the basepoint nor the parametrisations and numberings of the circles.
A biholomorphism of surfaces carries data, regular paths and the counts, and an orientation
preserving diffeomorphism is the end of a deformation of the complex structure.  So diagrams with
one basepoint whose circles correspond under such a map have one parity at corresponding
generators.

## Main results

* `FloerAnalysis.Degeneration.parity_eq_of_atPoint`: the basepoint does not matter.
* `FloerAnalysis.Degeneration.parity_eq_of_biholomorph`: biholomorphisms.
* `FloerAnalysis.Degeneration.parity_eq_of_diffeomorph`: orientation preserving diffeomorphisms.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Degeneration

open _root_.FloerAnalysis _root_.FloerAnalysis.Degeneration
open FurtherProofs.RationalSurgery

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The parity does not see the basepoint.** -/
theorem parity_eq_of_atPoint {D : PointedDiagram} (hk : D.k = 1) (A : AnalyticData D)
    {q : D.Surface} {hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)}
    (A' : AnalyticData (D.atPoint hk hq))
    {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J) (hJ' : A'.IsPath J')
    (hr' : (D.atPoint hk hq).IsMinusRegular 3 J') (x : D.Generator) :
    parity D.lower D.upper J x = parity D.lower D.upper J' x := by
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
  exact (parity_eq_of_two_data hk A B hJ hr hL.1 hL.2 x).trans
    (parity_eq_of_two_data (D := D.atPoint hk hq) hk B₂ A' hL.1 hL.2 hJ' hr' x)

/-- **Biholomorphisms keep the parity.** -/
theorem parity_eq_of_biholomorph {D D' : PointedDiagram} (hk : D.k = 1) (hk' : D'.k = 1)
    (σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hl : range (fun i => range (σ ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (σ ∘ D.upper i)) = range (range ∘ D'.upper))
    (A : AnalyticData D) {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J) (A' : AnalyticData D')
    {J' : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ) (SymmetricProductSpace D'.Surface D'.d)}
    (hJ' : A'.IsPath J') (hr' : D'.IsMinusRegular 3 J') (hd : D'.d = D.d)
    (x : D.Generator) (x' : D'.Generator)
    (hx : ∀ p : Fin D.d → D.Surface, SymmetricProductSpace.mk p = x.1 →
      SymmetricProductSpace.mk (σ ∘ p ∘ Fin.cast hd) = x'.1) :
    parity D'.lower D'.upper J' x' = parity D.lower D.upper J x := by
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
  set K := pullbackPath (realDiffeomorph (Transport.symMap (d := D.d) σ)).symm J
  have hKr : D''.IsMinusRegular 3 K := fun a b φ u hu hnc =>
    Transport.isRegularDisc_image ha hb hr hu hnc
  rw [parity_eq_of_atPoint hk' A' A'' hJ' hr' (hpath J hJ) hKr x']
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
  obtain rfl : x' = Transport.generatorMap ha hb x := Subtype.ext (by
    refine (hx p hp).symm.trans ?_
    show _ = Transport.symMap σ x.1
    rw [← hp, Transport.symMap_mk]
    rfl)
  have hp3 : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨G, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  obtain ⟨G', ⟨hmfin', -, -, -, -, -, -⟩, -⟩ := A''.exists_isNearlySymmetric
  obtain ⟨l', v, -, hv⟩ := hmfin'.fin_param
  have hS := A.squareInputs hp3 ENNReal.ofNat_ne_top hJ hr hk hw
  have hS' := A''.squareInputs hp3 ENNReal.ofNat_ne_top (hpath J hJ) hKr hk' hv
  have hmatch := Transport.matchesDisks_classMap ha hb
    (intertwines_pullbackPath (realDiffeomorph (Transport.symMap (d := D.d) σ)).symm J).symm
  exact parity_eq_of_matches (Transport.generatorMap ha hb)
    (fun a b => Transport.classMap ha hb a.1 b.1) σ.surjective hoff
    (fun a b φ => Transport.isMaslovIndex_classMap_iff ha hb φ 1)
    (fun r _ a b φ n => Transport.isClassMultiplicity_classMap_iff ha hb r φ n)
    (fun _ _ _ => hS.finite_orbits) (fun _ _ _ => hS'.finite_orbits)
    (fun a b φ ψ _ _ _ => congrArg₂ (· * ·) (hmatch a b φ).2 (hmatch b a ψ).2) x

/-- **Orientation preserving diffeomorphisms keep the parity.** -/
theorem parity_eq_of_diffeomorph {D D' : PointedDiagram} (hk : D.k = 1) (hk' : D'.k = 1)
    (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (hh : IsOrientationPreservingOn h univ)
    (hl : range (fun i => range (h ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (h ∘ D.upper i)) = range (range ∘ D'.upper))
    (A : AnalyticData D) {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J) (A' : AnalyticData D')
    {J' : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ) (SymmetricProductSpace D'.Surface D'.d)}
    (hJ' : A'.IsPath J') (hr' : D'.IsMinusRegular 3 J') (hd : D'.d = D.d)
    (x : D.Generator) (x' : D'.Generator)
    (hx : ∀ p : Fin D.d → D.Surface, SymmetricProductSpace.mk p = x.1 →
      SymmetricProductSpace.mk (h ∘ p ∘ Fin.cast hd) = x'.1) :
    parity D'.lower D'.upper J' x' = parity D.lower D.upper J x := by
  classical
  have hm : (0 : ℕ) < D.k := by omega
  have hU : curveUnion (range ∘ D'.lower) = h '' curveUnion (range ∘ D.lower) ∧
      curveUnion (range ∘ D'.upper) = h '' curveUnion (range ∘ D.upper) :=
    ⟨Transport.circleSet_eq_image hl, Transport.circleSet_eq_image hu⟩
  have hq : h (D.w ⟨0, hm⟩) ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper) := by
    rw [offCurves, hU.1, hU.2, ← image_union, mem_compl_iff,
      (show Injective (⇑h) from h.injective).mem_set_image]
    exact D.w_notMem _
  set E := D'.atPoint hk' hq
  have he : D.IsPointedDiffeomorphism E h := by
    refine ⟨hh, hl, hu, ?_⟩
    have h0 : ∀ m : Fin D.k, m = ⟨0, hm⟩ := fun m => Fin.ext (by omega)
    ext z
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨⟨0, by show 0 < D'.k; omega⟩, by rw [h0 m]⟩
    · rintro ⟨_, rfl⟩
      exact mem_image_of_mem h (mem_range_self _)
  obtain ⟨B⟩ := Diag.nonempty_analyticData E
  obtain ⟨L, hL, -⟩ := B.toNearlySymmetricData.exists_of_holdsForGenericPath
    (E.holdsForGenericPath_isMinusRegular hk' B) (E.holdsForGenericPath_isMinusRegular hk' B)
  rw [parity_eq_of_atPoint hk' A' B hJ' hr' hL.1 hL.2 x']
  set F := Beltrami.Deformation.ofDiffeomorph h hh with hF
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, -⟩ := F.exists_biholomorph_diagramAt_zero
    (show F.weight 0 = 0 from Real.smoothTransition.zero)
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, -⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one
    (D₁ := E) h he
    (show (Beltrami.Deformation.ofDiffeomorph h he.1).weight 1 = 1 from Real.smoothTransition.one)
  have hgood : ∀ s, ∃ M, (F.dataAt A s).IsPath M ∧ (F.diagramAt s).IsMinusRegular 3 M := fun s =>
    let g := (F.diagramAt s).holdsForGenericPath_isMinusRegular hk (F.dataAt A s)
    let ⟨M, hM, _⟩ := (F.dataAt A s).toNearlySymmetricData.exists_of_holdsForGenericPath g g
    ⟨M, hM⟩
  obtain ⟨M₀, hM₀, hM₀r⟩ := hgood 0
  obtain ⟨M₁, hM₁, hM₁r⟩ := hgood 1
  have hbase : ∀ (s : ℝ) (p : Fin D.d → (F.diagramAt s).Surface),
      SymmetricProductSpace.mk p = (F.generatorAt s x).1 →
      SymmetricProductSpace.mk (fun k => F.toBase s (p k)) = x.1 := fun s p hp => by
    refine (SymmetricProductSpace.map_mk (F.toBase s) p).symm.trans ?_
    rw [hp]
    show SymmetricProductSpace.map (F.toBase s) (SymmetricProductSpace.map (F.toBase s).symm x.1) =
      _
    rw [SymmetricProductSpace.map_map]
    exact SymmetricProductSpace.map_id' x.1
  have h₀ := parity_eq_of_biholomorph (D := F.diagramAt 0) (D' := D) hk hk σ₀ hl₀ hu₀ _ hM₀ hM₀r A
    hJ hr rfl (F.generatorAt 0 x) x fun p hp => by
      rw [show (⇑σ₀ ∘ p ∘ Fin.cast rfl : Fin D.d → D.Surface) = fun k => F.toBase 0 (p k) from
        funext fun k => hσ₀ (p k)]
      exact hbase 0 p hp
  have h₁ := parity_eq_of_biholomorph (D := F.diagramAt 1) (D' := E) hk hk' σ₁ hl₁ hu₁ _ hM₁ hM₁r B
    hL.1 hL.2 hd (F.generatorAt 1 x) x' fun p hp => by
      rw [show (⇑σ₁ ∘ p ∘ Fin.cast hd : Fin D'.d → D'.Surface) =
        h ∘ (fun k => F.toBase 1 (p k)) ∘ Fin.cast hd from funext fun k => hσ₁ _]
      exact hx _ (hbase 1 p hp)
  exact h₁.trans ((F.parity_eq_at A hk _ _ hM₁ hM₁r hM₀ hM₀r x).trans h₀.symm)

end FurtherProofs.RationalSurgery.FloerAnalysis.Degeneration

end
