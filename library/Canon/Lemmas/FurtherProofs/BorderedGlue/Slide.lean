/-
Handleslides of the β-circles of a bordered diagram off the chart at the puncture.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideConfigExists
import Canon.Lemmas.FloerApplications.Signs.Slide.FrameExists
import Canon.Lemmas.FurtherProofs.BorderedGlue.BetaIsotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.FramePush
import Canon.Lemmas.FurtherProofs.BorderedGlue.SlideSteps
import Canon.Lemmas.FurtherProofs.BorderedGlue.ThinWitness

/-!
# Handleslides of the β-circles

The β-circles of two provincially admissible diagrams with the same chart and α-curves that
differ by an isotopy fixing a neighbourhood of the chart and a handleslide off the chart are
joined by moves of nodes: the circles before the slide are fingered and carried by the isotopy,
the slide follows them and its pants are cleared of the witness, a frame of it is put in general
position against the glued lower circles, and the thin family of that frame is isotopic to the
circles after the slide.  Thin slides need only be invariant in one direction, so the results
pass a property from before the slide to after it.

## Main results

* `FurtherProofs.BorderedGlue.of_ambientSlide`: on one glued surface.
* `FurtherProofs.BorderedGlue.of_betaSlide`: for the β-circles of a diagram.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerAnalysis.Isotopy (AmbientIsotopy CutFamily IsWitness isSmoothCircleIsotopy_mono
  disjoint_of_isotopy exists_homeomorphs_of_isotopy)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FarFloer.Signs (thinFamily IsThinParam thinFamilyAt_spec)

open FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FurtherProofs.BorderedGlue

/-- A handleslide whose pants miss a larger set avoids it. -/
theorem exists_pants_of_isSmoothHandleslide {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [T2Space S] {avoid : Set S} {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}
    (h : IsSmoothHandleslide avoid γ γ') :
    ∃ C : Set S, IsCompact C ∧ Disjoint C avoid ∧
      ∀ avoid', Disjoint C avoid' → IsSmoothHandleslide avoid' γ γ' := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, hav, hothers, hset⟩ := h
  exact ⟨P '' discWithHoles 2,
    (isCompact_discWithHoles 2).image_of_continuousOn (hP.continuousOn.mono hsub), hav,
    fun avoid' h' => ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, h', hothers, hset⟩⟩

variable {k : ℕ} {W : PointedMatchedCircle k}
  {L : AnalyticBorderedDiagram W.reverse} [NeZero L.genus]
  {P : AnalyticBorderedDiagram W → Prop}

section OneSurface

variable {H : AnalyticBorderedDiagram W} {Q₀ Q₁ : Set (GluedSurface L H)}
  {c c₁ : Fin H.genus → Circle → GluedSurface L H}

/-- **A handleslide between nodes on one glued surface.**  When an isotopy of the surface that
fixes an open set about the fixed side carries the circles of one node to circles with a
handleslide off the fixed side to those of the other, an invariant property passes from the
first to the second. -/
theorem of_ambientSlide (hm : IsRangeInvariant L P) (htr : IsTranslateInvariant L P)
    (hfi : IsFingerInvariant L P) (hsl : IsThinSlideInvariant L P) {φ : ℂ → H.Surface}
    (hφ : IsDiscEnd H φ) (hQ₀ : Q₀.Finite) (hQ₁ : Q₁.Finite) (u₀ : IsRightNode L H Q₀ c)
    (u₁ : IsRightNode L H Q₁ c₁)
    (hw₀ : ∀ F G : CutFamily (GluedSurface L H) (Fin (gluedBased L H).d),
      range F.curve = range (range ∘ (gluedBased L H).lower) →
      range G.curve = range (range ∘ upperWith L H c) →
      IsWitness F G (range (gluedBased L H).w) Q₀)
    (hw₁ : ∀ F G : CutFamily (GluedSurface L H) (Fin (gluedBased L H).d),
      range F.curve = range (range ∘ (gluedBased L H).lower) →
      range G.curve = range (range ∘ upperWith L H c₁) →
      IsWitness F G (range (gluedBased L H).w) Q₁)
    {U : Set (GluedSurface L H)} (hU : IsOpen U) (hUfix : fixedSide L H ⊆ U)
    (Ψ : AmbientIsotopy 𝓘(ℝ, ℂ) U)
    (hs : IsSmoothHandleslide (fixedSide L H) (fun j => Ψ.map 1 ∘ c j) c₁) :
    P u₀.diagram → P u₁.diagram := by
  have : CompactSpace (GluedSurface L H) := (gluedBased L H).isOfType.compactSpace
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (GluedSurface L H) :=
    HeegaardFloer.SmoothEmbedding.isManifold_real (GluedSurface L H)
  have hfix := isClosed_fixedSide L H
  obtain ⟨c₀', T, hT, hTU, -, hiso, v₀⟩ := exists_fingered_node hφ u₀.system u₀.crosses hw₀
    (disjoint_union_left.1 u₀.witness.1).2 hU (hUfix hφ.exitPoint_mem) hQ₀ u₀.disjoint_witness
  -- the fingered circles as a node of the first witness
  have w₀ : IsRightNode L H Q₀ c₀' :=
    u₀.move hQ₀ hiso v₀.system.isSmoothEmbedding v₀.system.disjoint v₀.crosses
  have h₀ : P u₀.diagram ↔ P w₀.diagram := iff_of_isotopy hm htr hfi hQ₀ u₀ w₀ hiso
  set Q := T ∪ (Q₀ ∩ fixedSide L H)
  have hQ : Q.Finite := hT.union (hQ₀.inter_of_left _)
  set K := fixedSide L H ∪ Q
  have hK : IsClosed K := hfix.union hQ.isClosed
  have hKU : K ⊆ U := union_subset hUfix (union_subset hTU (inter_subset_right.trans hUfix))
  -- carried by the isotopy and in general position
  have hiso₀ := isSmoothCircleIsotopy_of_ambient (Ψ.restrict hKU) v₀.system.isSmoothEmbedding
    v₀.system.disjoint (disjoint_union_left.2 ⟨v₀.system.notMem, v₀.disjoint_witness⟩)
  obtain ⟨c₂, -, hemb₂, hdis₂, -, hiso₂, hcr₂, -, -, -, -⟩ := MOV.exists_transverse_translate
    (fun j => (v₀.system.isSmoothEmbedding j).diffeomorph_comp (Ψ.map 1))
    (fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective (Ψ.map 1).injective (v₀.system.disjoint hij))
    hK (fun j => ((disjoint_of_isotopy hiso₀).mono_right
      (subset_iUnion (fun j => range (Ψ.map 1 ∘ c₀' j)) j)).symm)
    (b := lowerCircle L H ∘ lowerIndex L H) fun i => ((lowerCircle_spec L H).1 _).contMDiff
  have hx₂ : CrossesLower L H c₂ := fun q j s t hst => by
    rw [← (lowerIndex L H).apply_symm_apply q] at hst ⊢
    exact FarFloer.Signs.im_conj_mul_ne_zero_symm (hcr₂ j ((lowerIndex L H).symm q) t s hst.symm)
  have hi₂ : IsSmoothCircleIsotopy K c₀' c₂ := MOV.isSmoothCircleIsotopy_trans hiso₀ hiso₂
  have v : IsRightNode L H Q c₂ := v₀.move hQ hi₂ hemb₂ hdis₂ hx₂
  have h₁ : P w₀.diagram ↔ P v.diagram := iff_of_isotopy hm htr hfi hQ v₀ v hi₂
  -- the circles before the slide follow, and the slide with them
  have hθ : IsSmoothCircleIsotopy (fixedSide L H) (fun j => Ψ.map 1 ∘ c j) c₂ :=
    MOV.isSmoothCircleIsotopy_trans
      (isSmoothCircleIsotopy_mono (MOV.isSmoothCircleIsotopy_map hiso (Ψ.map 1)) fun x hx =>
        ⟨x, Or.inl hx, Ψ.map_eq_self 1 x (hUfix hx)⟩)
      (isSmoothCircleIsotopy_mono hiso₂ subset_union_left)
  obtain ⟨D, hD, hD', hD0, hDfix, hDc⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy hfix
    isCompact_univ (subset_univ _) hθ
  let Θ : AmbientIsotopy 𝓘(ℝ, ℂ) (fixedSide L H) := ⟨D, hD, hD', hD0, hDfix⟩
  set b : Fin H.genus → Circle → GluedSurface L H := fun j => Θ.map 1 ∘ (Ψ.map 1 ∘ c j)
  have hbr : range (range ∘ b) = range (range ∘ c₂) :=
    Eq.trans (congrArg range (funext fun j => range_comp _ _)) hDc
  have hbemb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j) := fun j =>
    ((u₀.system.isSmoothEmbedding j).diffeomorph_comp (Ψ.map 1)).diffeomorph_comp (Θ.map 1)
  have hbdis : Pairwise fun i j => Disjoint (range (b i)) (range (b j)) := fun i j hij => by
    simp only [b, range_comp]
    exact disjoint_image_of_injective (Θ.map 1).injective
      (disjoint_image_of_injective (Ψ.map 1).injective (u₀.system.disjoint hij))
  have hbset : circleSet b = circleSet c₂ :=
    (sUnion_range _).symm.trans ((congrArg sUnion hbr).trans (sUnion_range _))
  have hbK : Disjoint K (circleSet b) :=
    hbset ▸ disjoint_union_left.2 ⟨v.system.notMem, v.disjoint_witness⟩
  have hs' : IsSmoothHandleslide (fixedSide L H) b fun j => Θ.map 1 ∘ c₁ j := by
    have h := MOV.isSmoothHandleslide_map hs (Θ.map 1)
    rwa [EqOn.image_eq_self fun x hx => Θ.map_eq_self 1 x hx] at h
  obtain ⟨C, hC, hCfix, hCslide⟩ := exists_pants_of_isSmoothHandleslide hs'
  -- the witness is pushed out of the pants, off the circles before the slide
  set V := (circleSet b)ᶜ \ fixedSide L H
  have hV : IsOpen V := (isClosed_iUnion_of_finite fun j =>
    (isCompact_range (hbemb j).contMDiff.continuous).isClosed).isOpen_compl.sdiff hfix
  obtain ⟨A₂, hA₂⟩ := exists_ambientIsotopy_mapsTo (E := ℂ) (O := Cᶜ) hV
    (hQ.subset (sdiff_subset (t := fixedSide L H)))
    (fun x hx => ⟨fun hb' => disjoint_left.1 hbK (Or.inr hx.1) hb', hx.2⟩) fun F hF x hx => by
      have hpre : IsPreconnected (V \ F) := by
        rw [show V = (circleSet c₂)ᶜ \ fixedSide L H by rw [← hbset], sdiff_sdiff]
        exact (v.system.isPreconnected_compl v.crosses hφ hF).2
      rw [hpre.connectedComponentIn hx]
      have hO : IsOpen ((circleSet b)ᶜ ∩ Cᶜ) := (isClosed_iUnion_of_finite fun j =>
        (isCompact_range (hbemb j).contMDiff.continuous).isClosed).isOpen_compl.inter
          hC.isClosed.isOpen_compl
      obtain ⟨y, hy, hyfix⟩ := mem_closure_iff.1 (hφ.exitPoint_mem_closure (L := L)) _ hO
        ⟨disjoint_left.1 hbK (Or.inl hφ.exitPoint_mem),
          fun h => disjoint_left.1 hCfix h hφ.exitPoint_mem⟩
      obtain ⟨z, ⟨hz, hzfix⟩, hzF⟩ := (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) hF).inter_open_nonempty
        _ (hO.inter hfix.isOpen_compl) ⟨y, hy, hyfix⟩
      exact ⟨z, hz.2, ⟨hz.1, hzfix⟩, hzF⟩
  have hA₂fix : ∀ x, x ∈ fixedSide L H ∪ circleSet b → A₂.map 1 x = x := fun x hx =>
    A₂.map_eq_self 1 x fun h => hx.elim h.2 h.1
  have hslide : IsSmoothHandleslide K b fun j => (A₂.map 1).symm ∘ (Θ.map 1 ∘ c₁ j) := by
    have h := MOV.isSmoothHandleslide_map (hCslide
      (fixedSide L H ∪ A₂.map 1 '' (Q \ fixedSide L H)) (disjoint_union_right.2
        ⟨hCfix, disjoint_left.2 fun x hxC hx => hA₂ hx hxC⟩)) (A₂.map 1).symm
    obtain ⟨C', -, hC'd, hC'slide⟩ := exists_pants_of_isSmoothHandleslide h
    have hb' : (fun j => (A₂.map 1).symm ∘ b j) = b := funext fun j => funext fun u =>
      (A₂.map 1).injective (((A₂.map 1).apply_symm_apply _).trans
        (hA₂fix _ (Or.inr (mem_iUnion.2 ⟨j, u, rfl⟩))).symm)
    rw [← hb']
    refine hC'slide K (hC'd.mono_right fun x hx => ?_)
    refine ⟨A₂.map 1 x, ?_, (A₂.map 1).symm_apply_apply x⟩
    by_cases hxf : x ∈ fixedSide L H
    · rw [hA₂fix x (Or.inl hxf)]
      exact Or.inl hxf
    · exact Or.inr (mem_image_of_mem _ ⟨hx.resolve_left hxf, hxf⟩)
  -- the frame in general position against the lower circles
  obtain ⟨B, ρ, hB, hslid, hupper⟩ := FarFloer.Signs.exists_slideFrame hK hbemb hbdis
    (fun j => (hbK.mono_right (subset_iUnion (fun j => range (b j)) j)).symm) hslide
  obtain ⟨A₃, harc, hcor, hcross⟩ := exists_frame_position B hK
    (gluedBased L H).lower_isSmoothEmbedding (gluedBased L H).lower_disjoint
  set B' := B.map A₃
  have hBr : range (range ∘ B.coreCurve) = range (range ∘ c₂) := by
    rw [hB, ← comp_assoc, ρ.surjective.range_comp, hbr]
  have hBd : Pairwise fun i j => Disjoint (range (B.coreCurve i)) (range (B.coreCurve j)) :=
    fun i j hij => by rw [hB]; exact hbdis (ρ.injective.ne hij)
  have hBK : Disjoint K (circleSet B.coreCurve) := disjoint_iUnion_right.2 fun l => by
    rw [hB]
    exact hbK.mono_right (subset_iUnion (fun j => range (b j)) (ρ l))
  have hiB : IsSmoothCircleIsotopy K c₂ B'.coreCurve :=
    MOV.isSmoothCircleIsotopy_trans
      (HS.isSmoothCircleIsotopy_of_range_eq v.system.isSmoothEmbedding
        (fun j => ((disjoint_union_left.2 ⟨v.system.notMem, v.disjoint_witness⟩).mono_right
          (subset_iUnion (fun j => range (c₂ j)) j)).symm) v.system.disjoint hBr)
      (isSmoothCircleIsotopy_of_ambient A₃ B.isSmoothEmbedding_coreCurve hBd hBK)
  have hxB : CrossesLower L H B'.coreCurve := fun q j s t hst => by
    rw [← (lowerIndex L H).apply_symm_apply q] at hst ⊢
    exact hcross ((lowerIndex L H).symm q) j s t hst
  have v' : IsRightNode L H Q B'.coreCurve := v.move hQ hiB B'.isSmoothEmbedding_coreCurve
    (fun i j hij => by
      show Disjoint (range (A₃.map 1 ∘ B.coreCurve i)) (range (A₃.map 1 ∘ B.coreCurve j))
      simp only [range_comp]
      exact disjoint_image_of_injective (A₃.map 1).injective (hBd hij)) hxB
  have h₂ : P v.diagram ↔ P v'.diagram := iff_of_isotopy hm htr hfi hQ v v' hiB
  -- the thin families are isotopic to the circles after the slide
  have hA₂fix' : fixedSide L H ⊆ ((circleSet b)ᶜ \ fixedSide L H)ᶜ := fun x hx h => h.2 hx
  obtain ⟨A₁, hA₁⟩ := Θ.exists_trans subset_rfl (A₂.inv.restrict hA₂fix')
  obtain ⟨A, hA⟩ := A₁.exists_trans subset_rfl (A₃.restrict subset_union_left)
  have hupperA : ∀ j, A.map 1 ∘ c₁ j = A₃.map 1 ∘ ((A₂.map 1).symm ∘ (Θ.map 1 ∘ c₁ j)) :=
    fun j => funext fun u => ((hA _).1.trans (congrArg (A₃.map 1) (hA₁ _).1))
  have hiA : IsSmoothCircleIsotopy (fixedSide L H) c₁ fun j => A.map 1 ∘ c₁ j :=
    isSmoothCircleIsotopy_of_ambient A u₁.system.isSmoothEmbedding u₁.system.disjoint
      u₁.system.notMem
  have hthin : ∀ ν η, IsThinParam B' ν η →
      IsSmoothCircleIsotopy (fixedSide L H) c₁ (thinFamily B' ν η) := fun ν η hP =>
    MOV.isSmoothCircleIsotopy_trans hiA (isSmoothCircleIsotopy_mono
      (FarFloer.Signs.isSmoothCircleIsotopy_thinFamily hP
        (upper := fun j => A.map 1 ∘ c₁ j)
        (by
          simp only [hupperA]
          show range (A₃.map 1 ∘ ((A₂.map 1).symm ∘ (Θ.map 1 ∘ c₁ B.slid))) =
            (A₃.map 1 ∘ B.chart) '' HS.roundCircle B.shape.outLeft B.shape.outRight
          rw [range_comp, hslid, image_comp])
        fun l hl => by
          simp only [hupperA]
          show range (A₃.map 1 ∘ _) = range (A₃.map 1 ∘ fun θ => B.shell l (θ, 0))
          rw [range_comp, hupper l hl, ← range_comp])
      subset_union_left)
  have hsys : ∀ ν η, IsThinParam B' ν η → IsRightSystem L H (thinFamily B' ν η) := fun ν η hP =>
    u₁.system.move (hthin ν η hP)
      (fun k => ((thinFamilyAt_spec hP (right_mem_Icc.2 zero_le_one)).1 k).1)
      (thinFamilyAt_spec hP (right_mem_Icc.2 zero_le_one)).2
  obtain ⟨ν, η, hP, h, hPh⟩ := hsl H Q K B' hQ subset_rfl v' harc hcor fun ν η hP => by
    refine ⟨hsys ν η hP, isCircleWitness_thinFamily subset_rfl v' hP ?_⟩
    obtain ⟨e, -, -, -, hr⟩ := exists_homeomorphs_of_isotopy hfix (hthin ν η hP)
    have hset : circleSet (thinFamily B' ν η) = e 1 ⁻¹' circleSet c₁ := by
      rw [circleSet, circleSet, preimage_iUnion, ← sUnion_range, ← sUnion_range]
      exact congrArg sUnion hr.symm
    rw [hset, ← preimage_compl, Homeomorph.isPreconnected_preimage]
    exact (u₁.system.isPreconnected_compl u₁.crosses hφ finite_empty).1
  -- back to the circles after the slide
  obtain ⟨D', hD₁, hD₁', hD₁0, hD₁fix, hD₁c⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy hfix
    isCompact_univ (subset_univ _) (hthin ν η hP)
  obtain ⟨Lc, hLc, hLd, A', hA'⟩ := AmbientIsotopy.exists_clear
    (⟨D', hD₁, hD₁', hD₁0, hD₁fix⟩ : AmbientIsotopy 𝓘(ℝ, ℂ) (fixedSide L H)) hfix
    u₁.system.isSmoothEmbedding u₁.system.disjoint
    fun j => (u₁.system.notMem.mono_right (subset_iUnion (fun j => range (c₁ j)) j)).symm
  have h₃ : P u₁.diagram ↔ P h.diagram := iff_of_ambientIsotopy hm htr hfi hφ hQ₁ hQ u₁ h hw₁
    hLc.isClosed.isOpen_compl (fun x hx hxL => disjoint_left.1 hLd hxL hx) A'
    (Eq.trans (congrArg range (funext fun j => by
      show range (A'.map 1 ∘ c₁ j) = D' 1 '' range (c₁ j)
      rw [← range_comp]
      exact congrArg range (funext fun u => hA' j u))) hD₁c)
  exact fun hP₀ => h₃.2 (hPh (((h₀.trans h₁).trans h₂).1 hP₀))

end OneSurface

/-- **Handleslides of the β-circles.**  When an isotopy of the surface that fixes an open set
about the closure of the chart carries other β-circles to circles with a handleslide off the chart
to those of a diagram and both diagrams are provincially admissible, an invariant property passes
from the first to the second. -/
theorem of_betaSlide (hL : L.IsAdmissible) (hm : IsRangeInvariant L P)
    (htr : IsTranslateInvariant L P) (hfi : IsFingerInvariant L P) (hsl : IsThinSlideInvariant L P)
    {H : AnalyticBorderedDiagram W} {φ : ℂ → H.Surface} (hφ : IsDiscEnd H φ) (B : BetaCurves H 1)
    (hx : (AlphaCurves.self H).Crosses B)
    (hB : (curvesDiagram (AlphaCurves.self H) B hx).IsProvinciallyAdmissible)
    (hH : H.IsProvinciallyAdmissible)
    (hB₀ : ∀ j, Disjoint (range (B.beta j)) (closure H.endChart.source))
    (hH₀ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source)) {V : Set H.Surface}
    (hV : IsOpen V) (hcl : closure H.endChart.source ⊆ V) (A : AmbientIsotopy 𝓘(ℝ, ℂ) V)
    (hA : IsSmoothHandleslide (closure H.endChart.source) (fun j => A.map 1 ∘ B.beta j) H.beta) :
    P (curvesDiagram (AlphaCurves.self H) B hx) → P H := by
  set D₀ := curvesDiagram (AlphaCurves.self H) B hx
  obtain ⟨Q₀, u₀, hQ₀, hu₀, hw₀⟩ := exists_node_self hL D₀ hB hB₀
  obtain ⟨Q₁, u₁, hQ₁, hu₁, hw₁⟩ := exists_node_self hL H hH hH₀
  -- the isotopy and the slide on the glued surface
  have : CompactSpace H.Surface := H.compactSpace
  have hKc : IsCompact Vᶜ := hV.isClosed_compl.isCompact
  have hKout : ∀ y ∈ Vᶜ, y ∉ closure H.endChart.source := fun y hy h => hy (hcl h)
  obtain ⟨hr, hr'⟩ := mdifferentiableOn_right L H
  have hsm := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
    (right L H).open_source hr
  have hsm' := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
    (right L H).open_target hr'
  obtain ⟨Ψ, hΨ⟩ := exists_ambientIsotopy_image (right L H) hsm hsm' hKc
    (fun y hy => mem_source_of_notMem_closure L H (hKout y hy))
    (A.restrict fun x hx => not_not.1 hx)
  have hUo : IsOpen (right L H '' Vᶜ)ᶜ := (hKc.image_of_continuousOn
    ((right L H).continuousOn.mono fun y hy =>
      mem_source_of_notMem_closure L H (hKout y hy))).isClosed.isOpen_compl
  have hUfix : fixedSide L H ⊆ (right L H '' Vᶜ)ᶜ := fun p hp ⟨y, hy, hyp⟩ =>
    hp ⟨y, hKout y hy, hyp⟩
  obtain ⟨σ, i, j, hij, hl, U, R, hU, hsub, hinj, hR, hd, hav, hothers, hset⟩ := hA
  have hcarry : ∀ l, right L H '' range (A.map 1 ∘ B.beta l) =
      range (Ψ.map 1 ∘ (right L H ∘ B.beta l)) := fun l => by
    rw [← range_comp]
    exact congrArg range (funext fun u => ((hΨ 1 _ (mem_source_of_notMem_closure L H
      (disjoint_left.1 (hB₀ l) (mem_range_self u)))).2).symm)
  have hsrc : ∀ z ∈ discWithHoles 2, R z ∈ (right L H).source := fun z hz =>
    mem_source_of_notMem_closure L H (disjoint_left.1 hav (mem_image_of_mem R hz))
  have hs : IsSmoothHandleslide (fixedSide L H)
      (fun l => Ψ.map 1 ∘ (right L H ∘ B.beta l)) fun l => right L H ∘ H.beta l := by
    refine ⟨σ, i, j, hij, fun l hlj => ?_, U ∩ R ⁻¹' (right L H).source, right L H ∘ R,
      hR.continuousOn.isOpen_inter_preimage hU (right L H).open_source,
      fun z hz => ⟨hsub hz, hsrc z hz⟩, fun x hx y hy e => hinj hx.1 hy.1
        ((right L H).injOn hx.2 hy.2 e), hsm.comp (hR.mono inter_subset_left) fun z hz => hz.2,
      fun z hz => ?_, ?_, fun l h1 h2 => ?_, ?_⟩
    · rw [← hcarry, range_comp, hl l hlj]
    · rw [mfderiv_comp z
        ((hsm.contMDiffAt ((right L H).open_source.mem_nhds hz.2)).mdifferentiableAt (by simp))
        ((hR.contMDiffAt (hU.mem_nhds hz.1)).mdifferentiableAt (by simp)),
        ContinuousLinearMap.coe_comp]
      exact Injective.comp (OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
        (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
        ⟨hsm.mdifferentiableOn (by simp), hsm'.mdifferentiableOn (by simp)⟩ hz.2) (hd z hz.1)
    · refine disjoint_left.2 fun p ⟨z, hz, e⟩ hp => hp ?_
      exact ⟨R z, disjoint_left.1 hav (mem_image_of_mem R hz), e⟩
    · rw [← hcarry, image_comp, disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨u, rfl⟩ := hy
      have hyc : A.map 1 (B.beta l u) ∈ (right L H).source := (hΨ 1 _
        (mem_source_of_notMem_closure L H (disjoint_left.1 (hB₀ l) (mem_range_self u)))).1
      exact disjoint_left.1 (hothers l h1 h2) (mem_image_of_mem R hz)
        ((right L H).injOn hyc (hsrc z hz) e ▸ mem_range_self u)
    · simp only [← hcarry, image_comp, range_comp (right L H)]
      have h := congrArg (fun S => image (right L H) '' S) hset
      simpa only [image_insert_eq, image_singleton] using h
  -- the first node on the glued surface of `H`, which is that of `D₀`
  have u₀' : IsRightNode L H Q₀ fun j => right L H ∘ B.beta j :=
    ⟨⟨u₀.system.isSmoothEmbedding, u₀.system.disjoint, u₀.system.notMem, u₀.system.connected⟩,
      u₀.crosses, u₀.witness⟩
  have hd₀ : u₀'.diagram = D₀ := hu₀
  rw [← hu₁, ← hd₀]
  exact of_ambientSlide hm htr hfi hsl hφ hQ₀ hQ₁ u₀' u₁ hw₀ hw₁ hUo hUfix Ψ hs

end FurtherProofs.BorderedGlue

end
