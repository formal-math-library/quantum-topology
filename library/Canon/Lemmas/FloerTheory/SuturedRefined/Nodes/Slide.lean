/-
Handleslides off the cap from isotopies and thin slides.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinSlide
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.Reduction

/-!
# Handleslides of inner pairs

A slide off the cap `X` has a frame that avoids a neighbourhood of the cap.  Fingers of the lower
circles into this neighbourhood, squeezed off the arc of the slide, have tips that are a witness
against every family that avoids it and never enter the cap.  So a relation that holds for small
translates, fingers and one thin slide in this situation holds across every slide off the cap.

## Main definitions

* `FarFloer.Sutured.Nodes.IsInnerThinSlideInvariant`: one thin family is related.

## Main results

* `FarFloer.Sutured.Nodes.exists_inner_off_arc`: the lower circles.
* `FarFloer.Sutured.Nodes.IsInnerMoveRelation.of_upperSlide`, `of_lowerSlide`: the slides.
-/

noncomputable section

open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsCircleWitness disjoint_of_isotopy isSmoothCircleIsotopy_mono
  exists_cutFamily_of_circles)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily circleSet_eq_of_range)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam thinCorners)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.Nodes

variable {D : BasedDiagram} {X K : Set D.Surface}

/-- `R` holds from some thin family to the circles before a slide, when the frame avoids the set
`K` around the cap `X`, the other family misses the arc and the corners of the thin slide and a
finite set in `K` is its witness against every family that misses `K`. -/
def IsInnerThinSlideInvariant (X : Set D.Surface) (R : CirclePair D → CirclePair D → Prop) :
    Prop :=
  ∀ (K : Set D.Surface) (B : SlideFrame D.Surface D.d K) (a : Fin D.d → Circle → D.Surface)
    (T : Set D.Surface), X ⊆ K → IsInnerPair D X (a, B.coreCurve) → T.Finite → T ⊆ K →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
    Disjoint (thinCorners B) (circleSet a) →
    (∀ ν η, IsThinParam B ν η → IsDiagramFamily D (thinFamily B ν η)) →
    (∀ c, IsDiagramFamily D c → Disjoint K (circleSet c) →
      IsCircleWitness (range D.w) T a c) →
    ∃ (ν η : ℝ) (_ : IsThinParam B ν η), IsInnerPair D X (a, thinFamily B ν η) ∧
      R (a, thinFamily B ν η) (a, B.coreCurve)

/-- **The lower circles off the arc with a witness in `K`, inside the surface.**  They are
isotopic off `X` to circles that cross the cores and miss the arc and the corners of the thin
slide, and that have finitely many points of `K` as a witness against every family that misses
`K`. -/
theorem exists_inner_off_arc (hX : IsClosed X) (hXp : IsPreconnected X) (hwX : range D.w ⊆ X)
    (hw : (range D.w).Nonempty) (B : SlideFrame D.Surface D.d K) {U : Set D.Surface}
    (hU : IsOpen U) (hXU : X ⊆ U) (hUK : U ⊆ K) {a₀ : Fin D.d → Circle → D.Surface}
    (ha₀ : IsDiagramFamily D a₀) (hXa₀ : Disjoint X (circleSet a₀))
    (hcore : IsDiagramFamily D B.coreCurve) :
    ∃ (a : Fin D.d → Circle → D.Surface) (T : Set D.Surface), IsDiagramFamily D a ∧
      IsSmoothCircleIsotopy X a₀ a ∧ CurveFamily.Crosses a B.coreCurve ∧
      Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) ∧
      Disjoint (thinCorners B) (circleSet a) ∧ T.Finite ∧ T ⊆ K ∧
      ∀ c, IsDiagramFamily D c → Disjoint K (circleSet c) →
        IsCircleWitness (range D.w) T a c := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  obtain ⟨a₁, T, hT, hTU, -, hTa, hiso₁, hemb₁, hdis₁, hwit⟩ :=
    exists_fingers_isCircleWitness_off_connected hX hXp hwX hw finite_empty (empty_disjoint X)
      ha₀.isSmoothEmbedding ha₀.disjoint (by rwa [union_empty]) ha₀.exists_mem hU hXU
  rw [union_empty] at hiso₁
  set Z : Set D.Surface := X ∪ T
  have hZ : IsClosed Z := hX.union hT.isClosed
  have hZK : Z ⊆ K := union_subset (hXU.trans hUK) (hTU.trans hUK)
  have ha₁Z : Disjoint Z (circleSet a₁) :=
    disjoint_union_left.2 ⟨disjoint_of_isotopy hiso₁, hTa⟩
  -- off the arc
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles hemb₁ hdis₁
  have hFu : F.union = circleSet a₁ := iUnion_congr hF
  obtain ⟨V, W, Φ, -, hsegV, hVW, hVc, hWN, hdisV⟩ :=
    FarFloer.Signs.exists_ambientIsotopy_off_segment B.isDisc B.isOpen_window
      (FarFloer.Signs.segment_subset_window B) B.window_subset (hFu ▸ F.isClosed_union)
      (hFu ▸ F.dense_compl_union)
  have hfix : Z ⊆ (B.chart '' W)ᶜ := fun x hx hxW =>
    disjoint_left.1 B.disjoint_avoid (image_mono hWN hxW) (hZK hx)
  set a₂ : Fin D.d → Circle → D.Surface := fun i u => Φ.map 1 (a₁ i u) with ha₂
  have hdis₂ : ∀ t : ℝ, Pairwise fun i j => Disjoint (range fun u => Φ.map t (a₁ i u))
      (range fun u => Φ.map t (a₁ j u)) := fun t i j hij => by
    simp only [range_comp' (Φ.map t)]
    exact disjoint_image_of_injective (Φ.map t).injective (hdis₁ hij)
  have hiso₂ : IsSmoothCircleIsotopy Z a₁ a₂ := by
    refine ⟨fun i p => Φ.map p.1 (a₁ i p.2), fun i => Φ.contMDiff_map.comp
      (contMDiff_fst.prodMk ((hemb₁ i).contMDiff.comp contMDiff_snd)),
      congrArg range (funext fun i => by simp [Φ.map_zero, Function.comp_apply]), rfl,
      fun t _ => ⟨fun i => ⟨(hemb₁ i).diffeomorph_comp (Φ.map t), disjoint_left.2 ?_⟩,
        hdis₂ t⟩⟩
    rintro _ ⟨u, rfl⟩ hP
    have := (Φ.map t).injective (Φ.map_eq_self t _ (hfix hP))
    exact disjoint_left.1 ha₁Z (this ▸ hP) (mem_iUnion.2 ⟨i, u, rfl⟩)
  -- general position off the arc
  set Z' := Z ∪ B.chart '' closure V
  have hVwin : closure V ⊆ B.window := hVW.trans hWN
  have hZ'c : IsClosed Z' := hZ.union (hVc.image_of_continuousOn
    (B.isDisc.contMDiffOn.continuousOn.mono (hVwin.trans B.window_subset))).isClosed
  have himg : circleSet a₂ = Φ.map 1 '' circleSet a₁ := by
    simp only [circleSet, image_iUnion, ha₂, range_comp' (Φ.map 1)]
  have ha₂Z : ∀ i, Disjoint (range (a₂ i)) Z' := fun i => by
    refine ((disjoint_union_left.2 ⟨disjoint_of_isotopy hiso₂, ?_⟩).mono_right
      (subset_iUnion (fun i => range (a₂ i)) i)).symm
    rw [himg]
    exact hdisV
  -- the corners are read as constant curves
  have : Finite (thinCorners B) := FarFloer.Signs.finite_thinCorners.to_subtype
  obtain ⟨a, -, hemb, hdis, -, hiso₃, hcr, -, -, -, -⟩ := MOV.exists_transverse_translate
    (fun i => (hemb₁ i).diffeomorph_comp (Φ.map 1)) (hdis₂ 1) hZ'c ha₂Z
    (b := Sum.elim B.coreCurve fun p : thinCorners B => fun _ => p.1) fun j => by
      rcases j with j | p
      exacts [(hcore.isSmoothEmbedding j).contMDiff, contMDiff_const]
  have hiso₂₃ : IsSmoothCircleIsotopy Z a₁ a :=
    MOV.isSmoothCircleIsotopy_trans hiso₂ (isSmoothCircleIsotopy_mono hiso₃ subset_union_left)
  have hiso : IsSmoothCircleIsotopy X a₀ a :=
    MOV.isSmoothCircleIsotopy_trans hiso₁ (isSmoothCircleIsotopy_mono hiso₂₃ subset_union_left)
  refine ⟨a, T, ha₀.move hX hwX hiso hemb hdis, hiso, fun i j => hcr i (.inl j),
    (disjoint_of_isotopy hiso₃).mono_left
      ((image_mono (hsegV.trans subset_closure)).trans subset_union_right),
    disjoint_left.2 fun p hp hpa => ?_, hT, hTU.trans hUK, fun c hc hcK => ?_⟩
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 hpa
    exact hcr i (.inr ⟨p, hp⟩) u 1 hu (by simp [HeegaardFloer.velocity, deriv_const])
  exact ((hwit c hc.isSmoothEmbedding hc.disjoint (hcK.mono_left hUK) hc.exists_mem).symm.move
    hZ (union_subset_union_left T hwX) hiso₂₃).symm

/-- **A slide of an upper circle off the cap keeps a relation** that holds for small translates
and fingers of either family and for one thin slide. -/
theorem IsInnerMoveRelation.of_upperSlide {R : CirclePair D → CirclePair D → Prop}
    (hR : IsInnerMoveRelation X R) (htr : IsInnerTranslateInvariant X R)
    (hfi : IsInnerFingerInvariant X R) (htr' : IsInnerTranslateInvariant X (swapRel R))
    (hfi' : IsInnerFingerInvariant X (swapRel R)) (hthin : IsInnerThinSlideInvariant X R)
    (hX : IsClosed X) (hXp : IsPreconnected X) (hwX : range D.w ⊆ X)
    (hw : (range D.w).Nonempty) {p q : CirclePair D} (hp : IsInnerPair D X p)
    (hq : IsInnerPair D X q) (hl : range (range ∘ p.1) = range (range ∘ q.1))
    (hu : IsSmoothHandleslide X p.2 q.2) : R p q := by
  obtain ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hinj, hP, hd, hPX, hPb, hABC⟩ := hu
  -- a closed neighbourhood of the cap off the slide
  set S : Set D.Surface := P '' discWithHoles 2 ∪ circleSet p.2 ∪ circleSet q.2
  have hSc : IsClosed S := by
    refine (IsClosed.union ?_ ?_).union ?_
    · exact ((Manifold3.isCompact_discWithHoles 2).image_of_continuousOn
        (hP.continuousOn.mono hsub)).isClosed
    · exact isClosed_iUnion_of_finite fun k =>
        (isCompact_range (hp.upper.isSmoothEmbedding k).contMDiff.continuous).isClosed
    · exact isClosed_iUnion_of_finite fun k =>
        (isCompact_range (hq.upper.isSmoothEmbedding k).contMDiff.continuous).isClosed
  have hXS : X ⊆ Sᶜ := by
    rintro x hx ((h | h) | h)
    exacts [disjoint_left.1 hPX h hx, disjoint_left.1 hp.disjoint hx (Or.inr h),
      disjoint_left.1 hq.disjoint hx (Or.inr h)]
  obtain ⟨O, hO, hXO, hOS⟩ := normal_exists_closure_subset hX hSc.isOpen_compl hXS
  set K := closure O
  have hXK : X ⊆ K := hXO.trans subset_closure
  have hbK : ∀ k, Disjoint (range (p.2 k)) K := fun k => disjoint_left.2 fun x hx hxK =>
    hOS hxK (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hx⟩)))
  have hs' : IsSmoothHandleslide K p.2 q.2 :=
    ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hinj, hP, hd,
      disjoint_left.2 fun x hx hxK => hOS hxK (Or.inl (Or.inl hx)), hPb, hABC⟩
  obtain ⟨B, π, hB, hslid, hupper⟩ := FarFloer.Signs.exists_slideFrame isClosed_closure
    hp.upper.isSmoothEmbedding hp.upper.disjoint hbK hs'
  have hrange : range (range ∘ B.coreCurve) = range (range ∘ p.2) := by
    rw [hB, ← comp_assoc, π.surjective.range_comp]
  have hset : circleSet B.coreCurve = circleSet p.2 := circleSet_eq_of_range hrange
  have hcore : IsDiagramFamily D B.coreCurve :=
    ⟨fun k => by rw [hB]; exact hp.upper.isSmoothEmbedding _,
      fun k l h => by rw [hB]; exact hp.upper.disjoint (π.injective.ne h),
      fun k => by rw [hset]; exact hp.upper.w_notMem k,
      by rw [hset]; exact hp.upper.component⟩
  have hpK : Disjoint K (circleSet p.2) := disjoint_iUnion_right.2 fun k => (hbK k).symm
  -- the thin families
  have hthinIso : ∀ {ν η}, IsThinParam B ν η →
      IsSmoothCircleIsotopy X q.2 (thinFamily B ν η) := fun H =>
    isSmoothCircleIsotopy_mono (FarFloer.Signs.isSmoothCircleIsotopy_thinFamily H hslid hupper) hXK
  have hthinFam : ∀ ν η, IsThinParam B ν η → IsDiagramFamily D (thinFamily B ν η) := fun ν η H =>
    hq.upper.move hX hwX (hthinIso H)
      (fun k => ((FarFloer.Signs.thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)).1 k).1)
      (FarFloer.Signs.thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)).2
  obtain ⟨a, T, ha, hia, hx, harc, hcorners, hT, hTK, hwit⟩ :=
    exists_inner_off_arc hX hXp hwX hw B hO hXO subset_closure hp.lower
      (disjoint_union_right.1 hp.disjoint).1 hcore
  have hXa : Disjoint X (circleSet a) := disjoint_of_isotopy hia
  have hac : IsInnerPair D X (a, B.coreCurve) :=
    .of_witness ha hcore hx hXa (hset ▸ (disjoint_union_right.1 hp.disjoint).2)
      (hwit _ hcore (hset ▸ hpK))
  obtain ⟨ν, η, H, hat, hrel⟩ := hthin K B a T hXK hac hT hTK harc hcorners hthinFam hwit
  have hab : IsInnerPair D X (a, p.2) := by
    refine .of_witness ha hp.upper (fun k l s t h => ?_) hXa
      (disjoint_union_right.1 hp.disjoint).2 (hwit _ hp.upper hpK)
    simpa [hB] using hx k (π.symm l) s t (by simpa [hB] using h)
  have hstill : IsSmoothCircleIsotopy X p.2 p.2 :=
    ⟨fun k v => p.2 k v.2,
      fun k => (hp.upper.isSmoothEmbedding k).contMDiff.comp contMDiff_snd, rfl, rfl,
      fun _ _ => ⟨fun k => ⟨hp.upper.isSmoothEmbedding k,
        ((disjoint_union_right.1 hp.disjoint).2.mono_right
          (subset_iUnion (fun k => range (p.2 k)) k)).symm⟩, hp.upper.disjoint⟩⟩
  have hia' : IsSmoothCircleIsotopy X q.1 a := by
    obtain ⟨F, hF, h0, h1, ht⟩ := hia
    exact ⟨F, hF, h0.trans hl, h1, ht⟩
  have h₁ : R p (a, p.2) := hR.of_isotopic htr hfi htr' hfi' hX hXp hwX hw hp hab hia hstill
  have h₂ : R (a, p.2) (a, B.coreCurve) := hR.range_eq hab hac rfl hrange.symm
  have h₃ : R q (a, thinFamily B ν η) :=
    hR.of_isotopic htr hfi htr' hfi' hX hXp hwX hw hq hat hia' (hthinIso H)
  exact hR.trans (hR.trans (hR.trans h₁ h₂) (hR.symm hrel)) (hR.symm h₃)

/-- **A slide of a lower circle off the cap keeps a relation** that holds for small translates
and fingers of either family and for one thin slide of the interchanged pairs. -/
theorem IsInnerMoveRelation.of_lowerSlide {R : CirclePair D → CirclePair D → Prop}
    (hR : IsInnerMoveRelation X R) (htr : IsInnerTranslateInvariant X R)
    (hfi : IsInnerFingerInvariant X R) (htr' : IsInnerTranslateInvariant X (swapRel R))
    (hfi' : IsInnerFingerInvariant X (swapRel R))
    (hthin' : IsInnerThinSlideInvariant X (swapRel R)) (hX : IsClosed X) (hXp : IsPreconnected X)
    (hwX : range D.w ⊆ X) (hw : (range D.w).Nonempty) {p q : CirclePair D}
    (hp : IsInnerPair D X p) (hq : IsInnerPair D X q)
    (hu : range (range ∘ p.2) = range (range ∘ q.2)) (hl : IsSmoothHandleslide X p.1 q.1) :
    R p q :=
  hR.swap.of_upperSlide htr' hfi' htr hfi hthin' hX hXp hwX hw hp.swap hq.swap hu hl

end FarFloer.Sutured.Nodes
