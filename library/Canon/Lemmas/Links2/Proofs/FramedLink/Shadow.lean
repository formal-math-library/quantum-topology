/-
The points of a surface under a framed link and the shadow of a tangle.
-/
import Canon.Export.Skein.VerticalLift
import Canon.Lemmas.Links2.Proofs.FramedLink.Stack
import Canon.Lemmas.Skein.RibbonGrid
import Canon.Other.Proofs.Lemmas.Skein.Bullock.ShadowProduct

/-!
# Two notions of the shadow of a link

`Canon.FramedLink.shadowPoints` is the set of the points of `F` under the curves of a framed link of
`F × (0, 1)`.  `Export.tangleShadow` is the set of the points of `F` under the bands of a tangle of
`F × ℝ`; a framed link is a tangle without ends.  A band is wider than its core, so the shadow of a
link that thickens the curves contains the points under them.  These points are what the shadows
of all such links have in common, and for a vertically framed link they are the shadow of one of
them.

## Main results

* `Published2.Links.FramedLink.shadowPoints_eq_iInter_tangleShadow`: all framed links.
* `Published2.Links.FramedLink.exists_tangleShadow_eq_shadowPoints`: vertically framed links.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedLink

open _root_.Skein _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The points under a link are those under its image in `F × ℝ`. -/
private theorem mem_shadowPoints_iff
    {L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)} {x : F} :
    x ∈ L.shadowPoints ↔ ∃ i t, ((L.map contMDiff_fromThickening fromThickening_injective
      injective_mfderiv_fromThickening).curve i t).1 = x := by
  simp only [Canon.FramedLink.shadowPoints, mem_iUnion, mem_range]
  rfl

/-- The shadow of a link that thickens `L` contains the points under `L`. -/
theorem shadowPoints_subset_tangleShadow (X : Set F) (Λ : Type*)
    {L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    {K : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)} (h : ThickensOverLine K L) :
    L.shadowPoints ⊆ Export.tangleShadow (RibbonCurl.ofLink X Λ K) := by
  obtain ⟨b, hb, hK, hL⟩ := h
  intro x hx
  obtain ⟨i, t, rfl⟩ := mem_shadowPoints_iff.1 hx
  refine ⟨_, ?_, congrArg (fun p : TangentBundle (I.prod 𝓘(ℝ)) (F × ℝ) => p.proj.1) (hL i t)⟩
  rw [RibbonCurl.ofLink_bands, hK]
  exact ⟨i, t, 0, by simp, rfl⟩

variable [FiniteDimensional ℝ E] [T2Space F] [BoundarylessManifold I F]

/-- **The points under a framed link** of `F × (0, 1)` are the common points of the shadows of all
framed links of `F × ℝ` that thicken it. -/
theorem shadowPoints_eq_iInter_tangleShadow (X : Set F) (Λ : Type*)
    (L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) :
    L.shadowPoints = ⋂ (K : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ))
      (_ : ThickensOverLine K L), Export.tangleShadow (RibbonCurl.ofLink X Λ K) := by
  refine Subset.antisymm
    (subset_iInter₂ fun K h => shadowPoints_subset_tangleShadow X Λ h) fun x hx => ?_
  by_contra hxL
  set L' := L.map contMDiff_fromThickening fromThickening_injective
    (injective_mfderiv_fromThickening (I := I))
  obtain ⟨b, hb, hL⟩ := exists_isGermOf (L := L') fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_forall_mem (fun i (p : ℝ × ℝ × ℝ) => b i p.2)
    (fun i => (hb.1 i).continuous.comp continuous_snd) (fun i _ _ s a => hb.2.1 i s a)
    (W := Prod.fst ⁻¹' {x}ᶜ) (isOpen_compl_singleton.preimage continuous_fst)
    (fun i _ _ s h => hxL (mem_shadowPoints_iff.2
      ⟨i, s, (congrArg Prod.fst (IsGermOf.core (L := L') ⟨hb, hL⟩ i s)).symm.trans h⟩))
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily hb
  have hw : 0 < min δ ε := lt_min hδ hε
  have hs := isBandFamily_squashBand hw (hfam _ hw (min_le_right _ _))
  obtain ⟨p, hp, hpx⟩ := mem_iInter₂.1 hx ⟨_, _, _, hs, rfl⟩ ⟨_, hs, rfl, fun i t => by
    rw [← hL]
    refine (tangentMap_core_eq_iff _ i t _).2 ⟨?_, mfderiv_squashBand i (hb.1 i) _ t _⟩
    simp [squashBand, tangentMap]⟩
  obtain ⟨i, s, t, -, rfl⟩ := hp
  exact hmem i 0 (left_mem_Icc.2 zero_le_one) s _
    ((abs_squash_le hw t).trans (min_le_left _ _)) hpx

omit [FiniteDimensional ℝ E] in
/-- **The points under a vertically framed link** of `F × (0, 1)` are the shadow of a framed link of
`F × ℝ` that thickens it. -/
theorem exists_tangleShadow_eq_shadowPoints (X : Set F) (Λ : Type*)
    {L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)} (h : L.IsVerticallyFramed) :
    ∃ K : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ), ThickensOverLine K L ∧
      Export.tangleShadow (RibbonCurl.ofLink X Λ K) = L.shadowPoints := by
  set L' := L.map contMDiff_fromThickening fromThickening_injective
    (injective_mfderiv_fromThickening (I := I)) with hL'
  let c : Fin L'.numComponents → ℝ → ℝ := fun i t =>
    (tangentMap (I.prod 𝓘(ℝ)) 𝓘(ℝ) (Prod.snd : F × ℝ → ℝ) (L'.band i t)).2
  have hc : ∀ i, ContDiff ℝ ∞ (c i) := fun i =>
    ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp
      (((contMDiff_snd (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp)).comp
        (L'.isFramedLinkBand.smooth i))).contDiff
  have hcper : ∀ i, Periodic (c i) 1 := fun i t =>
    congrArg (fun p : TangentBundle (I.prod 𝓘(ℝ)) (F × ℝ) =>
      ((tangentMap (I.prod 𝓘(ℝ)) 𝓘(ℝ) (Prod.snd : F × ℝ → ℝ) p).2 : ℝ))
      (L'.isFramedLinkBand.periodic i t)
  -- the framing is vertical
  have hvec : ∀ i t, ((L'.band i t).2 : E × ℝ) = (0, c i t) := fun i t => by
    refine Prod.ext ?_ ?_
    · obtain ⟨c₀, -, hc₀⟩ := h i t
      have h1 := mfderiv_comp (I := I.prod 𝓘(ℝ)) (I' := I.prod 𝓘(ℝ)) (I'' := I)
        (g := (Prod.fst : F × ℝ → F)) (f := fromThickening) (L.band i t).proj
        mdifferentiableAt_fst (contMDiff_fromThickening.mdifferentiableAt (by simp))
      rw [mfderiv_fst, show (Prod.fst : F × ℝ → F) ∘ fromThickening = Prod.fst from rfl,
        mfderiv_fst] at h1
      have h2 : ((L.band i t).2 : E × ℝ).1 = (0 : E) := congrArg Prod.fst hc₀
      exact (DFunLike.congr_fun h1 (L.band i t).2).symm.trans h2
    · show _ = (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd (L'.band i t).proj (L'.band i t).2 : ℝ)
      rw [mfderiv_snd]
      rfl
  let b : Fin L'.numComponents → ℝ × ℝ → F × ℝ := fun i p =>
    ((L'.curve i p.1).1, (L'.curve i p.1).2 + p.2 * c i p.1)
  have hcurve : ∀ i, ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ)) ∞ (L'.curve i) := L'.contMDiff_curve
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) ∞ (b i) := fun i => by
    have h1 : ContDiff ℝ ∞ fun t => (L'.curve i t).2 := (contMDiff_snd.comp (hcurve i)).contDiff
    exact ((contMDiff_fst.comp (hcurve i)).comp contDiff_fst.contMDiff).prodMk
      ((h1.comp contDiff_fst).add (contDiff_snd.mul ((hc i).comp contDiff_fst))).contMDiff
  have hcore : ∀ i s, b i (s, 0) = L'.curve i s := fun i s => by simp [b]
  have hwidth : ∀ i s, coreWidth (I := I.prod 𝓘(ℝ)) b i s = (L'.band i s).2 := fun i s => by
    rw [hvec]
    have h1 : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun a : ℝ => b i (s, a)) 0
        ((0 : ℝ →L[ℝ] E).prod (c i s • ContinuousLinearMap.id ℝ ℝ)) := by
      have h0 : HasFDerivAt (fun a : ℝ => (L'.curve i s).2 + a * c i s)
          (c i s • ContinuousLinearMap.id ℝ ℝ) 0 :=
        ((hasFDerivAt_id (0 : ℝ)).mul_const (c i s)).const_add _
      exact HasMFDerivAt.prodMk (f := fun _ : ℝ => (L'.curve i s).1) (hasMFDerivAt_const _ _)
        h0.hasMFDerivAt
    have h2 : HasFDerivAt (fun a : ℝ => ((s, a) : ℝ × ℝ)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_const s _).prodMk (hasFDerivAt_id _)
    have h3 := (((hsm i).mdifferentiableAt (x := ((s, 0) : ℝ × ℝ)) (by simp)).hasMFDerivAt.comp
      (f := fun a : ℝ => ((s, a) : ℝ × ℝ)) (0 : ℝ) h2.hasMFDerivAt).mfderiv
    refine (DFunLike.congr_fun h3 (1 : ℝ)).symm.trans
      ((DFunLike.congr_fun h1.mfderiv (1 : ℝ)).trans ?_)
    exact Prod.ext rfl (mul_one (c i s))
  have hb : IsGermOf L' b := by
    refine ⟨isBandGerm_of_linearIndependent hsm (fun i s t => ?_) (fun i s => ?_)
      (fun i j s s' h => ?_) fun i s => BoundarylessManifold.isInteriorPoint, fun i t => ?_⟩
    · simp only [b, L'.periodic_curve i s, hcper i s]
    · rw [hwidth, coreVel_eq_curveVelocity i (hsm i),
        show (fun r => b i (r, 0)) = L'.curve i from funext (hcore i)]
      exact L'.isFramedLinkBand.independent i s
    · rw [hcore, hcore] at h
      exact L'.isFramedLinkBand.injective i j s s' h
    · exact (tangentMap_core_eq_iff b i t _).2 ⟨hcore i t, hwidth i t⟩
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily hb.1
  have hs := isBandFamily_squashBand hε (hfam ε hε le_rfl)
  have hK : ThickensOverLine ⟨_, _, _, hs, rfl⟩ L := ⟨_, hs, rfl, fun i t => by
    rw [← hb.2]
    refine (tangentMap_core_eq_iff _ i t _).2 ⟨?_, mfderiv_squashBand i (hsm i) _ t _⟩
    simp [squashBand, tangentMap]⟩
  refine ⟨_, hK, Subset.antisymm ?_ (shadowPoints_subset_tangleShadow X Λ hK)⟩
  rintro _ ⟨_, ⟨i, t, s, -, rfl⟩, rfl⟩
  exact mem_shadowPoints_iff.2 ⟨i, t, rfl⟩

end Published2.Links.FramedLink
