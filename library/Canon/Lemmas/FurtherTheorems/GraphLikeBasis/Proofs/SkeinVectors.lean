/-
Values of closed linked bordisms, and the skein vectors of a filling.
-/
import Canon.Bridge.Proofs.Export.TQFT.SkeinVectorMap
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.GermMap
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.FamilyIsotopy
import Canon.Lemmas.Manifold.InwardPush
import Canon.Lemmas.Skein.Transparency.GermThread
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Skein vectors of a filling

A framed link given by curves and framing vectors in the interior is the link of the cores and
widths of a family of bands.  So every closed linked bordism has a value of the invariant, and the
vectors of a filling with such links come from one linear map on the skein module of the filling:
a smooth family pushes the filling into its interior, where links are classes of annuli.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_isBandFamily_isGermOf`: the bands.
* `FurtherTheorems.GraphLikeBasis.exists_isThetaValue`: the value.
* `FurtherTheorems.GraphLikeBasis.exists_skeinVector`: the linear map.
-/

open scoped Manifold ContDiff
open Set Function BordismB Skein Skein.OtherBridge

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Bands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The link of the cores and widths of a germ along a link is that link. -/
theorem bandLink_eq {L : Canon.FramedLink I M} {b : Fin L.numComponents → ℝ × ℝ → M}
    (hb : IsGermOf L b) : bandLink hb.1 = L := by
  obtain ⟨n, c, hc⟩ := L
  have h : ∀ c', c' = c → ∀ hc', (⟨n, c', hc'⟩ : Canon.FramedLink I M) = ⟨n, c, hc⟩ := by
    rintro _ rfl _
    rfl
  exact h _ (funext₂ hb.2) _

variable [FiniteDimensional ℝ E] [T2Space M]

/-- A framed link in the interior has bands with its curves as cores and its framing vectors as
widths. -/
theorem exists_isBandFamily_isGermOf {L : Canon.FramedLink I M} (hL : IsInterior L) :
    ∃ b : Fin L.numComponents → ℝ × ℝ → M, IsBandFamily I b ∧ IsGermOf L b := by
  obtain ⟨c, hc, hcL⟩ := exists_isGermOf hL
  obtain ⟨ε, hε, h⟩ := hc.exists_pos_thinBand
  obtain ⟨h1, h2, h3, h4, h5⟩ := h ε ⟨hε, le_rfl⟩
  let σ : ℝ → ℝ := fun t => Real.arctan (2 / ε * t) / 2
  have hσ : ∀ t, HasDerivAt σ (1 / (1 + (2 / ε * t) ^ 2) * (2 / ε) / 2) t := fun t =>
    (((hasDerivAt_id t).const_mul (2 / ε)).arctan.div_const 2).congr_deriv (by simp)
  have hσ1 : ∀ t, |σ t| ≤ 1 := fun t => by
    have ha := Real.arctan_lt_pi_div_two (2 / ε * t)
    have hb := Real.neg_pi_div_two_lt_arctan (2 / ε * t)
    have := Real.pi_lt_four
    exact abs_le.2 ⟨by simp only [σ]; linarith, by simp only [σ]; linarith⟩
  have hσi : Injective σ := fun t t' htt => by simpa [σ, hε.ne'] using htt
  have hσs : ContDiff ℝ ∞ σ :=
    (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const 2
  let g : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, σ p.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (hσs.comp contDiff_snd)
  have hgd : ∀ p : ℝ × ℝ, HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((1 / (1 + (2 / ε * p.2) ^ 2) * (2 / ε) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := fun p =>
    hasFDerivAt_fst.prodMk ((hσ p.2).comp_hasFDerivAt p hasFDerivAt_snd)
  have hb : IsBandFamily I fun i => thinBand ε c i ∘ g := by
    refine ⟨fun i => (h1 i).comp hg.contMDiff, fun i s t => h2 i s _, fun i s t ht => ?_,
      fun i j s t s' t' ht ht' e => ?_, fun i s t ht => h5 i s _ (hσ1 t)⟩
    · rw [mfderiv_comp _ ((h1 i).mdifferentiableAt (by simp))
        (hg.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, (hgd _).fderiv]
      refine (h3 i s _ (hσ1 t)).comp fun x y hxy => ?_
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hxy
      exact Prod.ext e1 (mul_left_cancel₀ (by positivity) e2)
    · obtain ⟨e1, e2, e3⟩ := h4 i j s _ s' _ (hσ1 t) (hσ1 t') e
      exact ⟨e1, hσi e2, e3⟩
  refine ⟨_, hb, hb.isBandGerm, fun i t => ?_⟩
  rw [← hcL i t]
  have hG : HasFDerivAt (widthAffine 0 ε ∘ g) (.id ℝ (ℝ × ℝ)) (t, 0) := by
    refine ((hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul ε).const_add 0)).comp
      ((t, 0) : ℝ × ℝ) (hgd (t, 0))).congr_fderiv ?_
    ext <;> simp
    field_simp
  have h0 : widthAffine 0 ε (g (t, 0)) = (t, 0) := by simp [widthAffine, g, σ]
  have h1 := ((h0.symm ▸ (hc.1 i).mdifferentiableAt (by simp) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (c i) ((widthAffine 0 ε ∘ g) (t, 0))).hasMFDerivAt.comp
      ((t, 0) : ℝ × ℝ) hG.hasMFDerivAt).mfderiv
  refine (tangentMap_core_eq_iff (fun i => thinBand ε c i ∘ g) i t _).2 ⟨congrArg (c i) h0, ?_⟩
  refine (DFunLike.congr_fun h1 ((0 : ℝ), (1 : ℝ))).trans ?_
  show mfderiv 𝓘(ℝ, ℝ × ℝ) I (c i) (widthAffine 0 ε (g (t, 0))) ((0 : ℝ), (1 : ℝ)) =
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (c i) (t, 0) ((0 : ℝ), (1 : ℝ))
  rw [h0]

end Bands

variable {p : ℕ} {A : ℂˣ}

/-- Every closed linked bordism has a value. -/
theorem exists_isThetaValue (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (W : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty) :
    ∃ z, W.IsThetaValue p A z := by
  obtain ⟨W', hW, φ, hφ, -⟩ := Canon.LinkedBordism.exists_withEmptyTarget_isEquivalent
    ExtendedSurface.toOther_empty W
  obtain ⟨⟨⟨E, hE⟩, X, K⟩, hX, ψ, hψ, -⟩ := WRT.exists_fillingLinked_isEquivalent W'
  obtain ⟨⟨B, w⟩, L, hL⟩ := W
  let D := X.toBordismB.toOtherDiffeomorph
  let ψ' : X.toBordismB.toOther.carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ B.carrier :=
    ψ.trans φ
  let χ := D.trans ψ'
  have hψ' : (Manifold.Orientation.ofOther X.toBordismB.toOther.orientation).Preserves
      (.ofOther B.orientation) ψ' :=
    ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hφ).comp
      ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hψ)
      (φ.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp))
  have hD : X.toBordismB.orientation.Preserves (.ofOther X.toBordismB.toOther.orientation) D :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1
      X.toBordismB.isOrientationPreserving_toOtherDiffeomorph
  have hχ : X.toBordismB.orientation.Preserves (.ofOther B.orientation) χ := fun x =>
    (hψ' (D x)).comp (hD x) (ψ'.mdifferentiable (by simp) _) (D.mdifferentiable (by simp) x)
  have hi : ∀ x, Injective (mfderiv (Canon.collarModel 2) (𝓡∂ (2 + 1)) χ.symm x) := fun x =>
    (χ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  let L' := L.map χ.symm.contMDiff χ.symm.injective hi
  have hL' : IsInterior L' := by
    rintro _ ⟨_, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ((χ.symm.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
      (hL ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩)
  obtain ⟨b, hb, hbL⟩ := exists_isBandFamily_isGermOf hL'
  obtain ⟨z, hz⟩ := WRT.exists_isExtendedValue p A X ⟨bandSet b, _, _, hb, rfl⟩
  refine ⟨z, hz.isThetaValue hp hA (hW.symm.trans hX.symm) χ
    ((Manifold.Orientation.preserves_ofOther_iff _ _ _).1 hχ) hb rfl ?_⟩
  have hs : ∀ v, tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) χ
      (tangentMap (Canon.collarModel 2) (𝓡∂ (2 + 1)) χ.symm v) = v := fun v => by
    rw [← tangentMap_comp_at v (χ.mdifferentiable (by simp) _)
      (χ.symm.mdifferentiable (by simp) _), (funext χ.apply_symm_apply : χ ∘ χ.symm = id),
      tangentMap_id, id]
  show ⋃ i, range (L.band i) = _ '' ⋃ i, range _
  rw [image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← range_comp]
  exact congrArg range (funext fun t => (hs _).symm.trans (congrArg _ (hbL.2 i t).symm))

/-- **Skein vectors.**  The vectors of a filling with framed links come from one linear map on its
skein module. -/
theorem exists_skeinVector (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue p A W (θ W)) {S E : ExtendedSurface}
    [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S) :
    ∃ q : Canon.SkeinModule (I := Canon.collarModel 2)
        (Export.fillingWeighted M).bordism.orientation ℂ A →ₗ[ℂ] Canon.bhmvSpace θ S.toOther,
      ∀ L hL, q (Canon.SkeinModule.mk (I := Canon.collarModel 2)
          (Export.fillingWeighted M).bordism.orientation ℂ A L) =
        Canon.bhmvSpace.vector θ ((Export.fillingWeighted M).withLink L hL) := by
  obtain ⟨φ, hφ, h0, hu, hint⟩ :=
    Manifold.exists_inward_push (I := 𝓡∂ (2 + 1)) (isCompact_univ (X := M.toBordismB.carrier))
  let U := interiorPart (𝓡∂ (2 + 1)) M.toBordismB.carrier
  let oN := M.toBordismB.orientation
  let oU := oN.restrictOpens U
  let D := M.toBordismB.toOtherDiffeomorph
  have hs : ∀ u, ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (φ u) := fun u =>
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hbij : ∀ g : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)),
      Injective g → Bijective g := fun g h =>
    ⟨h, (LinearMap.injective_iff_surjective (f := g.toLinearMap)).1 h⟩
  have hφo : ∀ u, oN.Preserves oN (φ u) :=
    oN.preserves_of_family hφ (fun u x => hbij _ ((hu u).2.1 x))
      ((funext h0 : φ 0 = id) ▸ .id oN)
  let f : M.toBordismB.toOther.carrier → U := fun y =>
    ⟨φ 1 (D.symm y), hint 1 one_pos _ (mem_univ _)⟩
  have hf : ContMDiff (Canon.collarModel 2) (𝓡∂ (2 + 1)) ∞ f :=
    (ContMDiff.subtypeVal_comp_iff U f).1 ((hs 1).comp D.symm.contMDiff)
  have hfi : Injective f := fun x y h =>
    D.symm.injective ((hu 1).1 (congrArg Subtype.val h))
  have hD : (Manifold.Orientation.ofOther M.toBordismB.toOther.orientation).Preserves oN D.symm :=
    Manifold.Orientation.Preserves.diffeomorph_symm (f := D)
      ((Manifold.Orientation.preserves_toOther_iff _ (.ofOther _) _).1
        M.toBordismB.isOrientationPreserving_toOtherDiffeomorph)
  have hfo' : (Manifold.Orientation.ofOther M.toBordismB.toOther.orientation).Preserves oU f :=
    fun y => .of_comp_left (g := Subtype.val) (oN.restrictOpens_preserves U _)
      ((hφo 1 _).comp (hD y) ((hs 1).mdifferentiable (by simp) _)
        (D.symm.mdifferentiable (by simp) y))
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _) (hf.mdifferentiable (by simp) y)
  have hfo : Canon.IsOrientationPreserving M.toBordismB.toOther.orientation oU.toOther f :=
    (Manifold.Orientation.preserves_toOther_iff (.ofOther _) oU f).2 hfo'
  have := (𝓡∂ (2 + 1)).secondCountableTopology
  have : SecondCountableTopology M.toBordismB.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (2 + 1)) _
  obtain ⟨Φ, hΦ⟩ := exists_skeinModuleEquiv_thickens oU (by simp) ℂ A
  obtain ⟨q₀, hq₀⟩ := Export.exists_skeinModule_toStateSpace hp hA M
  refine ⟨(WRT.stateSpaceEquiv hp hA hθ S).toLinearMap ∘ₗ q₀ ∘ₗ
    SkeinModule.map oU oN ℂ A Subtype.val ∘ₗ Φ.toLinearMap ∘ₗ
    Canon.SkeinModule.map ℂ A hf hfi hfo, fun L hL => ?_⟩
  -- bands of the link
  have hL' : IsInterior L := by
    rintro _ ⟨_, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact hL i t
  obtain ⟨b', hb', hbL⟩ := exists_isBandFamily_isGermOf hL'
  have hb := hb'.comp_of_preserves D.symm.contMDiff D.symm.injective hD
  have hfb := hb'.comp_of_preserves hf hfi hfo'
  have hi : ∀ x, Injective (mfderiv (Canon.collarModel 2) (𝓡∂ (2 + 1)) f x) := fun x =>
    injective_mfderiv_of_preserves hfo' x
  have h1 : Φ (Canon.SkeinModule.map ℂ A hf hfi hfo (Canon.SkeinModule.mk _ ℂ A L)) =
      SkeinModule.mk oU ℂ A ⟨_, _, _, hfb, rfl⟩ :=
    (congrArg Φ ((Finsupp.linearCombination_single ℂ (1 : ℂ) _).trans (one_smul ℂ _))).trans
      (hΦ (L.map hf hfi hi) _ ((linkClass_eq_germClass (hbL.map hf hfi hi)).trans
        (germClass_eq_of_isBandFamily hfb _ rfl)))
  let K : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier := ⟨_, _, _, hb, rfl⟩
  have h2 : SkeinModule.map oU oN ℂ A Subtype.val (SkeinModule.mk oU ℂ A ⟨_, _, _, hfb, rfl⟩) =
      SkeinModule.mk oN ℂ A K := by
    refine (SkeinModule.map_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
      (oN.restrictOpens_preserves U)
      (L' := ⟨_, _, _, hb.comp_of_preserves (hs 1) (hu 1).1 (hφo 1), rfl⟩) ?_).trans
        (SkeinModule.mk_eq_of_isotopic oN ℂ A (FramedLink.BandIsotopic.isotopic ?_)).symm
    · exact bandSet_comp Subtype.val fun i x => f (b' i x)
    · exact ⟨_, fun u i x => φ u (D.symm (b' i x)), fun i => hφ.comp
        (contDiff_fst.contMDiff.prodMk ((hb.1 i).comp contDiff_snd.contMDiff)), fun u _ =>
        hb.comp_of_preserves (hs u) (hu u).1 (hφo u),
        congrArg bandSet (funext₂ fun i x => (h0 _).symm), rfl⟩
  refine (congrArg (WRT.stateSpaceEquiv hp hA hθ S) ((congrArg q₀ ((congrArg _ h1).trans h2)).trans
    (hq₀ K))).trans ?_
  have hg : IsGermOf L fun i x => D (D.symm (b' i x)) :=
    (funext₂ fun i x => D.apply_symm_apply (b' i x) : (fun i x => D (D.symm (b' i x))) = b') ▸ hbL
  have key : ∀ L', L' = L → ∃ hL', Canon.bhmvSpace.vector θ
      ((Export.fillingWeighted M).withLink L' hL') = Canon.bhmvSpace.vector θ
        ((Export.fillingWeighted M).withLink L hL) := by
    rintro _ rfl
    exact ⟨hL, rfl⟩
  obtain ⟨h, hv⟩ := key _ (bandLink_eq hg)
  exact (Export.vector_withLink_bandLink hp hA hθ M hb K rfl h).symm.trans hv

end FurtherTheorems.GraphLikeBasis
