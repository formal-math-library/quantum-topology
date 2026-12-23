import Canon.Bridge.Proofs.Skein.BandLink
import Canon.Bridge.Proofs.Skein.Thickening
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Other.Proofs.Lemmas.Skein.Diagram.FlatShadow
import Canon.Skein.RogerYang.Simple

/-!
# Flat links of a thickened surface

The proofs call a framed link of the thickening `F × (0, 1)` of a surface flat when its framing is
vertical and it projects to the surface without double points.  These are the official crossingless
links `Skein.RogerYang.Link.IsCrossingless` of a surface without punctures, which are swept out by
vertical bands in `F × ℝ`.  The curves of the flat link are the cores of the bands, and its framing
vectors are their widths.

## Main results

* `Published2.Links.FlatLink.isFlat_iff_exists_isCrossingless`: a framed link is flat exactly when
  it belongs to an official crossingless link in this way and its framing points upwards.
* `Published2.Links.FlatLink.exists_isFlat_of_isCrossingless`: every official crossingless link of a
  surface without punctures belongs to a flat link.
-/

open Set Function Skein Skein.OtherBridge
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FlatLink

/-- The change of height from the unit interval to the line has a positive derivative. -/
theorem exists_mfderiv_lineHeight (s : Canon.openUnitInterval) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ) lineHeight s k = c * k := by
  obtain ⟨h0, h1⟩ := s.2
  have h2 : 0 < 1 - (s : ℝ) := sub_pos.2 h1
  have hg : HasDerivAt (fun x : ℝ => Real.log (x / (1 - x)))
      ((1 / (1 - (s : ℝ)) ^ 2) / ((s : ℝ) / (1 - s))) (s : ℝ) := by
    have hq : HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - (s : ℝ)) ^ 2) (s : ℝ) := by
      have := (hasDerivAt_id (s : ℝ)).div ((hasDerivAt_id (s : ℝ)).const_sub 1) h2.ne'
      refine (this.congr_of_eventuallyEq (f₁ := fun x : ℝ => x / (1 - x))
        (Filter.Eventually.of_forall fun x => rfl)).congr_deriv ?_
      simp only [id]
      ring
    exact hq.log (div_pos h0 h2).ne'
  refine ⟨(1 / (1 - (s : ℝ)) ^ 2) / ((s : ℝ) / (1 - s)), by positivity, fun k => ?_⟩
  have h := mfderiv_comp s hg.differentiableAt.mdifferentiableAt
    ((contMDiff_subtype_val (I := 𝓘(ℝ)) (U := Canon.openUnitInterval) (n := 1)).mdifferentiableAt
      (x := s) one_ne_zero)
  refine (congrArg (fun φ => φ k) h).trans ?_
  rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv, Manifold.mfderiv_opens_subtype_val]
  exact mul_comm k _

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A tangent vector of a surface times an interval or the line, in the model space. -/
abbrev modelVec {T : Type*} [TopologicalSpace T] [ChartedSpace ℝ T]
    (v : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (F × T)) : EuclideanSpace ℝ (Fin 2) × ℝ := v.2

/-- A framed link of the thickening `F × (0, 1)` of a surface, carried to `F × ℝ` by the change of
height. -/
def lineLink (L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) :
    Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ) :=
  L.map contMDiff_fromThickening fromThickening_injective injective_mfderiv_fromThickening

/-- The change of height multiplies the heights of the framing vectors by positive factors. -/
theorem exists_band_lineLink
    (L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × Canon.openUnitInterval))
    (i : Fin L.numComponents) (t : ℝ) : ∃ c : ℝ, 0 < c ∧
      modelVec ((lineLink L).band i t) =
        ((modelVec (L.band i t)).1, c * (modelVec (L.band i t)).2) := by
  obtain ⟨c, hc, h⟩ := exists_mfderiv_lineHeight (L.band i t).proj.2
  refine ⟨c, hc, ?_⟩
  rw [← h]
  have e := mfderiv_prodMap (p := (L.band i t).proj) (I := 𝓡 2) (J := 𝓡 2)
    (mdifferentiableAt_id (I := 𝓡 2) (M := F))
    (contMDiff_lineHeight.mdifferentiableAt (x := (L.band i t).proj.2) (by simp))
  refine (congrArg (fun φ => φ (L.band i t).2) e).trans ?_
  rw [mfderiv_id]
  rfl

variable (L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ))

/-- The height of the framing vector of a link at the parameter `t` of a component. -/
def framingHeight (i : Fin L.numComponents) (t : ℝ) : ℝ := (modelVec (L.band i t)).2

/-- The bands of a framed link of `F × ℝ`: over the point of parameter `s` of a component, the
vertical segment about the point of the link whose half length is the height of the framing
vector. -/
def bands (i : Fin L.numComponents) (p : ℝ × ℝ) : F × ℝ :=
  ((L.curve i p.1).1, (L.curve i p.1).2 + framingHeight L i p.1 * p.2)

/-- A link of `F × ℝ` is vertical and simple when its framing vectors are vertical and point
upwards, and no two of its points lie over one point of the surface. -/
structure IsVerticalSimple : Prop where
  vertical : ∀ i t, ∃ c : ℝ, 0 < c ∧ modelVec (L.band i t) = (0, c)
  injOn : InjOn Prod.fst L.image

variable {L}

/-- The height of the framing vector is a smooth function of the parameter. -/
theorem contDiff_framingHeight (i : Fin L.numComponents) : ContDiff ℝ ∞ (framingHeight L i) := by
  have h := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).comp
    (((contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ)) (M := F) (N := ℝ) (n := ∞)).contMDiff_tangentMap
      (m := ∞) (by simp)).comp (L.isFramedLinkBand.smooth i))
  have e : framingHeight L i =
      fun t => mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd (L.band i t).proj (L.band i t).2 := by
    funext t
    rw [mfderiv_snd]
    rfl
  rw [e]
  exact h.contDiff

/-- The framing vector has the period of the link. -/
theorem periodic_framingHeight (i : Fin L.numComponents) : Periodic (framingHeight L i) 1 :=
  fun t => congrArg (fun v => (modelVec v).2) (L.isFramedLinkBand.periodic i t)

/-- A component has period one. -/
theorem periodic_curve (i : Fin L.numComponents) : Periodic (L.curve i) 1 :=
  fun t => congrArg Bundle.TotalSpace.proj (L.isFramedLinkBand.periodic i t)

/-- The curve under a component is smooth. -/
theorem contMDiff_curve_fst (i : Fin L.numComponents) :
    ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun t => (L.curve i t).1 :=
  contMDiff_fst.comp (L.isFramedLinkBand.contMDiff_proj i)

/-- The height of a component is smooth. -/
theorem contDiff_curve_snd (i : Fin L.numComponents) : ContDiff ℝ ∞ fun t => (L.curve i t).2 :=
  (contMDiff_snd.comp (L.isFramedLinkBand.contMDiff_proj i)).contDiff

/-- The framing vectors of a vertical link are not zero. -/
theorem IsVerticalSimple.framingHeight_pos (h : IsVerticalSimple L) (i : Fin L.numComponents)
    (t : ℝ) : 0 < framingHeight L i t := by
  obtain ⟨c, hc, e⟩ := h.vertical i t
  rw [framingHeight, e]
  exact hc

/-- The curve under a component of a vertical link is immersed. -/
theorem IsVerticalSimple.mfderiv_fst_ne_zero (h : IsVerticalSimple L) (i : Fin L.numComponents)
    (t : ℝ) : mfderiv 𝓘(ℝ) (𝓡 2) (fun t => (L.curve i t).1) t ≠ 0 := by
  intro h0
  obtain ⟨c, hc, e⟩ := h.vertical i t
  have hli := L.isFramedLinkBand.independent i t
  have hv : (Canon.curveVelocity ((𝓡 2).prod 𝓘(ℝ)) (L.curve i) t :
      EuclideanSpace ℝ (Fin 2) × ℝ).1 = 0 := by
    have h1 := mfderiv_comp t
      ((contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ)) (M := F) (N := ℝ)
        (n := 1)).mdifferentiableAt (x := L.curve i t) one_ne_zero)
      ((L.isFramedLinkBand.contMDiff_proj i).mdifferentiableAt (by simp))
    have h2 := congrArg (fun φ => φ (1 : ℝ)) (h1.symm.trans h0)
    rw [mfderiv_fst] at h2
    exact h2
  rw [LinearIndependent.pair_iff] at hli
  set k := (Canon.curveVelocity ((𝓡 2).prod 𝓘(ℝ)) (L.curve i) t :
      EuclideanSpace ℝ (Fin 2) × ℝ).2 with hk
  refine hc.ne' (hli c (-k) ?_).1
  rw [show (L.band i t).2 = _ from e]
  refine Prod.ext ?_ ?_
  · show c • (Canon.curveVelocity ((𝓡 2).prod 𝓘(ℝ)) (L.curve i) t :
      EuclideanSpace ℝ (Fin 2) × ℝ).1 + -k • (0 : EuclideanSpace ℝ (Fin 2)) = 0
    rw [hv, smul_zero, smul_zero, add_zero]
  · show c * k + -k * c = 0
    ring

/-- The bands of a vertical simple link are disjoint embedded annuli. -/
theorem IsVerticalSimple.isBandFamily_bands (h : IsVerticalSimple L) :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ)) (bands L) := by
  have hb : ∀ i, bands L i = fun p => verticalBand (fun t => (L.curve i t).1)
      (fun t => (L.curve i t).2) 1 (p.1, framingHeight L i p.1 * p.2) := fun i => by
    funext p
    simp [bands]
  have hg : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => framingHeight L i p.1 * p.2 := fun i =>
    ((contDiff_framingHeight i).comp contDiff_fst).mul contDiff_snd
  have hs := fun i => contMDiff_verticalBand (contMDiff_curve_fst (L := L) i)
    (contDiff_curve_snd i) 1
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' _ _ e => ?_,
    fun i s t _ => ?_⟩
  · rw [hb]
    exact (hs i).comp (contDiff_fst.prodMk (hg i)).contMDiff
  · simp only [bands, periodic_curve i s, periodic_framingHeight i s]
  · rw [hb]
    refine injective_mfderiv_comp_of_injective (hs i) (s, t)
      ((contDiff_fst.prodMk (hg i)).differentiable (by simp) _)
      (mfderiv_verticalBand_injective one_ne_zero
        ((contMDiff_curve_fst i).mdifferentiableAt (by simp))
        ((contDiff_curve_snd i).differentiable (by simp) _) (h.mfderiv_fst_ne_zero i s))
      (injective_fderiv_prodMk_fst ((hg i).differentiable (by simp) _) ?_)
    rw [(hasDerivAt_comp_prodMk_left ((hg i).differentiable (by simp) (s, t))).unique
      ((hasDerivAt_id t).const_mul (framingHeight L i s)), mul_one]
    exact (h.framingHeight_pos i s).ne'
  · have h1 : L.curve i s = L.curve j s' := h.injOn (L.proj_band_mem_image i s)
      (L.proj_band_mem_image j s') (congrArg Prod.fst e :)
    obtain ⟨rfl, k, rfl⟩ := L.isFramedLinkBand.injective i j s s' h1
    have h2 : framingHeight L i (s + k) = framingHeight L i s := by
      simpa using (periodic_framingHeight i).int_mul k s
    have h3 : (L.curve i s).2 + framingHeight L i s * t =
      (L.curve i (s + k)).2 + framingHeight L i (s + k) * t' := congrArg Prod.snd e
    rw [← h1, h2] at h3
    exact ⟨rfl, mul_left_cancel₀ (h.framingHeight_pos i s).ne' (add_left_cancel h3), k, rfl⟩
  · exact BoundarylessManifold.isInteriorPoint

/-- The bands of a vertical simple link have its curves as cores and its framing vectors as
widths. -/
theorem IsVerticalSimple.isGermOf_bands (h : IsVerticalSimple L) : IsGermOf L (bands L) := by
  refine ⟨h.isBandFamily_bands.isBandGerm, fun i t => ?_⟩
  obtain ⟨c, hc, e⟩ := h.vertical i t
  refine (tangentMap_core_eq_iff (bands L) i t _).2 ⟨by simp [bands, Canon.FramedLink.curve], ?_⟩
  have hι : HasFDerivAt (fun u : ℝ => (t, u)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id 0)
  have h1 := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ)) (bands L i) (t, 0) from
    (h.isBandFamily_bands.1 i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
      hι.hasMFDerivAt).mfderiv
  have hd : HasDerivAt (fun u : ℝ => (L.curve i t).2 + framingHeight L i t * u)
      (framingHeight L i t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (framingHeight L i t)).const_add (L.curve i t).2
  have h2 := mfderiv_prodMk (I := 𝓘(ℝ)) (I' := 𝓡 2) (x := (0 : ℝ))
    (mdifferentiableAt_const (c := (L.curve i t).1)) hd.differentiableAt.mdifferentiableAt
  refine Eq.trans ?_ e.symm
  refine (congrArg (fun φ => φ (1 : ℝ)) (h1.symm.trans h2)).trans ?_
  rw [mfderiv_const, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  refine Prod.ext rfl ?_
  show (1 : ℝ) * framingHeight L i t = c
  rw [one_mul, framingHeight, e]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The width of a vertical band is vertical. -/
theorem fst_coreWidth_eq_zero {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {i : Fin n}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ)) ∞ (c i)) {s : ℝ}
    (hv : ∀ t, |t| ≤ 1 → (c i (s, t)).1 = (c i (s, 0)).1) :
    (coreWidth (I := (𝓡 2).prod 𝓘(ℝ)) c i s).1 = 0 := by
  have h0 : (fun u : ℝ => (c i (s, u)).1) =ᶠ[nhds 0] fun _ => (c i (s, 0)).1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with u hu
    exact hv u (by simpa using hu)
  have hι : HasFDerivAt (fun u : ℝ => (s, u)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_const s (0 : ℝ)).prodMk (hasFDerivAt_id 0)
  have h1 := ((contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ)) (M := F) (N := ℝ)
    (n := 1)).mdifferentiableAt (x := c i (s, 0)) one_ne_zero).hasMFDerivAt.comp (0 : ℝ)
      ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ)) (c i) (s, 0) from
        hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) hι.hasMFDerivAt)
  have h2 := congrArg (fun φ => φ (1 : ℝ)) (h1.mfderiv.symm.trans
    (h0.mfderiv_eq.trans mfderiv_const))
  rw [mfderiv_fst] at h2
  exact h2

section Official

variable [T2Space F]

/-- A framed link of `F × ℝ` is vertical and simple exactly when its framing points upwards and it
runs along the cores of the bands of an official crossingless link of the surface without
punctures, its framing vectors being the widths of the bands. -/
theorem isVerticalSimple_iff : IsVerticalSimple L ↔
    (∀ i t, 0 < framingHeight L i t) ∧
      ∃ (K : RogerYang.Link (∅ : Set F)) (c : Fin L.numComponents → ℝ × ℝ → F × ℝ) (m : ℕ)
        (a : Fin m → ℝ × ℝ → F × ℝ), K.IsCrossingless c a ∧ IsGermOf L c := by
  constructor
  · intro h
    have hp : RogerYang.IsLinkParam (∅ : Set F) (bands L) (fun i : Fin 0 => i.elim0) :=
      ⟨h.isBandFamily_bands, fun _ _ => notMem_empty _, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        by simp [arcBandSet]⟩
    refine ⟨h.framingHeight_pos, ⟨_, _, _, bands L, _, hp, rfl⟩, bands L, 0, _,
      ⟨hp, rfl, fun i s t _ => rfl, fun i => i.elim0, ?_⟩, h.isGermOf_bands⟩
    have hmem : ∀ x ∈ (⋃ i, range fun s => bands L i (s, 0)) ∪
        ⋃ j : Fin 0, (fun t => (j.elim0 : ℝ × ℝ → F × ℝ) (t, 0)) '' Icc 0 1, x ∈ L.image := by
      rintro x (hx | hx)
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
        exact (congrArg (· ∈ L.image) (h.isGermOf_bands.core i s)).mpr (L.proj_band_mem_image i s)
      · obtain ⟨j, -⟩ := mem_iUnion.1 hx
        exact j.elim0
    exact fun x hx y hy e _ => h.injOn (hmem x hx) (hmem y hy) e
  · rintro ⟨hpos, K, c, m, a, ⟨-, -, hv, -, hi⟩, hc⟩
    refine ⟨fun i t => ⟨_, hpos i t, Prod.ext ?_ rfl⟩, ?_⟩
    · exact (congrArg Prod.fst (hc.width i t)).symm.trans
        (fst_coreWidth_eq_zero (hc.1.1 i) (hv i t))
    · have hmem : ∀ x ∈ L.image, x ∈ (⋃ i, range fun s => c i (s, 0)) ∪
          ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 := fun x hx => by
        obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
        exact Or.inl (mem_iUnion.2 ⟨i, t, hc.core i t⟩)
      exact fun x hx y hy e => hi x (hmem x hx) y (hmem y hy) e (notMem_empty _)

omit [T2Space F] in
/-- A framed link of `F × (0, 1)` is flat exactly when it is vertical and simple after the change of
height. -/
theorem isFlat_iff_isVerticalSimple
    {L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × Canon.openUnitInterval)} :
    L.IsFlat ↔ IsVerticalSimple (lineLink L) := by
  have himg : (lineLink L).image = fromThickening '' L.image := L.image_map _ _ _
  constructor
  · rintro ⟨hv, hi⟩
    refine ⟨fun i t => ?_, ?_⟩
    · obtain ⟨k, hk, e⟩ := hv i t
      obtain ⟨c, hc, h⟩ := exists_band_lineLink L i t
      refine ⟨c * k, mul_pos hc hk, h.trans ?_⟩
      rw [show modelVec (L.band i t) = (0, k) from e]
    · rw [himg]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      rw [hi hx hy e]
  · rintro ⟨hv, hi⟩
    refine ⟨fun i t => ?_, fun x hx y hy e => ?_⟩
    · obtain ⟨k, hk, e⟩ := hv i t
      obtain ⟨c, hc, h⟩ := exists_band_lineLink L i t
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.symm.trans e)
      have h3 : 0 < c * (modelVec (L.band i t)).2 := hk.trans_eq h2.symm
      exact ⟨(modelVec (L.band i t)).2, (mul_pos_iff_of_pos_left hc).1 h3, Prod.ext h1 rfl⟩
    · rw [himg] at hi
      exact fromThickening_injective (hi ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ e)

/-- **The flat links are the official crossingless links.**  A framed link of the thickening
`F × (0, 1)` of a surface is flat exactly when its framing points upwards and, after the change of
height, it runs along the cores of the bands of an official crossingless link of the surface without
punctures, its framing vectors being the widths of the bands. -/
theorem isFlat_iff_exists_isCrossingless
    (L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) :
    L.IsFlat ↔ (∀ i t, 0 < (modelVec (L.band i t)).2) ∧
      ∃ (K : RogerYang.Link (∅ : Set F)) (c : Fin L.numComponents → ℝ × ℝ → F × ℝ) (m : ℕ)
        (a : Fin m → ℝ × ℝ → F × ℝ), K.IsCrossingless c a ∧ IsGermOf (lineLink L) c := by
  rw [isFlat_iff_isVerticalSimple, isVerticalSimple_iff]
  refine and_congr_left fun _ => forall₂_congr fun i t => ?_
  obtain ⟨c, hc, h⟩ := exists_band_lineLink L i t
  rw [framingHeight, h]
  exact mul_pos_iff_of_pos_left hc

/-- Every official crossingless link of a surface without punctures belongs to a flat link: its
bands, turned over where they run downwards, have the curves of a flat link as cores and its framing
vectors as widths. -/
theorem exists_isFlat_of_isCrossingless {K : RogerYang.Link (∅ : Set F)} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} (h : K.IsCrossingless c a) :
    ∃ (L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × Canon.openUnitInterval))
      (c' : Fin L.numComponents → ℝ × ℝ → F × ℝ), L.IsFlat ∧ K.IsCrossingless c' a ∧
        IsGermOf (lineLink L) c' := by
  obtain ⟨⟨hb, hbV, ha1, ha2, ha3, ha4, ha5, ha6, hdisj⟩, hK, hv, hva, hi⟩ := h
  have hg := hb.isBandGerm
  -- the heights of the widths have constant signs
  have hsign : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s, 0 < ε * (coreWidth (I := (𝓡 2).prod 𝓘(ℝ)) c i s).2 := by
    intro i
    have hcont : Continuous fun s => (coreWidth (I := (𝓡 2).prod 𝓘(ℝ)) c i s).2 := by
      refine (contDiff_framingHeight (L := bandLink hg) i).continuous.congr fun s => ?_
      exact congrArg Prod.snd ((isGermOf_bandLink hg).width i s).symm
    have hne : ∀ s, (coreWidth (I := (𝓡 2).prod 𝓘(ℝ)) c i s).2 ≠ 0 := fun s h0 => by
      have h1 : coreWidth (I := (𝓡 2).prod 𝓘(ℝ)) c i s = 0 :=
        Prod.ext (fst_coreWidth_eq_zero (hb.1 i) (hv i s)) h0
      have h2 := hg.2.2.1 i s (h1.trans (map_zero _).symm)
      exact one_ne_zero (congrArg Prod.snd h2)
    by_cases h : ∃ s, 0 < (coreWidth (I := (𝓡 2).prod 𝓘(ℝ)) c i s).2
    · refine ⟨1, .inl rfl, fun s => ?_⟩
      rw [one_mul]
      by_contra hs
      obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨s, not_lt.1 hs⟩
        (h.imp fun _ => le_of_lt)
      exact hne r hr
    · refine ⟨-1, .inr rfl, fun s => ?_⟩
      have := lt_of_le_of_ne (not_lt.1 fun hs => h ⟨s, hs⟩) (hne s)
      linarith
  choose ε hε hpos using hsign
  obtain ⟨hg', hset, hcore, -, hwidth⟩ := flipGerm_spec hε hg
  have habs : ∀ i (t : ℝ), |ε i * t| = |t| := fun i t => by
    rcases hε i with h | h <;> simp [h]
  have hb' : IsBandFamily ((𝓡 2).prod 𝓘(ℝ)) (flipGerm ε c) := by
    have hne : ∀ i, ε i ≠ 0 := fun i => by rcases hε i with h | h <;> simp [h]
    refine ⟨hg'.1, hg'.2.1, fun i s t ht => ?_, fun i j s t s' t' ht ht' e => ?_,
      fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
    · refine injective_mfderiv_comp_of_injective (hb.1 i) (g := fun p => (p.1, ε i * p.2)) (s, t)
        (by fun_prop) (hb.2.2.1 i s _ (by rwa [habs]))
        (injective_fderiv_prodMk_fst (by fun_prop) ?_)
      rw [(hasDerivAt_comp_prodMk_left (by fun_prop)).unique
        ((hasDerivAt_id t).const_mul (ε i)), mul_one]
      exact hne i
    · obtain ⟨rfl, h2, h3⟩ := hb.2.2.2.1 i j s _ s' _ (by rwa [habs]) (by rwa [habs]) e
      exact ⟨rfl, mul_left_cancel₀ (hne i) h2, h3⟩
  have hset' : bandSet (flipGerm ε c) = bandSet c := by
    simpa only [thinBand_one] using hset 1
  have hcr : K.IsCrossingless (flipGerm ε c) a := by
    refine ⟨⟨hb', hset' ▸ hbV, ha1, ha2, ha3, ha4, ha5, ha6, hset' ▸ hdisj⟩, ?_, ?_, hva, ?_⟩
    · rw [hK, bandSystemSet, bandSystemSet, hset']
    · intro i s t ht
      rw [hcore]
      exact hv i s _ (by rwa [habs])
    · simp only [hcore]
      exact hi
  let L := (bandLink hg').map (f := toThickening) contMDiff_toThickening
    (LeftInverse.injective fromThickening_toThickening)
    (fun p => injective_mfderiv_of_leftInverse (g := fromThickening)
      (contMDiff_toThickening.mdifferentiableAt (by simp))
      (contMDiff_fromThickening.mdifferentiableAt (by simp)) fromThickening_toThickening)
  have hL : ∀ i t, (lineLink L).band i t = (bandLink hg').band i t := fun i t => by
    have h := tangentMap_comp (I := (𝓡 2).prod 𝓘(ℝ)) (I' := (𝓡 2).prod 𝓘(ℝ))
      (I'' := (𝓡 2).prod 𝓘(ℝ)) (f := (toThickening : F × ℝ → _)) (g := fromThickening)
      (contMDiff_fromThickening.mdifferentiable (by simp))
      (contMDiff_toThickening.mdifferentiable (by simp))
    rw [show (fromThickening ∘ toThickening : F × ℝ → F × ℝ) = id from
      funext fromThickening_toThickening, tangentMap_id] at h
    exact (congrFun h ((bandLink hg').band i t)).symm
  have hgerm : IsGermOf (lineLink L) (flipGerm ε c) :=
    ⟨hg', fun i t => ((isGermOf_bandLink hg').2 i t).trans (hL i t).symm⟩
  refine ⟨L, flipGerm ε c, isFlat_iff_isVerticalSimple.2
    (isVerticalSimple_iff.2 ⟨fun i t => ?_, K, _, m, a, hcr, hgerm⟩), hcr, hgerm⟩
  have h1 : framingHeight (lineLink L) i t =
      (coreWidth (I := (𝓡 2).prod 𝓘(ℝ)) (flipGerm ε c) i t).2 :=
    congrArg Prod.snd (hgerm.width i t).symm
  exact (hpos i t).trans_eq ((congrArg Prod.snd (hwidth i t)).symm.trans h1.symm)

end Official

end Published2.Links.FlatLink
