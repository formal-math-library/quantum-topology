/-
The value of a link without crossings over a surface.
-/
import Canon.Export.Skein.StateBracket
import Canon.Lemmas.Checks.Skein.DiagramSkeinModule
import Canon.Lemmas.Export.Skein.BracketWitness.Values
import Canon.Lemmas.Links2.Proofs.FramedLink.ComponentShadow
import Canon.Lemmas.Links2.Proofs.IntervalBundle.HalfTurns
import Canon.Lemmas.Links2.Proofs.Surface.SimpleDiagram

/-!
# Two values of a link without crossings

Let `p : M → F` be a bundle of lines over a surface.  A framed link in `M` without crossings over
`F` has a value in the module spanned by the multicurves of `F`.  The proofs define it for every
link, `Canon.FramedLink.baseValue`, with the half turns of the framing against the surface.
Officially it is the Kauffman bracket of the link, `Export.IsKauffmanBracket`, whose state sum has
one term here.  The official bracket counts the half twists from the framings of the basis elements;
at a one-sided circle the basis element has a half twist itself.  So for a shadow with `k` essential
one-sided circles the values differ by the factor `(-A³)^⌊k/2⌋`, and they are the same if there is
at most one such circle.

## Main results

* `Published2.Links.IntervalBundle.isKauffmanBracket_iff_of_crossings_eq_empty`: the official
  bracket of a link without crossings.
* `Published2.Links.IntervalBundle.isKauffmanBracket_iff_baseValue`: the official bracket in terms
  of the value of the proofs, for every link without crossings.
-/

noncomputable section

open Set Function
open Canon Canon.Skein
open scoped Manifold ContDiff

namespace Published2.Links.IntervalBundle

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {o : Manifold.Orientation I M} {p : M → F}

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] [FiniteDimensional ℝ E] [T2Space M] in
/-- Links with regular projection in the official sense and without crossings have regular shadow
in the sense of the proofs. -/
theorem isRegularShadow_of_crossings_eq_empty (hp : IsLineFibred (𝓡∂ 2) I p)
    {L : Canon.FramedLink I M} (hfib : Export.IsVerticallyFibred o p)
    (h : Export.HasRegularShadows o p L.curve) (h0 : L.shadowCrossings p = ∅) :
    L.IsRegularShadow (𝓡∂ 2) p := by
  have hinj := Canon.FramedLink.injOn_of_shadowCrossings_eq_empty h0
  have hmem : ∀ i t, L.curve i t ∈ L.image := fun i t =>
    Canon.FramedLink.mem_image_iff.2 ⟨i, t, rfl⟩
  refine ⟨fun i t => ?_, shadowVelocity_ne_zero hp.contMDiff hfib h, fun i j s t hst hne => ?_,
    fun y hy z hz w _ hyz _ => .inl (hinj hy hz hyz)⟩
  · exact (hp.contMDiff.mdifferentiable (by simp) _).isInteriorPoint_of_surjective_mfderiv
      (hp.surjective _) BoundarylessManifold.isInteriorPoint
  · exact absurd (hinj (hmem i s) (hmem j t) hst) hne

section Shadow

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

variable {L : Canon.FramedLink I M} (hp : ContMDiff I (𝓡∂ 2) ∞ p)
  (hr : L.IsRegularShadow (𝓡∂ 2) p) (h0 : L.shadowCrossings p = ∅)
include hp hr h0

/-- The components of a link without crossings have simple closed curves as shadows. -/
theorem isSmoothSimpleClosedCurve_shadowRange (i : Fin L.numComponents) :
    Surface.IsSmoothSimpleClosedCurve (L.shadowRange p i) :=
  Surface.isSmoothSimpleClosedCurve_iff.2 ⟨L.shadowCurve hp hr h0 i, rfl, by
    rintro _ ⟨t, rfl⟩
    exact hr.isInteriorPoint i t⟩

/-- The components of the shadow of a link without crossings are the shadows of its components. -/
theorem connectedComponentIn_shadow {i : Fin L.numComponents} {x : F} (hx : x ∈ L.shadowRange p i) :
    connectedComponentIn (⋃ j, L.shadowRange p j) x = L.shadowRange p i :=
  Surface.connectedComponentIn_iUnion_eq (isSmoothSimpleClosedCurve_shadowRange hp hr h0)
    (fun _ _ hij => Canon.FramedLink.disjoint_shadowRange h0 hij) hx

/-- A component of the shadow bounds a smooth disc if it bounds a disc. -/
theorem boundsSmoothDisk_shadowRange_iff (i : Fin L.numComponents) :
    Surface.BoundsSmoothDisk (L.shadowRange p i) ↔ IsDiscBoundary (L.shadowRange p i) :=
  (Checks.boundsSmoothDisk_iff_isContractibleCurve
    (isSmoothSimpleClosedCurve_shadowRange hp hr h0 i)).trans
    Checks.boundsDisk_iff_isContractibleCurve.symm

/-- The essential shadow is the official part of the shadow without trivial circles. -/
theorem nonTrivialPart_shadow :
    Export.nonTrivialPart (⋃ i, L.shadowRange p i) = L.essentialShadow p := by
  ext x
  simp only [Export.nonTrivialPart, Canon.FramedLink.essentialShadow, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    rw [connectedComponentIn_shadow hp hr h0 hi, boundsSmoothDisk_shadowRange_iff hp hr h0] at h
    exact ⟨i, h, hi⟩
  · rintro ⟨i, h, hi⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    rwa [connectedComponentIn_shadow hp hr h0 hi, boundsSmoothDisk_shadowRange_iff hp hr h0]

/-- The trivial circles of the shadow are the shadows of the components that bound discs. -/
theorem ncard_trivialCircles_shadow :
    (Export.trivialCircles (⋃ i, L.shadowRange p i)).ncard = L.numTrivial p := by
  have hne : ∀ i, (L.shadowRange p i).Nonempty := fun i => range_nonempty _
  have hinj : Injective (L.shadowRange p) := fun i j h => by
    by_contra hij
    obtain ⟨x, hx⟩ := hne i
    exact disjoint_left.1 (Canon.FramedLink.disjoint_shadowRange h0 hij) hx (h ▸ hx)
  rw [Canon.FramedLink.numTrivial, ← ncard_image_of_injective _ hinj]
  congr 1
  ext C
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [connectedComponentIn_shadow hp hr h0 hi] at h ⊢
    exact ⟨i, (boundsSmoothDisk_shadowRange_iff hp hr h0 i).1 h, rfl⟩
  · rintro ⟨i, h, rfl⟩
    obtain ⟨x, hx⟩ := hne i
    exact ⟨⟨x, mem_iUnion.2 ⟨i, hx⟩, connectedComponentIn_shadow hp hr h0 hx⟩,
      (boundsSmoothDisk_shadowRange_iff hp hr h0 i).2 h⟩

/-- The multicurves agree. -/
theorem multicurveEquiv_eq_shadowMulticurve {c : Surface.SmoothMulticurveClass F}
    (hc : L.essentialShadow p ∈ c) :
    SimpleDiagram.multicurveEquiv F c = L.shadowMulticurve (𝓡∂ 2) p := by
  obtain ⟨D, -, hD, -⟩ := Canon.FramedLink.exists_essentialDiagram hp hr h0
  obtain ⟨hm, rfl⟩ := hc
  rw [Canon.FramedLink.shadowMulticurve_eq hD, ← SimpleDiagram.multicurveEquiv_mk D (by
    rw [hD]
    refine iUnion₂_subset fun i _ => ?_
    rintro _ ⟨t, rfl⟩
    exact hr.isInteriorPoint i t)]
  simp only [hD]

end Shadow

variable {R : Type*} [CommRing R] {A : Rˣ} (hp : IsLineFibred (𝓡∂ 2) I p) (w : TurnForms o.toOther)
  {L : Canon.FramedLink I M} {b : Fin L.numComponents → ℝ × ℝ → M}
  (hL : ∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = L.band i t)
  {K : _root_.Skein.FramedLink I M} {g : Surface.SmoothMulticurveClass F →₀ R}
include hp hL

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] hp in
/-- **The Kauffman bracket of a link without crossings.**  The state sum of the official bracket has
one term, the class of the shadow without its trivial circles. -/
theorem isKauffmanBracket_iff_of_crossings_eq_empty (hb : Export.IsRegularProjection o p K b)
    (h0 : L.shadowCrossings p = ∅) :
    Export.IsKauffmanBracket o p R A K b g ↔
      ∃ (h : ℤ) (c : Surface.SmoothMulticurveClass F), Export.IsFramingHalfTwists o p b h ∧
        Export.nonTrivialPart (⋃ i, L.shadowRange p i) ∈ c ∧ g = Finsupp.single c
          ((Export.framingFactor A h (Export.nonTrivialPart (⋃ i, L.shadowRange p i)) : R) *
            (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
              (Export.trivialCircles (⋃ i, L.shadowRange p i)).ncard) := by
  have hcur : ∀ i t, b i (t, 0) = L.curve i t := fun i t =>
    congrArg (fun v : TangentBundle I M => v.proj) (hL i t)
  have hdiag : ∀ {D : _root_.Skein.SurfaceDiagram (∅ : Set F)},
      Export.IsLinkDiagramOver o p (fun i t => b i (t, 0)) D →
        D.crossings = ∅ ∧ D.carrier = ⋃ i, L.shadowRange p i := fun {D} hD => by
    refine ⟨(Export.BracketWitness.shadow_of_linkDiagram hD).crossings_eq_empty ?_ hD.2.1 ?_
      (eq_empty_of_forall_notMem ?_), ?_⟩
    · simpa only [Export.IsVerticallyFibred, _root_.Skein.Fibred.IsSmoothlyFibred,
        _root_.Skein.Fibred.IsFibred, Export.BracketWitness.verticalChart_iff_fibreChart] using hb.1
    · simpa only [Export.HasRegularShadows, _root_.Skein.Fibred.IsRegularOver,
        Export.BracketWitness.verticalChart_iff_fibreChart, mem_univ, forall_const] using hb.2.2.2
    · rintro y ⟨i, j, s, t, hs, ht, hne⟩
      simp only [hcur] at hs ht
      refine h0.subset ⟨_, Canon.FramedLink.mem_image_iff.2 ⟨i, s, rfl⟩, _,
        Canon.FramedLink.mem_image_iff.2 ⟨j, t, rfl⟩, fun h => hne ?_, hs, ht⟩
      exact L.isFramedLinkBand.injective i j s t h
    · rw [hD.2.2.2.1]
      ext y
      simp [hcur, Canon.FramedLink.shadowRange]
  constructor
  · rintro ⟨-, D, h, s, res, cls, hD, hh, hs, hres, rfl⟩
    obtain ⟨hD0, hDc⟩ := hdiag hD
    obtain rfl : s = ∅ := by rw [← Finset.coe_eq_empty, hs, hD0]
    obtain ⟨⟨-, -, e, -, -, -, hout⟩, hcls⟩ := hres ∅ (by simp)
    have hc : (res ∅).carrier = ⋃ i, L.shadowRange p i :=
      (Set.ext fun q => hout q (by simp [hD0])).trans hDc
    rw [hc] at hcls
    refine ⟨h, cls ∅, hh, hcls, ?_⟩
    rw [Finset.powerset_empty, Finset.sum_singleton, hc]
    simp
  · rintro ⟨h, c, hh, hc, rfl⟩
    obtain ⟨D, -, hD, -⟩ := Checks.exists_isLinkDiagramOver_isFramingHalfTwists hb
    obtain ⟨hD0, hDc⟩ := hdiag hD
    refine ⟨hb, D, h, ∅, fun _ => D, fun _ => c, hD, hh, by simp [hD0], fun S hS => ?_, ?_⟩
    · obtain rfl : S = ∅ := by simpa using hS
      exact ⟨⟨by simp, hD0, fun x =>
        { toFun := 0, invFun := fun _ => x, source := ∅, target := ∅, map_source' := by simp
          map_target' := by simp, left_inv' := by simp, right_inv' := by simp
          open_source := isOpen_empty, open_target := isOpen_empty
          continuousOn_toFun := by simp, continuousOn_invFun := by simp },
        by simp [hD0], by simp [hD0], by simp [hD0], fun q _ => Iff.rfl⟩, hDc ▸ hc⟩
    · rw [Finset.powerset_empty, Finset.sum_singleton, hDc]
      simp

/-- **The two values of a link without crossings.**  Let the bands `b` leave the curves of `L` along
its vector field.  If the link of these bands has a regular projection without crossings, then it
has exactly one official Kauffman bracket, the value of `L` in the proofs divided by
`(-A³)^⌊k/2⌋`, where `k` is the number of essential one-sided circles of the shadow. -/
theorem isKauffmanBracket_iff_baseValue (hb : Export.IsRegularProjection o p K b)
    (h0 : L.shadowCrossings p = ∅) :
    Export.IsKauffmanBracket o p R A K b g ↔
      (((-(A ^ 3)) ^ (((Export.oneSidedCircles (L.essentialShadow p)).ncard : ℤ) / 2) : Rˣ) : R) •
          g.mapDomain (SimpleDiagram.multicurveEquiv F) = L.baseValue (𝓡∂ 2) A w p := by
  have hcur : (fun i t => b i (t, 0)) = L.curve := funext fun i => funext fun t =>
    congrArg (fun v : TangentBundle I M => v.proj) (hL i t)
  have hr : L.IsRegularShadow (𝓡∂ 2) p :=
    isRegularShadow_of_crossings_eq_empty hp hb.1 (hcur ▸ hb.2.2.2) h0
  have key : ∀ {h : ℤ} {c : Surface.SmoothMulticurveClass F}, Export.IsFramingHalfTwists o p b h →
      L.essentialShadow p ∈ c →
      (((-(A ^ 3)) ^ (((Export.oneSidedCircles (L.essentialShadow p)).ncard : ℤ) / 2) : Rˣ) : R) •
        (Finsupp.single c ((Export.framingFactor A h (L.essentialShadow p) : R) *
          (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ L.numTrivial p)).mapDomain
            (SimpleDiagram.multicurveEquiv F) = L.baseValue (𝓡∂ 2) A w p := by
    intro h c hh hc
    rw [Finsupp.mapDomain_single, Finsupp.smul_single,
      multicurveEquiv_eq_shadowMulticurve hp.contMDiff hr h0 hc, Canon.FramedLink.baseValue,
      halfTurns_eq_of_isFramingHalfTwists hp w hb.2.1.isBandGerm hL hh]
    congr 1
    rw [smul_eq_mul, ← mul_assoc, Export.framingFactor, ← Units.val_mul, ← zpow_add, add_sub_cancel,
      mul_comm]
  rw [isKauffmanBracket_iff_of_crossings_eq_empty hL hb h0,
    nonTrivialPart_shadow hp.contMDiff hr h0, ncard_trivialCircles_shadow hp.contMDiff hr h0]
  constructor
  · rintro ⟨h, c, hh, hc, rfl⟩
    exact key hh hc
  · intro hg
    obtain ⟨D, -, hD, -⟩ := Canon.FramedLink.exists_essentialDiagram hp.contMDiff hr h0
    obtain ⟨-, k, -, hk⟩ := Checks.exists_isLinkDiagramOver_isFramingHalfTwists hb
    have hm : Surface.IsSmoothMulticurve (L.essentialShadow p) := by
      rw [← hD]
      refine SimpleDiagram.isSmoothMulticurve_iff.2 ⟨D, rfl, hD.symm ▸ iUnion₂_subset fun i _ => ?_⟩
      rintro _ ⟨t, rfl⟩
      exact hr.isInteriorPoint i t
    have hc : L.essentialShadow p ∈ Surface.SmoothMulticurveClass.mk _ hm := ⟨hm, rfl⟩
    exact ⟨k, _, hk, hc, Finsupp.mapDomain_injective (SimpleDiagram.multicurveEquiv F).injective
      ((Units.isUnit _).smul_left_cancel.1 (hg.trans (key hk hc).symm))⟩

end Published2.Links.IntervalBundle
