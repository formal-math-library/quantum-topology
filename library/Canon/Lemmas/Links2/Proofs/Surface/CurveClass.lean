/-
Isotopy classes of smooth simple closed curves and of topological ones.
-/
import Canon.Lemmas.Links2.Proofs.Surface.SimpleClosedCurve
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.Component
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.NullCurve
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.OpenModel
import Canon.Lemmas.Surface.EndIsotopy
import Canon.Lemmas.Surface.FiniteOrderSimple.CollarSmoothing
import Canon.Lemmas.Surface.IsotopyOpens
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Other.Proofs.Lemmas.Manifold.Plane.Circle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscPositions
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Monomials
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.EndLoops
import Canon.Surface.CurveClass
import Canon.Surface.NielsenThurstonTypes.Proofs.Reducible.CurveMotion

/-!
# Isotopy classes of simple closed curves

`Canon.SimpleClosedCurve.IsotopyClass I M` is the set of smooth simple closed curves of `M`, two of
them being identified when a smooth family of simple closed curves leads from the one to the other.
The official `Surface.CurveClass M` is the set of all simple closed curves, two of them being
identified when an isotopy of `M` with compact support carries the one onto the other.  On an
oriented surface without boundary the two are the same.

## Main results

* `Published2.Links.Surface.isotopyClassEquiv`: on every oriented surface without boundary, the
  bijection that sends the class of a smooth curve to the class of its set of points.
* `Published2.Links.Surface.isIsotopic_iff`: two smooth curves are isotopic in the one sense exactly
  when they are in the other.
* `Published2.Links.Surface.exists_isotopic_range`: every simple closed curve is isotopic to a
  smooth one.
* `Published2.Links.Surface.isIsotopic_of_isHomotopicTo`: smooth curves that are freely homotopic up
  to direction are isotopic.
-/

open Set Function Metric Topology Surface
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Surface

open Canon hiding standardOrientation
open FurtherProofs.CurveIsotopy

section Push

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {G M : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [TopologicalSpace M] [ChartedSpace H' M] {f : G → M}

/-- The image of a smooth curve under an injective local diffeomorphism. -/
private def push (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f) (γ : SimpleClosedCurve I G) :
    SimpleClosedCurve J M :=
  γ.map hf.contMDiff hi fun x => (hf.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The points of the image of a curve. -/
private theorem range_push (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f)
    (γ : SimpleClosedCurve I G) : (push hf hi γ).range = f '' γ.range :=
  range_comp f γ.toFun

/-- The points of a lifted curve. -/
private theorem image_range_of_lift {γ : SimpleClosedCurve I G} {δ : SimpleClosedCurve J M}
    (h : ∀ t, f (γ t) = δ t) : f '' γ.range = δ.range := by
  rw [SimpleClosedCurve.range, ← range_comp]
  exact congrArg range (funext h)

/-- The image of a lifted curve. -/
private theorem push_of_lift (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f)
    {γ : SimpleClosedCurve I G} {δ : SimpleClosedCurve J M} (h : ∀ t, f (γ t) = δ t) :
    push hf hi γ = δ :=
  SimpleClosedCurve.ext_toFun (funext h)

/-- Isotopic curves have isotopic images. -/
private theorem isIsotopic_push (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f)
    {γ δ : SimpleClosedCurve I G} (h : γ.IsIsotopic δ) :
    (push hf hi γ).IsIsotopic (push hf hi δ) := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := h
  exact ⟨fun u => push hf hi (Φ u), hf.contMDiff.comp hΦ, congrArg (f ∘ ·) h0,
    by rw [range_push, range_push, h1]⟩

end Push

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A simple closed curve of an oriented surface is carried onto a smooth one by an isotopy with
compact support. -/
private theorem exists_smooth_isotopic (o : Manifold.Orientation (𝓡 2) F) {C : Set F}
    (hC : IsSimpleClosedCurve C) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, IsotopicWithCompactSupport C γ.range := by
  obtain ⟨η, hη, rfl⟩ := hC
  -- the curve is the middle of an open annulus, which is a sphere without two points
  obtain ⟨b, hb, hb0⟩ := FiniteOrderSimple.exists_collar o (γ₀ := ⟨η, hη.continuous⟩) hη
  let U : TopologicalSpace.Opens F := ⟨range b, hb.isOpen_range⟩
  let e : Circle × ℝ ≃ₜ U := hb.isEmbedding.toHomeomorph
  obtain ⟨-, P, -, -, -, hP, -⟩ := isOfType_circle_prod_real
  let V : TopologicalSpace.Opens (standard 0) :=
    ⟨(P : Set (standard 0))ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩
  have hV : IsOfType V 0 0 2 := ⟨Fin.elim0, P, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, hP, ⟨Homeomorph.setCongr (by simp [V])⟩⟩
  obtain ⟨Φ, -⟩ := exists_diffeomorph_of_isOfType_punctured (o.restrictOpens U)
    ((standardOrientation 0).restrictOpens V) (isOfType_circle_prod_real.of_homeomorph e) hV
  have : CompactSpace (standard 0) := isCompact_iff_compactSpace.1 (isCompact_standard 0)
  let f : Circle × ℝ ≃ₜ V := e.trans Φ.toHomeomorph
  let j : V → F := fun y => Φ.symm y
  have hjf : ∀ q, j (f q) = b q := fun q => congrArg Subtype.val (Φ.symm_apply_apply (e q))
  have hj : IsOpenEmbedding j :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp Φ.symm.toHomeomorph.isOpenEmbedding
  have hjl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ j :=
    U.isLocalDiffeomorph_val.comp Φ.symm.isLocalDiffeomorph
  -- there the curve is isotopic to a smooth one, and the isotopy is carried back
  obtain ⟨x, G, hG, h0, hfix, h1⟩ := exists_smooth_curve_of_opens V
    (C := range fun z => f (z, 0)) (P := (f '' univ ×ˢ Ioo (-1) 1)ᶜ)
    ⟨fun z => f (z, 0), f.isEmbedding.comp (isEmbedding_prodMkLeft 0), rfl⟩
    (f.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (range_subset_iff.2 fun z =>
      mem_image_of_mem f ⟨mem_univ _, by norm_num, by norm_num⟩))
  have hiso : IsotopicWithCompactSupport (range fun z => f (z, 0)) x.range :=
    ⟨G, hG, h0, ⟨f '' univ ×ˢ Icc (-1) 1, (isCompact_univ.prod isCompact_Icc).image f.continuous,
      fun t y hy => hfix t y fun h => hy (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) h)⟩,
      h1⟩
  refine ⟨push hjl hj.injective x, ?_⟩
  have := hiso.image_of_isOpenEmbedding hj
  rw [← range_comp] at this
  rw [range_push]
  convert this using 2
  ext z
  exact ((hjf (z, 0)).trans (hb0 z)).symm

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve is isotopic to its images under a smooth isotopy. -/
private theorem isIsotopic_of_image {U : Set F} {h : F → F} (hh : IsIsotopicToIdIn (𝓡 2) U h)
    {γ δ : SimpleClosedCurve (𝓡 2) F} (e : h '' γ.range = δ.range) : γ.IsIsotopic δ := by
  obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hh
  exact ⟨fun u => γ.mapDiffeomorph (Φ u),
    hΦ.comp (contMDiff_fst.prodMk (γ.contMDiff_toFun.comp contMDiff_snd)),
    funext fun t => h0 _, by rw [SimpleClosedCurve.range_mapDiffeomorph, e]⟩

variable [SecondCountableTopology F]

/-- A null-homotopic curve is isotopic to the small circles of an oriented chart. -/
private theorem exists_small_circles (o : ManifoldOrientation (𝓡 2) F)
    {c : SimpleClosedCurve (𝓡 2) F} {z : F} (h : LoopHomotopic c.toFun fun _ => z) :
    ∃ j : EuclideanSpace ℝ (Fin 2) → F, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j 0 ∧
      PreservesOrientationAt (Canon.standardOrientation 2) o j 0 ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ∃ d : SimpleClosedCurve (𝓡 2) F,
        d.range = j '' sphere 0 r ∧ c.IsIsotopic d := by
  obtain ⟨Ψ, hb, hΨ, hΨ', hs⟩ := exists_planeChart_of_null h
  have hl : ∀ z ∈ Ψ.source, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ Ψ z := fun z hz =>
    ⟨⟨Ψ.toPartialEquiv, Ψ.open_source, Ψ.open_target, hΨ, hΨ'⟩, hz, fun _ _ => rfl⟩
  let U : TopologicalSpace.Opens ℂ := ⟨Ψ.source, Ψ.open_source⟩
  have hU : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ fun z : U => Ψ z := fun z =>
    (U.isLocalDiffeomorph_val z).comp (hg := hl z z.2)
  -- the circles about the centre of the disc
  have hmem : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t, 0 + r * SimpleClosedCurve.unitCircle t ∈ Ψ.source :=
    fun r hr t => hb (by
      rw [mem_closedBall_zero_iff, zero_add, norm_mul, SimpleClosedCurve.norm_unitCircle, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2)
  have hcirc : ∀ r ∈ Ioc (0 : ℝ) 1, ∃ d : SimpleClosedCurve (𝓡 2) F,
      ∀ t, d t = Ψ (0 + r * SimpleClosedCurve.unitCircle t) := fun r hr => by
    obtain ⟨δ, hδ⟩ := exists_lift_curve U.isLocalDiffeomorph_val Subtype.val_injective
      (SimpleClosedCurve.roundCircle 0 r hr.1.ne') (by
        rintro _ ⟨t, rfl⟩
        exact ⟨⟨_, hmem r hr t⟩, rfl⟩)
    exact ⟨push hU (fun z w e => Subtype.ext (Ψ.injOn z.2 w.2 e)) δ, fun t => congrArg Ψ (hδ t)⟩
  have : Nonempty (SimpleClosedCurve (𝓡 2) F) := ⟨c⟩
  choose! d hd using hcirc
  have hrange : ∀ r ∈ Ioc (0 : ℝ) 1, (d r).range = Ψ '' sphere 0 r := fun r hr => by
    have hs : Surjective fun t : ℝ => 2 * Real.pi * t := fun x =>
      ⟨x / (2 * Real.pi), mul_div_cancel₀ x (by positivity)⟩
    rw [← abs_of_pos hr.1, ← range_circleMap, ← hs.range_comp, ← range_comp, abs_of_pos hr.1]
    exact congrArg range (funext fun t => (hd r hr t).trans
      (by simp [circleMap, SimpleClosedCurve.unitCircle]))
  have hiso : ∀ r ∈ Ioc (0 : ℝ) 1, c.IsIsotopic (d r) := fun r hr => by
    let ρ : ℝ → ℝ := fun u => 1 - (1 - r) * Real.smoothTransition u
    have hρ : ∀ u, ρ u ∈ Ioc (0 : ℝ) 1 := fun u => by
      have h0 := Real.smoothTransition.nonneg u
      have h1 := Real.smoothTransition.le_one u
      constructor <;> simp only [ρ] <;> nlinarith [hr.1, hr.2]
    refine (SimpleClosedCurve.IsIsotopic.of_range_eq (δ := d 1) ?_).trans
      ⟨fun u => d (ρ u), ?_, ?_, ?_⟩
    · rw [hrange 1 (by norm_num), hs]
    · have : (fun p : ℝ × ℝ => d (ρ p.1) p.2) =
          fun p => Ψ (0 + ρ p.1 * SimpleClosedCurve.unitCircle p.2) :=
        funext fun p => hd _ (hρ _) _
      rw [this]
      refine hΨ.comp_contMDiff ?_ fun p => hmem _ (hρ _) _
      have h1 : ContDiff ℝ ∞ ρ :=
        contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
      have h2 : ContDiff ℝ ∞ SimpleClosedCurve.unitCircle.toFun :=
        SimpleClosedCurve.unitCircle.contMDiff_toFun.contDiff
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (h1.comp contDiff_fst)).mul
        (h2.comp contDiff_snd))).contMDiff
    · simp [ρ]
    · simp [ρ]
  -- one of the chart and its mirror image is positive
  let L := Complex.orthonormalBasisOneI.repr
  have hj : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Ψ ∘ L.symm) 0 := by
    have hL : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ L.symm 0 :=
      L.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0
    exact hL.comp (g := Ψ) (hg := hl _ (hb (by simp)))
  have hjS : ∀ r, Ψ ∘ L.symm '' sphere 0 r = Ψ '' sphere 0 r := fun r => by
    rw [image_comp, L.symm.image_sphere, map_zero]
  by_cases ho : PreservesOrientationAt (Canon.standardOrientation 2) o (Ψ ∘ L.symm) 0
  · exact ⟨_, hj, ho, fun r hr => ⟨d r, (hrange r hr).trans (hjS r).symm, hiso r hr⟩⟩
  · refine ⟨_, (Cone.reflectPlane.toDiffeomorph.isLocalDiffeomorph 0).comp (g := Ψ ∘ L.symm)
      (hg := by simpa using hj), preservesOrientationAt_comp_reflectPlane hj ho,
      fun r hr => ⟨d r, ?_, hiso r hr⟩⟩
    have hR : Cone.reflectPlane.toDiffeomorph '' sphere 0 r = sphere 0 r :=
      (LinearIsometryEquiv.image_sphere _ 0 r).trans (by rw [map_zero])
    rw [hrange r hr, image_comp, hR, hjS]

/-- Null-homotopic smooth curves of a connected surface are isotopic. -/
private theorem isIsotopic_of_null [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} {y z : F} (ha : LoopHomotopic a.toFun fun _ => y)
    (hb : LoopHomotopic b.toFun fun _ => z) : a.IsIsotopic b := by
  obtain ⟨j, hj, hjo, hja⟩ := exists_small_circles o ha
  obtain ⟨k, hk, hko, hkb⟩ := exists_small_circles o hb
  obtain ⟨h, hh, hjk⟩ := exists_isCompactlyIsotopicToId_germs (n := 2) (F := F) (o := o)
    (p := euclideanOrientation 2) le_rfl (ι := Unit) (j := fun _ => j) (j' := fun _ => k)
    (fun _ => hj) (fun _ => hk) (fun _ => hjo) (fun _ => hko) (injective_of_subsingleton _)
    (injective_of_subsingleton _)
  obtain ⟨ε, hε, hεk⟩ := Metric.eventually_nhds_iff_ball.1 (hjk ())
  have hr : min (ε / 2) 1 ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, min_le_right _ _⟩
  obtain ⟨c, hc, hac⟩ := hja _ hr
  obtain ⟨d, hd, hbd⟩ := hkb _ hr
  refine (hac.trans (isIsotopic_of_image hh.isIsotopicToIdIn_univ ?_)).trans hbd.symm
  rw [hc, hd, ← image_comp]
  exact image_congr fun v hv => hεk v (mem_ball_zero_iff.2 <|
    (mem_sphere_zero_iff_norm.1 hv).trans_lt <| (min_le_left _ _).trans_lt (half_lt_self hε))

/-- Smooth simple closed curves of an oriented surface that are freely homotopic up to direction are
isotopic. -/
theorem isIsotopic_of_isHomotopicTo (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (h : IsHomotopicTo a b) : a.IsIsotopic b := by
  by_cases hn : ∃ z, LoopHomotopic a.toFun fun _ => z
  · obtain ⟨z, H, hH, h0, h1, hp⟩ := hn
    obtain ⟨V, hVc, hV, a', b', ha', hb', h'⟩ := exists_component h
    have hHV : range H ⊆ V := hV _ (isPreconnected_range hH)
      ⟨_, mem_range_self (0, 0), by rw [h0, ← ha']; exact (a' 0).2⟩
    have hz : z ∈ V := by
      rw [← show H (1, 0) = z from h1 0]
      exact hHV (mem_range_self _)
    have hval : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : V → F) := V.isLocalDiffeomorph_val
    have ha : LoopHomotopic a'.toFun fun _ => (⟨z, hz⟩ : V) :=
      loopHomotopic_lift hval Subtype.val_injective hH (fun t => (h0 t).trans (ha' t).symm) h1 hp
        fun q => ⟨⟨_, hHV (mem_range_self q)⟩, rfl⟩
    obtain ⟨w, hb⟩ : ∃ w, LoopHomotopic b'.toFun fun _ => w := by
      by_contra hb
      exact h'.not_null (not_exists.1 hb) _ ha
    have := isIsotopic_push hval Subtype.val_injective (isIsotopic_of_null (o.restrict V) ha hb)
    rwa [push_of_lift hval Subtype.val_injective ha', push_of_lift hval _ hb'] at this
  · obtain ⟨h, hh, e⟩ := exists_isotopy_of_homotopic o isOpen_univ (subset_univ _) (subset_univ _) h
      (not_exists.1 hn) fun x hx => absurd (mem_univ x) hx
    exact isIsotopic_of_image hh e

section Surface

/-- An isotopy restricts to an open part that contains its support. -/
private theorem isotopicWithCompactSupport_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {j : Y → X} (hj : IsOpenEmbedding j) {K : Set X} (hK : IsCompact K)
    (hKj : K ⊆ range j)
    {h : unitInterval → X ≃ₜ X} (hc : Continuous fun p : unitInterval × X => h p.1 p.2)
    (h0 : h 0 = Homeomorph.refl X) (hfix : ∀ t, ∀ x ∉ K, h t x = x) {S T : Set Y}
    (hST : h 1 '' (j '' S) = j '' T) : IsotopicWithCompactSupport S T := by
  let U : TopologicalSpace.Opens X := ⟨range j, hj.isOpen_range⟩
  let e : Y ≃ₜ U := hj.isEmbedding.toHomeomorph
  have := (IsotopicWithCompactSupport.of_opens (U := U) h hc h0 hK hKj hfix (e '' S)).image e.symm
  convert this using 1
  · exact (e.toEquiv.symm_image_image S).symm
  · rw [← e.toEquiv.symm_image_image T]
    refine congrArg (e.symm '' ·) (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨_, ⟨s, hs, rfl⟩, hsy⟩ := hST.superset (mem_image_of_mem j hy)
      exact ⟨e s, mem_image_of_mem e hs, hsy⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, hsx⟩
      obtain ⟨y, hy, hyx⟩ := hST.subset (mem_image_of_mem _ (mem_image_of_mem j hs))
      exact ⟨y, hy, Subtype.ext (hyx.trans hsx)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The simple closed curves of an oriented surface are isotopic to smooth ones. -/
theorem exists_isotopic_range (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I M)
    {C : Set M} (hC : IsSimpleClosedCurve C) :
    ∃ γ : SimpleClosedCurve I M, IsotopicWithCompactSupport C γ.range := by
  obtain ⟨η, hη, rfl⟩ := hC
  obtain ⟨F, _, _, _, _, _, oF, f, hf, hi, hr⟩ := exists_openModel hE o
    (isCompact_range hη.continuous) fun x _ => BoundarylessManifold.isInteriorPoint
  have hfo := hf.isOpenEmbedding hi
  choose ξ hξ using fun z => hr (mem_range_self z)
  have hξη : f ∘ ξ = η := funext hξ
  obtain ⟨γ, hγ⟩ := exists_smooth_isotopic (.ofOther oF) (C := range ξ) ⟨ξ, .of_comp
    (hfo.isEmbedding.continuous_iff.2 (hξη ▸ hη.continuous)) hfo.continuous (hξη ▸ hη), rfl⟩
  refine ⟨push hf hi γ, ?_⟩
  rw [range_push, ← hξη, range_comp]
  exact hγ.image_of_isOpenEmbedding hfo

/-- Two smooth simple closed curves of an oriented surface without boundary are isotopic through
smooth curves exactly when an isotopy of the surface with compact support carries the one onto the
other. -/
theorem isIsotopic_iff (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I M)
    {γ δ : SimpleClosedCurve I M} :
    γ.IsIsotopic δ ↔ IsotopicWithCompactSupport γ.range δ.range := by
  constructor
  · rintro ⟨Φ, hΦ, h0, h1⟩
    let a := Real.smoothTransition
    have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff
    have hK : IsCompact ((fun p : ℝ × ℝ => Φ p.1 p.2) '' Icc 0 1 ×ˢ Icc 0 1) :=
      (isCompact_Icc.prod isCompact_Icc).image hΦ.continuous
    obtain ⟨F, _, _, _, _, _, oF, f, hf, hi, hr⟩ := exists_openModel hE o hK
      fun x _ => BoundarylessManifold.isInteriorPoint
    have hΦr : ∀ u, (Φ (a u)).range ⊆ range f := fun u => by
      rintro _ ⟨t, rfl⟩
      refine hr ⟨(a u, Int.fract t), ⟨⟨Real.smoothTransition.nonneg u,
        Real.smoothTransition.le_one u⟩, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      simpa using (Φ (a u)).periodic.sub_int_mul_eq (x := t) ⌊t⌋
    choose Ψ hΨ using fun u => exists_lift_curve hf hi (Φ (a u)) (hΦr u)
    have : Nonempty F := ⟨Ψ 0 0⟩
    obtain ⟨g, hg, hgl⟩ := exists_leftInverse hf hi
    have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ fun p : ℝ × ℝ => Ψ p.1 p.2 := by
      have e : (fun p : ℝ × ℝ => Ψ p.1 p.2) = g ∘ fun p => Φ (a p.1) p.2 :=
        funext fun p => by rw [comp_apply, ← hΨ, hg]
      rw [e]
      refine fun p => ContMDiffAt.comp p ?_ (hΦ.comp ((ha.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd) p)
      rw [← hΨ]
      exact (hgl _).contMDiffAt
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
    obtain ⟨h, hh, ht⟩ := SimpleClosedCurve.exists_isCompactlyIsotopicToId_of_family oF hs 1
    have hiso := (CurveClass.mk_eq_mk_iff.1 ((Ψ 0).curveClass_eq_of_image hh (δ := Ψ 1) (by
      rw [SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext ht)))).image_of_isOpenEmbedding (hf.isOpenEmbedding hi)
    rwa [image_range_of_lift (hΨ 0), image_range_of_lift (hΨ 1),
      show a 0 = 0 from Real.smoothTransition.zero, show a 1 = 1 from Real.smoothTransition.one, h1,
      SimpleClosedCurve.range, h0] at hiso
  · rintro ⟨h, hc, h0, ⟨S, hS, hfix⟩, him⟩
    obtain ⟨F, _, _, _, _, _, oF, f, hf, hi, hr⟩ := exists_openModel hE o
      ((hS.union (isSimpleClosedCurve_range γ).isCompact).union
        (isSimpleClosedCurve_range δ).isCompact)
      fun x _ => BoundarylessManifold.isInteriorPoint
    obtain ⟨γ', hγ⟩ := exists_lift_curve hf hi γ fun x hx => hr (.inl (.inr hx))
    obtain ⟨δ', hδ⟩ := exists_lift_curve hf hi δ fun x hx => hr (.inr hx)
    have hiso : IsotopicWithCompactSupport γ'.range δ'.range :=
      isotopicWithCompactSupport_preimage (hf.isOpenEmbedding hi) hS
        (fun x hx => hr (.inl (.inl hx))) hc h0 hfix
        (by rw [image_range_of_lift hγ, image_range_of_lift hδ, him])
    have := isIsotopic_push hf hi (isIsotopic_of_isHomotopicTo oF
      (SimpleClosedCurve.exists_loopHomotopic_of_curveClass_eq (CurveClass.mk_eq_mk_iff.2 hiso)))
    rwa [push_of_lift hf hi hγ, push_of_lift hf hi hδ] at this

/-- On an oriented surface without boundary, the isotopy classes of smooth simple closed curves
(`Canon.SimpleClosedCurve.IsotopyClass`) are the official isotopy classes of simple closed curves
(`Surface.CurveClass`): a smooth curve goes to its set of points. -/
def isotopyClassEquiv (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I M) :
    SimpleClosedCurve.IsotopyClass I M ≃ CurveClass M :=
  .ofBijective (Quot.lift (fun γ => CurveClass.mk γ.range (isSimpleClosedCurve_range γ))
      fun _ _ h => CurveClass.mk_eq_mk_iff.2 ((isIsotopic_iff hE o).1 h)) <| by
    constructor
    · rintro ⟨γ⟩ ⟨δ⟩ h
      exact Quot.sound ((isIsotopic_iff hE o).2 (CurveClass.mk_eq_mk_iff.1 h))
    · intro c
      obtain ⟨C, hC, rfl⟩ := c.exists_mk
      obtain ⟨γ, hγ⟩ := exists_isotopic_range hE o hC
      exact ⟨Quot.mk _ γ, CurveClass.mk_eq_mk_iff.2 hγ.symm⟩

/-- The class of a smooth curve corresponds to the class of its set of points. -/
@[simp]
theorem isotopyClassEquiv_mk (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I M)
    (γ : SimpleClosedCurve I M) :
    isotopyClassEquiv hE o (Quot.mk _ γ) = CurveClass.mk γ.range (isSimpleClosedCurve_range γ) :=
  rfl

end Surface

end Published2.Links.Surface
