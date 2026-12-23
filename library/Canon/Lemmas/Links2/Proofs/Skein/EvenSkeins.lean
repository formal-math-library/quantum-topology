/-
Even simple diagrams and even skeins, in the proofs and officially.
-/
import Canon.Lemmas.Checks.SurfaceCurves.ModTwoDegree
import Canon.Lemmas.Links2.Proofs.Skein.CurveClass
import Canon.Lemmas.Links2.Proofs.Surface.CurveClass
import Canon.Lemmas.Skein.Centre.WildSets
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurveTransparency
import Canon.Lemmas.Skein.ChebyshevFrobenius.EvenCrossings
import Canon.Lemmas.Skein.ChebyshevFrobenius.LevelTransverseFinite
import Canon.Other.Proofs.Lemmas.Skein.Transverse
import Canon.Other.Proofs.Skein.ChebyshevFrobenius
import Canon.Skein.Even

/-!
# Even skeins

In the proofs a simple diagram is even if every smooth curve transverse to it meets it in an even
number of points.  Officially its geometric intersection number with every simple closed curve is to
be even.  On an oriented surface without boundary the two agree, and so do the spans of the even
diagrams in the skein algebra.

## Main results

* `Published2.Links.EvenSkeins.isEven_iff`: the even simple diagrams.
* `Published2.Links.EvenSkeins.map_evenSkeins`: the even skeins.
-/

noncomputable section

open Set Function Topology Surface Skein
open scoped Manifold ContDiff

namespace Published2.Links.EvenSkeins

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- At a common point of two transverse curves some chart off a given closed set shows them as the
two axes. -/
theorem exists_axes (hE : Module.finrank ℝ E = 2) {γ c : ℝ → F} (hγ : KCF.IsLoop I γ)
    (hc : KCF.IsLoop I c) {t t' : ℝ} (h : γ t = c t') (htr : KCF.IsTransverseAt I γ c t t')
    {L : Set F} (hL : IsClosed L) (hcL : c t' ∉ L) :
    ∃ e : OpenPartialHomeomorph F ℂ, c t' ∈ e.source ∧ e (c t') = 0 ∧ Disjoint e.source L ∧
      ∀ y ∈ e.source, (y ∈ range γ ↔ (e y).im = 0) ∧ (y ∈ range c ↔ (e y).re = 0) := by
  obtain ⟨ψ, a₀, ha₀, hψ, hd, hinj, hint, hl, hr⟩ := KCF.exists_chart_of_isTransverseAt hE
    hγ.contMDiff hc.contMDiff h (hγ.isInteriorPoint _) htr
  obtain ⟨a, hch⟩ := KCF.exists_isCrossingChart hγ hc ha₀ hψ hd hinj hint hl hr
  have hφ : IsOpenEmbedding (ψ ∘ Complex.equivRealProdCLM) :=
    .of_continuous_injective_isOpenMap (hψ.continuous.comp Complex.equivRealProdCLM.continuous)
      (hinj.comp Complex.equivRealProdCLM.injective)
      ((IsLocalDiffeomorph.isOpenMap fun p => KCF.isLocalDiffeomorphAt_of_injective_mfderiv hE hψ
        (hd p)).comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap)
  let B : Set ℂ := {z | |z.re| < a} ∩ {z | |z.im| < a}
  have hB : IsOpen B := (isOpen_lt (continuous_abs.comp Complex.continuous_re)
    continuous_const).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  let e := (hφ.toOpenPartialHomeomorph _).symm.restrOpen
    ((ψ ∘ Complex.equivRealProdCLM) '' B ∩ Lᶜ) ((hφ.isOpenMap _ hB).inter hL.isOpen_compl)
  have hs : e.source = range (ψ ∘ Complex.equivRealProdCLM) ∩
      ((ψ ∘ Complex.equivRealProdCLM) '' B ∩ Lᶜ) := by
    rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
  have he : ∀ z, e (ψ (z.re, z.im)) = z := fun z => hφ.toOpenPartialHomeomorph_left_inv _
  have h0 : ψ ((0 : ℂ).re, (0 : ℂ).im) = c t' := by
    simpa using hch.map_right 0 (by simpa using hch.pos.le)
  refine ⟨e, ?_, h0 ▸ he 0, ?_, ?_⟩
  · rw [hs]
    exact ⟨⟨0, h0⟩, ⟨0, by simp [B, hch.pos], h0⟩, hcL⟩
  · exact disjoint_left.2 fun y hy => (hs ▸ hy).2.2
  · intro y hy
    rw [hs] at hy
    obtain ⟨-, ⟨z, ⟨hz1, hz2⟩, rfl⟩, -⟩ := hy
    have hz : ((z.re, z.im) : ℝ × ℝ) ∈ Icc (-a) a ×ˢ Icc (-a) a :=
      ⟨abs_le.1 (le_of_lt hz1), abs_le.1 (le_of_lt hz2)⟩
    show (ψ (z.re, z.im) ∈ _ ↔ (e (ψ (z.re, z.im))).im = 0) ∧
      (ψ (z.re, z.im) ∈ _ ↔ (e (ψ (z.re, z.im))).re = 0)
    rw [he]
    constructor
    · constructor
      · rintro ⟨s, hs⟩
        obtain ⟨k, hk⟩ := hch.left_mem s (hs ▸ mem_image_of_mem ψ hz)
        have h1 := hγ.apply_add_intCast (t + (s - t - k)) k
        rw [add_assoc, sub_add_cancel, add_sub_cancel, ← hch.map_left _ hk, hs] at h1
        exact congrArg Prod.snd (hinj h1)
      · intro h
        rw [h, hch.map_left _ (le_of_lt hz1)]
        exact mem_range_self _
    · constructor
      · rintro ⟨s, hs⟩
        obtain ⟨k, hk⟩ := hch.right_mem s (hs ▸ mem_image_of_mem ψ hz)
        have h1 := hc.apply_add_intCast (t' + (s - t' - k)) k
        rw [add_assoc, sub_add_cancel, add_sub_cancel, ← hch.map_right _ hk, hs] at h1
        exact congrArg Prod.fst (hinj h1)
      · intro h
        rw [h, hch.map_right _ (le_of_lt hz2)]
        exact mem_range_self _

variable [BoundarylessManifold I F]

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- The smooth simple closed curves of the proofs are the official loops. -/
theorem isLoop (γ : Canon.SimpleClosedCurve I F) : KCF.IsLoop I γ where
  contMDiff := γ.contMDiff_toFun
  periodic := γ.periodic
  mfderiv_ne_zero t h := γ.immersion t (by rw [h]; rfl)
  eq_add_int := γ.injective_mod
  isInteriorPoint _ := BoundarylessManifold.isInteriorPoint

/-- A smooth curve transverse to a simple diagram meets it in a number of points that has the parity
of their geometric intersection number. -/
theorem exists_geometricIntersection_and_even (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) (D : Canon.SimpleDiagram I F) {β : Canon.SimpleClosedCurve I F}
    (h : ∀ i, (D.component i).IsTransverse β) :
    ∃ m : ℕ, geometricIntersection D.support β.range = m ∧
      Even ((D.support ∩ β.range).ncard + m) := by
  have hγ := fun i => isLoop (D.component i)
  obtain ⟨f, hone, hsign⟩ := KCF.exists_collapse_of_isLoop hE o hγ D.disjoint
  let δ : C(Circle, F) := ⟨Surface.onCircle β, (Surface.contMDiff_onCircle β).continuous⟩
  have hδ : Injective δ := Surface.injective_onCircle β
  have hδr : range δ = β.range := Surface.range_onCircle β
  have hchart : ∀ x ∈ D.support ∩ range δ, ∃ e : OpenPartialHomeomorph F ℂ,
      x ∈ e.source ∧ e x = 0 ∧ e '' (D.support ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (range δ ∩ e.source) = {z | z.re = 0} ∩ e.target := by
    rw [hδr]
    rintro _ ⟨hx, t', rfl⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
    have hL : IsClosed (⋃ j ∈ {j | j ≠ i}, (D.component j).range) :=
      (toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => (hγ j).isCompact_range.isClosed
    obtain ⟨e, he, he0, heL, hea⟩ := exists_axes hE (hγ i) (isLoop β) ht
      (LinearIndependent.pair_iff.1
        ((Canon.SimpleClosedCurve.isTransverse_iff_linearIndependent hE).1 (h i) t t' ht)) hL
      fun h => by
        obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (D.disjoint hj) hmem ⟨t, ht⟩
    refine ⟨e, he, he0, (MarkedSurface.image_inter_source_eq_iff e).2 fun y hy =>
        Iff.trans ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, h⟩⟩ (hea y hy).1,
      (MarkedSurface.image_inter_source_eq_iff e).2 fun y hy => (hea y hy).2⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact (disjoint_left.1 heL hy (mem_iUnion₂.2 ⟨j, hji, hj⟩)).elim
  have hK : IsCompact D.support := isCompact_iUnion fun i => (hγ i).isCompact_range
  have hfin := finite_inter_of_forall_exists_chart hK (isCompact_range δ.continuous).isClosed hchart
  rw [← hδr]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1
    ((geometricIntersection_le_encard_inter_self _ _).trans_lt hfin.encard_lt_top).ne
  refine ⟨m, hm.symm, even_ncard_inter_add_of_geometricIntersection
    (fun p hp => KCF.planarAt_iUnion_range hE o hγ D.disjoint hp) hone hsign hδ hfin
    (fun ζ hζ => ?_) hm.symm⟩
  have hopen : IsOpen {x | 0 < ((f x : Circle) : ℂ).re} :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_subtype_val.comp f.continuous))
  have hζ1 : f (δ ζ) = 1 := hone.subset hζ
  exact Checks.sign_changes_of_chart hδ (hchart _ ⟨hζ, mem_range_self ζ⟩)
    (σ := fun x => ((f x : Circle) : ℂ).im)
    (Complex.continuous_im.comp (continuous_subtype_val.comp f.continuous))
    (Filter.mem_of_superset (hopen.mem_nhds (by simp [hζ1])) fun x hx =>
      (Set.ext_iff.1 hone x).trans (Checks.eq_one_iff_im_eq_zero hx)) (hsign _ hζ)

/-- An official loop is a smooth simple closed curve of the proofs. -/
def ofLoop {γ : ℝ → F} (h : KCF.IsLoop I γ) : Canon.SimpleClosedCurve I F where
  toFun := γ
  contMDiff_toFun := h.contMDiff
  periodic := h.periodic
  injective_mod := h.eq_add_int
  immersion t e := h.mfderiv_ne_zero t (ContinuousLinearMap.ext_ring e)

/-- Every smooth curve is isotopic to one that is transverse to a given simple diagram. -/
theorem exists_isotopic_isTransverse (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I F)
    (D : Canon.SimpleDiagram I F) (β : Canon.SimpleClosedCurve I F) :
    ∃ c : Canon.SimpleClosedCurve I F, (∀ i, (D.component i).IsTransverse c) ∧
      IsotopicWithCompactSupport β.range c.range := by
  obtain ⟨τ, hτ, hcore⟩ := KCF.exists_isBandFamily_of_isLoop hE o (isLoop β)
  obtain ⟨v, hv, htr⟩ := KCF.exists_level_forall_isTransverseAt hE hτ fun i =>
    isLoop (D.component i)
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσv : ∀ u, |σ u * v| ≤ 1 := fun u => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact mul_le_one₀ (Real.smoothTransition.le_one u) (abs_nonneg v) hv.le
  let Φ : ℝ → Canon.SimpleClosedCurve I F := fun u => ofLoop (KCF.isLoop_level hτ (hσv u))
  have h1 : (Φ 1).toFun = fun t => τ (t, v) := funext fun t => by
    show τ (t, σ 1 * v) = _
    rw [show σ 1 = 1 from Real.smoothTransition.one, one_mul]
  refine ⟨Φ 1, fun i => ?_, (Surface.isIsotopic_iff hE o).1 ⟨Φ, ?_, ?_, rfl⟩⟩
  · refine (Canon.SimpleClosedCurve.isTransverse_iff_linearIndependent hE).2 fun t t' h => ?_
    have h' : τ (t', v) = D.component i t := (congrFun h1 t').symm.trans h.symm
    have hv' : (Φ 1).velocity t' = KCF.velocity I (fun t => τ (t, v)) t' := by
      rw [Canon.SimpleClosedCurve.velocity, h1]
      rfl
    rw [hv']
    exact LinearIndependent.pair_iff.2 fun x y hxy => (htr i t' t h' y x (by rwa [add_comm])).symm
  · show ContMDiff _ _ _ fun p : ℝ × ℝ => τ (p.2, σ p.1 * v)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (p.2, σ p.1 * v) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_snd.prodMk ((hσ.comp contDiff_fst).mul contDiff_const)).contMDiff
    exact (hτ.1 0).comp h2
  · funext t
    show τ (t, σ 0 * v) = _
    rw [show σ 0 = 0 from Real.smoothTransition.zero, zero_mul, hcore]

/-- **Even simple diagrams.**  A simple diagram of an oriented surface without boundary is even in
the sense of the proofs, with respect to transverse smooth curves, exactly when its set of points is
an official even diagram. -/
theorem isEven_iff (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I F)
    (D : Canon.SimpleDiagram I F) : D.IsEven ↔ IsEvenDiagram D.support := by
  constructor
  · intro h
    refine ⟨⟨_, _, fun i => ⟨Surface.isSimpleClosedCurve_range _, D.not_boundsDisc i⟩, D.disjoint,
      rfl⟩, fun B hB => ?_⟩
    obtain ⟨γ, hγ⟩ := Surface.exists_isotopic_range hE o hB
    obtain ⟨c, hc, hγc⟩ := exists_isotopic_isTransverse hE o D γ
    obtain ⟨m, hm, hm'⟩ := exists_geometricIntersection_and_even hE o D hc
    refine ⟨m, (Nat.even_add.1 hm').1 (h c hc), ?_⟩
    rw [geometricIntersection_congr_right _ hγ, geometricIntersection_congr_right _ hγc, hm]
  · intro h β hβ
    obtain ⟨m, hm, hm'⟩ := exists_geometricIntersection_and_even hE o D hβ
    obtain ⟨k, hk, hk'⟩ := h.2 _ (Surface.isSimpleClosedCurve_range β)
    obtain rfl : k = m := by exact_mod_cast hk'.symm.trans hm
    exact (Nat.even_add.1 hm').2 hk

/-- **Even skeins.**  On an oriented surface without boundary the isomorphism of the skein algebras
takes the span of the even simple diagrams to the official submodule of the even skeins. -/
theorem map_evenSkeins [SecondCountableTopology F] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) :
    (Canon.evenSkeins o.toOther R A).map
      (SkeinBoundary.algebraEquiv o hE R A).toLinearMap = evenSubmodule o R A := by
  rw [Canon.evenSkeins, Submodule.map_span, ← image_comp]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨D, hD, rfl⟩
    exact ⟨D.support, (isEven_iff hE o D).1 hD,
      (SkeinBoundary.algebraEquiv_diagram o hE R A D).symm⟩
  · rintro _ ⟨α, hα, rfl⟩
    suffices h : ∃ D : Canon.SimpleDiagram I F, D.IsEven ∧
        curveClass o R A D.support = curveClass o R A α by
      obtain ⟨D, hD, h⟩ := h
      exact Submodule.subset_span ⟨D, hD, (SkeinBoundary.algebraEquiv_diagram o hE R A D).trans h⟩
    rcases curveClass_eq_one_or_exists_isLoop o R A α with h1 | ⟨n, γ, hγ, hd, hU⟩
    · have h : (Canon.SimpleDiagram.empty I F).support = ∅ :=
        iUnion_eq_empty.2 fun i => Fin.elim0 i
      refine ⟨.empty I F, fun β _ => by simp [h], ?_⟩
      rw [h, h1]
      exact curveClass_eq_mk_of_coe_eq o R A (L := ∅) (by simp)
    · rw [inwardCopy_of_boundaryless] at hU
      obtain ⟨m, c, hc, hcd, hαc⟩ := hα.1
      let D : Canon.SimpleDiagram I F := ⟨n, fun i => ofLoop (hγ i), hd, fun i hb => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 ((hU.symm.trans hαc).subset (mem_iUnion.2 ⟨i, 0, rfl⟩))
        refine (hc j).2 ?_
        have h1 := connectedComponentIn_iUnion_of_mem (fun j => (hc j).1.isConnected.isPreconnected)
          (fun j => (hc j).1.isCompact.isClosed) hcd hj
        have h2 := connectedComponentIn_iUnion_of_mem (c := fun i => range (γ i)) (fun i =>
          isPreconnected_range (hγ i).contMDiff.continuous)
          (fun i => (hγ i).isCompact_range.isClosed) hd (i := i) (p := γ i 0) ⟨0, rfl⟩
        rw [← h1, ← hαc, hU, h2]
        exact hb⟩
      have hD : D.support = α := hU.symm
      exact ⟨D, (isEven_iff hE o D).2 (hD ▸ hα), by rw [hD]⟩

end Published2.Links.EvenSkeins
