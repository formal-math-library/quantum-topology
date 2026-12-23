/-
Mapping classes with a periodic curve: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Checks.Surface.Proofs.FiniteMarking
import Canon.Lemmas.Links2.Proofs.Surface.CurveClass
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Surface.PeripheralAroundLoop
import Canon.Other.Proofs.Manifold.Surface.PseudoAnosov
import Canon.Published2.MappingClass.PeriodicCurve

/-!
# Mapping classes with a periodic curve

In the proofs `Canon.HasPeriodicCurve` is about smooth curves with their parameters, smooth families
of them, and discs and annuli in the surface with its marked points.  The official
`Published2.MappingClass.HasPeriodicCurve` is about subsets of the surface without these points and
isotopies through embeddings.  On closed oriented surfaces with finitely many marked points both
say the same.

## Main results

* `Published2.Links.PeriodicCurve.hasPeriodicCurve_iff`: the two notions agree.
* `Published2.Links.PeriodicCurve.isIsotopic_iff_isotopicB`,
  `Published2.Links.PeriodicCurve.isIsotopicRel_iff`: isotopy through smooth curves and through
  embeddings.
* `Published2.Links.PeriodicCurve.isEssentialRel_iff`: essential curves.
-/

open Set Function Topology Canon
open scoped Manifold ContDiff

namespace Published2.Links.PeriodicCurve

open FurtherProofs.CurveIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]

/-- On an oriented surface without boundary, smooth simple closed curves are isotopic through smooth
curves exactly when their sets of points are isotopic through embeddings. -/
theorem isIsotopic_iff_isotopicB (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    {γ δ : SimpleClosedCurve I S} : γ.IsIsotopic δ ↔ Surface.IsotopicB γ.range δ.range := by
  constructor
  · intro h
    obtain ⟨h, hc, h0, -, h1⟩ := (Links.Surface.isIsotopic_iff hE o).1 h
    exact .of_ambientIsotopic ⟨h, hc, h0, h1⟩
  · rintro ⟨F, hF, hemb, h0, h1⟩
    have hγ : Continuous fun t => (⟨γ t, t, rfl⟩ : γ.range) :=
      γ.contMDiff_toFun.continuous.subtype_mk _
    have hp : ∀ s t, F (s, ⟨γ (t + 1), t + 1, rfl⟩) = F (s, ⟨γ t, t, rfl⟩) := fun s t =>
      congrArg (fun x => F (s, x)) (Subtype.ext (γ.periodic t))
    -- the curves are homotopic up to direction
    obtain ⟨ε, hε, h⟩ := Surface.LoopHomotopic.of_range_subset_range
      (α := fun t => F (1, ⟨γ t, t, rfl⟩)) (β := δ.toFun) (by fun_prop) (hp 1)
      (fun t t' e => γ.injective_mod t t' (congrArg Subtype.val ((hemb 1).injective e)))
      δ.contMDiff_toFun.continuous δ.periodic δ.injective_mod
      (range_subset_iff.2 fun t => h1.subset ⟨_, rfl⟩)
    have h' : Surface.LoopHomotopic γ.toFun fun t => F (1, ⟨γ t, t, rfl⟩) :=
      ⟨fun p => F (projIcc 0 1 zero_le_one p.1, ⟨γ p.2, p.2, rfl⟩),
        hF.comp ((continuous_projIcc.comp continuous_fst).prodMk (hγ.comp continuous_snd)),
        fun t => by simpa using h0 _, fun t => by simp, fun s t => hp _ t⟩
    obtain ⟨η, hη, η0, η1, ηp⟩ := h'.trans h
    beta_reduce at η1
    -- this happens in an open surface of the lowest universe
    have hK : IsCompact (η '' Icc 0 1 ×ˢ Icc 0 1) :=
      (isCompact_Icc.prod isCompact_Icc).image hη
    obtain ⟨F', _, _, _, _, _, oF, f, hf, hi, hr⟩ := exists_openModel hE o hK fun x _ =>
      BoundarylessManifold.isInteriorPoint
    have hr' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, η (s, t) ∈ range f := fun s hs t => by
      have := (show Function.Periodic (fun t => η (s, t)) 1 from ηp s).sub_int_mul_eq (x := t) ⌊t⌋
      rw [← show η (s, t - ⌊t⌋ * 1) = η (s, t) from this, mul_one]
      exact hr ⟨_, ⟨hs, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩
    obtain ⟨a, ha⟩ := exists_lift_curve hf hi γ fun x ⟨t, ht⟩ =>
      ht ▸ η0 t ▸ hr' 0 (left_mem_Icc.2 zero_le_one) t
    obtain ⟨b, hb⟩ := exists_lift_curve hf hi δ fun x ⟨t, ht⟩ => by
      have h1 := hr' 1 (right_mem_Icc.2 zero_le_one) (ε * t)
      rw [η1, ← mul_assoc, show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul] at h1
      exact ht ▸ h1
    have hab : a.IsIsotopic b := Links.Surface.isIsotopic_of_isHomotopicTo oF ⟨ε, hε,
      loopHomotopic_lift hf hi (η := fun p => η (projIcc 0 1 zero_le_one p.1, p.2)) (by fun_prop)
        (fun t => by simp [η0, ha]) (fun t => by simp [η1, hb]) (fun s t => ηp _ t)
        fun q => hr' _ (Subtype.mem _) _⟩
    have := ((Links.Surface.isIsotopic_iff finrank_euclideanSpace_fin (.ofOther oF)).1
      hab).image_of_isOpenEmbedding (hf.isOpenEmbedding hi)
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp, ← range_comp,
      show f ∘ a = γ from funext ha, show f ∘ b = δ from funext hb] at this
    exact (Links.Surface.isIsotopic_iff hE o).2 this

variable {P : Set S}

/-- Let `c` and `d` be smooth curves off a closed set of marked points.  They are isotopic through
smooth curves off the marked points exactly when their sets of points are isotopic through
embeddings there. -/
theorem isIsotopicRel_iff (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    (hP : IsClosed P) {c d : SimpleClosedCurve I S} (hc : Disjoint c.range P)
    (hd : Disjoint d.range P) :
    c.IsIsotopicRel d P ↔
      Surface.IsotopicB (Subtype.val ⁻¹' c.range : Set ↥(I.interior S \ P))
        (Subtype.val ⁻¹' d.range) := by
  let U : TopologicalSpace.Opens S :=
    ⟨I.interior S \ P, (I.isOpen_interior (n := ∞) (by simp)).sdiff hP⟩
  have hU : ∀ {a : SimpleClosedCurve I S}, Disjoint a.range P →
      a.range ⊆ range (Subtype.val : U → S) := fun h x hx =>
    ⟨⟨x, BoundarylessManifold.isInteriorPoint, disjoint_left.1 h hx⟩, rfl⟩
  have hloc : IsLocalDiffeomorph I I ∞ (Subtype.val : U → S) := U.isLocalDiffeomorph_val
  have hr : ∀ {a : SimpleClosedCurve I S} {a' : SimpleClosedCurve I U}, (∀ t, (a' t : S) = a t) →
      a'.range = Subtype.val ⁻¹' a.range := fun {a a'} h => by
    ext x
    exact exists_congr fun t => by rw [← h, Subtype.ext_iff]
  obtain ⟨c', hc'⟩ := exists_lift_curve hloc Subtype.val_injective c (hU hc)
  obtain ⟨d', hd'⟩ := exists_lift_curve hloc Subtype.val_injective d (hU hd)
  refine Iff.trans ?_ ((isIsotopic_iff_isotopicB hE (o.restrictOpens U)).trans
    (Iff.of_eq (congrArg₂ _ (hr hc') (hr hd'))))
  constructor
  · rintro ⟨Φ, hΦ, hΦP, h0, h1⟩
    choose Ψ hΨ using fun s => exists_lift_curve hloc Subtype.val_injective (Φ s) (hU (hΦP s))
    refine ⟨Ψ, (ContMDiff.subtypeVal_comp_iff _ _).1 ?_, funext fun t => Subtype.ext ?_, ?_⟩
    · exact hΦ.congr fun p => hΨ p.1 p.2
    · exact (hΨ 0 t).trans ((congrFun h0 t).trans (hc' t).symm)
    · rw [hr (hΨ 1), h1, hr hd']
  · rintro ⟨Ψ, hΨ, h0, h1⟩
    refine ⟨fun s => (Ψ s).map contMDiff_subtype_val Subtype.val_injective fun x =>
      (hloc.mfderivToContinuousLinearEquiv (by simp) x).injective,
      contMDiff_subtype_val.comp hΨ, fun s => disjoint_left.2 ?_, funext fun t => ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact (Ψ s t).2.2
    · exact (congrArg Subtype.val (congrFun h0 t)).trans (hc' t)
    · refine ((Ψ 1).range_map _ _ _).trans ?_
      rw [h1, hr hd']
      exact image_preimage_eq_of_subset (hU hd)

omit [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S] in
/-- A set off the marked points, read in the surface without them and put back. -/
private theorem image_preimage_val {C : Set S} (h : Disjoint C P) :
    Subtype.val '' (Subtype.val ⁻¹' C : Set ↥(I.interior S \ P)) = C :=
  image_preimage_eq_of_subset fun x hx =>
    ⟨⟨x, BoundarylessManifold.isInteriorPoint, disjoint_left.1 h hx⟩, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- On a closed surface a smooth curve is essential relative to finitely many marked points exactly
when it avoids them and is an official essential curve of the surface without these points. -/
theorem isEssentialRel_iff [CompactSpace S] (hP : P.Finite) (c : SimpleClosedCurve I S) :
    c.IsEssentialRel P ↔ Disjoint c.range P ∧
      Surface.IsEssentialCurve (Subtype.val ⁻¹' c.range : Set ↥(I.interior S \ P)) := by
  have hι : IsOpenEmbedding (Subtype.val : ↥(I.interior S \ P) → S) :=
    ((I.isOpen_interior (n := ∞) (by simp)).sdiff hP.isClosed).isOpenEmbedding_subtypeVal
  have hr : range (Subtype.val : ↥(I.interior S \ P) → S) = Pᶜ := by
    rw [Subtype.range_coe, I.interior_eq_univ, ← compl_eq_univ_sdiff]
  unfold SimpleClosedCurve.IsEssentialRel
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty]
  refine and_congr_right fun hd => ?_
  have hc := image_preimage_val (I := I) hd
  have hscc : Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' c.range : Set ↥(I.interior S \ P)) := by
    obtain ⟨γ, hγ, hγc⟩ := Links.Surface.isSimpleClosedCurve_range c
    have hmem : ∀ z, γ z ∈ I.interior S \ P := fun z => by
      rw [← Subtype.range_coe (s := I.interior S \ P), hr]
      exact hd.subset_compl_right (hγc ▸ mem_range_self z)
    refine ⟨fun z => ⟨γ z, hmem z⟩, hγ.codRestrict _ hmem, ?_⟩
    rw [← hγc]
    ext x
    exact exists_congr fun z => Subtype.ext_iff
  constructor
  · rintro ⟨h, -⟩
    refine ⟨hscc, fun hb => ?_, fun hp => ?_⟩
    · obtain ⟨f, hf, hfc, hfr⟩ := Surface.boundsDisk_subtype_iff.1 hb
      exact h f hf (hfc.trans hc) fun x hx => absurd hx.2 (hfr hx.1).2
    · obtain ⟨v, -, hv⟩ := hp.exists_isPeripheralLoopAround hι (by rwa [hr, compl_compl])
      rw [hr, compl_compl, hc] at hv
      obtain ⟨-, f, hf, hfc, hfP⟩ := Surface.isPeripheralLoopAround_iff.1 hv
      exact h f hf hfc (hfP ▸ subsingleton_singleton)
  · rintro ⟨-, hb, hp⟩
    refine ⟨fun f hf hfc h => ?_, fun f _ _ hf => absurd (hf ⟨(1, 1), rfl, rfl⟩) (notMem_empty _)⟩
    rcases h.eq_empty_or_singleton with h | ⟨v, hv⟩
    · refine hb (Surface.boundsDisk_subtype_iff.2 ⟨f, hf, hfc.trans hc.symm, fun x hx => ?_⟩)
      exact ⟨BoundarylessManifold.isInteriorPoint, fun hxP => h.le ⟨hx, hxP⟩⟩
    · refine hp (Surface.IsPeripheralLoopAround.isPeripheralLoop hι.isEmbedding (v := v) ?_)
      rw [hr, compl_compl, hc]
      exact Surface.isPeripheralLoopAround_iff.2
        ⟨fun hvc => disjoint_left.1 hd hvc (hv.ge rfl).2, f, hf, hfc, hv⟩

/-- An official essential curve off the marked points is isotopic to a smooth one. -/
private theorem exists_smooth (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    (hP : IsClosed P) {C : Set ↥(I.interior S \ P)} (hC : Surface.IsEssentialCurve C) :
    ∃ c : SimpleClosedCurve I S, Disjoint c.range P ∧
      Surface.IsEssentialCurve (Subtype.val ⁻¹' c.range : Set ↥(I.interior S \ P)) ∧
        Surface.IsotopicB C (Subtype.val ⁻¹' c.range) := by
  let U : TopologicalSpace.Opens S :=
    ⟨I.interior S \ P, (I.isOpen_interior (n := ∞) (by simp)).sdiff hP⟩
  have hloc : IsLocalDiffeomorph I I ∞ (Subtype.val : U → S) := U.isLocalDiffeomorph_val
  obtain ⟨γ, R, hR, R0, -, R1⟩ :=
    Links.Surface.exists_isotopic_range hE (o.restrictOpens U) (C := C) hC.1
  let c := γ.map contMDiff_subtype_val Subtype.val_injective fun x =>
    (hloc.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hc : (Subtype.val ⁻¹' c.range : Set U) = R 1 '' C := by
    rw [R1, ← preimage_image_eq γ.range Subtype.val_injective]
    exact congrArg _ (γ.range_map _ _ _)
  refine ⟨c, disjoint_left.2 ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (γ t).2.2
  · exact hc ▸ hC.image (R 1)
  · exact .of_ambientIsotopic ⟨R, hR, R0, hc.symm⟩

/-- **Mapping classes with a periodic curve.**  On a closed oriented surface with finitely many
marked points, a mapping class has a periodic curve in the official sense exactly when it has one in
the sense of the proofs. -/
theorem hasPeriodicCurve_iff [CompactSpace S] (hE : Module.finrank ℝ E = 2)
    {o : Manifold.Orientation I S} (hP : P.Finite) (φ : Surface.Mod o P) :
    HasPeriodicCurve (Checks.FiniteMarking.modEquiv o hP φ) ↔
      Published2.MappingClass.HasPeriodicCurve φ := by
  constructor
  · rintro ⟨m, hm, f, hf, c, d, hc, hd, hcd⟩
    obtain ⟨g, rfl⟩ := (Surface.diffeoGroupEquivOther o P).surjective f
    obtain ⟨hcP, hc⟩ := (isEssentialRel_iff hP c).1 hc
    have hdP : Disjoint d.range P := by
      obtain ⟨Φ, -, hΦ, -, h1⟩ := hcd
      exact h1 ▸ hΦ 1
    refine ⟨_, m, g, hc, hm, (Checks.FiniteMarking.modEquiv o hP).injective ?_, ?_⟩
    · rw [Checks.FiniteMarking.modEquiv_mk, hf, map_pow]
    · rw [image_preimage_val hcP]
      exact (hd ▸ (isIsotopicRel_iff hE o hP.isClosed hcP hdP).1 hcd).symm
  · rintro ⟨C, k, g, hC, hk, hg, h⟩
    obtain ⟨c, hcP, hc, hCc⟩ := exists_smooth hE o hP.isClosed hC
    let ψ : S ≃ₘ⟮I, I⟯ S := ⟨(g : S ≃ₜ S).toEquiv, Surface.contMDiff_of_mem_diffeoGroup g.2,
      Surface.contMDiff_symm_of_mem_diffeoGroup g.2⟩
    have hd : (c.mapDiffeomorph ψ).range = (g : S ≃ₜ S) '' c.range := c.range_mapDiffeomorph ψ
    have hgP : (g : S ≃ₜ S) '' P = P := g.2.2
    have hdP : Disjoint (c.mapDiffeomorph ψ).range P :=
      hd ▸ ((disjoint_image_iff (g : S ≃ₜ S).injective).2 hcP).mono_right hgP.ge
    refine ⟨k, hk, Surface.diffeoGroupEquivOther o P g, ?_, c, c.mapDiffeomorph ψ,
      (isEssentialRel_iff hP c).2 ⟨hcP, hc⟩, hd, (isIsotopicRel_iff hE o hP.isClosed hcP hdP).2 ?_⟩
    · rw [← Checks.FiniteMarking.modEquiv_mk hP, hg, map_pow]
    · have hgU := Surface.image_interior_diff_of_mem_diffeoGroup g.2
      let G : ↥(I.interior S \ P) ≃ₜ ↥(I.interior S \ P) := (g : S ≃ₜ S).subtype fun x => by
        rw [← (g : S ≃ₜ S).injective.mem_set_image]
        exact iff_of_eq (congrArg ((g : S ≃ₜ S) x ∈ ·) hgU)
      have hG : ∀ A : Set ↥(I.interior S \ P),
          Subtype.val ⁻¹' ((g : S ≃ₜ S) '' (Subtype.val '' A)) = G '' A := fun A => by
        rw [← preimage_image_eq (G '' A) Subtype.val_injective, ← image_comp, ← image_comp]
        rfl
      rw [hG] at h
      rw [hd, ← image_preimage_val (I := I) hcP, hG, image_preimage_val hcP]
      exact hCc.symm.trans (h.symm.trans (hCc.image G))

end Published2.Links.PeriodicCurve
