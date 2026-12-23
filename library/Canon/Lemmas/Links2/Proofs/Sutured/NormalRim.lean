import Canon.Lemmas.Links2.Proofs.Sutured.DecoratedPiece
import Canon.Lemmas.Links2.Proofs.Sutured.TrivialCircle
import Canon.Lemmas.Topology.CircleMaps
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage
import Canon.Published2.SuturedManifold.ParallelTowards

/-!
# Sheets with normal rim

A sheet of a piece `P` has a normal rim, `P.HasNormalRim φ`, when off the sutures to be filled its
boundary has no trivial circle and no bigon with the other sutures, and each of its circles that is
parallel to a suture to be filled is coherent with one. In a copy of the piece as an official
decorated sutured manifold the discs and bigons are the official ones, and the last condition says
that a boundary curve with a trivialising annulus is parallel towards a `u`-suture.

The sheet is there a surface with a bicollar along which the imaginary part of the sheet map
increases, such as the decomposing surface of `Published2.Links.Sutured.exists_decomposingSurface`.

## Main results

* `Published2.Links.Sutured.hasCoherentRim_iff`
* `Published2.Links.Sutured.hasNormalRim_iff`
-/

open scoped Manifold ContDiff
open Set Function Topology Filter Metric

noncomputable section

namespace Published2.Links.Sutured

open _root_.Sutured Published2.SuturedManifold

/-- A map to a part of the image of an embedding comes from a map to its source. -/
theorem exists_lift {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {e : X → Y} (he : IsEmbedding e) {U : Set X} {g : Z → Y} {s : Set Z} (hs : s.Nonempty)
    (hg : ContinuousOn g s) (hi : InjOn g s) (hU : MapsTo g s (e '' U)) :
    ∃ f : Z → X, ContinuousOn f s ∧ InjOn f s ∧ MapsTo f s U ∧ EqOn (e ∘ f) g s := by
  have : Nonempty X := ⟨(hU hs.some_mem).choose⟩
  choose! f hfU hf using fun z (hz : z ∈ s) => hU hz
  exact ⟨f, he.isInducing.continuousOn_iff.2 (hg.congr hf), fun a ha b hb h =>
    hi ha hb (by rw [← hf a ha, ← hf b hb, h]), hfU, hf⟩

section Curves

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {e : X → Y} {U : Set X}
  {A B : Set Y}

/-- Trivial circles in a copy. -/
theorem noTrivialCircle_image (he : IsEmbedding e) :
    Canon.Sutured.NoTrivialCircle (e '' U) A ↔ Canon.Sutured.NoTrivialCircle U (e ⁻¹' A) := by
  constructor
  · intro h g hg hU hA
    exact h (e ∘ g) ⟨he.continuous.comp_continuousOn hg.continuousOn,
      he.injective.comp_injOn hg.injOn⟩ ((mapsTo_image e U).comp hU) hA
  · intro h g hg hU hA
    obtain ⟨f, hfc, hfi, hfU, hf⟩ := exists_lift he (nonempty_closedBall.2 zero_le_one)
      hg.continuousOn hg.injOn hU
    exact h f ⟨hfc, hfi⟩ hfU fun z hz =>
      mem_preimage.2 (mem_of_eq_of_mem (hf (sphere_subset_closedBall hz)) (hA hz))

/-- Bigons in a copy. -/
theorem hasBigon_image (he : IsEmbedding e) :
    Canon.Sutured.HasBigon (e '' U) A B ↔ Canon.Sutured.HasBigon U (e ⁻¹' A) (e ⁻¹' B) := by
  constructor
  · rintro ⟨g, hg, hU⟩
    obtain ⟨f, hfc, hfi, hfU, hf⟩ := exists_lift he (nonempty_closedBall.2 zero_le_one)
      hg.isDiscMap.continuousOn hg.isDiscMap.injOn hU
    have hf' : ∀ z : ℂ, ‖z‖ = 1 → e (f z) = g z := fun z hz => hf (by simp [hz])
    exact ⟨f, ⟨⟨hfc, hfi⟩, fun z hz => mem_preimage.2 (mem_of_eq_of_mem (hf' z hz.1) (hg.upper hz)),
      fun z hz => mem_preimage.2 (mem_of_eq_of_mem (hf' z hz.1) (hg.lower hz))⟩, hfU⟩
  · rintro ⟨g, hg, hU⟩
    exact ⟨e ∘ g, ⟨⟨he.continuous.comp_continuousOn hg.isDiscMap.continuousOn,
      he.injective.comp_injOn hg.isDiscMap.injOn⟩, fun z hz => hg.upper hz,
      fun z hz => hg.lower hz⟩, (mapsTo_image e U).comp hU⟩

end Curves

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Canon.Sutured.Piece N}

/-- An annulus in the edge without points of one sign meets the sutures at most in its ends. -/
theorem sign_ne_zero_of_annulus [SigmaCompactSpace N] {E : Circle × unitInterval → N}
    (hE : IsEmbedding E) (h0 : ∀ p, P.height (E p) = 0) {a : ℝ} (ha : |a| = 1)
    (hs : ∀ p, 0 ≤ a * P.sign (E p)) {p : Circle × unitInterval} (hp : p.2 ≠ 0) (hp' : p.2 ≠ 1) :
    P.sign (E p) ≠ 0 := fun hz => by
  obtain ⟨z, t⟩ := p
  let g : ℂ → P.edge := fun w =>
    ⟨E (z * Circle.exp w.re, projIcc 0 1 zero_le_one w.im), h0 _⟩
  let V : Set ℂ := {w | w.re ∈ Ioo (-Real.pi) Real.pi ∧ w.im ∈ Ioo (0 : ℝ) 1}
  have hV : IsOpen V := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  have hg : Continuous g := by
    refine (hE.continuous.comp (?_ : Continuous fun w : ℂ =>
      (z * Circle.exp w.re, projIcc (0 : ℝ) 1 zero_le_one w.im))).subtype_mk _
    exact (continuous_const.mul (Circle.exp.continuous.comp Complex.continuous_re)).prodMk
      (continuous_projIcc.comp Complex.continuous_im)
  have hi : InjOn g V := fun v hv w hw h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hE.injective (congrArg Subtype.val h))
    refine Complex.ext (Circle.invOn_arg_exp.1.injOn (Ioo_subset_Ioc_self hv.1)
      (Ioo_subset_Ioc_self hw.1) (mul_left_cancel h1)) ?_
    have := congrArg Subtype.val h2
    rwa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv.2),
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hw.2)] at this
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (Canon.isOpen_image_of_planeCharts
    Canon.hasPlaneCharts_plane P.hasPlaneCharts_edge hV hg.continuousOn hi)
  have hzO : (⟨E (z, t), h0 _⟩ : P.edge) ∈ (↑) ⁻¹' O := hOV.superset
    ⟨⟨0, t⟩, ⟨⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩, unitInterval.pos_iff_ne_zero.2 hp,
      unitInterval.lt_one_iff_ne_one.2 hp'⟩, Subtype.ext (by simp [g])⟩
  obtain ⟨U, hU, S, hS, -, hS', -, hUS⟩ := P.exists_nhds_isPreconnected_part
    ((abs_neg a).trans ha) (x := E (z, t)) ⟨h0 _, hz⟩
  obtain ⟨y, hyO, hyS⟩ := mem_closure_iff.1 (hUS _ (mem_of_mem_nhds hU) (h0 _) (by simp [hz])) O hO
    hzO
  obtain ⟨w, -, hw⟩ := hOV.subset (show (⟨y, hS hyS⟩ : P.edge) ∈ _ from hyO)
  have h1 := hS' y hyS
  have h2 := hs (z * Circle.exp w.re, projIcc 0 1 zero_le_one w.im)
  rw [show E _ = y from congrArg Subtype.val hw] at h2
  linarith

/-- Near the end of an annulus on the boundary of a sheet the annulus lies on one side of it. -/
theorem eventually_im_neg {φ : N → ℂ} (hφ : P.IsSheet φ) {E : Circle × unitInterval → N}
    (hE : IsEmbedding E) (h0 : ∀ p, P.height (E p) = 0) {x : N}
    (hC : E '' {p | p.2 = 0} = connectedComponentIn (P.rim φ) x) {a : ℝ} {z : Circle}
    (hz : ∃ᶠ t in 𝓝[≠] (0 : unitInterval), a * (φ (E (z, t))).im < 0) :
    ∀ᶠ p in 𝓝 (z, (0 : unitInterval)), p.2 ≠ 0 → a * (φ (E p)).im < 0 := by
  have hzC : E (z, 0) ∈ connectedComponentIn (P.rim φ) x := hC.subset (mem_image_of_mem E rfl)
  have hzr := connectedComponentIn_subset _ _ hzC
  obtain ⟨O, hO, hzO, hOC⟩ :=
    (Canon.Sutured.Piece.isCurve_rim hφ).1.exists_nhds_subset_component hzr
  have : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have hφE : Continuous (φ ∘ E) := hφ.contMDiff.continuous.comp hE.continuous
  have hW : E ⁻¹' O ∩ {p | 0 < (φ (E p)).re} ∈ 𝓝 (z, (0 : unitInterval)) :=
    ((hO.preimage hE.continuous).inter (isOpen_lt continuous_const
      (Complex.continuous_re.comp hφE))).mem_nhds ⟨hzO, by simp [hzr.2]⟩
  obtain ⟨⟨V, δ⟩, ⟨⟨hV, hzV, hVc⟩, hδ⟩, hVW⟩ :=
    ((LocallyConnectedSpace.open_connected_basis z).prod_nhds
      (nhds_bot_basis (α := unitInterval))).mem_iff.1 hW
  have hne : ∀ p ∈ V ×ˢ Ioo (0 : unitInterval) δ, (φ (E p)).im ≠ 0 := fun p hp hi => by
    have hpW := hVW ⟨hp.1, hp.2.2⟩
    have hp1 := hφ.eq_one_of_im_eq_zero (h0 p).ge hi (le_of_lt hpW.2)
    obtain ⟨q, hq, hqp⟩ := hC.superset (connectedComponentIn_eq hzC ▸ hOC ⟨⟨h0 p, hp1⟩, hpW.1⟩)
    exact hp.2.1.ne' (hE.injective hqp ▸ hq)
  obtain ⟨t, ht, ht0, htδ⟩ := (hz.and_eventually (eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)))).exists
  have ha : a ≠ 0 := fun ha => by simp [ha] at ht
  rcases Canon.forall_sign_of_isPreconnected (hVc.isPreconnected.prod isPreconnected_Ioo)
    (continuous_const.mul (Complex.continuous_im.comp hφE)).continuousOn
    fun p hp => mul_ne_zero ha (hne p hp) with h | h
  · exact absurd (h (z, t) ⟨hzV, unitInterval.pos_iff_ne_zero.2 ht0, htδ⟩) ht.not_gt
  · filter_upwards [prod_mem_nhds (hV.mem_nhds hzV) (Iio_mem_nhds hδ)] with p hp hp0
    exact h p ⟨hp.1, unitInterval.pos_iff_ne_zero.2 hp0, hp.2⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : DecoratedSuturedManifold o} {o₀ : Manifold.Orientation (𝓡 3) N} {e : M → N}

/-- A trivialising annulus runs off the sutures to a suture that is to be filled. -/
theorem exists_annulus [SigmaCompactSpace N] (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hf : e '' ⋃ i ∈ γ.uSutures, range (γ.suture i) = P.filled) {C A : Set M}
    (h : IsTrivialisingAnnulus γ C A) :
    ∃ E : C(Circle × unitInterval, M), IsEmbedding E ∧ range E = A ∧ E '' {p | p.2 = 0} = C ∧
      (∀ p, P.height (e (E p)) = 0) ∧ (∀ z, e (E (z, 1)) ∈ P.filled) ∧
        ∀ p, p.2 ≠ 1 → P.sign (e (E p)) ≠ 0 := by
  obtain ⟨hA, hCs, i, hi, E, hE, rfl, rfl, h1⟩ := h
  obtain ⟨a, ha, hs⟩ : ∃ a : ℝ, |a| = 1 ∧
      ∀ p, P.height (e (E p)) = 0 ∧ 0 ≤ a * P.sign (e (E p)) := by
    refine hA.elim (fun hA => ⟨1, abs_one, fun p => ?_⟩) fun hA => ⟨-1, by simp, fun p => ?_⟩
    · simpa using (image_positivePart hc).subset (mem_image_of_mem e (hA (mem_range_self p)))
    · simpa using (image_negativePart hc).subset (mem_image_of_mem e (hA (mem_range_self p)))
  refine ⟨E, hE, rfl, rfl, fun p => (hs p).1, fun z => ?_, fun p hp hz => ?_⟩
  · exact hf.subset (mem_image_of_mem e (mem_biUnion hi (h1.subset (mem_image_of_mem E rfl))))
  · by_cases h0 : p.2 = 0
    · exact disjoint_left.1 hCs (mem_image_of_mem E h0)
        (hc.isEmbedding.injective.mem_set_image.1 ((image_sutures hc).superset ⟨(hs p).1, hz⟩))
    · exact sign_ne_zero_of_annulus (hc.isEmbedding.comp hE) (fun p => (hs p).1) ha
        (fun p => (hs p).2) h0 hp hz

/-- An annulus in the edge that runs off the sutures to a suture that is to be filled is a
trivialising annulus. -/
theorem isTrivialisingAnnulus_range (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hf : e '' ⋃ i ∈ γ.uSutures, range (γ.suture i) = P.filled)
    {E : C(Circle × unitInterval, M)} (hE : IsEmbedding E) (h0 : ∀ p, P.height (e (E p)) = 0)
    (h1 : ∀ z, e (E (z, 1)) ∈ P.filled) (hs : ∀ p, p.2 ≠ 1 → P.sign (e (E p)) ≠ 0) :
    IsTrivialisingAnnulus γ (E '' {p | p.2 = 0}) (range E) := by
  have hmem : ∀ {U : Set M} {x}, e x ∈ e '' U ↔ x ∈ U := hc.isEmbedding.injective.mem_set_image
  refine ⟨?_, disjoint_left.2 ?_, ?_⟩
  · have key : ∀ (a : ℝ), (∀ p ∈ univ ×ˢ Iio (1 : unitInterval), 0 < a * P.sign (e (E p))) →
        ∀ p, 0 ≤ a * P.sign (e (E p)) := fun a ha p => by
      by_cases hp : p.2 = 1
      · have := (P.filled_subset (h1 p.1)).2
        rw [← hp] at this
        exact (mul_eq_zero_of_right a this).ge
      · exact (ha p ⟨trivial, unitInterval.lt_one_iff_ne_one.2 hp⟩).le
    refine (Canon.forall_sign_of_isPreconnected (isPreconnected_univ.prod isPreconnected_Iio)
      ((P.continuous_sign.comp (hc.isEmbedding.continuous.comp E.continuous)).continuousOn)
      fun p hp => hs p (unitInterval.lt_one_iff_ne_one.1 hp.2)).imp (fun h => ?_) fun h => ?_
    · rintro _ ⟨p, rfl⟩
      exact hmem.1 ((image_positivePart hc).superset
        ⟨h0 p, by simpa using key 1 (fun q hq => by simpa using h q hq) p⟩)
    · rintro _ ⟨p, rfl⟩
      exact hmem.1 ((image_negativePart hc).superset
        ⟨h0 p, by simpa using key (-1) (fun q hq => by simpa using h q hq) p⟩)
  · rintro _ ⟨p, hp, rfl⟩ h
    exact hs p (by simp [show p.2 = 0 from hp])
      ((image_sutures hc).subset (mem_image_of_mem e h)).2
  · obtain ⟨i, hi, hi1⟩ := mem_iUnion₂.1 (hmem.1 (hf.superset (h1 1)))
    have hE1 : Continuous fun z : Circle => E (z, 1) := E.continuous.comp (Continuous.prodMk_left 1)
    have hi2 : ∀ z, E (z, 1) ∈ range (γ.suture i) := fun z => by
      obtain ⟨w, hw⟩ := hi1
      rw [← connectedComponentIn_sutures γ.toSuturedManifold i w]
      refine (isPreconnected_range hE1).subset_connectedComponentIn ⟨1, hw.symm⟩ ?_
        (mem_range_self z)
      rintro _ ⟨z, rfl⟩
      exact hmem.1 ((image_sutures hc).superset (P.filled_subset (h1 z)))
    choose g hg using hi2
    have hγ : IsEmbedding (γ.suture i) := (γ.collar_isEmbedding i).comp (isEmbedding_prodMkLeft 0)
    refine ⟨i, hi, E, hE, rfl, rfl, ?_⟩
    have hgc : Continuous g := hγ.continuous_iff.2 (hE1.congr fun z => (hg z).symm)
    have hgs := Circle.surjective_of_continuous_of_injective hgc fun z w h =>
      (Prod.ext_iff.1 (hE.injective (((hg z).symm.trans (congrArg _ h)).trans (hg w)))).1
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, rfl, rfl⟩
      exact ⟨g z, hg z⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨z, rfl⟩ := hgs w
      exact ⟨(z, 1), rfl, (hg z).symm⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The annulus of `Canon.Sutured.Piece.IsParallelToFilled` that an annulus in the edge gives. -/
theorem exists_ribbon {E : Circle × unitInterval → N} (hE : IsEmbedding E)
    (h0 : ∀ p, P.height (E p) = 0) (h1 : ∀ z, E (z, 1) ∈ P.filled)
    (hs : ∀ p, p.2 ≠ 1 → P.sign (E p) ≠ 0) :
    ∃ c : Circle × ℝ → N, ContinuousOn c (univ ×ˢ Icc 0 1) ∧ InjOn c (univ ×ˢ Icc 0 1) ∧
      MapsTo c (univ ×ˢ Icc 0 1) P.edge ∧ c '' (univ ×ˢ {0}) = E '' {p | p.2 = 0} ∧
      (∀ z, c (z, 1) ∈ P.filled) ∧ (∀ z, ∀ t ∈ Ico (0 : ℝ) 1, P.sign (c (z, t)) ≠ 0) ∧
        ∀ p, c (p.1, p.2) = E p := by
  refine ⟨fun q => E (q.1, projIcc 0 1 zero_le_one q.2), ?_, fun p hp q hq h => ?_,
    fun p _ => h0 _, ?_, fun z => ?_, fun z t ht => hs _ ?_, fun p => by simp⟩
  · exact (hE.continuous.comp (continuous_fst.prodMk
      (continuous_projIcc.comp continuous_snd))).continuousOn
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hE.injective h)
    refine Prod.ext h1 ?_
    have := congrArg Subtype.val h2
    rwa [projIcc_of_mem zero_le_one hp.2, projIcc_of_mem zero_le_one hq.2] at this
  · ext y
    constructor
    · rintro ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
      exact ⟨(z, 0), rfl, by simp⟩
    · rintro ⟨⟨z, t⟩, rfl, rfl⟩
      exact ⟨(z, 0), ⟨trivial, rfl⟩, by simp⟩
  · simpa using h1 z
  · rw [projIcc_of_mem zero_le_one (Ico_subset_Icc_self ht)]
    exact fun h => ht.2.ne (congrArg Subtype.val h)

/-- An annulus of `Canon.Sutured.Piece.IsParallelToFilled` gives a trivialising annulus. -/
theorem exists_isTrivialisingAnnulus (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hf : e '' ⋃ i ∈ γ.uSutures, range (γ.suture i) = P.filled) {C : Set M} {c : Circle × ℝ → N}
    (hcc : ContinuousOn c (univ ×ˢ Icc 0 1)) (hci : InjOn c (univ ×ˢ Icc 0 1))
    (hce : MapsTo c (univ ×ˢ Icc 0 1) P.edge) (h0 : c '' (univ ×ˢ {0}) = e '' C)
    (h1 : ∀ z, c (z, 1) ∈ P.filled) (hs : ∀ z, ∀ t ∈ Ico (0 : ℝ) 1, P.sign (c (z, t)) ≠ 0) :
    ∃ E : C(Circle × unitInterval, M), IsEmbedding E ∧ (∀ p, e (E p) = c (p.1, p.2)) ∧
      E '' {p | p.2 = 0} = C ∧ IsTrivialisingAnnulus γ C (range E) := by
  obtain ⟨f, hfc, hfi, -, hf'⟩ := exists_lift hc.isEmbedding (U := univ)
    ⟨((1 : Circle), (0 : ℝ)), by simp⟩ hcc hci fun p hp => by
      rw [image_univ, hc.range_eq]
      exact (hce hp).ge
  have hmem : ∀ p : Circle × unitInterval, (p.1, (p.2 : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 := fun p =>
    ⟨trivial, p.2.2⟩
  let E : C(Circle × unitInterval, M) := ⟨fun p => f (p.1, p.2), hfc.comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) hmem⟩
  have hE : IsEmbedding E := by
    refine (E.continuous.isClosedEmbedding fun p q h => ?_).isEmbedding
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hfi (hmem p) (hmem q) h)
    exact Prod.ext h1 (Subtype.ext h2)
  have he : ∀ p, e (E p) = c (p.1, p.2) := fun p => hf' (hmem p)
  have hC : E '' {p | p.2 = 0} = C := by
    refine hc.isEmbedding.injective.image_injective (h0.symm.trans ?_).symm
    ext y
    constructor
    · rintro ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
      exact ⟨_, ⟨(z, 0), rfl, rfl⟩, he _⟩
    · rintro ⟨_, ⟨⟨z, t⟩, rfl, rfl⟩, rfl⟩
      exact ⟨(z, 0), ⟨trivial, rfl⟩, (he (z, 0)).symm⟩
  refine ⟨E, hE, he, hC, hC ▸ isTrivialisingAnnulus_range hc hf hE (fun p => ?_) (fun z => ?_)
    fun p hp => ?_⟩
  · rw [he]
    exact hce (hmem p)
  · rw [he]
    exact h1 z
  · rw [he]
    exact hs _ _ ⟨p.2.2.1, p.2.2.2.lt_of_ne fun h => hp (Subtype.ext h)⟩

section Rim

variable {φ : N → ℂ} {F : Type*} [TopologicalSpace F] {f : C(F, M)}

/-- The boundary of the surface is that of the sheet. -/
theorem preimage_rim (hc : γ.IsSideCopy o₀ P.height P.sign e) (hr : range f = e ⁻¹' P.sheet φ) :
    e ⁻¹' P.rim φ = range f ∩ (𝓡∂ 3).boundary M := by
  ext x
  have hb : x ∈ (𝓡∂ 3).boundary M ↔ P.height (e x) = 0 := by
    rw [← hc.isEmbedding.injective.mem_set_image, hc.image_boundary, mem_ofPred_eq]
  rw [mem_inter_iff, hr, hb]
  exact ⟨fun h => ⟨⟨h.1.ge, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

/-- The boundary curve `C` is parallel towards a suture that is to be filled exactly if some
trivialising annulus leaves it where the product of the suture function and of the imaginary part of
the sheet map is negative. -/
theorem isParallelTowards_iff (hc : γ.IsSideCopy o₀ P.height P.sign e) (B : f.Bicollar)
    (hr : range f = e ⁻¹' P.sheet φ)
    (hB : ∀ x, StrictMono fun t => (φ (e (B.toFun (x, t)))).im) {C : Set M} (hC : C ⊆ range f) :
    IsParallelTowards γ B C ↔ ∃ A, IsTrivialisingAnnulus γ C A ∧ ∃ a : ℝ, |a| = 1 ∧
      (∀ y ∈ A, 0 ≤ a * P.sign (e y)) ∧ ∀ x ∈ C, ∀ᶠ y in 𝓝[A \ C] x, a * (φ (e y)).im < 0 := by
  have h0 : ∀ x, (φ (e (B.toFun (x, 0)))).im = 0 := fun x => by
    rw [(hr.subset ⟨x, (B.zero x).symm⟩ : B.toFun (x, 0) ∈ e ⁻¹' P.sheet φ).2, Complex.one_im]
  have hneg : ∀ p, (φ (e (B.toFun p))).im < 0 ↔ p.2 < 0 := fun p => by
    simpa only [h0] using (hB p.1).lt_iff_lt (a := p.2) (b := 0)
  have hpos : ∀ p, 0 < (φ (e (B.toFun p))).im ↔ 0 < p.2 := fun p => by
    simpa only [h0] using (hB p.1).lt_iff_lt (a := 0) (b := p.2)
  have hn : ∀ x ∈ C, ∀ A : Set M, ∀ᶠ y in 𝓝[A] x, y ∈ range B.toFun := fun x hx A => by
    obtain ⟨z, rfl⟩ := hC hx
    exact mem_nhdsWithin_of_mem_nhds (B.isOpenEmbedding.isOpen_range.mem_nhds ⟨(z, 0), B.zero z⟩)
  have hP : ∀ y, y ∈ positivePart γ.toSuturedManifold ↔ P.height (e y) = 0 ∧ 0 ≤ P.sign (e y) :=
    fun y => by rw [← hc.isEmbedding.injective.mem_set_image, image_positivePart hc]; rfl
  have hN : ∀ y, y ∈ negativePart γ.toSuturedManifold ↔ P.height (e y) = 0 ∧ P.sign (e y) ≤ 0 :=
    fun y => by rw [← hc.isEmbedding.injective.mem_set_image, image_negativePart hc]; rfl
  constructor
  · rintro ⟨-, A, hA, ⟨hs, h⟩ | ⟨hs, h⟩⟩
    · refine ⟨A, hA, 1, abs_one, fun y hy => by simpa using ((hP y).1 (hs hy)).2, fun x hx => ?_⟩
      filter_upwards [h x hx]
      rintro _ ⟨p, hp, rfl⟩
      simpa using (hneg p).2 hp
    · refine ⟨A, hA, -1, by simp, fun y hy => by simpa using ((hN y).1 (hs hy)).2, fun x hx => ?_⟩
      filter_upwards [h x hx]
      rintro _ ⟨p, hp, rfl⟩
      simpa using (hpos p).2 hp
  · rintro ⟨A, hA, a, ha, hs, h⟩
    have hA0 : ∀ y ∈ A, P.height (e y) = 0 := fun y hy =>
      hA.1.elim (fun hA => ((hP y).1 (hA hy)).1) fun hA => ((hN y).1 (hA hy)).1
    refine ⟨hC, A, hA, ?_⟩
    rcases eq_or_eq_neg_of_abs_eq ha with rfl | rfl
    · refine Or.inl ⟨fun y hy => (hP y).2 ⟨hA0 y hy, by simpa using hs y hy⟩, fun x hx => ?_⟩
      filter_upwards [h x hx, hn x hx _]
      rintro _ hp ⟨p, rfl⟩
      exact ⟨p, (hneg p).1 (by simpa using hp), rfl⟩
    · refine Or.inr ⟨fun y hy => (hN y).2 ⟨hA0 y hy, by simpa using hs y hy⟩, fun x hx => ?_⟩
      filter_upwards [h x hx, hn x hx _]
      rintro _ hp ⟨p, rfl⟩
      exact ⟨p, (hpos p).1 (by simpa using hp), rfl⟩

/-- **Coherent rims.** In a copy of the piece the rim of a sheet is coherent exactly if each of its
circles with a trivialising annulus is parallel towards a `u`-suture. -/
theorem hasCoherentRim_iff [SigmaCompactSpace N] (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hf : e '' ⋃ i ∈ γ.uSutures, range (γ.suture i) = P.filled) (hφ : P.IsSheet φ) (B : f.Bicollar)
    (hr : range f = e ⁻¹' P.sheet φ)
    (hB : ∀ x, StrictMono fun t => (φ (e (B.toFun (x, t)))).im) :
    P.HasCoherentRim φ ↔ ∀ x ∈ range f ∩ (𝓡∂ 3).boundary M,
      (∃ A, IsTrivialisingAnnulus γ (connectedComponentIn (range f ∩ (𝓡∂ 3).boundary M) x) A) →
        IsParallelTowards γ B (connectedComponentIn (range f ∩ (𝓡∂ 3).boundary M) x) := by
  set K := range f ∩ (𝓡∂ 3).boundary M
  have hK : e '' K = P.rim φ := by
    rw [show K = _ from (preimage_rim hc hr).symm,
      image_preimage_eq_of_subset fun y hy => hc.range_eq.superset hy.1.ge]
  have hKx : ∀ x, e '' connectedComponentIn K x = connectedComponentIn (P.rim φ) (e x) := fun x =>
    (hc.isEmbedding.image_connectedComponentIn_eq K x).trans (by rw [hK])
  have hKf : ∀ x, connectedComponentIn K x ⊆ range f := fun x =>
    (connectedComponentIn_subset _ _).trans inter_subset_left
  constructor
  · rintro h x hx ⟨A, hA⟩
    obtain ⟨E, hE, rfl, hEC, h0, h1, hs⟩ := exists_annulus hc hf hA
    obtain ⟨c, h2, h3, h4, h5, h6, h7, -⟩ := exists_ribbon (hc.isEmbedding.comp hE) h0 h1 hs
    obtain ⟨c, hcc, hci, hce, hc0, hc1, hcs, hlt⟩ := h (e x) ⟨hK.subset (mem_image_of_mem e hx), c,
      h2, h3, h4, h5.trans (by rw [image_comp, hEC, hKx]), h6, h7⟩
    obtain ⟨E, hE, he, hE0, hT⟩ := exists_isTrivialisingAnnulus hc hf hcc hci hce
      (hc0.trans (hKx x).symm) hc1 hcs
    refine (isParallelTowards_iff hc B hr hB (hKf x)).2 ⟨range E, hT, ?_⟩
    obtain ⟨a, ha, hs⟩ : ∃ a : ℝ, |a| = 1 ∧ ∀ y ∈ range E, 0 ≤ a * P.sign (e y) := by
      refine hT.1.elim (fun hA => ⟨1, abs_one, fun y hy => ?_⟩)
        fun hA => ⟨-1, by simp, fun y hy => ?_⟩
      · simpa using ((image_positivePart hc).subset (mem_image_of_mem e (hA hy))).2
      · simpa using ((image_negativePart hc).subset (mem_image_of_mem e (hA hy))).2
    have ha2 : a * a = 1 := by rw [← abs_mul_abs_self, ha, one_mul]
    refine ⟨a, ha, hs, fun y hy => ?_⟩
    obtain ⟨⟨z, t⟩, rfl, rfl⟩ := hE0.superset hy
    have hev := eventually_im_neg hφ (hc.isEmbedding.comp hE)
      (fun p => (congrArg P.height (he p)).trans (hce ⟨trivial, p.2.2⟩))
      (by rw [image_comp, hE0, hKx]) (a := a) (z := z) ?_
    · have h1 : ∀ᶠ w in 𝓝[range E] E (z, 0), w ∉ connectedComponentIn K x →
          a * (φ (e w)).im < 0 := by
        rw [← hE.map_nhds_eq, eventually_map]
        filter_upwards [hev] with p hp hpC
        exact hp fun h => hpC (hE0.subset ⟨p, h, rfl⟩)
      filter_upwards [nhdsWithin_mono _ sdiff_subset h1, self_mem_nhdsWithin] with w hw hwC
      exact hw hwC.2
    · have ht : Tendsto ((↑) : unitInterval → ℝ) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
        ⟨(continuous_subtype_val.tendsto 0).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun t ht => unitInterval.pos_iff_ne_zero.2 ht⟩
      refine ((ht.eventually (hlt z)).mono fun t ht => ?_).frequently
      rw [← he (z, t)] at ht
      refine neg_of_mul_neg_right ?_ (hs _ (mem_range_self (z, t)))
      show _ * (a * (φ (e (E (z, t)))).im) < 0
      linear_combination ht + P.sign (e (E (z, t))) * (φ (e (E (z, t)))).im * ha2
  · rintro h y hy
    obtain ⟨x, hx, rfl⟩ := hK.superset hy.1
    obtain ⟨c, hcc, hci, hce, hc0, hc1, hcs⟩ := hy.2
    obtain ⟨E, hE, he, hE0, hT⟩ := exists_isTrivialisingAnnulus hc hf hcc hci hce
      (hc0.trans (hKx x).symm) hc1 hcs
    obtain ⟨A, hA, a, ha, hs, ha'⟩ := (isParallelTowards_iff hc B hr hB (hKf x)).1 (h x hx ⟨_, hT⟩)
    obtain ⟨E, hE, rfl, hEC, h0, h1, hs'⟩ := exists_annulus hc hf hA
    obtain ⟨c, h2, h3, h4, h5, h6, h7, h8⟩ := exists_ribbon (hc.isEmbedding.comp hE) h0 h1 hs'
    refine ⟨c, h2, h3, h4, h5.trans (by rw [image_comp, hEC, hKx]), h6, h7, fun z => ?_⟩
    have ha2 : a * a = 1 := by rw [← abs_mul_abs_self, ha, one_mul]
    have ht : Tendsto (fun t : ℝ => E (z, projIcc 0 1 zero_le_one t)) (𝓝[>] 0)
        (𝓝[range E \ connectedComponentIn K x] E (z, 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((E.continuous.comp ((Continuous.prodMk_right z).comp
        continuous_projIcc)).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun t ht => ⟨mem_range_self _, fun h => ?_⟩⟩
      obtain ⟨p, hp, hpt⟩ := hEC.superset h
      rw [hE.injective hpt] at hp
      exact ht.not_ge ((projIcc_eq_left zero_lt_one).1 hp)
    filter_upwards [ht.eventually (ha' _ (hEC.subset ⟨(z, 0), rfl, rfl⟩)),
      Ioo_mem_nhdsGT zero_lt_one] with t ht ht'
    have h9 := h8 (z, ⟨t, Ioo_subset_Icc_self ht'⟩)
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht')] at ht
    rw [h9]
    have h10 := mul_neg_of_pos_of_neg ((hs _ (mem_range_self _)).lt_of_ne'
      (mul_ne_zero (fun h => by simp [h] at ha) (hs' (z, ⟨t, Ioo_subset_Icc_self ht'⟩)
        fun h => ht'.2.ne (congrArg Subtype.val h)))) ht
    simp only [comp_apply]
    linear_combination h10 - P.sign (e (E (z, ⟨t, Ioo_subset_Icc_self ht'⟩))) *
      (φ (e (E (z, ⟨t, Ioo_subset_Icc_self ht'⟩)))).im * ha2

/-- **Normal rims.** In a copy of the piece the rim of a sheet is normal exactly if in the boundary
without the `u`-sutures no part of it bounds an official disc and it has no official bigon with the
other sutures, and each of its circles with a trivialising annulus is parallel towards a
`u`-suture. -/
theorem hasNormalRim_iff [SigmaCompactSpace N] [T2Space N]
    (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hf : e '' ⋃ i ∈ γ.uSutures, range (γ.suture i) = P.filled) (hφ : P.IsSheet φ) (B : f.Bicollar)
    (hr : range f = e ⁻¹' P.sheet φ)
    (hB : ∀ x, StrictMono fun t => (φ (e (B.toFun (x, t)))).im) :
    let K := range f ∩ (𝓡∂ 3).boundary M
    let U := ⋃ i ∈ γ.uSutures, range (γ.suture i)
    P.HasNormalRim φ ↔
      (∀ C : Set ↥((𝓡∂ 3).boundary M \ U), (↑) '' C ⊆ K → ¬ Surface.BoundsDisk C) ∧
        (¬ ∃ D ⊆ (𝓡∂ 3).boundary M \ U,
          Published2.Bigon.IsBigon K (sutures γ.toSuturedManifold \ U) D) ∧
        ∀ x ∈ K, (∃ A, IsTrivialisingAnnulus γ (connectedComponentIn K x) A) →
          IsParallelTowards γ B (connectedComponentIn K x) := by
  intro K U
  have hi := hc.isEmbedding.injective
  have h1 : P.edge \ P.filled = e '' ((𝓡∂ 3).boundary M \ U) := by
    rw [image_sdiff hi, hc.image_boundary, hf]
    rfl
  have h2 : e ⁻¹' P.rim φ = K := preimage_rim hc hr
  have h3 : e ⁻¹' (P.sutures \ P.filled) = sutures γ.toSuturedManifold \ U := by
    rw [← hf, preimage_sdiff, hi.preimage_image]
    congr 1
    exact (congrArg _ (image_sutures hc).symm).trans (hi.preimage_image _)
  refine and_congr ?_ (and_congr (not_congr ?_) (hasCoherentRim_iff hc hf hφ B hr hB))
  · rw [h1, noTrivialCircle_image hc.isEmbedding, h2, noTrivialCircle_iff]
  · rw [h1, hasBigon_image hc.isEmbedding, h2, h3, hasBigon_iff]

end Rim

end Published2.Links.Sutured

end
