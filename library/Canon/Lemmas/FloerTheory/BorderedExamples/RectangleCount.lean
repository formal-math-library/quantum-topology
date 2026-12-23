/-
The rectangle of the solid torus is the only curve with its two chords.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.RectangleCurve
import Canon.Lemmas.BorderedFloer.TriangleCount
import Canon.Lemmas.FloerTheory.BorderedExamples.SolidTorus

/-!
# The count of the rectangle

For the complex structure of the torus the curves on the standard diagram of the solid torus with
the chord from the second point to the third and then that from the first to the second are the
translates of the rectangle.  Their domain is the lower half of the square, over whose inside the
surface projection is then bijective and holomorphic.  Read in the disc it differs from the strip
projection by an automorphism of the disc, which fixes the two ends because the arcs and the
circle lie over different edges of the strip, so it is a translation.

## Main results

* `FloerTheory.BorderedExamples.exists_mobius`: the automorphisms of the disc.
* `FloerTheory.BorderedExamples.curveCount_rectangle`: the count is one.
-/

noncomputable section

open Set Filter Metric HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FloerTheory.BorderedExamples

open AnalyticDiagramTest RectangleCurve Canon.Models Canon.Models.CayleyDisc ConformalRectangle
open DiscBranchedCover
open TrivialStrip (bottom top strip)
open TriangleCurve (vertex exp_eq_exp_iff bijOn_of_simple_fibre exists_translation toDisc_strip
  exists_real_mobius mobius_norm_le mobius_mobius)
open SolidTorusCrossing (gen point)

/-! ### The disc -/

/-- **The automorphisms of the disc.**  A holomorphic bijection of the open disc is a Möbius
transformation followed by a rotation. -/
theorem exists_mobius {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hb : BijOn h (ball 0 1) (ball 0 1)) :
    ∃ a μ : ℂ, ‖a‖ < 1 ∧ ‖μ‖ = 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, h z = μ * ((z - a) / (1 - conj a * z)) := by
  obtain ⟨a, ha, ha0⟩ := hb.surjOn (mem_ball_self (zero_lt_one' ℝ) : (0 : ℂ) ∈ ball 0 1)
  rw [mem_ball_zero_iff] at ha
  have hmap : ∀ {b : ℂ}, ‖b‖ < 1 →
      MapsTo (fun z => (z - b) / (1 - conj b * z)) (ball 0 1) (ball 0 1) ∧
        DifferentiableOn ℂ (fun z => (z - b) / (1 - conj b * z)) (ball 0 1) := fun {b} hb' => by
    refine ⟨fun z hz => mem_ball_zero_iff.2
      ((mobius_norm_le hb' (mem_ball_zero_iff.1 hz).le).2.2 (mem_ball_zero_iff.1 hz)),
      fun z hz => ?_⟩
    exact ((differentiableAt_id.sub_const b).div
      ((differentiableAt_id.const_mul (conj b)).const_sub 1)
      (mobius_norm_le hb' (mem_ball_zero_iff.1 hz).le).1).differentiableWithinAt
  obtain ⟨hMb, hMd⟩ := hmap ha
  obtain ⟨hNb, hNd⟩ := hmap (b := -a) (by rwa [norm_neg])
  set M : ℂ → ℂ := fun z => (z - a) / (1 - conj a * z) with hM
  set N : ℂ → ℂ := fun z => (z - -a) / (1 - conj (-a) * z) with hN
  have hNM : ∀ z ∈ ball (0 : ℂ) 1, N (M z) = z := fun z hz =>
    mobius_mobius ha (mem_ball_zero_iff.1 hz).le
  have hk0 : (h ∘ N) 0 = 0 := by simpa [hN] using ha0
  have hgd : DifferentiableOn ℂ (Function.invFunOn h (ball 0 1)) (ball 0 1) := by
    have := Kleinian.Uniformisation.differentiableOn_invFunOn isOpen_ball hd hb.injOn
    rwa [hb.image_eq] at this
  have hgb : MapsTo (Function.invFunOn h (ball 0 1)) (ball 0 1) (ball 0 1) := fun w hw =>
    Function.invFunOn_mem (hb.surjOn hw)
  have hgh : ∀ z ∈ ball (0 : ℂ) 1, Function.invFunOn h (ball 0 1) (h z) = z :=
    hb.injOn.leftInvOn_invFunOn
  have heq : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ = ‖M z‖ := fun z hz => by
    refine le_antisymm ?_ ?_
    · have := Complex.norm_le_norm_of_mapsTo_ball (f := h ∘ N) (hd.comp hNd hNb)
        (fun w hw => ball_subset_closedBall (hb.mapsTo (hNb hw))) hk0
        (mem_ball_zero_iff.1 (hMb hz))
      simpa [hNM z hz] using this
    · have h0 : (M ∘ Function.invFunOn h (ball 0 1)) 0 = 0 := by
        have : Function.invFunOn h (ball 0 1) 0 = a := ha0 ▸ hgh a (mem_ball_zero_iff.2 ha)
        simp [hM, this]
      have := Complex.norm_le_norm_of_mapsTo_ball (f := M ∘ Function.invFunOn h (ball 0 1))
        (hMd.comp hgd hgb) (fun w hw => ball_subset_closedBall (hMb (hgb hw))) h0
        (mem_ball_zero_iff.1 (hb.mapsTo hz))
      simpa [hgh z hz] using this
  have hMN : M (N (1 / 2)) = 1 / 2 := by
    simpa [hN, hM] using mobius_mobius (a := -a) (z := 1 / 2) (by rwa [norm_neg]) (by norm_num)
  have hnorm : ‖dslope (h ∘ N) 0 (1 / 2)‖ = 1 / 1 := by
    rw [dslope_of_ne _ (by norm_num), slope_def_field, hk0, sub_zero, sub_zero, norm_div,
      Function.comp_apply, heq _ (hNb (by norm_num)), hMN, div_self (by norm_num), div_one]
  refine ⟨a, dslope (h ∘ N) 0 (1 / 2), ha, by simpa using hnorm, fun z hz => ?_⟩
  have := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div (c := 0) (R₁ := 1) (R₂ := 1)
    (hd.comp hNd hNb) (by rw [hk0]; exact fun w hw => ball_subset_closedBall (hb.mapsTo (hNb hw)))
    (by norm_num : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1) hnorm (hMb hz)
  have hk0' : h (N 0) = 0 := hk0
  simp only [Function.comp_apply, hk0', zero_add, sub_zero, smul_eq_mul] at this
  rw [hNM z hz] at this
  exact this.trans (mul_comm _ _)

/-- A point over the line at `1` is on the upper half circle, one over the line at `0` on the
lower. -/
theorem im_toDisc_of_line (t : ℝ) :
    0 < (StripCover.toDisc (1 + t * Complex.I)).im ∧ (StripCover.toDisc (t * Complex.I)).im < 0 := by
  have key : ∀ e : ℝ, (((e : ℂ) - Complex.I) / ((e : ℂ) + Complex.I)).im = -(2 * e) / (e * e + 1) :=
    fun e => by
      rw [Complex.div_im]
      simp [Complex.normSq_apply]
      ring
  have he : Complex.exp (Complex.I * π * (t * Complex.I)) = (Real.exp (-(π * t)) : ℝ) := by
    rw [Complex.ofReal_exp]
    refine congrArg Complex.exp ?_
    push_cast
    linear_combination ((π : ℂ) * t) * Complex.I_sq
  have hpos := Real.exp_pos (-(π * t))
  constructor
  · rw [StripCover.toDisc, mul_add, Complex.exp_add, mul_one, mul_comm Complex.I (π : ℂ),
      Complex.exp_pi_mul_I, mul_comm (π : ℂ) Complex.I, he, neg_one_mul, ← Complex.ofReal_neg, key]
    exact div_pos (by linarith) (by nlinarith)
  · rw [StripCover.toDisc, he, key]
    exact div_neg_of_neg_of_pos (by linarith) (by nlinarith)

/-! ### The torus -/

/-- The complex structure of the torus is split over every set. -/
theorem structureFamily_mem (V : Set solidTorus.Surface) :
    (structureFamily : EndomorphismPath 𝓘(ℝ, ℂ) solidTorus.Surface) ∈
      solidTorus.structuresSplitOver V := by
  refine ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, fun s _ =>
    ⟨fun a v hv => ?_, fun _ _ _ => rfl⟩⟩
  show 0 < ((starRingEnd ℂ) v * (Complex.I * v)).im
  rw [mul_left_comm, Complex.conj_mul']
  simpa [← Complex.ofReal_pow] using pow_pos (norm_pos_iff.2 hv) 2

/-- Every non-empty open set meets the complement of the curves and of a countable set. -/
theorem exists_mem_open_off_curves {O : Set solidTorus.Surface} (hO : IsOpen O) (hne : O.Nonempty)
    {B : Set solidTorus.Surface} (hB : B.Countable) :
    ∃ a ∈ O, a ∉ solidTorus.alphaSet ∪ solidTorus.betaSet ∪ B := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨U, W, hU, hW, haU, haW, hsub⟩ :=
    isOpen_prod_iff.1 (hO : IsOpen (O : Set (Circle × Circle))) a.1 a.2 ha
  have hfib : ∀ c : Circle, {x : ℝ | Circle.exp x = c}.Countable := fun c => by
    obtain ⟨x₁, rfl⟩ := Circle.exp_surjective c
    refine (countable_range fun m : ℤ => x₁ + m * (2 * π)).mono fun x hx => ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hx
    exact ⟨m, hm.symm⟩
  have pick : ∀ {U : Set Circle}, IsOpen U → U.Nonempty → ∀ {C : Set Circle}, C.Countable →
      ∃ c ∈ U, c ∉ C := fun {U} hU ⟨c, hc⟩ {C} hC => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective c
    obtain ⟨y, hy, hy'⟩ := ((hC.biUnion fun c _ => hfib c).dense_compl ℝ).inter_open_nonempty
      (Circle.exp ⁻¹' U) (hU.preimage Circle.exp.continuous) ⟨x, hc⟩
    exact ⟨_, hy, fun h => hy' (mem_biUnion h rfl)⟩
  obtain ⟨p, hp, hp'⟩ := pick hU ⟨_, haU⟩ ((hB.image Prod.fst).insert 1)
  obtain ⟨q, hq, hq'⟩ := pick hW ⟨_, haW⟩ (((countable_singleton (Circle.exp π))).insert 1)
  refine ⟨AngleTorus.mk p q, hsub ⟨hp, hq⟩, ?_⟩
  rintro ((h | h) | h)
  · exact ((mem_alphaSet_iff _).1.1 h).elim (fun e => hp' (Or.inl e)) fun e => hq' (Or.inl e)
  · exact hq' (Or.inr ((mem_alphaSet_iff _).2.1 h))
  · exact hp' (Or.inr ⟨_, h, rfl⟩)

/-- Only the two poles of the disc go to the crossing. -/
theorem val_eq_of_rectangleMap_eq_point {q : CayleyDisc.Surface}
    (h : rectangleMap q = point) : val q = 1 ∨ val q = -1 := by
  have hπ := Real.pi_pos
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := lift_mem (norm_val_le q)
  have h1 : Circle.exp (lift (val q)).re = 1 := congrArg Prod.fst h
  have h2 : Circle.exp (lift (val q)).im = Circle.exp π := congrArg Prod.snd h
  have him : (lift (val q)).im = -π := by
    have h3 : Circle.exp (lift (val q)).im = Circle.exp (-π) := by
      rw [h2, show -π = π - 2 * π by ring, Circle.periodic_exp.sub_eq]
    exact (exp_eq_exp_iff (abs_lt.2 ⟨by linarith, by linarith⟩)).1 h3
  obtain ⟨-, -, -, -, -, -, -, e1, e2, -⟩ := lift_spec
  rcases le_total (lift (val q)).re π with hr | hr
  · have hre : (lift (val q)).re = 0 :=
      (exp_eq_exp_iff (abs_lt.2 ⟨by linarith, by linarith⟩)).1 (h1.trans Circle.exp_zero.symm)
    exact Or.inr (lift_spec.2.1 (norm_val_le q) (by simp)
      ((Complex.ext (by simp [hre]) (by simp [him]) : lift (val q) = -(π * Complex.I)).trans
        e2.symm))
  · have hre : (lift (val q)).re = 2 * π :=
      (exp_eq_exp_iff (abs_lt.2 ⟨by linarith, by linarith⟩)).1 (h1.trans Circle.exp_two_pi.symm)
    exact Or.inl (lift_spec.2.1 (norm_val_le q) (by simp)
      ((Complex.ext (by simp [hre]) (by simp [him]) :
        lift (val q) = 2 * π - π * Complex.I).trans e1.symm))

/-- The closure of the lower half: the points whose second angle is in `[-π, 0]`. -/
theorem closure_openRect_subset {a : solidTorus.Surface} (ha : a ∈ closure (proj '' openRect)) :
    a.2 ∈ Circle.exp '' Icc (-π) 0 := by
  refine closure_minimal ?_ ((isCompact_Icc.image Circle.exp.continuous).isClosed.preimage
    continuous_snd) ha
  rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
  exact ⟨w.im, Ioo_subset_Icc_self hw, rfl⟩

/-! ### The curves -/

section Unique

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [CompactSpace X] [BorderedRiemannSurface X] {Pm Pp E : Set X}
  {u : X → solidTorus.Surface} {v : X → ℂ}
  (h : solidTorus.IsEmbeddedCurve structureFamily gen gen chordSets Pm Pp E u v)

include h

/-- The projection to the strip, read in the disc, is bijective. -/
theorem bijOn_completion : BijOn (StripCover.completion v Pm Pp) univ (closedBall 0 1) := by
  have hv := CurveProjection.isStripMap h
  refine bijOn_of_simple_fibre hv.isDiscMap hv.isNowhereConstant (w₀ := 1) norm_one.le
    (fun q hq => hv.isDiscMap.isSimplePoint_of_mem_boundary hv.isNowhereConstant
      (hv.subset_boundary (Or.inl (hv.completion_eq_one_iff.1 hq)))) ?_
  rw [show StripCover.completion v Pm Pp ⁻¹' {1} = Pm from
    Set.ext fun q => hv.completion_eq_one_iff]
  exact (CurveProjection.ncard_punctures h).1

/-- The inverse of the completion is continuous on the closed disc. -/
theorem continuousOn_inverse [Nonempty X] :
    ContinuousOn (Function.invFun (StripCover.completion v Pm Pp)) (closedBall 0 1) := by
  have hv := CurveProjection.isStripMap h
  set c := StripCover.completion v Pm Pp
  have hb := bijOn_completion h
  have hinj : Function.Injective c := fun _ _ e => hb.injOn trivial trivial e
  have hemb : Topology.IsClosedEmbedding c := hv.continuous_completion.isClosedEmbedding hinj
  rw [← hb.image_eq, image_univ, continuousOn_iff_continuous_domRestrict]
  refine hemb.isEmbedding.toHomeomorph.symm.continuous.congr fun w => ?_
  obtain ⟨_, r, rfl⟩ := w
  show hemb.isEmbedding.toHomeomorph.symm ⟨c r, r, rfl⟩ = Function.invFun c (c r)
  rw [Function.leftInverse_invFun hinj r, Homeomorph.symm_apply_eq]
  exact Subtype.ext rfl

/-- The inside of the source is what lies over the open disc, and it is preconnected. -/
theorem interior_spec : (∀ r, r ∈ (𝓡∂ 2).interior X ↔ ‖StripCover.completion v Pm Pp r‖ < 1) ∧
    IsPreconnected ((𝓡∂ 2).interior X) := by
  have hv := CurveProjection.isStripMap h
  set c := StripCover.completion v Pm Pp
  have hb := bijOn_completion h
  have hbd : ∀ r, r ∈ (𝓡∂ 2).interior X ↔ ‖c r‖ < 1 := fun r => by
    rw [← (𝓡∂ 2).compl_boundary]
    exact ⟨fun h' => (hv.isDiscMap.norm_le r).lt_of_ne fun h1 =>
        h' (hv.isDiscMap.mem_boundary_of_norm_eq_one hv.isNowhereConstant h1),
      fun h' hb => h'.ne (hv.isDiscMap.norm_boundary r hb)⟩
  refine ⟨hbd, ?_⟩
  have hemb : Topology.IsEmbedding c := (hv.continuous_completion.isClosedEmbedding
    fun _ _ e => hb.injOn trivial trivial e).isEmbedding
  refine (hemb.isInducing.isPreconnected_image).1 ?_
  rw [show c '' (𝓡∂ 2).interior X = ball 0 1 from Subset.antisymm (by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_ball_zero_iff.2 ((hbd r).1 hr)) fun w hw => by
    obtain ⟨r, -, rfl⟩ := hb.surjOn (ball_subset_closedBall hw)
    exact mem_image_of_mem c ((hbd r).2 (mem_ball_zero_iff.1 hw))]
  exact (convex_ball _ _).isPreconnected

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The two ends go to the crossing, and a puncture at east infinity to the puncture. -/
theorem exists_marked : ∃ p ∈ Pm, ∃ q ∈ Pp, ∃ e ∈ E,
    u p = point ∧ u q = point ∧ u e = solidTorus.puncture := by
  obtain ⟨⟨-, h1⟩, -, h2⟩ := h.asymptotic
  obtain ⟨p, hp, ep⟩ : point ∈ u '' Pm := h1 ▸ rfl
  obtain ⟨q, hq, eq⟩ : point ∈ u '' Pp := h2 ▸ rfl
  obtain ⟨t, lab, -, hlab, -⟩ := h.chords
  obtain ⟨e, -, -⟩ := hlab.surjOn (a := (⟨0, Nat.zero_lt_succ _⟩, ((1 : Fin 4), (2 : Fin 4))))
    (Finset.mem_singleton_self _)
  exact ⟨p, hp, q, hq, e.1, e.2, ep, eq, (h.eq_puncture_iff _).2 e.2⟩

/-- The projection to the torus is open inside. -/
theorem image_mem_nhds_interior {q : X} (hq : q ∈ (𝓡∂ 2).interior X) :
    ∀ N ∈ 𝓝 q, u '' N ∈ 𝓝 (u q) := by
  have hJ := structureFamily_mem univ
  have hq' : q ∉ (𝓡∂ 2).boundary X := by rwa [← (𝓡∂ 2).compl_boundary] at hq
  rcases CurveLocalDegree.local_cases hJ h hq' with hev | ⟨-, hopen, -⟩
  swap
  · exact hopen
  exfalso
  set S := {r : X | ∀ᶠ s in 𝓝 r, u s = u q}
  have hclosed : closure S ∩ (𝓡∂ 2).interior X ⊆ S := by
    rintro r ⟨hr, hri⟩
    have hru : u r = u q := closure_minimal (fun p hp => hp.self_of_nhds)
      (isClosed_singleton.preimage h.continuous.1) hr
    rw [← (𝓡∂ 2).compl_boundary] at hri
    rcases CurveLocalDegree.local_cases hJ h hri with hc | ⟨hne, -⟩
    · exact hc.mono fun s hs => hs.trans hru
    · by_contra hrS
      obtain ⟨s, hs, hsS⟩ := ((mem_closure_iff_frequently.1 hr).and_eventually
        (eventually_nhdsWithin_iff.1 hne)).exists
      refine hsS (fun hsr => hrS ?_) (hs.self_of_nhds.trans hru.symm)
      exact (mem_singleton_iff.1 hsr) ▸ hs
  have hall : (𝓡∂ 2).interior X ⊆ S :=
    (interior_spec h).2.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨q, hq, hev⟩ hclosed
  have hconst : ∀ r, u r = u q := fun r =>
    closure_minimal (fun p hp => (hall hp).self_of_nhds)
      (isClosed_singleton.preimage h.continuous.1) (mem_closure_iff_frequently.2
        ((BorderedRiemannSurface.frequently_mem_interior r).filter_mono nhdsWithin_le_nhds))
  obtain ⟨p, -, -, -, e, -, ep, -, ee⟩ := exists_marked h
  exact exp_pi_ne_one (congrArg Prod.snd
    (ep.symm.trans ((hconst p).trans ((hconst e).symm.trans ee)) :
      point = AngleTorus.mk 1 1))

variable {n : solidTorus.Surface → ℤ} (hn : solidTorus.IsDomain u n)

include hn

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The domain is that of the rectangle. -/
theorem domain_eq {a : solidTorus.Surface}
    (ha : a ∉ solidTorus.alphaSet ∪ solidTorus.betaSet) : n a = RectangleCurve.multiplicity a := by
  obtain ⟨T, hT, hT'⟩ : ∃ T, a ∈ proj '' T ∧ (T = openRect ∨ T = upperRect) := by
    rcases RectangleCurve.exists_piece ha with h' | h'
    exacts [⟨_, h', Or.inl rfl⟩, ⟨_, h', Or.inr rfl⟩]
  obtain ⟨b, hb, hbc⟩ := exists_mem_endChart_source hT'
  have hbo := (RectangleCurve.pieces_spec hT').2.2.2 hb
  have hmem : a ∈ connectedComponentIn (solidTorus.alphaSet ∪ solidTorus.betaSet)ᶜ b := by
    rwa [RectangleCurve.connectedComponentIn_piece hT' hb]
  rw [hn.1 b hbo a hmem, isDomain_rectangle.1 b hbo a hmem]
  exact EastInfinity.domain_eq_of_chords_eq isCurve_rectangle h (V := univ) univ_mem
    (fun _ _ _ _ _ => rfl) isDomain_rectangle hn b ⟨hbc, fun hA => hbo (Or.inl hA)⟩

/-- Over a point of the lower half off the curves and off a countable set there is one point, and
over one of the upper half none. -/
theorem exists_fibre : ∃ B : Set solidTorus.Surface, B.Countable ∧
    ∀ a ∉ solidTorus.alphaSet ∪ solidTorus.betaSet ∪ B,
      (a ∈ proj '' openRect → ∃ r, u ⁻¹' {a} = {r}) ∧ (a ∉ proj '' openRect → u ⁻¹' {a} = ∅) := by
  classical
  obtain ⟨B, hB, hcount⟩ := hn.2
  refine ⟨B, hB, fun a ha => ?_⟩
  have hval := (hcount a ha).symm.trans (domain_eq h hn fun h' => ha (Or.inl h'))
  refine ⟨fun hA => ncard_eq_one.1 ?_, fun hA => (ncard_eq_zero
    (CurveLocalDegree.finite_fibre (structureFamily_mem univ) h fun h' => ha (Or.inl h'))).1 ?_⟩
  · rw [RectangleCurve.multiplicity, if_pos hA] at hval
    exact_mod_cast hval
  · rw [RectangleCurve.multiplicity, if_neg hA] at hval
    exact_mod_cast hval

/-- **Nothing else lies over the image of an inner point.** -/
theorem eq_of_surface_eq {q : X} (hq : q ∈ (𝓡∂ 2).interior X) {r : X} (he : u r = u q) :
    r = q := by
  by_contra hne
  obtain ⟨N, M, hN, hM, hqN, hrM, hNM⟩ := t2_separation (Ne.symm hne)
  obtain ⟨O, hO, hOo, hqO⟩ := _root_.mem_nhds_iff.1
    (image_mem_nhds_interior h hq _ (hN.mem_nhds hqN))
  have hpre : M ∩ u ⁻¹' O ∈ 𝓝 r := inter_mem (hM.mem_nhds hrM)
    (h.continuous.1.continuousAt (hOo.mem_nhds (he ▸ hqO)))
  obtain ⟨s, ⟨hsM, hsO⟩, hs⟩ := ((eventually_mem_set.2 hpre).and_frequently
    ((BorderedRiemannSurface.frequently_mem_interior r).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨O', hO', hO'o, hsO'⟩ := _root_.mem_nhds_iff.1 (image_mem_nhds_interior h hs _
    (inter_mem (hM.mem_nhds hsM) (h.continuous.1.continuousAt (hOo.mem_nhds hsO))))
  obtain ⟨B, hB, hfib⟩ := exists_fibre h hn
  obtain ⟨a, haO, ha⟩ := exists_mem_open_off_curves hO'o ⟨_, hsO'⟩ hB
  obtain ⟨t, ⟨htM, htO⟩, rfl⟩ := hO' haO
  obtain ⟨t', ht'N, ht'⟩ := hO htO
  by_cases hA : u t ∈ proj '' openRect
  · obtain ⟨w, hw⟩ := (hfib _ ha).1 hA
    have e₁ : t = w := hw.le rfl
    have e₂ : t' = w := hw.le ht'
    exact disjoint_left.1 hNM ht'N (e₂ ▸ e₁ ▸ htM)
  · exact notMem_empty t ((hfib _ ha).2 hA ▸ (rfl : u t = u t))

/-- The image of the curve is the closure of the lower half. -/
theorem range_spec : closure (proj '' openRect) ⊆ range u ∧
    ∀ q, u q ∈ closure (proj '' openRect) := by
  obtain ⟨B, hB, hfib⟩ := exists_fibre h hn
  have hcl : IsClosed (range u) := (isCompact_range h.continuous.1).isClosed
  constructor
  · refine closure_minimal (fun a ha => ?_) hcl
    by_contra hout
    obtain ⟨b, ⟨hb, hbT⟩, hb'⟩ := exists_mem_open_off_curves (hcl.isOpen_compl.inter
      (isOpenMap_proj _ (RectangleCurve.pieces_spec (Or.inl rfl)).1)) ⟨a, hout, ha⟩ hB
    obtain ⟨r, hr⟩ := (hfib b hb').1 hbT
    exact hb ⟨r, hr.ge rfl⟩
  · have hin : (𝓡∂ 2).interior X ⊆ u ⁻¹' closure (proj '' openRect) := fun q hq => by
      by_contra hout
      obtain ⟨O, hO, hOo, hqO⟩ := _root_.mem_nhds_iff.1 (inter_mem
        (image_mem_nhds_interior h hq univ univ_mem) (isClosed_closure.isOpen_compl.mem_nhds hout))
      obtain ⟨b, hbO, hb⟩ := exists_mem_open_off_curves hOo ⟨_, hqO⟩ hB
      obtain ⟨⟨r, -, hr⟩, hbc⟩ := hO hbO
      exact notMem_empty r ((hfib b hb).2 (fun hA => hbc (subset_closure hA)) ▸ hr)
    exact fun q => closure_minimal hin (isClosed_closure.preimage h.continuous.1)
      (mem_closure_iff_frequently.2
        ((BorderedRiemannSurface.frequently_mem_interior q).filter_mono nhdsWithin_le_nhds))

omit hn [CompactSpace X] [BorderedRiemannSurface X] in
/-- Over the upper half circle the curve lies on the arcs, and over the lower one on the circle
`β`. -/
theorem side {q : X} (hb : q ∈ (𝓡∂ 2).boundary X) (hq : q ∉ Pm ∪ Pp) :
    (0 ≤ (StripCover.completion v Pm Pp q).im → u q ∈ solidTorus.alphaSet) := by
  intro him
  by_cases hE : q ∈ E
  · exact Or.inl (Or.inl ((h.eq_puncture_iff q).2 hE))
  rcases h.boundary q ⟨hb, fun h' => h'.elim hq hE⟩ with h' | h'
  · exact h'.2
  · exfalso
    rw [StripCover.IsStripMap.completion_of_notMem hq,
      show v q = ((v q).im : ℂ) * Complex.I from Complex.ext (by simp [h'.1]) (by simp)] at him
    exact (im_toDisc_of_line _).2.not_ge him

/-- **The inside lies over the lower half.** -/
theorem mem_openRect_of_interior {q : X} (hq : q ∈ (𝓡∂ 2).interior X) :
    u q ∈ proj '' openRect := by
  have hπ := Real.pi_pos
  set c := StripCover.completion v Pm Pp with hc
  have hv := CurveProjection.isStripMap h
  obtain ⟨hin, -⟩ := interior_spec h
  obtain ⟨y, hy, hy'⟩ := closure_openRect_subset ((range_spec h hn).2 q)
  obtain ⟨O, hO, hOo, hqO⟩ :=
    _root_.mem_nhds_iff.1 (image_mem_nhds_interior h hq univ univ_mem)
  obtain ⟨U, W, hU, hW, hqU, hqW, hsub⟩ :=
    isOpen_prod_iff.1 (hOo : IsOpen (O : Set (Circle × Circle))) (u q).1 (u q).2 hqO
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hW.preimage Circle.exp.continuous) y
    (show Circle.exp y ∈ W from hy'.symm ▸ hqW)
  set d := min ε π / 2
  have hd0 : 0 < d := by positivity
  have hdπ : d < π := (half_lt_self (lt_min hε hπ)).trans_le (min_le_right _ _)
  have hdε : d < ε := (half_lt_self (lt_min hε hπ)).trans_le (min_le_left _ _)
  -- the second angle is not at an end, as the image near the point has angles on both sides
  have hout : ∀ z, |z - y| < ε → ∃ z' ∈ Icc (-π) 0, Circle.exp z' = Circle.exp z := fun z hz => by
    have hz1 : Circle.exp z ∈ W := hball (by rwa [mem_ball, Real.dist_eq])
    obtain ⟨s, -, hs⟩ := hO (hsub (show ((u q).1, Circle.exp z) ∈ U ×ˢ W from ⟨hqU, hz1⟩))
    obtain ⟨z', hz', hz''⟩ := closure_openRect_subset ((range_spec h hn).2 s)
    rw [hs] at hz''
    exact ⟨z', hz', hz''⟩
  have hy₀ : -π < y := hy.1.lt_of_ne fun e => by
    obtain ⟨z, hz, hz'⟩ := hout (y - d) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hd0]; exact hdε)
    have := (exp_eq_exp_iff (a := z) (b := y - d + 2 * π)
      (abs_lt.2 ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩)).1
      (hz'.trans (Circle.periodic_exp _).symm)
    linarith [hz.2]
  have hy₁ : y < 0 := hy.2.lt_of_ne fun e => by
    obtain ⟨z, hz, hz'⟩ := hout (y + d) (by rw [add_sub_cancel_left, abs_of_pos hd0]; exact hdε)
    have := (exp_eq_exp_iff (a := z + 2 * π) (b := y + d)
      (abs_lt.2 ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩)).1
      ((Circle.periodic_exp _).trans hz')
    linarith [hz.1]
  by_cases hx : (u q).1 ≠ 1
  · obtain ⟨x, hx'⟩ := Circle.exp_surjective (u q).1
    have e : Circle.exp (toIcoMod Real.two_pi_pos 0 x) = (u q).1 := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq, hx']
    have hm : toIcoMod Real.two_pi_pos 0 x ∈ Ico (0 : ℝ) (2 * π) := by
      simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 x
    exact ⟨⟨_, y⟩, ⟨⟨hm.1.lt_of_ne fun e' => hx (by rw [← e, ← e', Circle.exp_zero]), hm.2⟩,
      hy₀, hy₁⟩, Prod.ext e hy'⟩
  rw [ne_eq, not_not] at hx
  exfalso
  -- the image of the upper half circle meets every point of the seam between the two ends
  obtain ⟨p, hp, -, -, e, he, ep, -, ee⟩ := exists_marked h
  have : Nonempty X := ⟨p⟩
  have hinj : Function.Injective c := fun _ _ e => (bijOn_completion h).injOn trivial trivial e
  set g : ℝ → X := fun t => Function.invFun c (Circle.exp t : ℂ) with hg
  have hgc : ContinuousOn g (Icc 0 π) :=
    (continuousOn_inverse h).comp (continuous_subtype_val.comp Circle.exp.continuous).continuousOn
      fun t _ => mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  have hcg : ∀ t, c (g t) = Circle.exp t := fun t => by
    obtain ⟨r, -, hr⟩ := (bijOn_completion h).surjOn
      (mem_closedBall_zero_iff.2 (Circle.norm_coe (Circle.exp t)).le)
    rw [hg]
    simp only
    rw [← hr, Function.leftInverse_invFun hinj r]
  have hwc : ContinuousOn (fun t => (u (g t)).2) (Icc 0 π) :=
    (_root_.continuous_snd (X := Circle) (Y := Circle)).comp_continuousOn
      (h.continuous.1.comp_continuousOn hgc)
  have hbd : ∀ t, g t ∈ (𝓡∂ 2).boundary X := fun t => by
    by_contra hb
    rw [← mem_compl_iff, (𝓡∂ 2).compl_boundary, hin, ← hc, hcg, Circle.norm_coe] at hb
    exact lt_irrefl _ hb
  have hval : ∀ t ∈ Icc (0 : ℝ) π,
      (u (g t)).2 ∈ Circle.exp '' Ioo (-(3 * π / 2)) y ∪ Circle.exp '' Ioo y (π / 4) := by
    intro t ht
    by_cases hP : g t ∈ Pm ∪ Pp
    · refine Or.inl ⟨-π, ⟨by linarith, hy₀⟩, ?_⟩
      have hpt : u (g t) = point := by
        obtain ⟨⟨-, h1⟩, -, h2⟩ := h.asymptotic
        rcases hP with hP | hP
        · exact mem_singleton_iff.1 (h1.le ⟨_, hP, rfl⟩)
        · exact mem_singleton_iff.1 (h2.le ⟨_, hP, rfl⟩)
      rw [hpt, show -π = π - 2 * π by ring, Circle.periodic_exp.sub_eq]
      rfl
    have him : 0 ≤ (c (g t)).im := by
      rw [hcg, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    rcases (mem_alphaSet_iff _).1.1 (side h (hbd t) hP him)
      with h1 | h1
    · obtain ⟨z, hz, hz'⟩ := closure_openRect_subset ((range_spec h hn).2 (g t))
      rcases lt_trichotomy z y with hzy | hzy | hzy
      · exact Or.inl ⟨z, ⟨by linarith [hz.1], hzy⟩, hz'⟩
      · refine absurd (hbd t) ?_
        rw [eq_of_surface_eq h hn hq (Prod.ext (h1.trans hx.symm) (hz'.symm.trans (hzy ▸ hy')))]
        exact fun hqb => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hq, hqb⟩
      · exact Or.inr ⟨z, ⟨hzy, by linarith [hz.2]⟩, hz'⟩
    · exact Or.inr ⟨0, ⟨hy₁, by linarith⟩, by rw [Circle.exp_zero]; exact h1.symm⟩
  obtain ⟨t, ht, hte⟩ : ∃ t ∈ Icc (0 : ℝ) π, g t = e := by
    have hbe : e ∈ (𝓡∂ 2).boundary X := h.punctures.2.1 (Or.inr he)
    have heP : e ∉ Pm ∪ Pp := fun h' => disjoint_left.1 h.punctures.2.2.2 h' he
    have hn1 : ‖c e‖ = 1 := hv.isDiscMap.norm_boundary e hbe
    refine ⟨(c e).arg, ⟨Complex.arg_nonneg_iff.2 ?_, Complex.arg_le_pi _⟩, hinj ?_⟩
    · rw [hc, StripCover.IsStripMap.completion_of_notMem heP,
        show v e = 1 + ((v e).im : ℂ) * Complex.I from
          Complex.ext (by simp [CurveProjection.re_east h he]) (by simp)]
      exact (im_toDisc_of_line _).1.le
    · rw [hcg, Circle.coe_exp]
      have := Complex.norm_mul_exp_arg_mul_I (c e)
      rwa [hn1, Complex.ofReal_one, one_mul] at this
  have h0 : g 0 = p := hinj (by
    rw [hcg, hc, StripCover.IsStripMap.completion_of_mem_bot hp]; simp)
  have hopen : IsOpenMap Circle.exp := Circle.isCoveringMap_exp.isOpenMap
  obtain ⟨_, -, ⟨z, hz, rfl⟩, z', hz', hzz⟩ := (isPreconnected_Icc.image _ hwc) _ _
    (hopen (Ioo (-(3 * π / 2)) y) isOpen_Ioo) (hopen (Ioo y (π / 4)) isOpen_Ioo)
    (by rintro _ ⟨t, ht, rfl⟩; exact hval t ht)
    ⟨(u (g 0)).2, mem_image_of_mem _ ⟨le_rfl, hπ.le⟩, -π, ⟨by linarith, hy₀⟩, by
      rw [h0, ep, show -π = π - 2 * π by ring, Circle.periodic_exp.sub_eq]; rfl⟩
    ⟨(u (g t)).2, mem_image_of_mem _ ht, 0, ⟨hy₁, by linarith⟩, by
      rw [hte, ee, Circle.exp_zero]; rfl⟩
  have := (exp_eq_exp_iff (abs_lt.2 ⟨by linarith [hz.1, hz.2, hz'.1, hz'.2],
    by linarith [hz.1, hz.2, hz'.1, hz'.2]⟩)).1 hzz
  linarith [hz.2, hz'.1]

/-- The inverse of the torus over the lower half, read along the curve in a chart, is
holomorphic. -/
theorem differentiableAt_lowerCoordinate {ψ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hψ : ψ ∈ atlas (EuclideanHalfSpace 2) X) {z₀ : ℂ}
    (hz₀ : z₀ ∈ BorderedRiemannSurface.insideTarget ψ) :
    DifferentiableAt ℂ
      (fun z => Function.invFunOn proj openRect (u (BorderedRiemannSurface.insideParam ψ z)))
      z₀ := by
  set P := BorderedRiemannSurface.insideParam ψ
  set S := BorderedRiemannSurface.insideTarget ψ
  have hS : IsOpen S := BorderedRiemannSurface.isOpen_insideTarget ψ
  obtain ⟨hU, -, heq⟩ := h.holomorphic ψ hψ
  obtain ⟨hR, -, hinj, -⟩ := RectangleCurve.pieces_spec (Or.inl rfl)
  set g : ℂ → solidTorus.Surface := u ∘ P
  set ℓ : ℂ → ℂ := fun z => Function.invFunOn proj openRect (g z)
  have hmem : ∀ z ∈ S, g z ∈ proj '' openRect := fun z hz =>
    mem_openRect_of_interior h hn (BorderedRiemannSurface.insideParam_mem_interior hψ hz)
  have hproj : ∀ z ∈ S, proj (ℓ z) = g z := fun z hz => Function.invFunOn_eq (hmem z hz)
  have hreal : ∀ z ∈ S, DifferentiableAt ℝ ℓ z := fun z hz => by
    obtain ⟨w₀, hw₀, hgz⟩ := hmem z hz
    obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (g z) w₀ (hgz ▸ mem_chart_source ℂ _)
    have hgs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z := (hU z hz).contMDiffAt (hS.mem_nhds hz)
    have hev : ∀ᶠ a in 𝓝 (g z),
        Function.invFunOn proj openRect a = chartAt ℂ (g z) a - c := by
      have hN : proj '' {w | w ∈ openRect ∧ chartAt ℂ (g z) (proj w) = w + c} ∈ 𝓝 (g z) :=
        (congrArg 𝓝 hgz).ge (isOpenMap_proj.image_mem_nhds ((hR.eventually_mem hw₀).and hc))
      filter_upwards [hN] with a ⟨w, ⟨hw, hwc⟩, hwa⟩
      rw [← hwa, hinj.leftInvOn_invFunOn hw, hwc, add_sub_cancel_right]
    have hd : DifferentiableAt ℝ (fun s => chartAt ℂ (g z) (g s)) z :=
      mdifferentiableAt_iff_differentiableAt.1
        ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _)).comp z
          (hgs.mdifferentiableAt (by simp)))
    exact (hd.sub_const c).congr_of_eventuallyEq (hgs.continuousAt.eventually hev)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hreal z₀ hz₀, ?_⟩
  have hev : g =ᶠ[𝓝 z₀] fun z => proj (ℓ z) := by
    filter_upwards [hS.mem_nhds hz₀] with z hz using (hproj z hz).symm
  have hm := ((TorusDisk.hasMFDerivAt_proj_comp (hreal z₀ hz₀).hasFDerivAt).congr_of_eventuallyEq
    hev).mfderiv
  exact ((DFunLike.congr_fun hm Complex.I).symm.trans (heq z₀ hz₀).1).trans
    (congrArg (fun t : ℂ => Complex.I • t) (DFunLike.congr_fun hm (1 : ℂ)))

/-- **The curve is the rectangle read through an automorphism of the disc.** -/
theorem exists_automorphism : ∃ a μ : ℂ, ‖a‖ < 1 ∧ ‖μ‖ = 1 ∧
    ∀ q : X, ∃ z : CayleyDisc.Surface, rectangleMap z = u q ∧
      val z = μ * ((StripCover.completion v Pm Pp q - a) /
        (1 - conj a * StripCover.completion v Pm Pp q)) := by
  obtain ⟨p, -⟩ := exists_marked h
  have : Nonempty X := ⟨p⟩
  have hv := CurveProjection.isStripMap h
  set c := StripCover.completion v Pm Pp
  have hb := bijOn_completion h
  have hinj : Function.Injective c := fun _ _ e => hb.injOn trivial trivial e
  obtain ⟨hin, -⟩ := interior_spec h
  obtain ⟨-, -, hpinj, -⟩ := RectangleCurve.pieces_spec (Or.inl rfl)
  set ci := Function.invFun c
  have hci : ∀ r, ci (c r) = r := Function.leftInverse_invFun hinj
  have hcc : ∀ w ∈ closedBall (0 : ℂ) 1, c (ci w) = w := fun w hw => by
    obtain ⟨r, -, rfl⟩ := hb.surjOn hw
    rw [hci]
  have hlift : InjOn lift (ball 0 1) := lift_spec.2.1.mono fun z hz => (mem_ball_zero_iff.1 hz).le
  set H' : ℂ → ℂ := fun w =>
    Function.invFunOn lift (ball 0 1) (Function.invFunOn proj openRect (u (ci w))) with hH'
  have hint : ∀ w ∈ ball (0 : ℂ) 1, ci w ∈ (𝓡∂ 2).interior X := fun w hw =>
    (hin _).2 (show ‖c (ci w)‖ < 1 by
      rw [hcc w (ball_subset_closedBall hw)]; exact mem_ball_zero_iff.1 hw)
  have hR : ∀ w ∈ ball (0 : ℂ) 1,
      Function.invFunOn proj openRect (u (ci w)) ∈ lift '' ball 0 1 := fun w hw => by
    rw [lift_spec.2.2.2.1]
    exact Function.invFunOn_mem (mem_openRect_of_interior h hn (hint w hw))
  have hspec : ∀ w ∈ ball (0 : ℂ) 1, H' w ∈ ball (0 : ℂ) 1 ∧ proj (lift (H' w)) = u (ci w) :=
    fun w hw => ⟨Function.invFunOn_mem (hR w hw), by
      rw [hH', Function.invFunOn_eq (hR w hw),
        Function.invFunOn_eq (mem_openRect_of_interior h hn (hint w hw))]⟩
  have hbij : BijOn H' (ball 0 1) (ball 0 1) := by
    refine ⟨fun w hw => (hspec w hw).1, fun w hw w' hw' e => ?_, fun z hz => ?_⟩
    · have he : u (ci w) = u (ci w') := by rw [← (hspec w hw).2, e, (hspec w' hw').2]
      rw [← hcc w (ball_subset_closedBall hw), eq_of_surface_eq h hn (hint w' hw') he,
        hcc w' (ball_subset_closedBall hw')]
    · have hlz : lift z ∈ openRect := lift_spec.2.2.2.1 ▸ mem_image_of_mem lift hz
      obtain ⟨r, hr⟩ := (range_spec h hn).1 (subset_closure (mem_image_of_mem proj hlz))
      have hri : r ∈ (𝓡∂ 2).interior X := by
        rw [← (𝓡∂ 2).compl_boundary]
        exact CurveLocalDegree.notMem_boundary h
          (hr ▸ (RectangleCurve.pieces_spec (Or.inl rfl)).2.2.2 (mem_image_of_mem proj hlz))
      refine ⟨c r, mem_ball_zero_iff.2 ((hin r).1 hri), ?_⟩
      simp only [hH', hci, hr, hpinj.leftInvOn_invFunOn hlz, hlift.leftInvOn_invFunOn hz]
  have hdiff : DifferentiableOn ℂ H' (ball 0 1) := by
    intro w hw
    set r := ci w
    have hi := hint w hw
    set ψ := chartAt (EuclideanHalfSpace 2) r
    have hψ : ψ ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ r
    set S := BorderedRiemannSurface.insideTarget ψ
    set P := BorderedRiemannSurface.insideParam ψ
    have hS : IsOpen S := BorderedRiemannSurface.isOpen_insideTarget ψ
    set z := EuclideanHalfSpace.toComplex (ψ r)
    have hr : r ∈ ψ.source := mem_chart_source _ r
    have hz : z ∈ S := BorderedRiemannSurface.toComplex_mem_insideTarget hψ hr hi
    have hzr : P z = r := BorderedRiemannSurface.insideParam_toComplex hr
    have hfd : DifferentiableOn ℂ (c ∘ P) S := hv.isDiscMap.holomorphic ψ hψ
    have hcinj : InjOn (c ∘ P) S := fun a ha b hb' hab => by
      rw [← BorderedRiemannSurface.toComplex_insideParam ha,
        ← BorderedRiemannSurface.toComplex_insideParam hb']
      exact congrArg (fun t => (ψ t).toComplex) (hinj hab)
    have himg : (c ∘ P) '' S ∈ 𝓝 w := by
      rw [show w = (c ∘ P) z by rw [Function.comp_apply, hzr, hcc w (ball_subset_closedBall hw)]]
      rcases (hfd.analyticAt (hS.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds
        with hcon | hop
      · exfalso
        obtain ⟨y, hy, hyz⟩ := ((hcon.and (hS.mem_nhds hz)).filter_mono
          (nhdsWithin_le_nhds (s := {z}ᶜ))).and self_mem_nhdsWithin |>.exists
        exact hyz (hcinj hy.2 hz hy.1)
      · exact hop (image_mem_map (hS.mem_nhds hz))
    have hg := Kleinian.Uniformisation.differentiableOn_invFunOn hS hfd hcinj
    have hliftd := Kleinian.Uniformisation.differentiableOn_invFunOn isOpen_ball
      lift_spec.2.2.1 hlift
    set ℓ : ℂ → ℂ := fun s => Function.invFunOn proj openRect (u (P s))
    have hℓd : DifferentiableAt ℂ ℓ z := differentiableAt_lowerCoordinate h hn hψ hz
    have houter : DifferentiableAt ℂ (Function.invFunOn lift (ball 0 1)) (ℓ z) :=
      hliftd.differentiableAt (by
        rw [lift_spec.2.2.2.1]
        refine (RectangleCurve.pieces_spec (Or.inl rfl)).1.mem_nhds (Function.invFunOn_mem ?_)
        rw [hzr]
        exact mem_openRect_of_interior h hn hi)
    have hz' : Function.invFunOn (c ∘ P) S w = z := by
      rw [show w = (c ∘ P) z by rw [Function.comp_apply, hzr, hcc w (ball_subset_closedBall hw)],
        hcinj.leftInvOn_invFunOn hz]
    have hcomp : DifferentiableAt ℂ
        (fun y => Function.invFunOn lift (ball 0 1) (ℓ (Function.invFunOn (c ∘ P) S y))) w :=
      DifferentiableAt.comp w (hz'.symm ▸ houter.comp z hℓd :
        DifferentiableAt ℂ (fun s => Function.invFunOn lift (ball 0 1) (ℓ s))
          (Function.invFunOn (c ∘ P) S w)) (hg.differentiableAt himg)
    refine (hcomp.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [himg] with y hy
    obtain ⟨y, hy', rfl⟩ := hy
    simp only [hH', ℓ, Function.comp_apply, hci]
    rw [show Function.invFunOn (c ∘ P) S (c (P y)) = y from hcinj.leftInvOn_invFunOn hy']
  obtain ⟨a, μ, ha, hμ, hm⟩ := exists_mobius hdiff hbij
  refine ⟨a, μ, ha, hμ, fun q => ?_⟩
  set M : ℂ → ℂ := fun w => μ * ((w - a) / (1 - conj a * w))
  have hMle : ∀ w ∈ closedBall (0 : ℂ) 1, ‖M w‖ ≤ 1 := fun w hw => by
    rw [norm_mul, hμ, one_mul]
    exact (mobius_norm_le ha (mem_closedBall_zero_iff.1 hw)).2.1
  have hMc : ContinuousOn M (closedBall 0 1) := by
    refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div ?_ fun w hw =>
      (mobius_norm_le ha (mem_closedBall_zero_iff.1 hw)).1)
    fun_prop
  have hall : EqOn (fun w => proj (lift (M w))) (fun w => u (ci w)) (closedBall 0 1) := by
    refine EqOn.of_subset_closure (s := ball 0 1) (fun w hw => ?_) ?_ ?_ ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).ge
    · show proj (lift (M w)) = u (ci w)
      rw [show M w = H' w from (hm w hw).symm, (hspec w hw).2]
    · exact continuous_proj.comp_continuousOn (lift_spec.1.comp hMc fun w hw =>
        mem_closedBall_zero_iff.2 (hMle w hw))
    · exact h.continuous.1.comp_continuousOn (continuousOn_inverse h)
  have hq := mem_closedBall_zero_iff.2 (hv.isDiscMap.norm_le q)
  refine ⟨⟨M (c q), mem_closedBall_zero_iff.2 (hMle _ hq)⟩, ?_, rfl⟩
  exact (hall hq).trans (congrArg u (hci q))

/-- **Uniqueness.** The curve is a translate of the rectangle. -/
theorem exists_image_eq_translate :
    ∃ r : ℝ, (fun q => (u q, v q + r * Complex.I)) '' (Pm ∪ Pp ∪ E)ᶜ =
      (fun z => (rectangleMap z, strip 1 z)) '' (bottom ∪ top ∪ {vertex, secondVertex})ᶜ := by
  have hv := CurveProjection.isStripMap h
  obtain ⟨p, hp, q, hq, -, -, ep, eq, -⟩ := exists_marked h
  obtain ⟨a, μ, ha, hμ, hm⟩ := exists_automorphism h hn
  choose φ hφ hval using hm
  set c := StripCover.completion v Pm Pp with hc
  have hb := bijOn_completion h
  set m : ℂ → ℂ := fun w => μ * ((w - a) / (1 - conj a * w))
  have hμ0 : μ ≠ 0 := norm_ne_zero_iff.1 (by rw [hμ]; exact one_ne_zero)
  have hminj : InjOn m (closedBall 0 1) := fun w hw w' hw' e => by
    rw [← mobius_mobius ha (mem_closedBall_zero_iff.1 hw), mul_left_cancel₀ hμ0 e,
      mobius_mobius ha (mem_closedBall_zero_iff.1 hw')]
  have hmb : ∀ w, ‖w‖ ≤ 1 → ‖m w‖ ≤ 1 ∧ (‖w‖ < 1 → ‖m w‖ < 1) := fun w hw => by
    simp only [m, norm_mul, hμ, one_mul]
    exact ⟨(mobius_norm_le ha hw).2.1, (mobius_norm_le ha hw).2.2⟩
  have hcp : c p = 1 := StripCover.IsStripMap.completion_of_mem_bot hp
  have hcq : c q = -1 := hv.completion_of_mem_top hq
  have hends : ∀ w, w = (1 : ℂ) ∨ w = -1 → m w = 1 ∨ m w = -1 := by
    rintro w (rfl | rfl)
    · have := val_eq_of_rectangleMap_eq_point ((hφ p).trans ep)
      rwa [hval p, hcp] at this
    · have := val_eq_of_rectangleMap_eq_point ((hφ q).trans eq)
      rwa [hval q, hcq] at this
  have hone : m 1 ≠ m (-1) := fun e => by
    have := hminj (by simp) (by simp) e
    norm_num at this
  have hfix : m 1 = 1 ∧ m (-1) = -1 ∨ m 1 = -1 ∧ m (-1) = 1 := by
    rcases hends 1 (Or.inl rfl) with e | e <;> rcases hends (-1) (Or.inr rfl) with e' | e'
    exacts [absurd (e.trans e'.symm) hone, Or.inl ⟨e, e'⟩, Or.inr ⟨e, e'⟩,
      absurd (e.trans e'.symm) hone]
  have hreal : ∀ s : ℂ, ‖s‖ = 1 → (s * m 1 = 1 ∧ s * m (-1) = -1) →
      ∃ b : ℝ, |b| < 1 ∧ ∀ w ∈ closedBall (0 : ℂ) 1, s * m w = (w - b) / (1 - b * w) := by
    intro s hs hsm
    have hs0 : s ≠ 0 := norm_ne_zero_iff.1 (by rw [hs]; exact one_ne_zero)
    have hden : ∀ w ∈ closedBall (0 : ℂ) 1, 1 - conj a * w ≠ 0 := fun w hw =>
      (mobius_norm_le ha (mem_closedBall_zero_iff.1 hw)).1
    refine exists_real_mobius ?_ ?_ ?_ hsm.1 hsm.2
    · refine continuousOn_const.mul (continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).div ?_ hden))
      fun_prop
    · intro w hw
      exact (((((differentiableAt_id.sub_const a).div ((differentiableAt_id.const_mul _).const_sub 1)
        (hden w (ball_subset_closedBall hw))).const_mul μ)).const_mul s).differentiableWithinAt
    · refine ⟨fun w hw => ?_, fun w hw w' hw' e => hminj (ball_subset_closedBall hw)
        (ball_subset_closedBall hw') (mul_left_cancel₀ hs0 e), fun z hz => ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, hs, one_mul]
        exact (hmb w (mem_ball_zero_iff.1 hw).le).2 (mem_ball_zero_iff.1 hw)
      · have hz' : ‖z / s / μ‖ < 1 := by simpa [hs, hμ] using hz
        refine ⟨(z / s / μ - -a) / (1 - conj (-a) * (z / s / μ)), mem_ball_zero_iff.2
          ((mobius_norm_le (by rwa [norm_neg]) hz'.le).2.2 hz'), ?_⟩
        have := mobius_mobius (a := -a) (by rwa [norm_neg]) hz'.le
        rw [neg_neg] at this
        show s * (μ * _) = z
        rw [this]
        field_simp
  have hmain : m 1 = 1 ∧ m (-1) = -1 := by
    refine hfix.resolve_right fun hswap => ?_
    obtain ⟨b, hb', hbm⟩ := hreal (-1) (by simp) (by simp [hswap.1, hswap.2])
    have hI : (m Complex.I).im < 0 := by
      have := hbm Complex.I (by simp)
      rw [neg_one_mul, neg_eq_iff_eq_neg] at this
      rw [this, Complex.neg_im, neg_lt_zero, Complex.div_im]
      obtain ⟨h1, h2⟩ := abs_lt.1 hb'
      have hpos : 0 < Complex.normSq (1 - (b : ℂ) * Complex.I) := by
        simp [Complex.normSq_apply]; nlinarith
      rw [← sub_div]
      refine div_pos ?_ hpos
      simp
      nlinarith
    obtain ⟨s, -, hs⟩ := hb.surjOn (show Complex.I ∈ closedBall (0 : ℂ) 1 by simp)
    have hnotin : s ∉ Pm ∪ Pp := by
      rintro (h' | h')
      · have := hs.symm.trans (StripCover.IsStripMap.completion_of_mem_bot h')
        simpa using congrArg Complex.im this
      · have := hs.symm.trans (hv.completion_of_mem_top h')
        simpa using congrArg Complex.im this
    have hbd : s ∈ (𝓡∂ 2).boundary X :=
      hv.isDiscMap.mem_boundary_of_norm_eq_one hv.isNowhereConstant (by rw [hs]; simp)
    have hA : u s ∈ solidTorus.alphaSet :=
      side h hbd hnotin (by simp [hs])
    have hval' : val (φ s) = m Complex.I := by rw [hval s, hc, hs]
    have hn1 : ‖val (φ s)‖ = 1 := by
      rw [hval', norm_mul, hμ, one_mul]
      have e := TriangleCurve.mobius_normSq a Complex.I
      simp at e
      rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (mobius_norm_le ha (by simp)).1)]
      exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (by linarith)).symm
    have hB : rectangleMap (φ s) ∈ range (solidTorus.beta ⟨0, Nat.one_pos⟩) :=
      (rectangleMap_boundary hn1).2 (by rw [hval']; exact hI.le)
    have hpt : rectangleMap (φ s) = point := by
      have h2 := (mem_alphaSet_iff _).2.1 (mem_iUnion.2 ⟨_, hB⟩)
      rcases (mem_alphaSet_iff _).1.1 (hφ s ▸ hA) with h1 | h1
      · exact Prod.ext h1 h2
      · exact absurd (h2.symm.trans h1) exp_pi_ne_one
    rcases val_eq_of_rectangleMap_eq_point hpt with e | e <;> rw [hval'] at e <;>
      simp [e] at hI
  obtain ⟨b, hb', hbm⟩ := hreal 1 norm_one ⟨by rw [one_mul]; exact hmain.1,
    by rw [one_mul]; exact hmain.2⟩
  obtain ⟨r, hr⟩ := exists_translation hb'
  have hball : ∀ s, c s ∈ closedBall (0 : ℂ) 1 := fun s => hb.mapsTo trivial
  have hφinj : Function.Injective φ := fun s t e =>
    hb.injOn trivial trivial (hminj (hball s) (hball t) ((hval s).symm.trans
      ((congrArg val e).trans (hval t))))
  have hφp : φ p = pole true := val_injective (by
    rw [hval p, hcp]; exact hmain.1.trans (by simp [val_pole, centre]))
  have hφq : φ q = pole false := val_injective (by
    rw [hval q, hcq]; exact hmain.2.trans (by simp [val_pole, centre]))
  have hφsurj : Function.Surjective φ := fun z => by
    have hz := norm_val_le z
    have hz' : ‖val z / μ‖ ≤ 1 := by simpa [hμ] using hz
    obtain ⟨s, -, hs⟩ := hb.surjOn (mem_closedBall_zero_iff.2
      (mobius_norm_le (a := -a) (by rwa [norm_neg]) hz').2.1)
    refine ⟨s, val_injective ?_⟩
    rw [hval s, hc, hs]
    have := mobius_mobius (a := -a) (by rwa [norm_neg]) hz'
    rw [neg_neg] at this
    rw [this]
    field_simp
  have hPm : ∀ s, s ∈ Pm ↔ φ s ∈ bottom := fun s => by
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [show s = p from hb.injOn trivial trivial
        ((StripCover.IsStripMap.completion_of_mem_bot hs).trans hcp.symm)]
      exact hφp
    · rwa [hφinj ((hs : φ s = pole true).trans hφp.symm)]
  have hPp : ∀ s, s ∈ Pp ↔ φ s ∈ top := fun s => by
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [show s = q from hb.injOn trivial trivial ((hv.completion_of_mem_top hs).trans hcq.symm)]
      exact hφq
    · rwa [hφinj ((hs : φ s = pole false).trans hφq.symm)]
  have hE : ∀ s, s ∈ E ↔ φ s ∈ ({vertex, secondVertex} : Set CayleyDisc.Surface) := fun s => by
    rw [← h.eq_puncture_iff, ← hφ s, rectangleMap_eq_puncture_iff]
  have hmem : ∀ s, s ∈ (Pm ∪ Pp ∪ E)ᶜ ↔
      φ s ∈ (bottom ∪ top ∪ {vertex, secondVertex})ᶜ := fun s => by
    simp only [mem_compl_iff, mem_union, hPm, hPp, hE]
  have hheight : ∀ s ∈ (Pm ∪ Pp ∪ E)ᶜ,
      (u s, v s + r * Complex.I) = (rectangleMap (φ s), strip 1 (φ s)) := by
    intro s hs
    have hs' : s ∉ Pm ∪ Pp := fun h' => hs (Or.inl h')
    have hp' : φ s ∉ bottom ∪ top := fun h' => (hmem s).1 hs (Or.inl h')
    refine Prod.ext (hφ s).symm (StripCover.toDisc_inj (by simpa using h.strip s hs')
      (TrivialStrip.strip_re_mem 1 _) ?_)
    rw [hr _ (h.strip s hs'), toDisc_strip hp', hval s,
      ← StripCover.IsStripMap.completion_of_notMem hs', ← hbm _ (hball s), one_mul]
  refine ⟨r, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨φ s, (hmem s).1 hs, (hheight s hs).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, rfl⟩ := hφsurj t
    exact ⟨s, (hmem s).2 ht, hheight s ((hmem s).2 ht)⟩

end Unique

/-- **The count of the rectangle is one.** -/
theorem curveCount_rectangle :
    solidTorus.curveCount structureFamily gen gen chordSets = 1 := by
  have htr : ∀ (C : Set (solidTorus.Surface × ℂ)) (r : ℝ),
      solidTorus.translates ((fun w => (w.1, w.2 + r * Complex.I)) '' C) =
        solidTorus.translates C := fun C r => by
    have key : ∀ s : ℝ, (fun w : solidTorus.Surface × ℂ => (w.1, w.2 + s * Complex.I)) ''
        ((fun w => (w.1, w.2 + r * Complex.I)) '' C) =
        (fun w => (w.1, w.2 + (r + s : ℝ) * Complex.I)) '' C := fun s => by
      rw [image_image]
      refine image_congr fun w _ => Prod.ext rfl ?_
      push_cast
      ring
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨r + s, (key s).symm⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨s - r, (key (s - r)).trans (by rw [add_sub_cancel])⟩
  set O₀ := solidTorus.translates
    ((fun z => (rectangleMap z, strip 1 z)) '' (bottom ∪ top ∪ {vertex, secondVertex})ᶜ)
  have key : {O | ∃ n, solidTorus.embeddedIndex gen gen n chordSets = 1 ∧
      O ∈ solidTorus.imageModuliSpace structureFamily gen gen n chordSets} = {O₀} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨RectangleCurve.multiplicity, embeddedIndex_rectangle,
      mem_image_of_mem _ ⟨_, _, _, _, _, _, rectangleMap, strip 1, isCurve_rectangle,
        isDomain_rectangle, rfl⟩⟩, ?_⟩
    rintro _ ⟨n, -, C, ⟨X, iT, iC, Pm, Pp, E, u, v, hc, hd, rfl⟩, rfl⟩
    have := hc.source.1
    have := hc.source.2
    obtain ⟨r, hr⟩ := exists_image_eq_translate hc hd
    refine (htr _ r).symm.trans (congrArg solidTorus.translates ?_)
    rw [image_image]
    exact hr
  rw [AnalyticBorderedDiagram.curveCount_eq_imageCount ⟨univ, Filter.univ_mem,
    structureFamily_mem univ⟩, AnalyticBorderedDiagram.imageCount, key, ncard_singleton,
    Nat.cast_one]

end FloerTheory.BorderedExamples
