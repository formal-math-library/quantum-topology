/-
A loop crossing the band of a primitive curve once, null in the handlebody.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.BandTwist
import Canon.Lemmas.FloerLinks.Greene.Recognition.OffSlab
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoCollars
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold3.HandlebodyTwoGenerators
import Canon.Lemmas.FurtherProofs.LensRecognition.Proofs.MissingDisc
import Canon.Lemmas.Topology.ArcInPath
import Canon.Manifold.Orientation.Sphere

/-!
# A loop crossing the band once

On the surface of a handlebody of genus two the band of a primitive curve and the rim of a slab
missing it are together non-separating, when the surface off the curve carries the group of the
handlebody.  So an arc off both closes the crossing of the band up to an embedded circle; off
the slab it is a power of the curve, and a twist of the crossing makes it null in the handlebody.

## Main results

* `FurtherProofs.LensRecognition.exists_crossing_loop`: the circle and its disc.
-/

open Set Metric Topology Surface
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FurtherProofs.LensRecognition

open FloerLinks.Greene

open Manifold3

/-- A continuous function on a preconnected set whose exponential is `1` is constant. -/
theorem eq_of_circleExp_eq_one {T : Type*} [TopologicalSpace T] {s : Set T} (hs : IsPreconnected s)
    {f : T → ℝ} (hf : ContinuousOn f s) (h : ∀ x ∈ s, Circle.exp (f x) = 1) {x y : T} (hx : x ∈ s)
    (hy : y ∈ s) : f x = f y := by
  wlog hle : f x ≤ f y generalizing x y
  · exact (this hy hx (le_of_not_ge hle)).symm
  by_contra hne
  have hxy : f x + π ≤ f y := by
    obtain ⟨a, ha⟩ := Circle.exp_eq_one.1 (h x hx)
    obtain ⟨b, hb⟩ := Circle.exp_eq_one.1 (h y hy)
    have hab : a < b := by
      have : (a : ℝ) < b := by
        by_contra h'
        have := lt_of_le_of_ne hle hne
        nlinarith [Real.pi_pos]
      exact_mod_cast this
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    nlinarith [Real.pi_pos]
  obtain ⟨z, hz, hfz⟩ := hs.intermediate_value hx hy hf ⟨(by linarith [Real.pi_pos]), hxy⟩
  have h1 := h z hz
  rw [hfz, Circle.exp_add, h x hx, one_mul] at h1
  have h2 := congrArg Subtype.val h1
  rw [Circle.coe_exp, Circle.coe_one, Complex.exp_pi_mul_I] at h2
  norm_num at h2

variable {H : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Knot.Tube k}

/-- A tube split by a closed set along the real axis meets its frontier in the real points. -/
theorem mem_frontier_iff_im_eq_zero (hH : IsClosed H)
    (hU : (∀ t w, U 0 (t, w) ∈ H ↔ w.im ≤ 0) ∨ (∀ t w, U 0 (t, w) ∈ H ↔ 0 ≤ w.im)) (t : ℝ)
    (w : ℂ) : U 0 (t, w) ∈ frontier H ↔ w.im = 0 := by
  obtain ⟨sg, hsg, hH'⟩ : ∃ sg : ℝ, sg ≠ 0 ∧ ∀ t w, U 0 (t, w) ∈ H ↔ sg * w.im ≤ 0 := by
    rcases hU with h | h
    · exact ⟨1, one_ne_zero, fun t w => by rw [h, one_mul]⟩
    · exact ⟨-1, by norm_num, fun t w => by rw [h]; simp⟩
  constructor
  · intro h
    rcases lt_trichotomy (sg * w.im) 0 with h' | h' | h'
    · exfalso
      refine h.2 (mem_interior.2 ⟨U 0 '' {p | sg * p.2.im < 0}, ?_,
        U.isOpenMap 0 _ (isOpen_lt (by fun_prop) continuous_const), ⟨(t, w), h', rfl⟩⟩)
      rintro _ ⟨⟨t', w'⟩, hw', rfl⟩
      exact (hH' t' w').2 (le_of_lt hw')
    · exact (mul_eq_zero.1 h').resolve_left hsg
    · exact absurd ((hH' t w).1 (hH.frontier_subset h)) (not_le.2 h')
  · intro hw
    refine ⟨subset_closure ((hH' t w).2 (by simp [hw])), fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((U.contMDiff 0).continuous.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.1 hint) (x := (t, w)))
    have hmem : ((t, w + (ε / 2 * (sg / |sg|) : ℝ) * Complex.I) : ℝ × ℂ) ∈ ball (t, w) ε := by
      rw [mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_self_add_left, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        show abs (sg / |sg|) = 1 by rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hsg)], mul_one,
        abs_of_pos (half_pos hε)]
      linarith
    have h' := (hH' _ _).1 (hball hmem)
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, hw, zero_add] at h'
    have h1 : sg * (ε / 2 * (sg / |sg|)) = ε / 2 * |sg| := by
      rw [show sg * (ε / 2 * (sg / |sg|)) = ε / 2 * (sg * sg) / |sg| by ring, ← abs_mul_abs_self sg]
      field_simp
    have : 0 < ε / 2 * |sg| := by positivity
    linarith

/-- A circle of the surface of a handlebody on which some map winds does not separate it. -/
theorem isPreconnected_compl_of_degree (hH : IsSmoothHandlebody 2 H)
    (c : C(Circle, frontier H)) (hc : Function.Injective c) (ρ : C(frontier H, Circle))
    (hρ : Circle.degree (ρ.comp c) ≠ 0) : IsPreconnected (range c)ᶜ := by
  obtain ⟨hh⟩ := hH.nonempty_homeomorph_frontier
  let cS : C(Circle, standard 2) := (hh : C(frontier H, standard 2)).comp c
  have hS : IsPreconnected (range cS)ᶜ := by
    by_contra hsep
    refine hρ ?_
    rw [← degree_eq_zero_of_not_isPreconnected_compl
      (cS.continuous.isClosedEmbedding (hh.injective.comp hc)).isEmbedding hsep
      (ρ.comp (hh.symm : C(standard 2, frontier H)))]
    exact congrArg _ (ContinuousMap.ext fun z => by simp [cS])
  have e : (range c)ᶜ = hh.symm '' (range cS)ᶜ := by
    ext x
    constructor
    · intro hx
      exact ⟨hh x, fun ⟨z, hz⟩ => hx ⟨z, hh.injective hz⟩, hh.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩ ⟨z, hz⟩
      exact hy ⟨z, (congrArg hh hz).trans (hh.apply_symm_apply y)⟩
  rw [e]
  exact hS.image _ hh.symm.continuous.continuousOn

/-- **A loop crossing the band of a primitive curve once, null in the handlebody.**  A slab `d`
of the handlebody misses the tube of the curve and some map winds on its rim.  Then the rim does
not separate, and some circle of the surface off the slab meets the band in one twisted segment
across it and bounds a disc of the handlebody. -/
theorem exists_crossing_loop (hH : IsSmoothHandlebody 2 H)
    (hk : ∀ t, k 0 t ∈ frontier H) (hprim : IsPrimitiveCurve H k)
    (hsurj : ∃ (hsub : frontier H \ k.carrier ⊆ H) (x : ↥(frontier H \ k.carrier)),
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H \ k.carrier), H)) x))
    (hU : (∀ t w, U 0 (t, w) ∈ H ↔ w.im ≤ 0) ∨ (∀ t w, U 0 (t, w) ∈ H ↔ 0 ≤ w.im))
    {d : ℂ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hd : IsOpenEmbedding d)
    (hdH : ∀ p, d p ∈ H ↔ ‖p.1‖ ≤ 1)
    (hdF : ∀ p, d p ∈ frontier H ↔ ‖p.1‖ = 1)
    (hdU : ∀ (p : ℂ × ℝ) (t : ℝ) (w : ℂ), ‖w‖ ≤ 2 → d p ≠ U 0 (t, w))
    (hρ : ∃ (ρ : C(frontier H, Circle)) (r : C(Circle, frontier H)),
      (∀ z : Circle, (r z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = d ((z : ℂ), 0)) ∧
        Circle.degree (ρ.comp r) ≠ 0) :
    IsConnected (frontier H \ range fun z : Circle => d ((z : ℂ), 0)) ∧
    ∃ (n : ℤ) (e : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (f : C(closedBall (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsEmbedding e ∧ range e ⊆ frontier H ∧ (∀ u p, |p.2| ≤ 1 → e u ≠ d p) ∧
      (∀ t x : ℝ, |x| ≤ 1 → (U 0 (t + π * n * (x + 1), (x : ℂ)) ∈ range e ↔
        ∃ m : ℤ, t = m * (2 * π))) ∧
      (∀ z, f z ∈ H) ∧ ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → f z = e u := by
  classical
  have hHc : IsCompact H := hH.isCompact
  have hFH : frontier H ⊆ H := hHc.isClosed.frontier_subset
  have hUF : ∀ t x : ℝ, U 0 (t, (x : ℂ)) ∈ frontier H := fun t x =>
    (mem_frontier_iff_im_eq_zero hHc.isClosed hU _ _).2 (by simp)
  obtain ⟨hh⟩ := hH.nonempty_homeomorph_frontier
  have : LocallyPathConnectedSpace (standard 2) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : LocallyPathConnectedSpace (frontier H) := hh.isOpenEmbedding.locallyPathConnectedSpace
  -- the collars
  let q : Circle × ℝ → frontier H := fun p => ⟨d ((p.1 : ℂ), p.2), (hdF _).2 (Circle.norm_coe _)⟩
  have hq : IsOpenEmbedding q := by
    refine ⟨IsEmbedding.codRestrict (hd.isEmbedding.comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)) _ fun p => (hdF _).2 (Circle.norm_coe _),
      ?_⟩
    rw [show range q = Subtype.val ⁻¹' range d from Set.ext fun y => ⟨?_, ?_⟩]
    · exact hd.isOpen_range.preimage continuous_subtype_val
    · rintro ⟨p, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨⟨z, s⟩, hzs⟩
      exact ⟨(⟨z, mem_sphere_zero_iff_norm.2 ((hdF (z, s)).1 (hzs ▸ y.2))⟩, s), Subtype.ext hzs⟩
  let u : ℝ × ℝ → frontier H := fun p => ⟨U 0 (p.1, (p.2 : ℂ)), hUF _ _⟩
  have huc : Continuous u :=
    ((U.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _
  have hu : IsOpenMap u := by
    intro W hW
    have e : u '' W = Subtype.val ⁻¹' (U 0 '' {p | (p.1, p.2.re) ∈ W}) := by
      ext y
      constructor
      · rintro ⟨⟨t, x⟩, hW', rfl⟩
        exact ⟨(t, (x : ℂ)), by simpa using hW', rfl⟩
      · rintro ⟨⟨t, w⟩, hW', hy⟩
        have hw := (mem_frontier_iff_im_eq_zero hHc.isClosed hU t w).1 (hy ▸ y.2)
        refine ⟨(t, w.re), hW', Subtype.ext ?_⟩
        rw [← hy]
        exact congrArg (fun v => U 0 (t, v)) (Complex.ext (by simp) (by simp [hw]))
    rw [e]
    exact (U.isOpenMap 0 _ (hW.preimage (by fun_prop))).preimage continuous_subtype_val
  have huinj : ∀ {s t x y : ℝ}, u (s, x) = u (t, y) →
      x = y ∧ ∃ m : ℤ, s - t = m * (2 * π) := fun h => by
    obtain ⟨-, h1, h2⟩ := U.injective (congrArg Subtype.val h)
    exact ⟨Complex.ofReal_injective h1, h2⟩
  have huper : ∀ t x, u (t + 2 * π, x) = u (t, x) := fun t x => Subtype.ext (U.periodic 0 t _)
  have hdisj : ∀ z s t x, |x| ≤ 2 → q (z, s) ≠ u (t, x) := fun z s t x hx h =>
    hdU _ t (x : ℂ) (by simpa using hx) (congrArg Subtype.val h)
  set S := q '' (univ ×ˢ Icc (-1 : ℝ) 1)
  set B := u '' (univ ×ˢ Icc (-1 : ℝ) 1) with hBdef
  have hS : IsClosed S := ((isCompact_univ.prod isCompact_Icc).image hq.continuous).isClosed
  have huimage : ∀ J : Set ℝ, u '' (univ ×ˢ J) = u '' (Icc 0 (2 * π) ×ˢ J) := by
    refine fun J => Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
    rintro _ ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
    obtain ⟨t', ht', he⟩ := Function.Periodic.exists_mem_Ico₀
      (f := fun t => u (t, x)) (fun t => huper t x) Real.two_pi_pos t
    exact ⟨(t', x), ⟨Ico_subset_Icc_self ht', hx⟩, he.symm⟩
  have hB : IsClosed B := by
    rw [hBdef, huimage]
    exact ((isCompact_Icc.prod isCompact_Icc).image huc).isClosed
  have hR : IsPreconnected (q '' (univ ×ˢ {0}))ᶜ := by
    obtain ⟨ρ, r, hr, hdeg⟩ := hρ
    have e : q '' (univ ×ˢ {(0 : ℝ)}) = range r := by
      ext y
      constructor
      · rintro ⟨⟨z, s⟩, ⟨-, rfl⟩, rfl⟩
        exact ⟨z, Subtype.ext (hr z)⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(z, 0), ⟨mem_univ _, rfl⟩, Subtype.ext (hr z).symm⟩
    rw [e]
    refine isPreconnected_compl_of_degree hH r (fun a b hab => ?_) ρ hdeg
    have := hd.injective ((hr a).symm.trans ((congrArg Subtype.val hab).trans (hr b)))
    exact Subtype.ext (congrArg Prod.fst this)
  have hkmem : ∀ y : frontier H, y ∈ u '' (univ ×ˢ {(0 : ℝ)}) ↔
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ k.carrier := fun y => by
    constructor
    · rintro ⟨⟨t, x⟩, ⟨-, rfl⟩, rfl⟩
      exact mem_iUnion.2 ⟨0, t, by simp [u, U.core]⟩
    · intro hy
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hy
      obtain rfl := Subsingleton.elim i 0
      exact ⟨(t, 0), ⟨mem_univ _, rfl⟩, Subtype.ext (by simp [u, U.core, ← ht])⟩
  have hK : IsPreconnected (u '' (univ ×ˢ {(0 : ℝ)}))ᶜ := by
    let γ : C(Circle, frontier H) := ⟨fun z => ⟨Manifold.circleDescent (k 0) z, hk _⟩,
      (Manifold.contMDiff_circleDescent (k.contMDiff 0) (k.periodic 0)).continuous.subtype_mk _⟩
    obtain ⟨u₀, hu₀⟩ := exists_degree_ne_zero_of_isPrimitiveCurve hH hprim
      (γ := (⟨Set.inclusion hFH, continuous_inclusion hFH⟩ : C(frontier H, H)).comp γ)
      fun t => Manifold.circleDescent_exp (k.periodic 0) t
    have e : u '' (univ ×ˢ {(0 : ℝ)}) = range γ := by
      ext y
      rw [hkmem y, carrier_eq_range_circleDescent k]
      exact ⟨fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩⟩
    rw [e]
    refine isPreconnected_compl_of_degree hH γ (fun a b hab => ?_)
      (u₀.comp ⟨Set.inclusion hFH, continuous_inclusion hFH⟩) hu₀
    exact Manifold.injective_circleDescent (fun _ _ hst => (k.injective hst).2)
      (congrArg Subtype.val hab)
  -- the slab of the handlebody and the angle across it
  let c : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → H := fun w =>
    ⟨d ((w.1 : ℂ), (w.2 : ℝ)), (hdH _).2 (mem_closedBall_zero_iff.1 w.1.2)⟩
  have hcc : IsClosedEmbedding c := by
    refine Continuous.isClosedEmbedding ((hd.continuous.comp (by fun_prop)).subtype_mk _) ?_
    intro v w h
    have := hd.injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this :))
  have hopen : IsOpen (c '' {w | |(w.2 : ℝ)| < 1}) := by
    rw [show c '' {w | |(w.2 : ℝ)| < 1} = Subtype.val ⁻¹' (d '' {p | |p.2| < 1}) from
      Set.ext fun y => ⟨?_, ?_⟩]
    · exact (hd.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).preimage
        continuous_subtype_val
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, hw, rfl⟩
    · rintro ⟨⟨z, s⟩, hs, hzs⟩
      exact ⟨(⟨z, mem_closedBall_zero_iff.2 ((hdH (z, s)).1 (hzs ▸ y.2))⟩,
        ⟨s, abs_le.1 (le_of_lt hs)⟩), hs, Subtype.ext hzs⟩
  obtain ⟨Θ, hΘc, hΘW⟩ := exists_continuousMap_of_slab hcc hopen
    ⟨fun w => Circle.exp (π * ((w.2 : ℝ) + 1)), by fun_prop⟩ (ContinuousMap.const H (1 : Circle))
    fun w hw => by
      rcases (abs_eq zero_le_one).1 hw with h | h
      · simp only [ContinuousMap.coe_mk, h, ContinuousMap.const_apply]
        rw [show π * (1 + 1) = 2 * π by ring, Circle.exp_two_pi]
      · simp [h]
  let ι : C(frontier H, H) := ⟨Set.inclusion hFH, continuous_inclusion hFH⟩
  have hιS : ∀ y, ι y ∈ c '' {w | |(w.2 : ℝ)| < 1} → y ∈ S := by
    rintro y ⟨w, hw, hwy⟩
    have hy : d ((w.1 : ℂ), (w.2 : ℝ)) = y := congrArg Subtype.val hwy
    exact ⟨(⟨w.1, mem_sphere_zero_iff_norm.2 ((hdF _).1 (hy ▸ y.2))⟩, w.2),
      ⟨mem_univ _, w.2.2⟩, Subtype.ext hy⟩
  have hΘ₁ : ∀ y ∉ S, Θ (ι y) = 1 := fun y hy => hΘW _ fun h => hy (hιS y h)
  have hΘq : ∀ z s, Θ (ι (q (z, s))) = Circle.exp (2 * π * bandParam s) := fun z s => by
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · have e : ι (q (z, s)) = c (⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, ⟨s, hs⟩) :=
        Subtype.ext rfl
      rw [e, hΘc]
      show Circle.exp (π * (s + 1)) = _
      rw [bandParam, min_eq_right (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]
      congr 1
      ring
    · rw [hΘ₁ _ fun h => hs (hq.injective.mem_set_image.1 h).2]
      rcases not_and_or.1 hs with h | h
      · rw [bandParam_of_le (not_le.1 h).le, mul_zero, Circle.exp_zero]
      · rw [bandParam_of_ge (not_le.1 h).le, mul_one, Circle.exp_two_pi]
  -- the angle has no lift off the curve
  obtain ⟨hsub, x, hsurj⟩ := hsurj
  obtain ⟨eh, -⟩ := hH.exists_homeomorph_handlebody
  have := locallyPathConnectedSpace_of_homeomorph_handlebody eh
  have : PathConnectedSpace H := isPathConnected_iff_pathConnectedSpace.1 hH.isPathConnected
  have hnolift : ¬ ∃ Λ : frontier H → ℝ, ContinuousOn Λ (u '' (univ ×ˢ {(0 : ℝ)}))ᶜ ∧
      ∀ y ∈ (u '' (univ ×ˢ {(0 : ℝ)}))ᶜ, Circle.exp (Λ y) = Θ (ι y) := by
    rintro ⟨Λ, hΛc, hΛ⟩
    let j : C(↥(frontier H \ k.carrier), H) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
    let Λ' : C(↥(frontier H \ k.carrier), ℝ) := ⟨fun a => Λ ⟨a, a.2.1⟩,
      hΛc.comp_continuous (by fun_prop) fun a h => a.2.2 ((hkmem _).1 h)⟩
    obtain ⟨Λ₁, hΛ₁⟩ := Circle.exists_lift_of_forall_map_eq_one Θ (j x) fun α => by
      obtain ⟨β, rfl⟩ := hsurj α
      obtain ⟨P, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath β)
      exact Circle.map_eq_one_of_lift (Θ.comp j) Λ'
        (fun a => hΛ ⟨a, a.2.1⟩ fun h => a.2.2 ((hkmem _).1 h)) x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P))
    let L : frontier H → ℝ := fun y => if h : y ∈ range q then
      if 0 < h.choose.2 then 2 * π * (bandParam h.choose.2 - 1) else 2 * π * bandParam h.choose.2
      else 0
    have hLq : ∀ z s, L (q (z, s)) =
        if 0 < s then 2 * π * (bandParam s - 1) else 2 * π * bandParam s := fun z s => by
      have h : q (z, s) ∈ range q := mem_range_self _
      simp only [L, dif_pos h, hq.injective h.choose_spec]
    have hL0 : ∀ y ∉ S, L y = 0 := fun y hy => by
      by_cases h : y ∈ range q
      · obtain ⟨⟨z, s⟩, rfl⟩ := h
        rw [hLq]
        rcases not_and_or.1 (fun hs => hy ⟨(z, s), ⟨mem_univ _, hs⟩, rfl⟩ :
          ¬ (-1 ≤ s ∧ s ≤ 1)) with h | h
        · rw [if_neg (by linarith [not_le.1 h]), bandParam_of_le (not_le.1 h).le, mul_zero]
        · rw [if_pos (by linarith [not_le.1 h]), bandParam_of_ge (not_le.1 h).le, sub_self,
            mul_zero]
      · simp only [L, dif_neg h]
    have hLc : ContinuousOn L (q '' (univ ×ˢ {0}))ᶜ := fun y hy => by
      refine ContinuousAt.continuousWithinAt ?_
      by_cases h : y ∈ S
      · obtain ⟨⟨z, s⟩, -, rfl⟩ := h
        refine hq.continuousAt_iff.1 ?_
        have hs : s ≠ 0 := fun h0 => hy ⟨(z, s), ⟨mem_univ _, h0⟩, rfl⟩
        have hb := continuous_bandParam
        rcases hs.lt_or_gt with h0 | h0
        · refine (show ContinuousAt (fun p : Circle × ℝ => 2 * π * bandParam p.2) (z, s) by
            fun_prop).congr ?_
          filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds
            (⟨mem_univ z, h0⟩ : (z, s) ∈ univ ×ˢ Iio (0 : ℝ))] with p hp
          rw [Function.comp_apply, show p = (p.1, p.2) from rfl, hLq,
            if_neg (not_lt.2 (show p.2 ≤ 0 from le_of_lt hp.2))]
        · refine (show ContinuousAt (fun p : Circle × ℝ => 2 * π * (bandParam p.2 - 1)) (z, s) by
            fun_prop).congr ?_
          filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds
            (⟨mem_univ z, h0⟩ : (z, s) ∈ univ ×ˢ Ioi (0 : ℝ))] with p hp
          rw [Function.comp_apply, show p = (p.1, p.2) from rfl, hLq,
            if_pos (show 0 < p.2 from hp.2)]
      · exact Filter.EventuallyEq.continuousAt
          (Filter.eventually_of_mem (hS.isOpen_compl.mem_nhds h) hL0)
    have hLexp : ∀ y, Circle.exp (L y) = Θ (ι y) := fun y => by
      by_cases h : y ∈ range q
      · obtain ⟨⟨z, s⟩, rfl⟩ := h
        rw [hLq, hΘq]
        split_ifs
        · rw [mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, div_one]
        · rfl
      · rw [hΘ₁ y fun ⟨p, _, hp⟩ => h ⟨p, hp⟩]
        simp only [L, dif_neg h, Circle.exp_zero]
    have hout : ∀ s : ℝ, s ≠ 0 → q (1, s) ∈ (q '' (univ ×ˢ {0}))ᶜ := fun s hs h =>
      hs (hq.injective.mem_set_image.1 h).2
    have h1 := eq_of_circleExp_eq_one hR (f := fun y => Λ₁ (ι y) - L y)
      ((Λ₁.continuous.comp ι.continuous).continuousOn.sub hLc)
      (fun y _ => by rw [Circle.exp_sub, hΛ₁, hLexp, div_self']) (hout 1 one_ne_zero)
      (hout (-1) (by norm_num))
    have h2 := eq_of_circleExp_eq_one (isPreconnected_Icc (a := (-1 : ℝ)) (b := 1))
      (f := fun s => Λ₁ (ι (q (1, s))) - π * (s + 1))
      (Continuous.continuousOn (by have := hq.continuous; fun_prop))
      (fun s hs => by
        rw [Circle.exp_sub, hΛ₁, hΘq, bandParam, min_eq_right (by linarith [hs.2]),
          max_eq_right (by linarith [hs.1]),
          show 2 * π * ((s + 1) / 2) = π * (s + 1) by ring, div_self'])
      (right_mem_Icc.2 (by norm_num)) (left_mem_Icc.2 (by norm_num))
    simp only [hLq, bandParam_of_ge le_rfl, bandParam_of_le le_rfl] at h1
    norm_num at h1 h2
    linarith [Real.pi_pos]
  -- the complement of the band and the slab
  set G := (S ∪ B)ᶜ
  have hG : IsOpen G := (hS.union hB).isOpen_compl
  have hjoin : ∀ {a b}, a ∈ G → b ∈ G → JoinedIn G a b :=
    joinedIn_compl_bands hq hu huc (fun h => (huinj h).1) hS hB hdisj hR hK hΘq hΘ₁ hnolift
  have huG : ∀ t r, |r| ≤ 2 → 1 < |r| → u (t, r) ∈ G := fun t r h2 h1 h => by
    rcases h with ⟨⟨z, s⟩, -, h⟩ | ⟨⟨t', r'⟩, ⟨-, hr⟩, h⟩
    · exact hdisj z s t r h2 h
    · exact absurd (abs_le.2 ((huinj h).1 ▸ hr)) (not_le.2 h1)
  have hqG : ∀ z s, 1 < |s| → q (z, s) ∈ G := fun z s hs h => by
    rcases h with h | ⟨⟨t, r⟩, ⟨-, hr⟩, h⟩
    · exact absurd (abs_le.2 (hq.injective.mem_set_image.1 h).2) (not_le.2 hs)
    · exact hdisj z s t r ((abs_le.2 hr).trans (by norm_num)) h.symm
  -- the arc
  obtain ⟨γ', hγ', hγG⟩ : ∃ γ' : Path (u (0, 1)) (u (0, -1)), Function.Injective γ' ∧
      range γ' ⊆ insert (u (0, 1)) (insert (u (0, -1)) G) := by
    have h1 : JoinedIn (insert (u (0, 1)) (insert (u (0, -1)) G)) (u (0, 1)) (u (0, 2)) :=
      joinedIn_image (a := ((0 : ℝ), (1 : ℝ))) (b := ((0 : ℝ), (2 : ℝ))) huc
        ((convex_singleton (0 : ℝ)).prod (convex_Icc (1 : ℝ) 2) |>.isPathConnected
          ⟨(0, 1), by simp⟩)
        (by
          rintro ⟨t, r⟩ ⟨rfl : t = 0, hr⟩
          rcases hr.1.eq_or_lt with rfl | h
          · exact mem_insert _ _
          · exact .inr (.inr (huG 0 r (by rw [abs_of_pos (by linarith)]; exact hr.2)
              (by rwa [abs_of_pos (by linarith)]))))
        (by simp) (by simp)
    have h2 : JoinedIn (insert (u (0, 1)) (insert (u (0, -1)) G)) (u (0, -2)) (u (0, -1)) :=
      joinedIn_image (a := ((0 : ℝ), (-2 : ℝ))) (b := ((0 : ℝ), (-1 : ℝ))) huc
        ((convex_singleton (0 : ℝ)).prod (convex_Icc (-2 : ℝ) (-1)) |>.isPathConnected
          ⟨(0, -1), by norm_num⟩)
        (by
          rintro ⟨t, r⟩ ⟨rfl : t = 0, hr⟩
          rcases hr.2.eq_or_lt with rfl | h
          · exact .inr (mem_insert _ _)
          · exact .inr (.inr (huG 0 r (by rw [abs_of_neg (by linarith)]; linarith [hr.1])
              (by rw [abs_of_neg (by linarith)]; linarith))))
        (by norm_num) (by norm_num)
    have h3 := (h1.trans ((hjoin (huG 0 2 (by norm_num) (by norm_num))
      (huG 0 (-2) (by norm_num) (by norm_num))).mono
        ((subset_insert _ _).trans (subset_insert _ _)))).trans h2
    obtain ⟨γ', hi, hr⟩ := h3.somePath.exists_injective_range_subset
      fun h => by have := (huinj h).1; norm_num at this
    exact ⟨γ', hi, hr.trans (range_subset_iff.2 h3.somePath_mem)⟩
  have hγS : ∀ t, γ' t ∉ S := fun t h => by
    rcases hγG (mem_range_self t) with h' | h' | h'
    · obtain ⟨⟨z, s⟩, -, h⟩ := h' ▸ h
      exact hdisj z s 0 1 (by norm_num) h
    · obtain ⟨⟨z, s⟩, -, h⟩ := h' ▸ h
      exact hdisj z s 0 (-1) (by norm_num) h
    · exact h' (.inl h)
  -- loops off the slab
  let Φ : C(ℝ × ℝ, H) := ι.comp ⟨u, huc⟩
  set O := c '' {w | |(w.2 : ℝ)| < 1}
  have hΦO : ∀ t r, |r| ≤ 2 → Φ (t, r) ∉ O := fun t r hr h => by
    obtain ⟨⟨z, s⟩, -, h⟩ := hιS _ h
    exact hdisj z s t r hr h
  have hGO : MapsTo ι G Oᶜ := fun y hy h => hy (.inl (hιS y h))
  obtain ⟨hkH, hκprim⟩ := hprim
  have hx₀ : (⟨k 0 0, hkH 0⟩ : H) = Φ (0, 0) := Subtype.ext (by simp [Φ, ι, u, U.core])
  let κ : Path (Φ (0, 0)) (Φ (0, 0)) := (curveLoop H k hkH).cast hx₀.symm hx₀.symm
  have hκ : ∀ s : I, κ s = Φ (2 * π * s, 0) := fun s => Subtype.ext (by
    simp [κ, curveLoop, Φ, ι, u, U.core])
  have hface : ∀ (s : Icc (-1 : ℝ) 1), |(s : ℝ)| = 1 →
      JoinedIn Oᶜ (c (⟨0, by simp⟩, s)) (ι (q (1, s))) := fun s hs => by
    have e : ι (q (1, (s : ℝ))) = c (⟨1, by simp⟩, s) := Subtype.ext (by simp [ι, q, c])
    rw [e]
    refine joinedIn_image (s := univ ×ˢ {s}) hcc.continuous ?_ ?_ ⟨mem_univ _, rfl⟩
      ⟨mem_univ _, rfl⟩
    · have : PathConnectedSpace (closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
        ((convex_closedBall _ _).isPathConnected ⟨0, by simp⟩)
      exact isPathConnected_univ.prod (isPathConnected_singleton s)
    · rintro ⟨z, r⟩ ⟨-, rfl : r = s⟩ ⟨w, hw, hwc⟩
      rw [hcc.injective hwc] at hw
      exact absurd hs hw.ne
  have hside : ∀ s : ℝ, |s| = 1 → JoinedIn Oᶜ (ι (q (1, s))) (ι (q (1, 2 * s))) := fun s hs => by
    have h := joinedIn_image (G := Oᶜ) (f := fun r => ι (q (1, r * s))) (s := Icc (1 : ℝ) 2)
      (a := 1) (b := 2) (by have := hq.continuous; fun_prop)
      ((convex_Icc _ _).isPathConnected ⟨1, by simp⟩) (by
        rintro r hr ⟨w, hw, hwc⟩
        have := congrArg Prod.snd (hd.injective (congrArg Subtype.val hwc :))
        simp only at this
        have hw' : |(w.2 : ℝ)| < 1 := hw
        rw [this, abs_mul, hs, mul_one, abs_of_pos (by linarith [hr.1])] at hw'
        linarith [hr.1]) (by simp) (by simp)
    simpa using h
  have hbase : JoinedIn Oᶜ (Φ (0, 0)) (ι (u (0, 2))) :=
    joinedIn_image (f := fun r => Φ (0, r)) (s := Icc (0 : ℝ) 2) (a := 0) (b := 2) (by fun_prop)
      ((convex_Icc _ _).isPathConnected ⟨0, by simp⟩)
      (fun r hr => hΦO 0 r (by rw [abs_of_nonneg hr.1]; exact hr.2)) (by simp) (by simp)
  have hιjoin : ∀ {a b}, a ∈ G → b ∈ G → JoinedIn Oᶜ (ι a) (ι b) := fun ha hb =>
    ((hjoin ha hb).map ι.continuous).mono hGO.image_subset
  have hlo := (hbase.trans (hιjoin (huG 0 2 (by norm_num) (by norm_num))
    (hqG 1 (2 * -1) (by norm_num)))).trans ((hside (-1) (by norm_num)).symm.trans
      (hface ⟨-1, by norm_num⟩ (by norm_num)).symm)
  have hacross := ((hface ⟨-1, by norm_num⟩ (by norm_num)).trans (hside (-1) (by norm_num))).trans
    ((hιjoin (hqG 1 (2 * -1) (by norm_num)) (hqG 1 (2 * 1) (by norm_num))).trans
      ((hside 1 (by norm_num)).symm.trans (hface ⟨1, by norm_num⟩ (by norm_num)).symm))
  obtain ⟨eF, heF⟩ := exists_surjective_freeGroup_two hH (Φ (0, 0))
  obtain ⟨n, hn⟩ := exists_twist_homotopic_refl Φ
    (fun t x => congrArg ι (huper t x)) (γ'.map ι.continuous) κ hκ fun a b ha hb => by
      refine mem_zpowers_of_off_slab hcc hopen heF hlo.somePath hacross.somePath
        (fun t => hlo.somePath_mem t) (fun t => hacross.somePath_mem t)
        (fun t => by rw [hκ]; exact hΦO _ 0 (by norm_num)) ?_ _ fun t => ?_
      · have key : ∀ (y : H) (hy : (⟨k 0 0, hkH 0⟩ : H) = y), IsFreeGroup.IsPrimitiveElement
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              ((curveLoop H k hkH).cast hy.symm hy.symm))) := by
          rintro _ rfl
          exact hκprim
        exact key _ hx₀
      · have hI : ∀ r : I, |(r : ℝ)| ≤ 2 ∧ |(r : ℝ) - 1| ≤ 2 := fun r =>
          ⟨abs_le.2 ⟨by linarith [r.2.1], by linarith [r.2.2]⟩,
            abs_le.2 ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩
        simp only [Path.trans_apply]
        split_ifs
        · rw [hb]; exact hΦO 0 _ (hI _).1
        · exact fun h => hγS _ (hιS _ h)
        · rw [ha]; exact hΦO 0 _ (hI _).2
  -- the circle
  have hend : u (0 + π * n * (2 * (1 : ℝ)), 2 * (1 : ℝ) - 1) = u (0, 1) := by
    have hp : Function.Periodic (fun t => u (t, (1 : ℝ))) (2 * π) := fun t => huper t 1
    convert (hp.int_mul n 0) using 3 <;> ring
  let sT : Path (u (0, -1)) (u (0, 1)) :=
    { toFun := fun s => u (0 + π * n * (2 * (s : ℝ)), 2 * (s : ℝ) - 1)
      continuous_toFun := huc.comp (by fun_prop)
      source' := by simp
      target' := by simpa using hend }
  have hsTB : ∀ s : I, sT s ∈ B := fun s => ⟨_, ⟨mem_univ _,
    by constructor <;> linarith [unitInterval.nonneg s, unitInterval.le_one s]⟩, rfl⟩
  have hsTinj : Function.Injective sT := fun a b h => Subtype.ext (by
    have := (huinj h).1
    linarith)
  have hmeet : ∀ t, γ' t ∈ B → t = 0 ∨ t = 1 := fun t h => by
    rcases hγG (mem_range_self t) with h' | h' | h'
    · exact .inl (hγ' (h'.trans γ'.source.symm))
    · exact .inr (hγ' (h'.trans γ'.target.symm))
    · exact absurd (Or.inr h) h'
  have hpinj : ∀ s t, (sT.trans γ') s = (sT.trans γ') t →
      s = t ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) := by
    have key : ∀ (s t : I) (hs : (s : ℝ) ≤ 1 / 2) (ht : ¬ (t : ℝ) ≤ 1 / 2)
        (s' t' : I), (s' : ℝ) = 2 * s → (t' : ℝ) = 2 * t - 1 → sT s' = γ' t' →
        s = t ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) := by
      intro s t hs ht s' t' hs' ht' h
      rcases hmeet t' (h ▸ hsTB s') with h0 | h0
      · rw [h0, Icc.coe_zero] at ht'; linarith
      · have : sT s' = sT 0 := h.trans (by rw [h0, γ'.target, sT.source])
        rw [hsTinj this, Icc.coe_zero] at hs'
        rw [h0, Icc.coe_one] at ht'
        exact .inr ⟨.inl (Subtype.ext (show (s : ℝ) = 0 by linarith)),
          .inr (Subtype.ext (show (t : ℝ) = 1 by linarith))⟩
    intro s t h
    simp only [Path.trans_apply] at h
    split_ifs at h with hs ht ht
    · have := congrArg Subtype.val (hsTinj h)
      exact .inl (Subtype.ext (by simpa using this))
    · exact key s t hs ht _ _ rfl rfl h
    · exact ((key t s ht hs _ _ rfl rfl h.symm).imp Eq.symm And.symm)
    · have := congrArg Subtype.val (hγ' h)
      exact .inl (Subtype.ext (by simpa using this))
  have hnull : ((sT.trans γ').map ι.continuous).Homotopic (Path.refl _) := by
    rw [Path.map_trans]
    rw [show sT.map ι.continuous = twistSegment Φ (fun t x => congrArg ι (huper t x)) n from
      Path.ext (funext fun s => congrArg ι (congrArg u (Prod.ext (zero_add _) rfl)))]
    exact hn
  obtain ⟨e', f', he', hrange, hf'⟩ := exists_isEmbedding_of_loop ι _ hpinj hnull
  refine ⟨⟨?_, ?_⟩, n, fun z => (e' z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    (⟨Subtype.val, continuous_subtype_val⟩ : C(H, _)).comp f', IsEmbedding.subtypeVal.comp he',
    ?_, ?_, ?_, fun z => (f' z).2, fun z v hzv => congrArg Subtype.val (hf' z v hzv)⟩
  · exact ⟨_, hUF 0 0, fun ⟨z, hz⟩ => hdU _ 0 0 (by norm_num) hz⟩
  · have e : frontier H \ range (fun z : Circle => d ((z : ℂ), 0)) =
        Subtype.val '' (q '' (univ ×ˢ {(0 : ℝ)}))ᶜ := by
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        exact ⟨⟨y, hy⟩, fun ⟨⟨z, s⟩, ⟨_, h0⟩, h⟩ => hy' ⟨z, by
          rw [show s = 0 from h0] at h; exact congrArg Subtype.val h⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, fun ⟨z, hz⟩ => hy ⟨(z, 0), ⟨mem_univ _, rfl⟩, Subtype.ext hz⟩⟩
    rw [e]
    exact hR.image _ continuous_subtype_val.continuousOn
  · rintro _ ⟨z, rfl⟩
    exact (e' z).2
  · intro v p hp h
    have hv : e' v ∈ range (sT.trans γ') := hrange ▸ mem_range_self v
    have hS' : e' v ∈ S := ⟨(⟨p.1, mem_sphere_zero_iff_norm.2 ((hdF p).1 (h ▸ (e' v).2))⟩, p.2),
      ⟨mem_univ _, abs_le.1 hp⟩, Subtype.ext h.symm⟩
    rw [Path.trans_range] at hv
    rcases hv with ⟨s, hs⟩ | ⟨s, hs⟩
    · obtain ⟨⟨z, r⟩, -, hzr⟩ := hS'
      obtain ⟨⟨t', r'⟩, ⟨-, hr'⟩, ht'⟩ := hsTB s
      exact hdisj z r t' r' ((abs_le.2 hr').trans (by norm_num))
        (hzr.trans (hs.symm.trans ht'.symm))
    · exact hγS s (hs.symm ▸ hS')
  · intro t x hx
    have hxI : (x + 1) / 2 ∈ I := by
      rw [abs_le] at hx
      constructor <;> linarith
    constructor
    · rintro ⟨v, hv⟩
      have hv' : e' v = u (t + π * n * (x + 1), x) := Subtype.ext hv
      have hr : e' v ∈ range (sT.trans γ') := hrange ▸ mem_range_self v
      have hs : ∃ s : I, sT s = u (t + π * n * (x + 1), x) := by
        rw [Path.trans_range] at hr
        rcases hr with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact ⟨s, hs.trans hv'⟩
        · rcases hmeet s (hs.symm ▸ hv' ▸ ⟨_, ⟨mem_univ _, abs_le.1 hx⟩, rfl⟩) with h0 | h0
          · exact ⟨1, sT.target.trans (γ'.source.symm.trans (h0 ▸ hs.trans hv'))⟩
          · exact ⟨0, sT.source.trans (γ'.target.symm.trans (h0 ▸ hs.trans hv'))⟩
      obtain ⟨s, hs⟩ := hs
      obtain ⟨hsx, m, hm⟩ := huinj hs
      refine ⟨-m, ?_⟩
      rw [show x + 1 = 2 * (s : ℝ) by linarith] at hm
      push_cast
      linarith
    · rintro ⟨m, rfl⟩
      have h : u ((m : ℝ) * (2 * π) + π * n * (x + 1), x) ∈ range (sT.trans γ') := by
        rw [Path.trans_range]
        refine .inl ⟨⟨_, hxI⟩, ?_⟩
        have hp : Function.Periodic (fun t => u (t, x)) (2 * π) := fun t => huper t x
        show u (0 + π * n * (2 * ((x + 1) / 2)), 2 * ((x + 1) / 2) - 1) = _
        rw [show 2 * ((x + 1) / 2) = x + 1 by ring, add_sub_cancel_right, zero_add]
        simpa [add_comm] using (hp.int_mul m (π * n * (x + 1))).symm
      rw [← hrange] at h
      obtain ⟨v, hv⟩ := h
      exact ⟨v, congrArg Subtype.val hv⟩

end FurtherProofs.LensRecognition

end
