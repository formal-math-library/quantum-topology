/-
Maps to the circle from bands about disjoint circles that do not separate a surface.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BDC.CrossingDegree
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.CircleClasses
import Canon.Lemmas.Topology.PlanarSign

/-!
# Band maps of a cut system

Disjoint smooth circles whose union does not separate an oriented surface have bands and dual
curves, each of which crosses its circle once and misses the others, such that a band meets no
other circle and no dual curve of another circle.  The dual maps of the bands have degree zero
along the circles and the identity as matrix of degrees along the duals, and their degrees along
any curve are read off the heights in the bands.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, proof of
Corollary 1.2, where the first homology is read off a Heegaard diagram.

## Main results

* `FloerAnalysis.BDC.exists_bandMaps`.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BDC

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {n : ℕ} {f : Fin n → Circle → X}

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- Near the core of a band the imaginary part of the dual map has the sign opposite to the
height. -/
theorem height_mul_im_dualMap_neg {e : ℝ × ℝ → X} (he : IsAnnularBand (𝓡 2) e) {x : X}
    (hx : x ∈ range e) (hs : |bandHeight e x| < 1 / 2) (h0 : bandHeight e x ≠ 0) :
    bandHeight e x * (IsAnnularBand.dualMap e x : ℂ).im < 0 := by
  obtain ⟨q, rfl⟩ := hx
  rw [he.bandHeight_apply] at hs h0 ⊢
  rw [he.dualMap_apply]
  set s := q.2
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  have him : (Band.phase s : ℂ).im = Real.sin (2 * π * Band.step s) := by
    rw [Band.phase, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hmono := fun x y hx hy => @smoothTransition_strictMonoOn x hx y hy
  have hI : s + 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hπ := Real.pi_pos
  rw [him, Band.step]
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have a1 := hmono _ (1 / 2) hI ⟨by norm_num, by norm_num⟩ (by linarith)
    have a2 := hmono 0 _ ⟨le_rfl, zero_le_one⟩ hI (by linarith)
    rw [smoothTransition_half] at a1
    rw [Real.smoothTransition.zero_of_nonpos le_rfl] at a2
    exact mul_neg_of_neg_of_pos hneg
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))
  · have a1 := hmono (1 / 2) _ ⟨by norm_num, by norm_num⟩ hI (by linarith)
    have a2 := hmono _ 1 hI ⟨zero_le_one, le_rfl⟩ (by linarith)
    rw [smoothTransition_half] at a1
    rw [Real.smoothTransition.one_of_one_le le_rfl] at a2
    refine mul_neg_of_pos_of_neg hpos ?_
    rw [show 2 * π * Real.smoothTransition (s + 1 / 2) =
      (2 * π * Real.smoothTransition (s + 1 / 2) - 2 * π) + 2 * π by ring, Real.sin_add_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)

/-- A simple closed curve as a map of the circle. -/
def curveMap (d : SimpleClosedCurve (𝓡 2) X) : C(Circle, X) :=
  ⟨(d.periodic.lift : AddCircle (1 : ℝ) → X) ∘ (AddCircle.homeomorphCircle one_ne_zero).symm,
    (show Continuous (d.periodic.lift : AddCircle (1 : ℝ) → X) from
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
        d.contMDiff_toFun.continuous).comp (Homeomorph.continuous _)⟩

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- The map of a curve at an angle is the curve at the corresponding fraction of a turn. -/
theorem curveMap_exp (d : SimpleClosedCurve (𝓡 2) X) (u : ℝ) :
    curveMap d (Circle.exp u) = d (u / (2 * π)) := by
  have : (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp u) =
      ((u / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    congr 1
    field_simp
  simp only [curveMap, ContinuousMap.coe_mk, comp_apply, this]
  exact d.periodic.lift_coe _

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- The dual map of a band has degree `1` or `-1` along a curve that crosses its core once,
transversally. -/
theorem natAbs_degree_dualMap_curveMap {e : ℝ × ℝ → X} (he : IsAnnularBand (𝓡 2) e)
    (d : SimpleClosedCurve (𝓡 2) X) (htr : (he.parallel 0).IsTransverse d) {p : X}
    (hp : (he.parallel 0).range ∩ d.range = {p}) (u : C(X, Circle))
    (hu : ∀ x, u x = IsAnnularBand.dualMap e x) :
    (Circle.degree (u.comp (curveMap d))).natAbs = 1 := by
  obtain ⟨hpa, ⟨t₀, ht₀⟩⟩ : p ∈ (he.parallel 0).range ∧ p ∈ d.range := hp.symm.subset rfl
  obtain ⟨hpe, hp0⟩ := he.mem_range_parallel_iff.1 hpa
  set h : ℝ → ℝ := fun t => bandHeight e (d t)
  have hne : deriv h t₀ ≠ 0 :=
    (he.isTransverse_parallel_iff d 0).1 htr t₀ (ht₀ ▸ hpe) (ht₀ ▸ hp0)
  have hder : HasDerivAt h (deriv h t₀) t₀ := (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, 0 < ((σ : ℤ) : ℝ) * deriv h t₀ := by
    rcases lt_or_gt_of_ne hne with h | h
    exacts [⟨-1, by simpa using h⟩, ⟨1, by simpa using h⟩]
  have hslope : ∀ᶠ v in 𝓝[≠] t₀, 0 < ((σ : ℤ) : ℝ) * ((v - t₀) * h v) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hder).const_mul ((σ : ℤ) : ℝ)
    filter_upwards [h1.eventually (eventually_gt_nhds hσ), self_mem_nhdsWithin] with v hv hvne
    have h0 : h t₀ = 0 := by simp [h, show d t₀ = p from ht₀, hp0]
    have hsub : v - t₀ ≠ 0 := sub_ne_zero.2 hvne
    rw [slope_def_field, h0, sub_zero] at hv
    have := mul_pos hv (mul_self_pos.2 hsub)
    rwa [show ((σ : ℤ) : ℝ) * (h v / (v - t₀)) * ((v - t₀) * (v - t₀)) =
      ((σ : ℤ) : ℝ) * ((v - t₀) * h v) by field_simp] at this
  have hnear : ∀ᶠ v in 𝓝 t₀, d v ∈ range e ∧ |h v| < 1 / 2 := by
    have hh : Tendsto h (𝓝 t₀) (𝓝 0) := by
      have h0 : h t₀ = 0 := by simp [h, show d t₀ = p from ht₀, hp0]
      have := hder.continuousAt.tendsto
      rwa [h0] at this
    exact (d.contMDiff_toFun.continuous.continuousAt.eventually_mem
      (he.isOpen_range.mem_nhds (ht₀ ▸ hpe))).and
      ((hh.eventually (eventually_abs_sub_lt 0 (by norm_num : (0 : ℝ) < 1 / 2))).mono
        fun v hv => by simpa using hv)
  have key := degree_eq_sum_of_crossings (φ := u.comp (curveMap d))
    (fun _ : Unit => Circle.exp (2 * π * t₀)) (fun _ _ _ => rfl) (fun w => ?_) (fun _ => σ)
    (fun _ t ht => ?_) fun _ t ht => ?_
  · simp only [Finset.univ_unique, Finset.sum_singleton] at key
    rw [key]
    rcases Int.units_eq_one_or σ with h | h <;> simp [h]
  · obtain ⟨v, rfl⟩ := Circle.exp_surjective w
    rw [ContinuousMap.comp_apply, hu, curveMap_exp,
      show (-1 : Circle) = Circle.exp π from (Circle.exp_eq_neg_one_iff.2 ⟨0, by simp⟩).symm,
      he.dualMap_eq_exp_pi_iff]
    constructor
    · intro hv
      obtain ⟨m, hm⟩ := d.injective_mod t₀ (v / (2 * π))
        (ht₀.trans (hp.subset ⟨hv, mem_range_self _⟩).symm)
      refine ⟨(), Circle.exp_eq_exp.2 ⟨-m, ?_⟩⟩
      rw [div_eq_iff (by positivity)] at hm
      rw [hm]
      push_cast
      ring
    · intro hv
      obtain ⟨y, hy⟩ := hv
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hy.symm
      have hdv : d (v / (2 * π)) = p := by
        rw [show v / (2 * π) = t₀ + (m : ℤ) • (1 : ℝ) by
          rw [hm, zsmul_eq_mul]; field_simp]
        exact (d.periodic.zsmul m t₀).trans ht₀
      obtain ⟨t, ht⟩ := hpa
      exact ⟨t, ht.trans hdv.symm⟩
  all_goals
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ht
    have hmap : Tendsto (fun v => v / (2 * π) - m) (𝓝 t) (𝓝 t₀) := by
      refine (Continuous.tendsto' (by fun_prop) t t₀ ?_)
      rw [hm]
      field_simp
      ring
    have hmap' : Tendsto (fun v => v / (2 * π) - m) (𝓝[≠] t) (𝓝[≠] t₀) :=
      tendsto_nhdsWithin_iff.2 ⟨hmap.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun v hv h => hv (by
          rw [mem_singleton_iff, hm]
          rw [mem_singleton_iff] at h
          field_simp at h
          linarith)⟩
    filter_upwards [nhdsWithin_mono t (fun v (hv : v ∈ _) => ne_of_mem_of_not_mem hv (by simp))
      (hmap'.eventually (hslope.and (hnear.filter_mono nhdsWithin_le_nhds))),
      self_mem_nhdsWithin] with v hv hside
    obtain ⟨hpos, hmem, habs⟩ := hv
    set w := v / (2 * π) - m
    have hw : u.comp (curveMap d) (Circle.exp v) = IsAnnularBand.dualMap e (d w) := by
      rw [ContinuousMap.comp_apply, hu, curveMap_exp,
        show v / (2 * π) = w + (m : ℤ) • (1 : ℝ) by simp [w],
        show d (w + (m : ℤ) • (1 : ℝ)) = d w from d.periodic.zsmul m w]
    rw [hw]
    have hne' : bandHeight e (d w) ≠ 0 := fun h0 => by simp [h, h0] at hpos
    have := height_mul_im_dualMap_neg he hmem habs hne'
    change 0 < ((σ : ℤ) : ℝ) * ((w - t₀) * bandHeight e (d w)) at hpos
    have hwt : w - t₀ = (v - t) / (2 * π) := by
      simp only [w, hm]
      field_simp
      ring
    simp only [mem_Ioi, mem_Iio] at hside
    rw [hwt] at hpos
    have h2 := mul_neg_of_pos_of_neg hpos this
    rw [show ((σ : ℤ) : ℝ) * ((v - t) / (2 * π) * bandHeight e (d w)) *
      (bandHeight e (d w) * (IsAnnularBand.dualMap e (d w) : ℂ).im) =
      bandHeight e (d w) * bandHeight e (d w) / (2 * π) *
        (((σ : ℤ) : ℝ) * (IsAnnularBand.dualMap e (d w) : ℂ).im * (v - t)) by ring] at h2
    have h3 : ((σ : ℤ) : ℝ) * (IsAnnularBand.dualMap e (d w) : ℂ).im * (v - t) < 0 :=
      (mul_neg_iff.1 h2).elim And.right fun h4 => absurd h4.1
        (not_lt.2 (div_nonneg (mul_self_nonneg _) (by positivity)))
    nlinarith

/-- **Band maps of a cut system.**  Disjoint smooth circles whose union does not separate have
maps to the circle that are `-1` exactly on them, with heights near them that tell the sides, of
degree zero along the circles and the identity as matrix of degrees along further curves. -/
theorem exists_bandMaps (o : ManifoldOrientation (𝓡 2) X)
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hconn : IsPreconnected (⋃ i, range (f i))ᶜ) :
    ∃ (u : Fin n → C(X, Circle)) (W : Fin n → Set X) (ht : Fin n → X → ℝ)
      (γ : Fin n → C(Circle, X)),
      (∀ i, IsOpen (W i) ∧ range (f i) ⊆ W i ∧ ContinuousOn (ht i) (W i) ∧
        (∀ x ∈ W i, ht i x = 0 ↔ x ∈ range (f i)) ∧
        (∀ x ∈ range (f i), ∀ N ∈ 𝓝 x, (∃ y ∈ N, 0 < ht i y) ∧ ∃ y ∈ N, ht i y < 0) ∧
        (∀ x, u i x = -1 ↔ x ∈ range (f i)) ∧
        ∀ x ∈ W i, |ht i x| < 1 / 2 → ht i x ≠ 0 → ht i x * (u i x : ℂ).im < 0) ∧
      (∀ i k, Circle.degree ((u i).comp ⟨f k, (hf k).isEmbedding.continuous⟩) = 0) ∧
      ∀ i k, Circle.degree ((u i).comp (γ k)) = if i = k then 1 else 0 := by
  classical
  have hcl : ∀ j, IsClosed (range (f j)) := fun j =>
    (isCompact_range (hf j).isEmbedding.continuous).isClosed
  let U : Fin n → Set X := fun i => (⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (f j))ᶜ
  have hU : ∀ i, IsOpen (U i) := fun i =>
    ((toFinite _).isClosed_biUnion fun j _ => hcl j).isOpen_compl
  have hiU : ∀ i, range (f i) ⊆ U i := fun i x hx h => by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hd (fun e : i = j => hj (by simp [e]))) hx hxj
  have hcurve : ∀ i, ∃ a : SimpleClosedCurve (𝓡 2) X, a.range = range (f i) := fun i => by
    obtain ⟨e, he, hr⟩ := Canon.Floer.Heegaard.Nice.exists_orientedBand o (hf i)
    exact ⟨he.1.parallel 0, hr⟩
  choose a ha using hcurve
  have hdual : ∀ i, ∃ d : SimpleClosedCurve (𝓡 2) X, d.range ⊆ U i ∧ (a i).IsTransverse d ∧
      ((a i).range ∩ d.range).ncard = 1 := fun i => by
    refine exists_dual o (hU i) (ha i ▸ hiU i) ?_
    rw [ha]
    convert hconn using 1
    ext x
    simp only [U, Set.mem_sdiff, mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩ ⟨j, hj⟩
      exact (eq_or_ne j i).elim (fun e => h2 (e ▸ hj)) fun e => h1 ⟨j, e, hj⟩
    · intro h
      exact ⟨fun ⟨j, _, hj⟩ => h ⟨j, hj⟩, fun hi => h ⟨i, hi⟩⟩
  choose d hdU hdt hdc using hdual
  let U' : Fin n → Set X := fun i => U i \ ⋃ k ∈ ({i}ᶜ : Set (Fin n)), (d k).range
  have hU' : ∀ i, IsOpen (U' i) := fun i => (hU i).sdiff
    ((toFinite _).isClosed_biUnion fun k _ => (d k).isCompact_range.isClosed)
  have haU' : ∀ i, (a i).range ⊆ U' i := fun i x hx => by
    refine ⟨hiU i (ha i ▸ hx), fun h => ?_⟩
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 h
    exact hdU k hxk (mem_iUnion₂.2 ⟨i, fun e => hk (by simp [mem_singleton_iff.1 e]), ha i ▸ hx⟩)
  choose e he hcore heU using fun i => exists_annularBand_subset o (hU' i) (haU' i)
  let u : Fin n → C(X, Circle) := fun i => ⟨IsAnnularBand.dualMap (e i),
    continuous_induced_rng.2 (he i).contMDiff_dualMap.continuous⟩
  have hneg : ∀ i x, u i x = -1 ↔ x ∈ range (f i) := fun i x => by
    rw [show (-1 : Circle) = Circle.exp π from (Circle.exp_eq_neg_one_iff.2 ⟨0, by simp⟩).symm,
      ← ha i, ← hcore i]
    exact (he i).dualMap_eq_exp_pi_iff
  have hone : ∀ i x, x ∉ U' i → u i x = 1 := fun i x hx => by
    show IsAnnularBand.dualMap (e i) x = 1
    exact extend_apply' _ _ _ fun h => hx (heU i h)
  have hrng : ∀ i, range (f i) ⊆ range (e i) := fun i x hx =>
    ((he i).mem_range_parallel_iff.1 (show x ∈ ((he i).parallel 0).range by
      rwa [hcore i, ha i])).1
  have hnull : ∀ i k, Circle.degree ((u i).comp ⟨f k, (hf k).isEmbedding.continuous⟩) = 0 := by
    intro i k
    rcases eq_or_ne k i with rfl | hne
    · obtain ⟨c, hc, hoff⟩ := Diag.exists_pushedOff o hf hd k
        ⟨f k, (hf k).isEmbedding.continuous⟩ subset_rfl
      rw [Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl (u k)).comp hc)]
      exact Circle.degree_eq_zero_of_ne_neg_one fun z hz =>
        hoff z (mem_iUnion.2 ⟨k, (hneg k _).1 hz⟩)
    · refine Circle.degree_eq_zero_of_ne_neg_one fun z hz => ?_
      exact disjoint_left.1 (hd hne) (mem_range_self z) ((hneg i _).1 hz)
  have hunit : ∀ i, (Circle.degree ((u i).comp (curveMap (d i)))).natAbs = 1 := fun i => by
    obtain ⟨p, hp⟩ := ncard_eq_one.1 (hdc i)
    exact natAbs_degree_dualMap_curveMap (he i) (d i) (hcore i ▸ hdt i) (hcore i ▸ hp) (u i)
      fun _ => rfl
  let γ : Fin n → C(Circle, X) := fun k =>
    if Circle.degree ((u k).comp (curveMap (d k))) = 1 then curveMap (d k)
    else (curveMap (d k)).comp Circle.invMap
  refine ⟨u, fun i => range (e i), fun i => bandHeight (e i), γ, fun i => ?_, hnull, ?_⟩
  · refine ⟨(he i).isOpen_range, hrng i, fun x hx => ?_, fun x hx => ?_, fun x hx N hN => ?_,
      hneg i, fun x hx hs h0 => height_mul_im_dualMap_neg (he i) hx hs h0⟩
    · obtain ⟨q, rfl⟩ := hx
      exact ((he i).contMDiffAt_bandHeight q).continuousAt.continuousWithinAt
    · rw [← ha i, ← hcore i, (he i).mem_range_parallel_iff]
      exact (and_iff_right hx).symm
    · rw [← ha i, ← hcore i] at hx
      obtain ⟨t, rfl⟩ := hx
      have hlim : Tendsto (fun s : ℝ => e i (t, s)) (𝓝 0) (𝓝 (e i (t, 0))) :=
        ((he i).contMDiff.continuous.comp (by fun_prop : Continuous fun s : ℝ => (t, s))).tendsto 0
      obtain ⟨s, hsN, hs⟩ := ((hlim.eventually hN).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)).exists
      obtain ⟨s', hsN', hs'⟩ := ((hlim.eventually hN).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[<] (0 : ℝ), s < 0)).exists
      exact ⟨⟨_, hsN, by show 0 < bandHeight (e i) _; rwa [(he i).bandHeight_apply]⟩,
        ⟨_, hsN', by show bandHeight (e i) _ < 0; rwa [(he i).bandHeight_apply]⟩⟩
  · intro i k
    rcases eq_or_ne i k with rfl | hne
    · rw [if_pos rfl]
      simp only [γ]
      split_ifs with h1
      · exact h1
      · rw [← ContinuousMap.comp_assoc, Circle.degree_comp]
        have h2 : Circle.degree Circle.invMap = -1 := by
          rw [← Circle.degree_id, ← Circle.degree_invMap_comp, ContinuousMap.comp_id]
        have := hunit i
        rw [h2]
        omega
    · rw [if_neg hne]
      refine Circle.degree_eq_zero_of_ne_neg_one fun z hz => ?_
      have hmem : ∀ w, curveMap (d k) w ∉ U' i := fun w h => h.2 (mem_iUnion₂.2 ⟨k, Ne.symm hne, by
        obtain ⟨v, rfl⟩ := Circle.exp_surjective w
        rw [curveMap_exp]
        exact mem_range_self _⟩)
      have h1 : ∃ w, γ k z = curveMap (d k) w := by
        simp only [γ]
        split_ifs <;> exact ⟨_, rfl⟩
      obtain ⟨w, hw⟩ := h1
      rw [ContinuousMap.comp_apply, hw, hone i _ (hmem w)] at hz
      have := congrArg (fun z : Circle => (z : ℂ)) hz
      norm_num at this

end FurtherProofs.RationalSurgery.FloerAnalysis.BDC
