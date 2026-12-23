/-
The rays of a horofunction develop to vertical lines.
-/
import Canon.Lemmas.Hyperbolic.Branched.Basic
import Canon.Lemmas.Hyperbolic.HalfSpaceLocalGeodesic
import Canon.Lemmas.Geometry.Metric.HypConvex.Horo

/-!
# Developing the rays of a horofunction

Let `b` be a horofunction on the space of a branched developing map, invariant under an isometry
`m`, and let the map preserve distances in the balls of radius `δ` about the deep points: those
that `m` moves less than `δ`.  After an isometry of hyperbolic space the deep points go to points
of height `exp (-b)`, their rays to vertical lines.  So two points of one level have a horospherical
distance, which bounds their distance from below and gives it exactly when it is small.

## Main definitions

* `Hyperbolic.Branched.IsVertical`.

## Main results

* `Hyperbolic.Branched.exists_isVertical`.
* `Hyperbolic.Branched.IsVertical.le_sinh_half_dist`, `IsVertical.sinh_half_dist_eq_of_small`,
  `IsVertical.norm_map_sub`.
-/

open Real Set Metric Filter HypConvex
open scoped Topology MatrixGroups

noncomputable section

namespace Hyperbolic.Branched

open UpperHalfSpace Geodesic

variable {X : Type*} [MetricSpace X]

/-- A segment that avoids the singular set is developed without changing its length. -/
theorem IsDeveloping.dist_eq_of_segment {D : X → UpperHalfSpace} {Sing : Set X}
    (hD : IsDeveloping D Sing) {c : ℝ → X} {p q : X} (hc : IsSegment c p q)
    (hfree : MapsTo c (Icc 0 1) Singᶜ) : dist (D p) (D q) = dist p q := by
  rcases eq_or_ne (dist p q) 0 with h0 | h0
  · rw [dist_eq_zero.1 h0, dist_self, dist_self]
  have hL : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
  set L := dist p q with hLdef
  choose r hr using fun x : ↥(Singᶜ) => hD.chart x.1 x.2
  obtain ⟨η, hη, hsub⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.image_of_continuousOn hc.continuousOn)
    (c := fun x : ↥(Singᶜ) => ball x.1 (r x)) (fun x => isOpen_ball) fun y hy => by
      obtain ⟨t, ht, rfl⟩ := hy
      exact mem_iUnion.2 ⟨⟨c t, hfree ht⟩, mem_ball_self (hr _).1⟩
  have hmem : ∀ u ∈ Icc 0 L, u / L ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨div_nonneg hu.1 hL.le, (div_le_one hL).2 hu.2⟩
  obtain ⟨γ, hγ, heq⟩ := exists_isometry_eqOn_of_local (q := fun u => D (c (u / L)))
    (ordConnected_Icc (a := 0) (b := L)) hη fun u hu v hv huv => by
      obtain ⟨x, hx⟩ := hsub _ (mem_image_of_mem c (hmem u hu))
      have e : dist (c (u / L)) (c (v / L)) = |u - v| := by
        rw [hc.dist_eq _ (hmem u hu) _ (hmem v hv), ← hLdef, ← sub_div, abs_div, abs_of_pos hL,
          div_mul_cancel₀ _ h0]
      show dist (D _) (D _) = _
      rw [(hr x).2.2.1 _ (hx (mem_ball_self hη)) _
        (hx (mem_ball.2 (by rw [dist_comm, e]; exact huv))), e]
  have e0 := heq (left_mem_Icc.2 hL.le)
  have e1 := heq (right_mem_Icc.2 hL.le)
  simp only [zero_div, div_self h0, hc.zero, hc.one] at e0 e1
  rw [e0, e1, hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hL]

/-- The distance of two points of one height, by their horospherical distance. -/
theorem sinh_half_dist_mk (z z' : ℂ) {s : ℝ} (hs : 0 < s) :
    sinh (dist (mk z s hs) (mk z' s hs) / 2) = ‖z - z'‖ / (2 * s) := by
  rw [sinh_half_dist]
  simp only [mk_z, mk_t, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  rw [Complex.normSq_eq_norm_sq, sqrt_sq (norm_nonneg _), sqrt_mul_self hs.le]

/-- The developing map `E` sends the points that `m` moves less than `δ` to height `exp (-b)`, over
`ψ`, which is constant along the rays of the horofunction `b`. -/
structure IsVertical (E : X → UpperHalfSpace) (b : X → ℝ) (m : X ≃ᵢ X) (δ : ℝ) (ψ : X → ℂ) :
    Prop where
  pos : 0 < δ
  horo : IsHoro b
  map_mer : ∀ x, b (m x) = b x
  isometric : ∀ {x}, dist x (m x) < δ →
    ∀ p ∈ ball x δ, ∀ q ∈ ball x δ, dist (E p) (E q) = dist p q
  vertical : ∀ {x}, dist x (m x) < δ → E x = mk (ψ x) (exp (-b x)) (exp_pos _)
  const : ∀ {γ}, IsDescRay b γ → ∀ {t : ℝ}, 0 ≤ t → ψ (γ t) = ψ (γ 0)

variable {b : X → ℝ}

/-- Rays from two points of one level approach each other. -/
theorem sinh_half_dist_le (hb : IsHoro b) {γ γ' : ℝ → X} (hγ : IsDescRay b γ)
    (hγ' : IsDescRay b γ') (h : b (γ 0) = b (γ' 0)) {t : ℝ} (ht : 0 ≤ t) :
    sinh (dist (γ t) (γ' t) / 2) ≤ exp (-t) * sinh (dist (γ 0) (γ' 0) / 2) := by
  have h1 := hb.cosh_dist_sub_one_le hγ hγ' (δ := 0) (sub_eq_zero.2 h) ht (by linarith)
  have e : ∀ d : ℝ, cosh d - 1 = 2 * sinh (d / 2) ^ 2 := fun d => by
    rw [show d = 2 * (d / 2) by ring, cosh_two_mul, cosh_sq']; ring_nf
  rw [add_zero, add_zero, cosh_zero, e, e,
    show exp (-(2 * t)) = exp (-t) ^ 2 by rw [← exp_nat_mul]; ring_nf] at h1
  refine (pow_le_pow_iff_left₀ (sinh_nonneg_iff.2 (by positivity))
    (mul_nonneg (exp_pos _).le (sinh_nonneg_iff.2 (by positivity))) two_ne_zero).1 ?_
  rw [mul_pow]
  linarith

/-- Rays from two points of one level come arbitrarily near. -/
theorem tendsto_dist_zero (hb : IsHoro b) {γ γ' : ℝ → X} (hγ : IsDescRay b γ)
    (hγ' : IsDescRay b γ') (h : b (γ 0) = b (γ' 0)) :
    Tendsto (fun t => dist (γ t) (γ' t)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
    (by simpa using (tendsto_exp_neg_atTop_nhds_zero.mul_const
      (sinh (dist (γ 0) (γ' 0) / 2))).const_mul 2)
  have h1 := sinh_half_dist_le hb hγ hγ' h ht
  have h2 := self_le_sinh_iff.2 (show 0 ≤ dist (γ t) (γ' t) / 2 by positivity)
  linarith

/-- An isometry that leaves `b` invariant carries descending rays to descending rays. -/
theorem isDescRay_map {f : X ≃ᵢ X} (hf : ∀ x, b (f x) = b x) {γ : ℝ → X} (hγ : IsDescRay b γ) :
    IsDescRay b fun t => f (γ t) :=
  ⟨fun s t hs ht => by rw [f.isometry.dist_eq]; exact hγ.1 s t hs ht,
    fun t ht => by rw [hf, hf, hγ.2 t ht]⟩

/-- Along every ray the points become deep. -/
theorem eventually_deep (hb : IsHoro b) {m : X ≃ᵢ X} (hm : ∀ x, b (m x) = b x) {γ : ℝ → X}
    (hγ : IsDescRay b γ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in atTop, dist (γ t) (m (γ t)) < δ :=
  (tendsto_order.1 (tendsto_dist_zero hb hγ (isDescRay_map hm hγ) (hm _).symm)).2 δ hδ

/-- The deep points of a ray form an interval. -/
theorem ordConnected_deep (hb : IsHoro b) {m : X ≃ᵢ X} (hm : ∀ x, b (m x) = b x) {γ : ℝ → X}
    (hγ : IsDescRay b γ) {δ : ℝ} :
    ({t : ℝ | 0 ≤ t ∧ dist (γ t) (m (γ t)) < δ}).OrdConnected := by
  refine ⟨fun s hs u hu t ht => ⟨hs.1.trans ht.1, ?_⟩⟩
  obtain ⟨hs0, hsd⟩ := hs
  have hts : 0 ≤ t - s := sub_nonneg.2 ht.1
  have h := sinh_half_dist_le hb (hγ.tail hs0) (isDescRay_map hm (hγ.tail hs0)) (hm _).symm hts
  rw [add_sub_cancel, add_zero] at h
  have h2 : sinh (dist (γ t) (m (γ t)) / 2) ≤ sinh (dist (γ s) (m (γ s)) / 2) :=
    h.trans (mul_le_of_le_one_left (sinh_nonneg_iff.2 (by positivity))
      (exp_le_one_iff.2 (by linarith)))
  linarith [sinh_le_sinh.1 h2]

/-- **The rays develop to vertical lines.** -/
theorem exists_isVertical [Nonempty X] {D : X → UpperHalfSpace} (hb : IsHoro b) {m : X ≃ᵢ X}
    (hm : ∀ x, b (m x) = b x) {δ : ℝ} (hδ : 0 < δ)
    (hiso : ∀ {x}, dist x (m x) < δ → ∀ p ∈ ball x δ, ∀ q ∈ ball x δ,
      dist (D p) (D q) = dist p q) :
    ∃ (A : SL(2, ℂ)) (ψ : X → ℂ), IsVertical (fun x => A • D x) b m δ ψ := by
  choose ray hray0 hray using hb.descend
  -- the deep part of every ray develops to a geodesic
  have hgeo : ∀ x, ∃ γ : ℝ → UpperHalfSpace, Isometry γ ∧
      EqOn (fun t => D (ray x t)) γ {t | 0 ≤ t ∧ dist (ray x t) (m (ray x t)) < δ} := fun x =>
    exists_isometry_eqOn_of_local (ordConnected_deep hb hm (hray x)) hδ fun u hu v hv huv => by
      have e : dist (ray x u) (ray x v) = |u - v| := (hray x).1 u v hu.1 hv.1
      show dist (D _) (D _) = _
      rw [hiso hu.2 _ (mem_ball_self hδ) _ (mem_ball.2 (by rw [dist_comm, e]; exact huv)), e]
  choose geo hgeo heq using hgeo
  have hdeep : ∀ x, ∀ᶠ t : ℝ in atTop, t ∈ {t | 0 ≤ t ∧ dist (ray x t) (m (ray x t)) < δ} :=
    fun x => (eventually_ge_atTop 0).and (eventually_deep hb hm (hray x) hδ)
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨A, hA⟩ := exists_smul_eq_axisPoint ((hgeo o).comp (g := geo o)
    (Isometry.of_dist_eq fun (a c : ℝ) => dist_add_right a c (b o)))
  -- on every ray the lines approach the vertical line of the first
  have hline : ∀ x, ∃ z : ℂ, ∀ u : ℝ, A • geo x (u + b x) = mk z (exp u) (exp_pos u) := fun x => by
    obtain ⟨g, hg⟩ := exists_smul_eq_axisPoint (γ := fun u => A • geo x (u + b x))
      (Isometry.of_dist_eq fun a c => by
        rw [dist_smul, (hgeo x).dist_eq, dist_add_right])
    have hg' : ∀ u, A • geo x (u + b x) = g⁻¹ • axisPoint u := fun u => by
      rw [← hg, inv_smul_smul]
    obtain ⟨z, hz⟩ := smul_axisPoint_of_tendsto g⁻¹ <| by
      set s := max 0 (b o - b x) with hs
      set s' := max 0 (b x - b o) with hs'
      have hlevel : b ((fun t => ray x (s' + t)) 0) = b ((fun t => ray o (s + t)) 0) := by
        show b (ray x (s' + 0)) = b (ray o (s + 0))
        rw [(hray x).2 _ (by positivity), (hray o).2 _ (by positivity), hray0, hray0]
        rcases le_total (b o) (b x) with h | h
        · rw [hs, hs', max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h)]; ring
        · rw [hs, hs', max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h)]; ring
      have hss : s' - b x = s - b o := by
        rcases le_total (b o) (b x) with h | h
        · rw [hs, hs', max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h)]; ring
        · rw [hs, hs', max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h)]; ring
      have hlim := tendsto_dist_zero hb ((hray x).tail (le_max_left 0 _))
        ((hray o).tail (le_max_left 0 _)) hlevel
      have hcomp := hlim.comp (tendsto_atTop_add_const_right atTop (b o - s) tendsto_id)
      refine hcomp.congr' ?_
      filter_upwards [(tendsto_atTop_add_const_right atTop (b x) tendsto_id).eventually (hdeep x),
        (tendsto_atTop_add_const_right atTop (b o) tendsto_id).eventually (hdeep o),
        (tendsto_order.1 hcomp).2 δ hδ] with u hx ho hnear
      simp only [Function.comp_apply, id_eq] at hx ho hnear ⊢
      have e1 : s' + (u + (b o - s)) = u + b x := by linarith
      have e2 : s + (u + (b o - s)) = u + b o := by ring
      rw [e1, e2] at hnear ⊢
      have h1 : A • D (ray x (u + b x)) = g⁻¹ • axisPoint u := by rw [← hg']; exact congrArg _ (heq x hx)
      have h2 : A • D (ray o (u + b o)) = axisPoint u := by
        rw [← hA]; exact congrArg _ (heq o ho)
      rw [← h1, ← h2, dist_smul, hiso hx.2 _ (mem_ball_self hδ) _ (mem_ball'.2 hnear)]
    exact ⟨z, fun u => (hg' u).trans (hz u)⟩
  choose ψ hψ using hline
  have hvert : ∀ x, ∀ t : ℝ, 0 ≤ t → dist (ray x t) (m (ray x t)) < δ →
      A • D (ray x t) = mk (ψ x) (exp (t - b x)) (exp_pos _) := fun x t ht hd => by
    rw [← hψ x (t - b x), sub_add_cancel]
    exact congrArg _ (heq x ⟨ht, hd⟩)
  have hconst : ∀ {γ}, IsDescRay b γ → ∀ {t : ℝ}, 0 ≤ t → ψ (γ t) = ψ (γ 0) := by
    intro γ hγ t ht
    have e1 : ∀ v : ℝ, 0 ≤ v → ray (γ t) v = γ (t + v) := fun v hv =>
      hb.eq_of_descRay (hray _) (hγ.tail ht) (by simp [hray0]) hv
    have e2 : ∀ v : ℝ, 0 ≤ v → ray (γ 0) v = γ v := fun v hv =>
      hb.eq_of_descRay (hray _) hγ (hray0 _) hv
    obtain ⟨v, hv⟩ := (((hdeep (γ t))).and
      ((tendsto_atTop_add_const_left atTop t tendsto_id).eventually (hdeep (γ 0)))).exists
    obtain ⟨⟨hv0, hvd⟩, hv0', hvd'⟩ := hv
    simp only [id_eq] at hv0' hvd'
    have h1 := hvert (γ t) v hv0 hvd
    have h2 := hvert (γ 0) (t + v) hv0' hvd'
    rw [e1 v hv0] at h1
    rw [e2 _ hv0'] at h2
    have := congrArg UpperHalfSpace.z (h1.symm.trans h2)
    simpa using this
  refine ⟨A, ψ, hδ, hb, hm, fun hx p hp q hq => by rw [dist_smul]; exact hiso hx p hp q hq,
    fun {x} hx => ?_, hconst⟩
  have h := hvert x 0 le_rfl (by rwa [hray0])
  rw [hray0] at h
  simp only [zero_sub] at h
  exact h

namespace IsVertical

variable {E : X → UpperHalfSpace} {m : X ≃ᵢ X} {δ : ℝ} {ψ : X → ℂ} (hV : IsVertical E b m δ ψ)
  {γ γ' : ℝ → X}
include hV

/-- Near deep points of one level have their horospherical distance. -/
theorem sinh_half_dist_eq_of_near {x y : X} (hx : dist x (m x) < δ) (hy : dist y (m y) < δ)
    (hxy : b x = b y) (hd : dist x y < δ) :
    sinh (dist x y / 2) = ‖ψ x - ψ y‖ * exp (b x) / 2 := by
  have h := hV.isometric hx x (mem_ball_self hV.pos) y (mem_ball'.2 hd)
  rw [← h, hV.vertical hx, hV.vertical hy]
  simp only [← hxy]
  rw [sinh_half_dist_mk, exp_neg]
  field_simp

/-- Far along two rays of one level the distance is the horospherical one. -/
theorem eventually_sinh_half_dist_eq (hγ : IsDescRay b γ) (hγ' : IsDescRay b γ')
    (h : b (γ 0) = b (γ' 0)) :
    ∀ᶠ t : ℝ in atTop,
      sinh (dist (γ t) (γ' t) / 2) = ‖ψ (γ 0) - ψ (γ' 0)‖ * exp (b (γ 0) - t) / 2 := by
  filter_upwards [eventually_deep hV.horo hV.map_mer hγ hV.pos,
    eventually_deep hV.horo hV.map_mer hγ' hV.pos, eventually_ge_atTop (0 : ℝ),
    (tendsto_order.1 (tendsto_dist_zero hV.horo hγ hγ' h)).2 δ hV.pos] with t h1 h2 ht h3
  rw [hV.sinh_half_dist_eq_of_near h1 h2 (by rw [hγ.2 t ht, hγ'.2 t ht, h]) h3, hγ.2 t ht,
    hV.const hγ ht, hV.const hγ' ht]

/-- **The horospherical distance bounds the distance below.** -/
theorem le_sinh_half_dist {x y : X} (hxy : b x = b y) :
    ‖ψ x - ψ y‖ * exp (b x) / 2 ≤ sinh (dist x y / 2) := by
  obtain ⟨γ, h0, hγ⟩ := hV.horo.descend x
  obtain ⟨γ', h0', hγ'⟩ := hV.horo.descend y
  have h : b (γ 0) = b (γ' 0) := by rw [h0, h0', hxy]
  obtain ⟨t, ht, ht0⟩ :=
    ((hV.eventually_sinh_half_dist_eq hγ hγ' h).and (eventually_ge_atTop (0 : ℝ))).exists
  have h1 := sinh_half_dist_le hV.horo hγ hγ' h ht0
  rw [ht, h0, h0', sub_eq_add_neg (b x), exp_add] at h1
  refine le_of_mul_le_mul_left ?_ (exp_pos (-t))
  linarith

/-- **Exact distance**: points of one level with small horospherical distance are that near, if
their rays are deep where they are near. -/
theorem sinh_half_dist_eq_of_small {x y : X} (hxy : b x = b y)
    (hsmall : ‖ψ x - ψ y‖ * exp (b x) < δ / 4)
    (hdeep : ∀ {γ γ'}, IsDescRay b γ → IsDescRay b γ' → γ 0 = x → γ' 0 = y → ∀ t : ℝ, 0 ≤ t →
      dist (γ t) (γ' t) < δ → dist (γ t) (m (γ t)) < δ ∧ dist (γ' t) (m (γ' t)) < δ) :
    sinh (dist x y / 2) = ‖ψ x - ψ y‖ * exp (b x) / 2 := by
  obtain ⟨γ, h0, hγ⟩ := hV.horo.descend x
  obtain ⟨γ', h0', hγ'⟩ := hV.horo.descend y
  have h : b (γ 0) = b (γ' 0) := by rw [h0, h0', hxy]
  set f := fun t => dist (γ t) (γ' t)
  have hformula : ∀ t : ℝ, 0 ≤ t → f t < δ →
      sinh (f t / 2) = ‖ψ x - ψ y‖ * exp (b x - t) / 2 := fun t ht hft => by
    obtain ⟨d1, d2⟩ := hdeep hγ hγ' h0 h0' t ht hft
    rw [hV.sinh_half_dist_eq_of_near d1 d2 (by rw [hγ.2 t ht, hγ'.2 t ht, h]) hft, hγ.2 t ht,
      hV.const hγ ht, hV.const hγ' ht, h0, h0']
  have hsm : ∀ t : ℝ, 0 ≤ t → f t < δ → f t < δ / 4 := fun t ht hft => by
    have h1 := self_le_sinh_iff.2 (show 0 ≤ f t / 2 from div_nonneg dist_nonneg zero_le_two)
    rw [hformula t ht hft] at h1
    have h2 : exp (b x - t) ≤ exp (b x) := exp_le_exp.2 (by linarith)
    nlinarith [norm_nonneg (ψ x - ψ y)]
  have hf0 : f 0 < δ / 2 := by
    by_contra hge
    have hcont : ContinuousOn f (Ici 0) := by
      refine continuous_dist.comp_continuousOn (ContinuousOn.prodMk ?_ ?_) <;>
        refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => ?_).continuousOn
      · rw [hγ.1 s t hs ht, NNReal.coe_one, one_mul, Real.dist_eq]
      · rw [hγ'.1 s t hs ht, NNReal.coe_one, one_mul, Real.dist_eq]
    obtain ⟨T, hT, hT0⟩ := (((tendsto_order.1 (tendsto_dist_zero hV.horo hγ hγ' h)).2 (δ / 2)
      (half_pos hV.pos)).and (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hT0 (hcont.mono Icc_subset_Ici_self)
      (show δ / 2 ∈ Icc (f T) (f 0) from ⟨hT.le, not_lt.1 hge⟩)
    have := hsm s hs.1 (by rw [hfs]; linarith [hV.pos])
    linarith [hV.pos]
  have h1 := hformula 0 le_rfl (hf0.trans (half_lt_self hV.pos))
  simp only [f, h0, h0', sub_zero] at h1
  exact h1

/-- Isometries leaving `b` invariant act by isometries of the horospherical plane. -/
theorem norm_map_sub {f : X ≃ᵢ X} (hf : ∀ x, b (f x) = b x) (x y : X) :
    ‖ψ (f x) - ψ (f y)‖ = ‖ψ x - ψ y‖ := by
  obtain ⟨γ₀, h0, hγ₀⟩ := hV.horo.descend x
  obtain ⟨γ₁, h1, hγ₁⟩ := hV.horo.descend y
  set s := max 0 (b x - b y) with hs
  set s' := max 0 (b y - b x) with hs'
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs0' : 0 ≤ s' := le_max_left _ _
  have hγ := hγ₀.tail hs0
  have hγ' := hγ₁.tail hs0'
  have h : b (γ₀ (s + 0)) = b (γ₁ (s' + 0)) := by
    rw [hγ₀.2 _ (by linarith), hγ₁.2 _ (by linarith), h0, h1]
    rcases le_total (b y) (b x) with hle | hle
    · rw [hs, hs', max_eq_right (sub_nonneg.2 hle), max_eq_left (sub_nonpos.2 hle)]; ring
    · rw [hs, hs', max_eq_left (sub_nonpos.2 hle), max_eq_right (sub_nonneg.2 hle)]; ring
  have hfγ := isDescRay_map hf hγ
  have hfγ' := isDescRay_map hf hγ'
  obtain ⟨t, e1, e2⟩ := ((hV.eventually_sinh_half_dist_eq hγ hγ' h).and
    (hV.eventually_sinh_half_dist_eq hfγ hfγ' (by rw [hf, hf]; exact h))).exists
  rw [hf, f.isometry.dist_eq, e1, hV.const (isDescRay_map hf hγ₀) (by linarith : 0 ≤ s + 0),
    hV.const (isDescRay_map hf hγ₁) (by linarith : 0 ≤ s' + 0),
    hV.const hγ₀ (by linarith : 0 ≤ s + 0), hV.const hγ₁ (by linarith : 0 ≤ s' + 0), h0, h1] at e2
  have := exp_pos (b (γ₀ (s + 0)) - t)
  exact (mul_right_cancel₀ this.ne' (by linarith)).symm

end IsVertical

end Hyperbolic.Branched
