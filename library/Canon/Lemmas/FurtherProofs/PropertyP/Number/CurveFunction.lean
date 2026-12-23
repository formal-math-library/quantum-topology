/-
Functions with two simple poles at branch points of a hyperelliptic curve.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Functions on a hyperelliptic curve

Let `u` be a function on a hyperelliptic curve of genus at least two which is holomorphic but for
simple poles at two branch points.  The sum of its values at the two points over `x`, and their
difference divided by `y`, are holomorphic functions of `x` but for finitely many points.  By the
theorem of Liouville the first is constant and the second is zero, so `u` is constant.

## Main definitions

* `FloerAnalysis.Diag.Hyperelliptic.flip`: the involution which exchanges the two sheets.
* `FloerAnalysis.Diag.Hyperelliptic.ordinary`: the finite points which are no branch points.

## Main results

* `FloerAnalysis.Diag.Hyperelliptic.exists_eq_of_poles`: the function is constant.
-/

open Set Filter Topology Asymptotics Bornology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag.Hyperelliptic

/-- A bounded holomorphic function with finitely many singularities which are smaller than simple
poles is constant. -/
private theorem exists_eq_of_singularities (S : Finset ℂ) {f : ℂ → ℂ}
    (hd : ∀ z ∉ S, DifferentiableAt ℂ f z)
    (ho : ∀ a ∈ S, Tendsto (fun z => (z - a) * f z) (𝓝[≠] a) (𝓝 0))
    (hb : ∃ C, ∀ᶠ z in cobounded ℂ, ‖f z‖ ≤ C) : ∃ c, ∀ z ∉ S, f z = c := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨C, hC⟩ := hb
    have hf : Differentiable ℂ f := fun z => hd z (Finset.notMem_empty z)
    obtain ⟨R, hR⟩ := (isBounded_compl_iff.2 (isCobounded_def.2 hC)).subset_closedBall (0 : ℂ)
    obtain ⟨c, hc⟩ := hf.exists_const_forall_eq_of_bounded
      ((((isCompact_closedBall (0 : ℂ) R).image hf.continuous).isBounded.union
        (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := C))).subset (by
          rintro _ ⟨z, rfl⟩
          by_cases hz : ‖f z‖ ≤ C
          · exact Or.inr (by simpa using hz)
          · exact Or.inl ⟨z, hR hz, rfl⟩))
    exact ⟨c, fun z _ => hc z⟩
  | insert a S ha ih =>
    have hne : ∀ {b}, b ≠ a →
        Function.update f a (limUnder (𝓝[≠] a) f) =ᶠ[𝓝 b] f := fun hb => by
      filter_upwards [isOpen_ne.mem_nhds hb] with z hz using Function.update_of_ne hz _ _
    have hS : (S : Set ℂ)ᶜ ∈ 𝓝 a := S.finite_toSet.isClosed.isOpen_compl.mem_nhds ha
    have h1 := ho a (Finset.mem_insert_self a S)
    have h2 : (fun z => f z - f a) =o[𝓝[≠] a] fun z => (z - a)⁻¹ := by
      refine (isLittleO_iff_tendsto' ?_).2 ?_
      · filter_upwards [self_mem_nhdsWithin] with z hz h0
        exact absurd (inv_eq_zero.1 h0) (sub_ne_zero.2 hz)
      · have h3 : Tendsto (fun z => (z - a) * f a) (𝓝[≠] a) (𝓝 0) :=
          (((continuous_id.sub continuous_const).mul continuous_const).tendsto' a 0
            (by simp)).mono_left nhdsWithin_le_nhds
        refine (sub_zero (0 : ℂ) ▸ h1.sub h3).congr fun z => ?_
        rw [div_inv_eq_mul]
        ring
    obtain ⟨C, hC⟩ := hb
    have h3 : ∀ z ∉ S, DifferentiableAt ℂ (Function.update f a (limUnder (𝓝[≠] a) f)) z :=
      fun z hz => by
        rcases eq_or_ne z a with rfl | hza
        · exact (Complex.differentiableOn_update_limUnder_of_isLittleO hS
            (fun w hw => (hd w fun h => (Finset.mem_insert.1 h).elim hw.2
              hw.1).differentiableWithinAt) h2).differentiableAt hS
        · exact (hd z fun h => (Finset.mem_insert.1 h).elim hza hz).congr_of_eventuallyEq (hne hza)
    obtain ⟨c, hc⟩ := ih h3 (fun b hb => (ho b (Finset.mem_insert_of_mem hb)).congr' (by
      filter_upwards [nhdsWithin_le_nhds (hne (b := b) fun h => ha (h ▸ hb))] with z hz
      rw [hz])) ⟨C, by
        filter_upwards [hC, eventually_ne_cobounded a] with z hz hza
        rwa [Function.update_of_ne hza]⟩
    refine ⟨c, fun z hz => ?_⟩
    rw [Finset.mem_insert, not_or] at hz
    rw [← hc z hz.2, Function.update_of_ne hz.1]

/-- The involution of the curve which exchanges the two sheets. -/
def flip {g : ℕ} (r : Curve g) : Curve g :=
  ⟨((val r).1, (val r).2.1, (val r).2.2.1, -(val r).2.2.2.1, -(val r).2.2.2.2), by
    obtain ⟨p, q, Y, h, hY, hr⟩ := exists_enc r
    refine ⟨p, q, -Y, h, by rw [neg_sq, hY], ?_⟩
    rw [hr]
    simp [enc, neg_div]⟩

variable {g : ℕ} {r r' : Curve g} {k : Bool}

theorem mem_piece_flip : flip r ∈ piece k ↔ r ∈ piece k := Iff.rfl

theorem coords_flip (k : Bool) (r : Curve g) :
    coords k (flip r) = ((coords k r).1, -(coords k r).2) := by
  cases k <;> exact Prod.ext rfl (neg_div _ _)

theorem flip_flip (r : Curve g) : flip (flip r) = r :=
  val_injective (by simp [flip, val])

/-- The coordinates determine the point. -/
theorem eq_of_coords_eq (h : r ∈ piece k) (h' : r' ∈ piece k) (he : coords k r' = coords k r) :
    r' = r :=
  val_injective (by rw [← (coords_spec h).2, ← (coords_spec h').2, he])

/-- The points of a piece with the same first coordinate. -/
theorem eq_or_eq_flip (h : r ∈ piece k) (h' : r' ∈ piece k)
    (hx : (coords k r').1 = (coords k r).1) : r' = r ∨ r' = flip r := by
  have h2 : (coords k r').2 ^ 2 = (coords k r).2 ^ 2 := by
    rw [(coords_spec h).1, (coords_spec h').1, hx]
  exact (sq_eq_sq_iff_eq_or_eq_neg.1 h2).imp (fun h2 => eq_of_coords_eq h h' (Prod.ext hx h2))
    fun h2 => eq_of_coords_eq (mem_piece_flip.2 h) h' (by rw [coords_flip]; exact Prod.ext hx h2)

/-- The branch points lie on both sheets. -/
theorem flip_eq (h : r ∈ piece k) (hy : (coords k r).2 = 0) : flip r = r :=
  eq_of_coords_eq h (mem_piece_flip.2 h) (by rw [coords_flip, hy, neg_zero, ← hy])

/-- The involution is continuous. -/
theorem continuous_flip : Continuous (flip (g := g)) := by
  have := continuous_val (g := g)
  exact Continuous.subtype_mk (by fun_prop) _

/-- The involution is holomorphic. -/
theorem mdifferentiable_flip : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (flip (g := g)) := fun r => by
  refine mdifferentiableAt_iff_target.2 ⟨continuous_flip.continuousAt, ?_⟩
  obtain ⟨k, hk, h, -⟩ := chart_mem_atlas ℂ (flip r)
  have h1 : ∀ᶠ s in 𝓝 r, flip s ∈ (chartAt ℂ (flip r)).source :=
    continuous_flip.continuousAt ((chartAt ℂ (flip r)).open_source.mem_nhds (mem_chart_source ℂ _))
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) (coords k) r := (mdifferentiableOn_coords k r
    (mem_piece_flip.1 (hk (mem_chart_source ℂ _)))).mdifferentiableAt ((isOpen_piece k).mem_nhds
      (mem_piece_flip.1 (hk (mem_chart_source ℂ _))))
  rcases h with h | h
  · refine ((ContinuousLinearMap.fst ℂ ℂ ℂ).mdifferentiableAt.comp r h2).congr_of_eventuallyEq ?_
    filter_upwards [h1] with s hs
    simp [h _ hs, coords_flip]
  · refine ((-ContinuousLinearMap.snd ℂ ℂ ℂ).mdifferentiableAt.comp r h2).congr_of_eventuallyEq ?_
    filter_upwards [h1] with s hs
    simp [h _ hs, coords_flip]

/-- Where the second coordinate is not zero, the points with a given first coordinate depend
holomorphically on it. -/
theorem exists_section (h : r ∈ piece k) (hy : (coords k r).2 ≠ 0) : ∃ σ : ℂ → Curve g,
    σ (coords k r).1 = r ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) σ (coords k r).1 ∧
      ∀ᶠ x in 𝓝 (coords k r).1, σ x ∈ piece k ∧ (coords k (σ x)).1 = x := by
  set e := chartAt ℂ r
  have hz : e r ∈ e.target := mem_chart_target ℂ r
  have he : e.symm (e r) = r := e.left_inv (mem_chart_source ℂ r)
  have ho : e.target ∩ e.symm ⁻¹' piece k ∈ 𝓝 (e r) :=
    (e.isOpen_inter_preimage_symm (isOpen_piece k)).mem_nhds ⟨hz, by rwa [mem_preimage, he]⟩
  have hs : HasStrictDerivAt (fun w => (coords k (e.symm w)).1)
      (deriv (fun w => (coords k (e.symm w)).1) (e r)) (e r) :=
    ((differentiableOn_coords_symm (chart_mem_atlas ℂ r) k).fst.analyticAt ho).hasStrictDerivAt
  have h0 := deriv_fst_coords_ne_zero (chart_mem_atlas ℂ r) (k := k) hz (by rwa [he]) (by rwa [he])
  have h1 := hs.to_localInverse h0
  have h2 := (hs.hasStrictFDerivAt_equiv h0).localInverse_apply_image
  have h3 := (hs.hasStrictFDerivAt_equiv h0).eventually_right_inverse
  set G := hs.localInverse _ _ _ h0
  simp only [he] at h1 h2 h3
  have h4 : G (coords k r).1 = e r := h2
  refine ⟨fun x => e.symm (G x), (congrArg e.symm h4).trans he, ?_, ?_⟩
  · refine MDifferentiableAt.comp _ (I' := 𝓘(ℂ)) (h4 ▸ mdifferentiableAt_atlas_symm
      (chart_mem_atlas ℂ r) hz) h1.hasDerivAt.differentiableAt.mdifferentiableAt
  · filter_upwards [h3, h1.hasDerivAt.continuousAt (h4 ▸ ho)] with x hx hx' using ⟨hx'.2, hx⟩

private theorem poly_eq_zero_iff {z : ℂ} : poly g false z = 0 ↔ ∃ j, (root g j : ℂ) = z := by
  simp only [poly, form, cond_false, neg_eq_zero, Finset.prod_eq_zero_iff, sub_eq_zero, mul_one,
    Finset.mem_univ, true_and]
  exact exists_congr fun j => eq_comm

/-- A function with the same values on the two sheets is constant if its singularities at the branch
points are smaller than simple poles in the first coordinate. -/
private theorem exists_eq_of_flip {s : Curve g → ℂ} (hs : ∀ r, s (flip r) = s r)
    (hd : ∀ r ∈ piece false, (coords false r).2 ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s r)
    (ho : ∀ r ∈ piece false, (coords false r).2 = 0 →
      Tendsto (fun q => ((coords false q).1 - (coords false r).1) * s q) (𝓝[≠] r) (𝓝 0))
    (hb : ∃ C R : ℝ, ∀ r ∈ piece false, R ≤ ‖(coords false r).1‖ → ‖s r‖ ≤ C) :
    ∃ c, ∀ r ∈ piece false, (coords false r).2 ≠ 0 → s r = c := by
  classical
  have h1 : ∀ x : ℂ, ∃ r : Curve g, r ∈ piece false ∧ (coords false r).1 = x := fun x => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (poly g false x) two_pos
    obtain ⟨r, -, hr, hc⟩ := exists_point (g := g) (k := false) (c := (x, y)) hy
    exact ⟨r, hr, by rw [hc]⟩
  choose P hP hPx using h1
  have hsP : ∀ r ∈ piece false, s (P (coords false r).1) = s r := fun r hr => by
    rcases eq_or_eq_flip hr (hP _) (hPx _) with h | h
    · rw [h]
    · rw [h, hs]
  have hS : ∀ z, z ∈ Finset.univ.image (fun j => (root g j : ℂ)) ↔ poly g false z = 0 := fun z => by
    simp [poly_eq_zero_iff]
  have hy : ∀ z, (coords false (P z)).2 ^ 2 = poly g false z := fun z => by
    rw [(coords_spec (hP z)).1, hPx]
  have h1 : ∀ z, (coords false (P z)).2 ≠ 0 ↔ z ∉ Finset.univ.image fun j => (root g j : ℂ) :=
    fun z => by rw [hS, ← hy, ne_eq, pow_eq_zero_iff two_ne_zero]
  have h2 : ∀ z ∉ Finset.univ.image (fun j => (root g j : ℂ)),
      DifferentiableAt ℂ (fun z => s (P z)) z := fun z hz => by
    obtain ⟨σ, hσ, hσd, hσe⟩ := exists_section (hP z) ((h1 z).2 hz)
    rw [hPx] at hσ hσd hσe
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => s (σ x)) z :=
      MDifferentiableAt.comp z (I' := 𝓘(ℂ)) (hσ ▸ hd _ (hP z) ((h1 z).2 hz)) hσd
    refine h3.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [hσe] with x hx
    rw [← hsP _ hx.1, hx.2]
  have h3 : ∀ a ∈ Finset.univ.image (fun j => (root g j : ℂ)),
      Tendsto (fun z => (z - a) * s (P z)) (𝓝[≠] a) (𝓝 0) := fun a ha => by
    have h4 : (coords false (P a)).2 = 0 := by
      by_contra h
      exact (h1 a).1 h ha
    have h5 : Tendsto (fun z => (coords false (P z)).2) (𝓝 a) (𝓝 0) := by
      have h6 : Tendsto (fun z => ‖poly g false z‖) (𝓝 a) (𝓝 0) :=
        (differentiable_poly g false).continuous.norm.tendsto' a 0 (by rw [← hy a, h4]; simp)
      refine tendsto_zero_iff_norm_tendsto_zero.2 ((Real.sqrt_zero ▸ h6.sqrt).congr fun z => ?_)
      rw [← hy, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    have h6 : Tendsto P (𝓝 a) (𝓝 (P a)) := by
      refine (IsInducing.subtypeVal (t := carrier g)).tendsto_nhds_iff.2 ?_
      have h7 : Tendsto (fun z => coords false (P z)) (𝓝 a) (𝓝 (coords false (P a))) := by
        rw [← Prod.mk.eta (p := coords false (P a)), h4, hPx]
        exact Tendsto.congr (f₁ := fun z => (z, (coords false (P z)).2))
          (fun z => Prod.ext (hPx z).symm rfl) (tendsto_id.prodMk_nhds h5)
      have h8 := ((continuous_param g false).tendsto _).comp h7
      rw [(coords_spec (hP a)).2] at h8
      exact h8.congr fun z => (coords_spec (hP z)).2
    have h7 : Tendsto P (𝓝[≠] a) (𝓝[≠] P a) := tendsto_nhdsWithin_iff.2
      ⟨h6.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with z hz h
        exact hz (by rw [mem_singleton_iff, ← hPx z, h, hPx])⟩
    refine ((ho _ (hP a) h4).comp h7).congr fun z => ?_
    simp only [Function.comp_apply, hPx]
  obtain ⟨C, R, hC⟩ := hb
  obtain ⟨c, hc⟩ := exists_eq_of_singularities _ h2 h3 ⟨C, by
    filter_upwards [eventually_cobounded_le_norm R] with z hz
    exact hC _ (hP z) (by rwa [hPx])⟩
  refine ⟨c, fun r hr hry => ?_⟩
  rw [← hsP r hr]
  refine hc _ fun h => hry (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [(coords_spec hr).1, (hS _).1 h]

/-- The branch points are isolated. -/
private theorem eventually_snd_ne (h : r ∈ piece false) (hy : (coords false r).2 = 0) :
    ∀ᶠ q in 𝓝[≠] r, q ∈ piece false ∧ (coords false q).2 ≠ 0 ∧
      (coords false q).1 ≠ (coords false r).1 := by
  have h1 : poly g false (coords false r).1 = 0 := by rw [← (coords_spec h).1, hy]; simp
  have h2 := ((differentiable_poly g false _).hasDerivAt.eventually_ne (c := 0)
    (deriv_poly_ne_zero h1))
  rw [eventually_nhdsWithin_iff] at h2
  have h3 : ContinuousAt (fun q => (coords false q).1) r :=
    ((continuousOn_coords false).continuousAt ((isOpen_piece false).mem_nhds h)).fst
  filter_upwards [nhdsWithin_le_nhds (h3.eventually h2), self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_piece false).mem_nhds h)] with q hq hqr hqp
  have h4 : (coords false q).1 ≠ (coords false r).1 := fun h4 => hqr (by
    have h5 : (coords false q).2 = 0 := by
      rw [← pow_eq_zero_iff two_ne_zero, (coords_spec hqp).1, h4, h1]
    exact eq_of_coords_eq h hqp (Prod.ext h4 (h5.trans hy.symm)))
  refine ⟨hqp, fun h5 => hq h4 ?_, h4⟩
  rw [← (coords_spec hqp).1, h5]
  simp

/-- The first coordinate is a multiple of the square of the second one near a branch point. -/
private theorem tendsto_div_sq (h : r ∈ piece false) (hy : (coords false r).2 = 0) :
    Tendsto (fun q => ((coords false q).1 - (coords false r).1) / (coords false q).2 ^ 2) (𝓝[≠] r)
      (𝓝 (deriv (poly g false) (coords false r).1)⁻¹) := by
  have h1 : poly g false (coords false r).1 = 0 := by rw [← (coords_spec h).1, hy]; simp
  have h2 := (hasDerivAt_iff_tendsto_slope.1
    (differentiable_poly g false (coords false r).1).hasDerivAt).inv₀ (deriv_poly_ne_zero h1)
  have h3 : ContinuousAt (fun q => (coords false q).1) r :=
    ((continuousOn_coords false).continuousAt ((isOpen_piece false).mem_nhds h)).fst
  refine (h2.comp (tendsto_nhdsWithin_iff.2 ⟨h3.tendsto.mono_left nhdsWithin_le_nhds,
    (eventually_snd_ne h hy).mono fun q hq => hq.2.2⟩)).congr' ?_
  filter_upwards [eventually_snd_ne h hy] with q hq
  rw [Function.comp_apply, slope_def_field, h1, sub_zero, inv_div, (coords_spec hq.1).1]

private theorem tendsto_div (h : r ∈ piece false) (hy : (coords false r).2 = 0) :
    Tendsto (fun q => ((coords false q).1 - (coords false r).1) / (coords false q).2) (𝓝[≠] r)
      (𝓝 0) := by
  have h1 : ContinuousAt (fun q => (coords false q).2) r :=
    ((continuousOn_coords false).continuousAt ((isOpen_piece false).mem_nhds h)).snd
  have h2 := (h1.tendsto.mono_left nhdsWithin_le_nhds).mul (tendsto_div_sq h hy)
  rw [hy, zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_snd_ne h hy] with q hq
  have := hq.2.1
  field_simp

/-- The growth of the polynomial of a curve of genus at least two. -/
private theorem tendsto_sq_div_poly (hg : 2 ≤ g) (a b : ℂ) :
    Tendsto (fun z => ((z - a) * (z - b)) ^ 2 / poly g false z) (cobounded ℂ) (𝓝 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hg
  have h0 : poly (2 + n) true 0 ≠ 0 := by simp [poly, form]
  have h1 : ContinuousAt (fun w => ((1 - a * w) * (1 - b * w)) ^ 2 * w ^ (2 * n + 2) /
      poly (2 + n) true w) 0 :=
    ContinuousAt.div₀ (by fun_prop) (differentiable_poly _ _).continuous.continuousAt h0
  have h2 := h1.tendsto.comp (tendsto_inv₀_cobounded (α := ℂ))
  simp only [ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, not_false_eq_true,
    zero_pow, mul_zero, zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_cobounded 0] with z hz
  rw [Function.comp_apply, poly_true_eq (inv_ne_zero hz), inv_inv]
  have h3 : ∀ c : ℂ, 1 - c * z⁻¹ = (z - c) * z⁻¹ := fun c => by
    rw [sub_mul, mul_inv_cancel₀ hz]
  rw [h3, h3, show ((z - a) * z⁻¹ * ((z - b) * z⁻¹)) ^ 2 * z⁻¹ ^ (2 * n + 2) =
    z⁻¹ ^ (2 * (2 + n + 1)) * ((z - a) * (z - b)) ^ 2 by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero hz))]

/-- The points at infinity. -/
theorem mem_piece_true_of_notMem (hr : r ∉ piece false) :
    r ∈ piece true ∧ (coords true r).1 = 0 := by
  obtain ⟨p, q, Y, hpq, -, hr'⟩ := exists_enc r
  obtain ⟨hf, ht, -, hct⟩ := coords_of_eq_enc hpq hr'
  rw [hf, not_not] at hr
  have hp := hpq.resolve_right (not_not.2 hr)
  exact ⟨ht.2 hp, by rw [hct hp, hr, zero_div]⟩

private theorem finite_compl_piece (g : ℕ) : {r : Curve g | r ∉ piece false}.Finite := by
  rcases {r : Curve g | r ∉ piece false}.eq_empty_or_nonempty with h | ⟨r, hr⟩
  · rw [h]
    exact finite_empty
  · have h1 := mem_piece_true_of_notMem hr
    exact (toFinite {r, flip r}).subset fun q hq =>
      have h2 := mem_piece_true_of_notMem hq
      eq_or_eq_flip h1.1 h2.1 (h2.2.trans h1.2.symm)

variable (g) in
/-- The finite points which are not branch points. -/
def ordinary : Set (Curve g) := {r | r ∈ piece false ∧ (coords false r).2 ≠ 0}

/-- The ordinary points are an open set. -/
theorem isOpen_ordinary (g : ℕ) : IsOpen (ordinary g) :=
  (continuousOn_coords false).snd.isOpen_inter_preimage (isOpen_piece false) isOpen_compl_singleton

/-- The ordinary points are dense. -/
theorem dense_ordinary (g : ℕ) : Dense (ordinary g) := by
  have h0 : ∀ r : Curve g, NeBot (𝓝[≠] r) := fun r => by
    refine ⟨fun h => ?_⟩
    have h1 := (chartAt ℂ r).isOpen_image_of_subset_source
      ((isOpen_singleton_iff_punctured_nhds r).2 h) (singleton_subset_iff.2 (mem_chart_source ℂ r))
    rw [image_singleton] at h1
    exact not_isOpen_singleton _ h1
  have h2 : {r : Curve g | r ∈ piece false ∧ (coords false r).2 = 0}.Finite := by
    refine Set.Finite.of_injOn (f := fun r => (coords false r).1)
      (t := range fun j => (root g j : ℂ)) (fun r hr => ?_) (fun r hr q hq h => ?_) (finite_range _)
    · exact poly_eq_zero_iff.1 (by rw [← (coords_spec hr.1).1, hr.2]; simp)
    · exact eq_of_coords_eq hq.1 hr.1 (Prod.ext h (hr.2.trans hq.2.symm))
  refine (dense_univ.sdiff_finite ((finite_compl_piece g).union h2)).mono fun r hr => ?_
  by_contra h
  refine hr.2 ?_
  by_cases hr : r ∈ piece false
  · exact Or.inr ⟨hr, not_not.1 fun h' => h ⟨hr, h'⟩⟩
  · exact Or.inl hr

/-- Functions which are bounded near the points at infinity are bounded for large `x`. -/
private theorem exists_bound {u : Curve g → ℂ}
    (hu : ∀ r ∉ piece false, ∃ C : ℝ, ∀ᶠ q in 𝓝 r, q ∈ ordinary g → ‖u q‖ ≤ C) :
    ∃ C R : ℝ, ∀ r ∈ piece false, R ≤ ‖(coords false r).1‖ →
      (coords false r).2 ≠ 0 ∧ ‖u r‖ ≤ C := by
  choose! C hC using hu
  obtain ⟨D, hD⟩ := ((finite_compl_piece g).image C).bddAbove
  obtain ⟨V, hV, hKV, hVC⟩ := mem_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2
    fun r (hr : r ∈ {r : Curve g | r ∉ piece false}) => (hC r hr).mono fun q hq hq' =>
      (hq hq').trans (hD (mem_image_of_mem C hr)))
  obtain ⟨R, hR⟩ := hV.isClosed_compl.isCompact.exists_bound_of_continuousOn
    (f := fun r : Curve g => (coords false r).1) ((continuousOn_coords false).fst.mono fun r hr =>
      not_not.1 fun h => hr (hKV h))
  obtain ⟨R', hR'⟩ := (finite_range fun j => ‖(root g j : ℂ)‖).bddAbove
  refine ⟨D, max R R' + 1, fun r hr hrR => ?_⟩
  have h1 : (coords false r).2 ≠ 0 := fun h => by
    have h2 : poly g false (coords false r).1 = 0 := by rw [← (coords_spec hr).1, h]; simp
    obtain ⟨j, hj⟩ := poly_eq_zero_iff.1 h2
    linarith [hR' (mem_range_self j), le_max_right R R', congrArg norm hj]
  exact ⟨h1, hVC (not_not.1 fun h => by linarith [hR r h, le_max_left R R']) ⟨hr, h1⟩⟩

/-- **Functions with simple poles at two branch points** of a hyperelliptic curve of genus at least
two are constant: they are holomorphic at the ordinary points and bounded near the other ones. -/
theorem exists_eq_of_poles (hg : 2 ≤ g) {u : Curve g → ℂ} {r₁ r₂ : Curve g}
    (h₁ : r₁ ∈ piece false) (hy₁ : (coords false r₁).2 = 0) (h₂ : r₂ ∈ piece false)
    (hy₂ : (coords false r₂).2 = 0) (hu : ∀ r ∈ ordinary g, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u r)
    (hb : ∀ r ∈ piece false, (coords false r).2 = 0 → ∃ C, ∀ᶠ q in 𝓝 r, q ∈ ordinary g →
      ‖(coords false q).2 * u q‖ ≤ C ∧ (r ≠ r₁ → r ≠ r₂ → ‖u q‖ ≤ C))
    (hC : ∀ r ∉ piece false, ∃ C : ℝ, ∀ᶠ q in 𝓝 r, q ∈ ordinary g → ‖u q‖ ≤ C) :
    ∃ c, ∀ r ∈ ordinary g, u r = c := by
  have hc : ∀ {r : Curve g}, r ∈ piece false → ContinuousAt (coords false) r := fun hr =>
    (continuousOn_coords false).continuousAt ((isOpen_piece false).mem_nhds hr)
  -- the bounds near the branch points hold on both sheets
  have hB : ∀ r ∈ piece false, (coords false r).2 = 0 → ∃ C, ∀ᶠ q in 𝓝[≠] r,
      (‖(coords false q).2 * u q‖ ≤ C ∧ ‖(coords false q).2 * u (flip q)‖ ≤ C) ∧
        (r ≠ r₁ → r ≠ r₂ → ‖u q‖ ≤ C ∧ ‖u (flip q)‖ ≤ C) := fun r hr hy => by
    obtain ⟨C, hC⟩ := hb r hr hy
    have h1 := continuous_flip.tendsto r
    rw [flip_eq hr hy] at h1
    refine ⟨C, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hC, nhdsWithin_le_nhds (h1.eventually hC),
      eventually_snd_ne hr hy] with q hq hq' h
    replace hq := hq ⟨h.1, h.2.1⟩
    replace hq' := hq' ⟨mem_piece_flip.2 h.1, by rw [coords_flip]; exact neg_ne_zero.2 h.2.1⟩
    rw [coords_flip, neg_mul, norm_neg] at hq'
    exact ⟨⟨hq.1, hq'.1⟩, fun h h' => ⟨hq.2 h h', hq'.2 h h'⟩⟩
  obtain ⟨C, R, hC⟩ := exists_bound hC
  have hd : ∀ r ∈ piece false, (coords false r).2 ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u r ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun q => u (flip q)) r := fun r hr hy =>
    ⟨hu r ⟨hr, hy⟩, (hu _ ⟨mem_piece_flip.2 hr, by rwa [coords_flip, neg_ne_zero]⟩).comp r
      (mdifferentiable_flip r)⟩
  -- the sum of the values on the two sheets
  obtain ⟨c, hsum⟩ := exists_eq_of_flip (s := fun r => u r + u (flip r))
    (fun r => by rw [flip_flip, add_comm]) (fun r hr hy => (hd r hr hy).1.add (hd r hr hy).2)
    (fun r hr hy => by
      obtain ⟨B, hB'⟩ := hB r hr hy
      refine ((tendsto_div hr hy).zero_mul_isBoundedUnder_le (g := fun q =>
        (coords false q).2 * u q + (coords false q).2 * u (flip q)) ⟨B + B, ?_⟩).congr' ?_
      · exact eventually_map.2 (hB'.mono fun q hq => norm_add_le_of_le hq.1.1 hq.1.2)
      · filter_upwards [eventually_snd_ne hr hy] with q hq
        have := hq.2.1
        field_simp)
    ⟨C + C, _, fun r hr hR => norm_add_le_of_le (hC r hr hR).2
      (hC _ (mem_piece_flip.2 hr) (by rwa [coords_flip])).2⟩
  -- the difference of the values on the two sheets
  set a₁ := (coords false r₁).1
  set a₂ := (coords false r₂).1
  set s : Curve g → ℂ := fun r => ((coords false r).1 - a₁) * ((coords false r).1 - a₂) *
    (u r - u (flip r)) / (coords false r).2
  have hs2 : ∀ r ∈ piece false, R ≤ ‖(coords false r).1‖ → ‖s r‖ ^ 2 ≤
      ‖(((coords false r).1 - a₁) * ((coords false r).1 - a₂)) ^ 2 /
        poly g false (coords false r).1‖ * (C + C) ^ 2 := fun r hr hR => by
    have h1 : ‖u r - u (flip r)‖ ≤ C + C := norm_sub_le_of_le (hC r hr hR).2
      (hC _ (mem_piece_flip.2 hr) (by rwa [coords_flip])).2
    rw [← (coords_spec hr).1, ← div_pow, norm_pow, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg
      (((coords false r).1 - a₁) * ((coords false r).1 - a₂) / (coords false r).2))
    rw [← norm_mul, div_mul_eq_mul_div] at h2
    exact h2
  have hlim := ((tendsto_sq_div_poly hg a₁ a₂).norm.mul_const ((C + C) ^ 2))
  rw [norm_zero, zero_mul] at hlim
  have e1 : ∀ r, s (flip r) = s r := fun r => by
    simp only [s, coords_flip, flip_flip]
    rw [← neg_sub (u r), mul_neg, neg_div_neg_eq]
  have e2 : ∀ r ∈ piece false, (coords false r).2 ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s r :=
    fun r hr hy => by
      have h1 := ((mdifferentiableOn_coords false r hr).mdifferentiableAt
        ((isOpen_piece false).mem_nhds hr)).prodMk_space ((hd r hr hy).1.sub (hd r hr hy).2)
      have h2 : DifferentiableAt ℂ
          (fun p : (ℂ × ℂ) × ℂ => (p.1.1 - a₁) * (p.1.1 - a₂) * p.2 / p.1.2)
          (coords false r, u r - u (flip r)) := by
        fun_prop (disch := exact hy)
      exact h2.mdifferentiableAt.comp r h1
  have e3 : ∀ r ∈ piece false, (coords false r).2 = 0 →
      Tendsto (fun q => ((coords false q).1 - (coords false r).1) * s q) (𝓝[≠] r) (𝓝 0) :=
    fun r hr hy => by
      have h1 := (hc hr).tendsto.mono_left (nhdsWithin_le_nhds (s := {r}ᶜ))
      have h2 := (h1.fst_nhds.sub_const a₁).mul (h1.fst_nhds.sub_const a₂)
      obtain ⟨B, hB'⟩ := hB r hr hy
      have h3 : Tendsto (fun q => ((coords false q).1 - a₁) * ((coords false q).1 - a₂) *
          ((coords false q).2 * u q - (coords false q).2 * u (flip q))) (𝓝[≠] r) (𝓝 0) := by
        by_cases h : r = r₁ ∨ r = r₂
        · have h4 : ((coords false r).1 - a₁) * ((coords false r).1 - a₂) = 0 := by
            rcases h with h | h <;> simp [h, a₁, a₂]
          rw [h4] at h2
          exact h2.zero_mul_isBoundedUnder_le ⟨B + B, eventually_map.2 (hB'.mono fun q hq =>
            norm_sub_le_of_le hq.1.1 hq.1.2)⟩
        · rw [not_or] at h
          have h4 := h1.snd_nhds
          rw [hy] at h4
          have h5 := h2.mul (h4.zero_mul_isBoundedUnder_le (g := fun q => u q - u (flip q))
            ⟨B + B, eventually_map.2 (hB'.mono fun q hq =>
              norm_sub_le_of_le (hq.2 h.1 h.2).1 (hq.2 h.1 h.2).2)⟩)
          rw [mul_zero] at h5
          exact h5.congr fun q => by ring
      have h4 := (tendsto_div_sq hr hy).mul h3
      rw [mul_zero] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_snd_ne hr hy] with q hq
      have := hq.2.1
      simp only [s]
      field_simp
  have e4 : ∃ B R : ℝ, ∀ r ∈ piece false, R ≤ ‖(coords false r).1‖ → ‖s r‖ ≤ B := by
    obtain ⟨R', -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
      (hlim.eventually (ge_mem_nhds one_pos))
    refine ⟨1, max R' R, fun r hr hr' => ?_⟩
    rw [max_le_iff] at hr'
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 ((hs2 r hr hr'.2).trans (hR hr'.1))
  obtain ⟨d, hdiff⟩ := exists_eq_of_flip e1 e2 e3 e4
  have hd0 : d = 0 := by
    have h1 : ‖d‖ ^ 2 ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_cobounded_le_norm R,
        isBounded_def.1 (finite_range fun j => (root g j : ℂ)).isBounded] with z hz hz'
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (poly g false z) two_pos
      obtain ⟨r, -, hr, hr'⟩ := exists_point (g := g) (k := false) (c := (z, y)) hy
      have h0 : (coords false r).2 ≠ 0 := fun h => hz' (poly_eq_zero_iff.1 (by
        rw [hr'] at h
        rw [← hy, show y = 0 from h, zero_pow two_ne_zero]))
      rw [← hdiff r hr h0]
      have h2 := hs2 r hr (by rwa [hr'])
      rwa [hr'] at h2
    simpa using h1
  refine ⟨c / 2, fun r ⟨hr, hy⟩ => ?_⟩
  have h1 : ∀ {q : Curve g}, q ∈ piece false → (coords false q).2 = 0 →
      (coords false r).1 - (coords false q).1 ≠ 0 := fun {q} hq hqy h => hy (by
    rw [← pow_eq_zero_iff two_ne_zero, (coords_spec hr).1, sub_eq_zero.1 h, ← (coords_spec hq).1,
      hqy, zero_pow two_ne_zero])
  have h2 : u r - u (flip r) = 0 := by
    have h3 := hdiff r hr hy
    rw [hd0, div_eq_zero_iff, or_iff_left hy, mul_eq_zero] at h3
    exact h3.resolve_left (mul_ne_zero (h1 h₁ hy₁) (h1 h₂ hy₂))
  rw [← hsum r hr hy, ← sub_eq_zero.1 h2]
  ring

end FloerAnalysis.Diag.Hyperelliptic
