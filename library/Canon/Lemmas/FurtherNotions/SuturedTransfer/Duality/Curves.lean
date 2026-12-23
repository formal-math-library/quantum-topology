/-
The dual domain counts the turns of a map to the circle along the trajectories.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.CircleExtend
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.DualDomain
import Canon.Lemmas.Sutured.DiagramOfField.MaximalCurve
import Canon.Lemmas.Sutured.Slides.Realise.SideChange

/-!
# Dual domains and trajectories

The value at a point of the domain dual to a map to the circle is the change of a real lift of the
map along the trajectory from `R₋` to `R₊` through the point.

## Main results

* `FurtherNotions.SuturedTransfer.isDualDomain_iff_forall_curve`: this property characterises the dual
  domain.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology Sutured Manifold3

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {θ : C(M, Circle)} {P : D.Surface → ℤ}
  {v w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M} {d : ℕ}
  {c : Fin d → Circle → D.Surface} {a : Fin d → M} {f : D.Surface → ℝ}

/-- **The lower half of a trajectory.**  The end lift at a point of the surface is the change of a
lift along the trajectory from the bottom level to the point. -/
theorem sub_eq_of_halfCurve (H : Slides.IsSideFlow D.inclusion c a v g Θ)
    (hθ : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1)
    (hC : ∀ p ∉ circleSet c, (closure (D.inclusion '' connectedComponentIn (circleSet c)ᶜ p) ∩
      (𝓡∂ 3).boundary M).Nonempty) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hs : ∀ i, -s < g (a i))
    (hvw : ∀ q, |g q| ≤ s → v q = w q) {k : ℝ → M} {r t : ℝ} (hrt : r ≤ t)
    (hk : IsMIntegralCurveOn k w (Icc r t)) (hmono : MonotoneOn (fun x => g (k x)) (Icc r t))
    (hr : g (k r) = -1) {p : D.Surface} (ht : k t = D.inclusion p) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc r t)) (huθ : ∀ x ∈ Icc r t, Circle.exp (2 * π * u x) = θ (k x))
    (hf : IsEndLift D θ (circleSet c) f) : p ∉ circleSet c ∧ u t - u r = f p := by
  have hgc := H.flow.contMDiff_height.continuous
  have hkc : ContinuousOn k (Icc r t) := hk.continuousOn
  have hp0 : g (k t) = 0 := by
    rw [ht]
    exact (H.range_eq.subset (mem_range_self p)).2
  have hle : ∀ {q i}, Tendsto (fun x => Θ x q) atBot (𝓝 (a i)) → ∀ x, g (a i) ≤ g (Θ x q) :=
    fun {q i} hi => (H.flow.monotone_height q).le_of_tendsto ((hgc.tendsto _).comp hi)
  -- every point of the curve flows from a low one
  have hcross : ∀ x ∈ Icc r t, ∃ y, g (k y) ≤ -s ∧ k x = Θ (x - y) (k y) := fun x hx => by
    rcases le_or_gt (g (k x)) (-s) with h | h
    · exact ⟨x, h, by rw [sub_self, H.flow.map_zero]⟩
    have hsub : Icc r x ⊆ Icc r t := Icc_subset_Icc_right hx.2
    obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc hx.1 (hgc.comp_continuousOn (hkc.mono hsub))
      (show -s ∈ Icc (g (k r)) (g (k x)) from ⟨by linarith, h.le⟩)
    have hgy' : g (k y) = -s := hgy
    refine ⟨y, hgy'.le, H.flow.eq_flow_of_Icc (fun z hz => ?_) (right_mem_Icc.2 hy.2)⟩
    have hz' : z ∈ Icc r t := hsub ⟨hy.1.trans hz.1, hz.2⟩
    have h1 := hmono (hsub hy) hz' hz.1
    have h2 := hmono hz' (right_mem_Icc.2 hrt) hz'.2
    beta_reduce at h1 h2
    rw [hvw _ (abs_le.2 ⟨by linarith, by linarith⟩)]
    exact (hk z hz').mono ((Icc_subset_Icc_left hy.1).trans hsub)
  have hp : p ∉ circleSet c := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨-, -, hlim⟩ := (H.image_range i).subset (mem_image_of_mem _ hi)
    obtain ⟨y, hy, hky⟩ := hcross t (right_mem_Icc.2 hrt)
    have h1 := hle hlim (-(t - y))
    rw [← ht, hky, H.flow.flow_neg_flow] at h1
    linarith [hs i]
  refine ⟨hp, ?_⟩
  obtain ⟨b, hb, F, hF, hFθ, hFb⟩ := exists_lift_below H.flow θ hθ
  have hlow : ∀ q, g q ≤ -s → ∃ x, g (Θ x q) < b := fun q hq => by
    rcases le_or_gt (g q) (-1) with h | h
    · exact ⟨0, by rw [H.flow.map_zero]; linarith⟩
    refine exists_time_lt H (fun h0 => ?_) (by linarith) (fun i hi => ?_) hb
    · obtain ⟨i, rfl⟩ := H.mem_range q h0 h (by linarith)
      linarith [hs i]
    · have := hle hi 0
      rw [H.flow.map_zero] at this
      linarith [hs i]
  have hU : ∀ x ∈ Icc r t, ∃ y, g (Θ y (k x)) < b := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hcross x hx
    obtain ⟨z, hz⟩ := hlow _ hy
    exact ⟨z - (x - y), by rwa [hxy, ← H.flow.map_add, sub_add_cancel]⟩
  have hrb : k r ∈ (𝓡∂ 3).boundary M := by
    rw [← ModelWithCorners.compl_interior]
    exact fun hi => by
      have := H.flow.abs_lt_one _ hi
      rw [hr] at this
      norm_num at this
  have hfp : F (k t) / (2 * π) = f p := by
    rw [ht]
    exact (isEndLift_of_below H hb hF hFθ hFb).eq hf hC hp
  have h2 := sub_eq_of_lifts (f := u) (g := fun x => F (k x) / (2 * π)) isPreconnected_Icc hu
    ((hF.comp hkc hU).div_const _) (fun x hx => by
      obtain ⟨y, hy⟩ := hU x hx
      rw [huθ x hx, mul_div_cancel₀ _ (by positivity), hFθ _ _ hy]) (right_mem_Icc.2 hrt)
    (left_mem_Icc.2 hrt)
  obtain ⟨y, hy⟩ := hU r (left_mem_Icc.2 hrt)
  beta_reduce at h2
  rw [hfp, hFb _ hrb y hy, zero_div] at h2
  linarith

/-- **The dual domain counts the turns** along the trajectories. -/
theorem IsDualDomain.sub_eq_of_curve (hP : IsDualDomain D θ P)
    (hθ : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1) {k : ℝ → M} {r t : ℝ}
    (hk : IsMIntegralCurveOn k D.field (Icc r t)) (hr : k r ∈ γ.rMinus) (ht : k t ∈ γ.rPlus)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc r t))
    (huθ : ∀ x ∈ Icc r t, Circle.exp (2 * π * u x) = θ (k x)) {p : D.Surface}
    (hp : D.inclusion p ∈ k '' Icc r t) :
    p ∉ circleSet D.lower ∪ circleSet D.upper ∧ u t - u r = P p := by
  obtain ⟨f, e, hf, he, hfe⟩ := hP
  obtain ⟨x, hx, hxp⟩ := hp
  obtain ⟨v, Θ, s, hs0, hs1, hvw, hzero, H, H'⟩ := D.exists_isSideFlow
  have hgl := D.isGradientLike
  have h0 : ∀ i, |D.height (D.lowerZero i)| < s ∧ |D.height (D.upperZero i)| < s := fun i =>
    ⟨hzero _ ((hgl.2.2.2.1 _).2 (Or.inl (mem_range_self i))),
      hzero _ ((hgl.2.2.2.1 _).2 (Or.inr (mem_range_self i)))⟩
  have hmono := hgl.monotoneOn_curve (convex_Icc r t) hk
  have hl : Icc r x ⊆ Icc r t := Icc_subset_Icc_right hx.2
  obtain ⟨hpl, h1⟩ := sub_eq_of_halfCurve H hθ D.lower_reaches hs0 hs1
    (fun i => (abs_lt.1 (h0 i).1).1) hvw hx.1 (hk.mono hl) (hmono.mono hl)
    (hgl.2.2.2.2.2.2.1.2.1 _ hr) hxp (hu.mono hl) (fun y hy => huθ y (hl hy)) hf
  have hm : ∀ y ∈ Icc (-t) (-x), y * (-1) ∈ Icc r t := fun y hy =>
    ⟨by linarith [hy.2, hx.1], by linarith [hy.1]⟩
  obtain ⟨hpu, h2⟩ := sub_eq_of_halfCurve H' hθ D.upper_reaches hs0 hs1
    (fun i => neg_lt_neg (abs_lt.1 (h0 i).2).2) (w := (-1 : ℝ) • D.field)
    (k := k ∘ fun y => y * (-1)) (u := fun y => u (y * (-1)))
    (fun q hq => by
      rw [abs_neg] at hq
      rw [hvw q hq, Pi.smul_apply, neg_smul, one_smul])
    (neg_le_neg hx.2) ((hk.comp_mul (-1)).mono hm)
    (fun y hy z hz hyz => neg_le_neg (hmono (hm z hz) (hm y hy) (by linarith)))
    (by simp [hgl.2.2.2.2.2.2.1.2.2.1 _ ht]) (by simpa using hxp)
    (hu.comp (by fun_prop) hm) (fun y hy => huθ _ (hm y hy)) he
  refine ⟨fun h => h.elim hpl hpu, ?_⟩
  rw [hfe p fun h => h.elim hpl hpu]
  simp only [mul_neg, mul_one, neg_neg] at h2
  linarith

/-- Through every point off the circles runs a trajectory from `R₋` to `R₊`. -/
theorem exists_curve {p : D.Surface} (hp : p ∉ circleSet D.lower ∪ circleSet D.upper) :
    ∃ (k : ℝ → M) (r t : ℝ), r ≤ t ∧ IsMIntegralCurveOn k D.field (Icc r t) ∧ k r ∈ γ.rMinus ∧
      k t ∈ γ.rPlus ∧ D.inclusion p ∈ k '' Icc r t := by
  obtain ⟨-, -, -, hzero, hlz, huz, -, -, -⟩ := D.isGradientLike
  obtain ⟨hq, hq0⟩ := D.range_inclusion.subset (mem_range_self p)
  have h0 : D.field (D.inclusion p) ≠ 0 := fun h0 => by
    rcases (hzero _).1 h0 with ⟨i, hi⟩ | ⟨i, hi⟩
    · have := (hlz i).2
      rw [hi, hq0] at this
      exact lt_irrefl _ this
    · have := (huz i).2
      rw [hi, hq0] at this
      exact lt_irrefl _ this
  rcases D.isGradientLike.exists_backward D.tori_eq_empty hq h0 with
    ⟨c, z, hc, hc0, hz, hlt, hlim⟩ | ⟨k₁, r, hr, hk₁, hk₁0, hkr, -⟩
  · rcases (hzero _).1 hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨p', hp', e⟩ := (D.range_lower i).superset ⟨mem_range_self p, c, hc, hc0, hlim⟩
      exact absurd (Or.inl (mem_iUnion.2 ⟨i, D.isEmbedding.injective e ▸ hp'⟩)) hp
    · linarith [(huz i).2]
  rcases D.isGradientLike.exists_forward D.tori_eq_empty hq h0 with
    ⟨c, z, hc, hc0, hz, hlt, hlim⟩ | ⟨k₂, t, ht, hk₂, hk₂0, hkt, -⟩
  · rcases (hzero _).1 hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · linarith [(hlz i).2]
    · obtain ⟨p', hp', e⟩ := (D.range_upper i).superset ⟨mem_range_self p, c, hc, hc0, hlim⟩
      exact absurd (Or.inr (mem_iUnion.2 ⟨i, D.isEmbedding.injective e ▸ hp'⟩)) hp
  refine ⟨_, r, t, by linarith, Manifold.IsMIntegralCurveOn.concat hr.le ht.le hk₁ hk₂
    (hk₁0.trans hk₂0.symm), ?_, ?_, 0, ⟨hr.le, ht.le⟩, ?_⟩
  · rwa [if_pos hr.le]
  · rwa [if_neg ht.not_ge]
  · exact (if_pos le_rfl).trans hk₁0

/-- **The dual domain and the trajectories.**  A function on the surface is the domain dual to a map
if and only if its value at each point is the change of the lifts of the map along the trajectory
from `R₋` to `R₊` through the point. -/
theorem isDualDomain_iff_forall_curve (hθ : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1) :
    IsDualDomain D θ P ↔ ∀ (k : ℝ → M) (r t : ℝ) (u : ℝ → ℝ) (p : D.Surface),
      IsMIntegralCurveOn k D.field (Icc r t) → k r ∈ γ.rMinus → k t ∈ γ.rPlus →
      ContinuousOn u (Icc r t) → (∀ x ∈ Icc r t, Circle.exp (2 * π * u x) = θ (k x)) →
      D.inclusion p ∈ k '' Icc r t → u t - u r = P p := by
  refine ⟨fun hP k r t u p hk hr ht hu huθ hp => (hP.sub_eq_of_curve hθ hk hr ht hu huθ hp).2,
    fun h => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_isDualDomain D hθ
  obtain ⟨f, e, hf, he, hfe⟩ := id hQ
  refine ⟨f, e, hf, he, fun p hp => ?_⟩
  obtain ⟨k, r, t, hrt, hk, hr, ht, hkp⟩ := exists_curve hp
  obtain ⟨l, hlθ⟩ := exists_forall_exp_eq (A := ℝ)
    ⟨fun x => θ (k (projIcc r t hrt x)), θ.continuous.comp
      (hk.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun x => (projIcc r t hrt x).2)⟩
  have hu : ∀ x ∈ Icc r t, Circle.exp (2 * π * (l x / (2 * π))) = θ (k x) := fun x hx => by
    rw [mul_div_cancel₀ _ (by positivity), hlθ, ContinuousMap.coe_mk, projIcc_of_mem hrt hx]
  have hc : ContinuousOn (fun x => l x / (2 * π)) (Icc r t) :=
    (l.continuous.div_const _).continuousOn
  rw [← hfe p hp, ← (hQ.sub_eq_of_curve hθ hk hr ht hc hu hkp).2, h k r t _ p hk hr ht hc hu hkp]

end FurtherNotions.SuturedTransfer

end
