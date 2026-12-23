/-
The relative Euler number of the tangent bundle pulled back to a surface with boundary.
-/
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerNumberCurve

/-!
# The relative Euler number of a map of surfaces

Let `Φ` map a compact piece `F` of a Riemann surface to a Riemann surface `S` and be an immersion
along the boundary.  The image of the outward normal of `F` is a section without zeros of the
pull-back of the tangent bundle of `S` over the boundary, and the Euler number relative to it is
the number of zeros of a section over `F` that extends it.  It is also the number of preimages in
`F` of the zeros of a tangent field of `S` that crosses the image of the boundary.

## Main definitions

* `FurtherNotions.TriangleChern.IsEulerNumber F e Φ n`: the relative Euler number.

## Main results

* `FurtherNotions.TriangleChern.IsEulerNumber.eq_sum`: the Euler number from a field on `S`.
-/

noncomputable section

namespace FurtherNotions.TriangleChern

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.TransverseField FloerAnalysis.SpinClass PoleDegree
open scoped Manifold ContDiff Real ComplexConjugate

/-- A function without a zero at a point does not turn round small circles about it. -/
theorem eventually_winds_zero {f : ℂ → ℂ} {c : ℂ} (hf : ∀ᶠ z in 𝓝 c, ContinuousAt f z)
    (h0 : f c ≠ 0) : ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => f (c + r * rim θ)) 0 := by
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1
    (hf.and (hf.self_of_nhds.eventually_ne h0))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hin : ∀ ζ ∈ closedBall (0 : ℂ) 1, dist (c + r * ζ) c < δ := fun ζ hζ => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hζ)).trans_lt hr.2
  exact winds_of_ne_zero (g := fun ζ => f (c + r * ζ)) (fun ζ hζ =>
    (ContinuousAt.comp (f := fun ζ : ℂ => c + r * ζ) (hδs (hin ζ hζ)).1
      (by fun_prop)).continuousWithinAt) fun ζ hζ => (hδs (hin ζ hζ)).2

/-- What holds near a point holds on all small circles about it. -/
theorem eventually_forall_rim {p : ℂ → Prop} {c : ℂ} (h : ∀ᶠ z in 𝓝 c, p z) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ θ, p (c + r * rim θ) := by
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr θ
  refine hδs ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul_rim hr.1.le]
  exact hr.2

/-- A linear map of the plane on a vector and on its quarter turn. -/
theorem im_conj_mul_quarter (A : ℂ →L[ℝ] ℂ) (v : ℂ) :
    (conj (A v) * A (-(Complex.I * v))).im = -(Complex.normSq v * A.det) := by
  have h1 : A v = v.re * A 1 + v.im * A Complex.I := by
    rw [← Complex.real_smul, ← Complex.real_smul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h2 : A (-(Complex.I * v)) = v.im * A 1 - v.re * A Complex.I := by
    rw [← Complex.real_smul, ← Complex.real_smul, ← map_smul, ← map_smul, ← map_sub]
    congr 1
    apply Complex.ext <;> simp
  rw [h1, h2, det_eq_im, Complex.normSq_apply]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.sub_im,
    Complex.sub_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- An invertible linear map of the plane carries a vector and its quarter turn to independent
vectors. -/
theorem im_conj_mul_quarter_ne_zero {A : ℂ →L[ℝ] ℂ} (hA : A.det ≠ 0) {v : ℂ} (hv : v ≠ 0) :
    (conj (A v) * A (-(Complex.I * v))).im ≠ 0 :=
  (im_conj_mul_quarter A v).trans_ne
    (neg_ne_zero.2 (mul_ne_zero (Complex.normSq_pos.2 hv).ne' hA))

/-- The ratios of two independent vectors are not real. -/
theorem im_div_ne_zero {u w : ℂ} (h : (conj u * w).im ≠ 0) : (w / u).im ≠ 0 ∧ (u / w).im ≠ 0 := by
  have hu : u ≠ 0 := fun e => h (by simp [e])
  have h1 : (w / u).im ≠ 0 := fun h0 => h <| by
    rw [show conj u * w = (Complex.normSq u : ℂ) * (w / u) by
      rw [Complex.normSq_eq_conj_mul_self]; field_simp, Complex.im_ofReal_mul, h0, mul_zero]
  refine ⟨h1, fun h0 => h1 ?_⟩
  rw [← inv_div, Complex.inv_im, h0, neg_zero, zero_div]

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T]

/-- The section `s` of the pull-back by `Φ` of the tangent bundle, whose value at `x` is given in
the chart at `Φ x`, is continuous on `F`. -/
def IsContinuousSection (F : Set T) (Φ : T → S) (s : T → ℂ) : Prop :=
  ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (fun x => component (fun _ => s x) ψ (Φ x)) (F ∩ Φ ⁻¹' ψ.source)

/-- The image under the map `Φ` of the normal on the right of a closed curve. -/
def normalImage (Φ : T → S) (c : Circle → T) (t : Circle) : ℂ :=
  (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (c t) : ℂ →L[ℝ] ℂ) (-(Complex.I * velocity c t))

/-- The integer `n` is the *Euler number* over the piece `F`, bounded by the curves `e`, of the
pull-back by `Φ` of the tangent bundle, relative to the outward normal of `F`: a section that is
on the boundary the image of the outward normal has finitely many zeros, with indices of sum
`n`. -/
def IsEulerNumber {m : ℕ} (F : Set T) (e : Fin m → Circle → T) (Φ : T → S) (n : ℤ) : Prop :=
  ∃ (s : T → ℂ) (Z : Finset T) (ind : T → ℤ), IsContinuousSection F Φ s ∧
    (∀ k t, s (e k t) = normalImage Φ (e k) t) ∧
    (∀ x, x ∈ Z ↔ x ∈ F ∧ s x = 0) ∧
    (∀ x ∈ Z, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ =>
      component (fun _ => s ((chartAt ℂ x).symm (chartAt ℂ x x + r * rim θ))) (chartAt ℂ (Φ x))
        (Φ ((chartAt ℂ x).symm (chartAt ℂ x x + r * rim θ)))) (ind x)) ∧
    n = ∑ x ∈ Z, ind x

variable [RiemannSurface S] [RiemannSurface T] {m : ℕ} {F : Set T} {e : Fin m → Circle → T}
  {Φ : T → S}

omit [ChartedSpace ℂ T] [RiemannSurface T] in
/-- The ratio of a section and of a field without zeros along the map is continuous. -/
theorem IsContinuousSection.continuousOn_div {s : T → ℂ} (hs : IsContinuousSection F Φ s)
    (hΦ : ContinuousOn Φ F) {W : S → ℂ} (hW : IsContinuousField W) :
    ContinuousOn (fun x => s x / W (Φ x)) {x ∈ F | W (Φ x) ≠ 0} := fun x hx => by
  set ψ := chartAt ℂ (Φ x)
  have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (Φ x)
  have hxs := mem_chart_source ℂ (Φ x)
  have hnhds : F ∩ Φ ⁻¹' ψ.source ∈ 𝓝[{x ∈ F | W (Φ x) ≠ 0}] x :=
    inter_mem (mem_of_superset self_mem_nhdsWithin fun y hy => hy.1)
      (((hΦ x hx.1).mono fun y hy => hy.1) (ψ.open_source.mem_nhds hxs))
  have hd : ∀ p ∈ ψ.source, deriv (ψ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := fun p hp =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas p) hat (mem_chart_source ℂ p) hp
  have h1 := (hs ψ hat x ⟨hx.1, hxs⟩).mono_of_mem_nhdsWithin hnhds
  have h2 : ContinuousWithinAt (fun y => component W ψ (Φ y)) {x ∈ F | W (Φ x) ≠ 0} x :=
    ((hW ψ hat).continuousAt (ψ.open_source.mem_nhds hxs)).comp_continuousWithinAt
      ((hΦ x hx.1).mono fun y hy => hy.1)
  refine (h1.div h2 (mul_ne_zero (hd _ hxs) hx.2)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hnhds] with y hy
    exact (mul_div_mul_left _ _ (hd _ hy.2)).symm
  · exact (mul_div_mul_left _ _ (hd _ hxs)).symm

/-- Along a boundary curve the image of the outward normal does not turn against a field that
crosses the image of the curve. -/
theorem winds_normalImage (hF : IsPiece F e) (hΦ : ∀ x ∈ F, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ x)
    (hdet : ∀ k t, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (e k t) : ℂ →L[ℝ] ℂ).det ≠ 0) {W : S → ℂ}
    (hW : IsContinuousField W) (htr : ∀ k t, (conj (velocity (Φ ∘ e k) t) * W (Φ (e k t))).im ≠ 0)
    (k : Fin m) :
    Winds (fun θ => normalImage Φ (e k) (Circle.exp θ) / W (Φ (e k (Circle.exp θ)))) 0 := by
  have hΦe : ∀ t, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ (e k t) := fun t =>
    hΦ _ (hF.mem_and_notMem_interior k t).1
  have hW0 : ∀ t, W (Φ (e k t)) ≠ 0 := fun t h => htr k t (by simp [h])
  have he := hF.isCurveFamily.contMDiff k
  have hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => Φ (e k (Circle.exp θ)) := fun θ =>
    (hΦe _).comp θ (he θ)
  have hA := fun t => hasFDerivAt_mfderiv ((hΦe t).mdifferentiableAt one_ne_zero)
  -- the velocity of the image against the field
  set r : ℝ → ℂ := fun θ => velocity (Φ ∘ e k) (Circle.exp θ) / W (Φ (e k (Circle.exp θ)))
  have hrc : Continuous r := SpinPairing.continuous_velocity_div (a := Φ ∘ e k) hδ
    (O := {p | W p ≠ 0}) (fun φ hφ => (hW φ hφ).mono inter_subset_left) (fun p hp => hp)
    fun θ => hW0 _
  have hrim : ∀ θ, (r θ).im ≠ 0 := fun θ => (im_div_ne_zero (htr k (Circle.exp θ))).2
  have hr0 : ∀ θ, r θ ≠ 0 := fun θ h => hrim θ (by simp [h])
  -- the normal against the velocity of the image
  set q : ℝ → ℂ := fun θ => normalImage Φ (e k) (Circle.exp θ) / W (Φ (e k (Circle.exp θ)))
  have hqc : Continuous q := (continuous_image_div he hΦe hA hW hW0 (-Complex.I)).congr fun θ => by
    rw [neg_mul]
    rfl
  have hqr : ∀ θ, (q θ / r θ).im ≠ 0 := fun θ => by
    have h1 : q θ / r θ = normalImage Φ (e k) (Circle.exp θ) / velocity (Φ ∘ e k) (Circle.exp θ) :=
      div_div_div_cancel_right₀ (hW0 _) _ _
    rw [h1]
    refine (im_div_ne_zero ?_).1
    rw [velocity_comp he hδ (hA _)]
    exact im_conj_mul_quarter_ne_zero (hdet k _) (hF.isCurveFamily.velocity_ne_zero k _)
  have hper : ∀ f : Circle → ℂ, f (Circle.exp (2 * π)) = f (Circle.exp 0) := fun f => by
    rw [Circle.exp_two_pi, Circle.exp_zero]
  have h := (winds_zero_of_im_ne_zero (hqc.div hrc hr0) hqr (hper fun t =>
      normalImage Φ (e k) t / W (Φ (e k t)) / (velocity (Φ ∘ e k) t / W (Φ (e k t))))).mul
    (winds_zero_of_im_ne_zero hrc hrim (hper fun t => velocity (Φ ∘ e k) t / W (Φ (e k t))))
  rw [add_zero] at h
  exact (congrArg (Winds · 0) (funext fun θ => div_mul_cancel₀ _ (hr0 θ))).mp h

open scoped Classical in
/-- **The Euler number from a field.**  The relative Euler number is the number of preimages of
the zeros of a field that crosses the image of the boundary, counted with the signs of the
determinants of the derivative and the indices of the field. -/
theorem IsEulerNumber.eq_sum (hF : IsPiece F e)
    (hΦ : ∀ x ∈ F, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ x)
    (hdet : ∀ k t, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (e k t) : ℂ →L[ℝ] ℂ).det ≠ 0) {W : S → ℂ}
    (hW : IsContinuousField W) (hfin : {p | W p = 0}.Finite)
    (htr : ∀ k t, (conj (velocity (Φ ∘ e k) t) * W (Φ (e k t))).im ≠ 0) {j : S → ℤ}
    (hj : ∀ q, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component W (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (j q)) {X : Finset T}
    (hX : ∀ x, x ∈ X ↔ x ∈ F ∧ W (Φ x) = 0)
    (hreg : ∀ x ∈ X, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det ≠ 0) {n : ℤ}
    (hn : IsEulerNumber F e Φ n) :
    n = ∑ x ∈ X,
      SignType.sign (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det * j (Φ x) := by
  obtain ⟨s, Z, ind, hs, hse, hZ, hind, rfl⟩ := hn
  set J : T → ℤ := fun x =>
    SignType.sign (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det * j (Φ x) with hJ
  have hΦc : ContinuousOn Φ F := fun x hx => (hΦ x hx).continuousAt.continuousWithinAt
  have hW0 : ∀ k t, W (Φ (e k t)) ≠ 0 := fun k t h => htr k t (by simp [h])
  have hs0 : ∀ k t, s (e k t) ≠ 0 := fun k t h => by
    have key : ∀ {a b : ℂ}, (conj a * b).im ≠ 0 → b ≠ 0 := fun h e => h (by simp [e])
    exact key (im_conj_mul_quarter_ne_zero (hdet k t) (hF.isCurveFamily.velocity_ne_zero k t))
      ((hse k t).symm.trans h)
  -- the zeros lie inside
  have hint : ∀ x ∈ Z ∪ X, x ∈ interior F := fun x hx => by
    have hxF : x ∈ F := (Finset.mem_union.1 hx).elim (fun h => ((hZ x).1 h).1) fun h =>
      ((hX x).1 h).1
    by_contra hi
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 (hF.frontier_subset
      (by rw [hF.isCompact.isClosed.frontier_eq]; exact ⟨hxF, hi⟩))
    rcases Finset.mem_union.1 hx with h | h
    exacts [hs0 k t ((hZ _).1 h).2, hW0 k t ((hX _).1 h).2]
  -- the turns round the zeros
  have hlocal : ∀ x ∈ Z ∪ X, ∀ᶠ r : ℝ in 𝓝[>] 0,
      Winds (fun θ => s ((chartAt ℂ x).symm (chartAt ℂ x x + r * rim θ)) /
        W (Φ ((chartAt ℂ x).symm (chartAt ℂ x x + r * rim θ))))
        ((if x ∈ Z then ind x else 0) - if x ∈ X then J x else 0) := by
    intro x hx
    set φ := chartAt ℂ x
    set ψ := chartAt ℂ (Φ x)
    have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (Φ x)
    have hxφ := mem_chart_source ℂ x
    have hd : ∀ p ∈ ψ.source, deriv (ψ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := fun p hp =>
      ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas p) hat (mem_chart_source ℂ p) hp
    have hΦx : ∀ᶠ y in 𝓝 x, ContinuousAt Φ y := by
      filter_upwards [isOpen_interior.mem_nhds (hint x hx)] with y hy
      exact (hΦ y (interior_subset hy)).continuousAt
    have hgood : ∀ᶠ z in 𝓝 (φ x), z ∈ φ.target ∧ φ.symm z ∈ interior F ∧
        Φ (φ.symm z) ∈ ψ.source := by
      have h1 := φ.continuousAt_symm (φ.map_source hxφ)
      rw [ContinuousAt, φ.left_inv hxφ] at h1
      exact (φ.open_target.eventually_mem (φ.map_source hxφ)).and
        ((h1.eventually (isOpen_interior.mem_nhds (hint x hx))).and (h1.eventually
          (hΦx.self_of_nhds.eventually (ψ.open_source.eventually_mem (mem_chart_source ℂ _)))))
    have hcont : ∀ {g : T → ℂ}, ContinuousOn g (F ∩ Φ ⁻¹' ψ.source) →
        ∀ᶠ z in 𝓝 (φ x), ContinuousAt (fun z => g (φ.symm z)) z := fun {g} hg => by
      filter_upwards [hgood] with z hz
      exact ContinuousAt.comp (hg.continuousAt (inter_mem (mem_interior_iff_mem_nhds.1 hz.2.1)
        ((hΦ _ (interior_subset hz.2.1)).continuousAt (ψ.open_source.mem_nhds hz.2.2))))
          (φ.continuousAt_symm hz.1)
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component (fun _ => s (φ.symm (φ x + r * rim θ)))
        ψ (Φ (φ.symm (φ x + r * rim θ)))) (if x ∈ Z then ind x else 0) := by
      split_ifs with h
      · exact hind x h
      · refine eventually_winds_zero
          (f := fun z => component (fun _ => s (φ.symm z)) ψ (Φ (φ.symm z))) (hcont (hs ψ hat)) ?_
        rw [φ.left_inv hxφ]
        exact mul_ne_zero (hd _ (mem_chart_source ℂ _)) fun h' =>
          h ((hZ x).2 ⟨interior_subset (hint x hx), h'⟩)
    have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component W ψ (Φ (φ.symm (φ x + r * rim θ))))
        (if x ∈ X then J x else 0) := by
      split_ifs with h
      · exact eventually_winds_comp hΦx (hasFDerivAt_mfderiv ((hΦ x
          (interior_subset (hint x hx))).mdifferentiableAt one_ne_zero)) (hreg x h) hW hfin (hj _)
      · refine eventually_winds_zero (f := fun z => component W ψ (Φ (φ.symm z)))
          (hcont ((hW ψ hat).comp (hΦc.mono inter_subset_left) fun y hy => hy.2)) ?_
        rw [φ.left_inv hxφ]
        exact mul_ne_zero (hd _ (mem_chart_source ℂ _)) fun h' =>
          h ((hX x).2 ⟨interior_subset (hint x hx), h'⟩)
    filter_upwards [h1, h2, eventually_forall_rim hgood] with r h1 h2 h3
    refine (congrArg₂ Winds (funext fun θ => ?_) (by ring)).mp (h1.mul (winds_zpow h2 (-1)))
    rw [zpow_neg_one, ← div_eq_mul_inv]
    exact mul_div_mul_left _ _ (hd _ (h3 θ).2.2)
  have hmain := hF.sum_turn_eq (P := Z ∪ X) hint (h := fun x => s x / W (Φ x))
    ((hs.continuousOn_div hΦc hW).mono fun x hx => ⟨hx.1, fun h =>
      hx.2 (Finset.mem_union_right _ ((hX x).2 ⟨hx.1, h⟩))⟩)
    (fun x hx => div_ne_zero (fun h => hx.2 (Finset.mem_union_left _ ((hZ x).2 ⟨hx.1, h⟩)))
      fun h => hx.2 (Finset.mem_union_right _ ((hX x).2 ⟨hx.1, h⟩))) hlocal
    (N := fun _ => 0) fun k => by simpa only [hse] using winds_normalImage hF hΦ hdet hW htr k
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 Finset.subset_union_left,
    Finset.inter_eq_right.2 Finset.subset_union_right, Finset.sum_const_zero] at hmain
  exact sub_eq_zero.1 hmain

end FurtherNotions.TriangleChern
