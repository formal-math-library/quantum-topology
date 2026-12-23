/-
The Euler measure of a function with boundary arcs from the zeros and turns of a vector field.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.ArcWindings
import Canon.Lemmas.FloerAnalysis.SpinPairing.EulerField

/-!
# The Euler measure from a field, for boundary arcs

For whole circles `FloerAnalysis.eulerMeasure_eq_sum_of_field` gives the Euler measure from the
indices of a field and the turns of the velocities against it.  When the jumps are the passages of
arcs that begin and end at crossings, as for the domain of a class of discs, the turns become the
changes of a logarithm of the velocity over the field along the arcs, and each arc on the second
family adds the change of the angle from the line of the first circle at its ends.

## Main results

* `FloerTheory.TorsionNonvanishing.hasWinding_div_pow_four`: a section over a field at one point.
* `FloerTheory.TorsionNonvanishing.eulerMeasure_eq_sum_of_field_arcs`: the Euler measure.
-/

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  PoleDegree FloerAnalysis
open scoped Manifold ContDiff Real

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- Along a coordinate circle a quartic section over the fourth power of a field winds the
winding of the section less four times that of the field. -/
theorem hasWinding_div_pow_four {σ Y : S → ℂ} {q : S} {r : ℝ} (hr : 0 ≤ r)
    (hball : closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target) {m l : ℤ}
    (hσ : HasWinding (fun z => IND.quarticComponent σ (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * z))) m)
    (hY : HasWinding (fun z => TransverseField.component Y (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * z))) l)
    (hc : ContinuousOn (fun x => σ x / Y x ^ 4)
      ((chartAt ℂ q).symm '' sphere (chartAt ℂ q q) r))
    (h0 : ∀ x ∈ (chartAt ℂ q).symm '' sphere (chartAt ℂ q q) r, σ x / Y x ^ 4 ≠ 0) :
    HasWinding (fun z => σ ((chartAt ℂ q).symm (chartAt ℂ q q + r * z)) /
      Y ((chartAt ℂ q).symm (chartAt ℂ q q + r * z)) ^ 4) (m - 4 * l) := by
  set c := chartAt ℂ q
  have hm : MapsTo (fun z : ℂ => c q + r * z) (sphere 0 1) (sphere (c q) r) := fun z hz => by
    simp [mem_sphere_zero_iff_norm.1 hz, abs_of_nonneg hr]
  obtain ⟨k, hk⟩ := exists_hasWinding (g := fun z => (fun x => σ x / Y x ^ 4)
      (c.symm (c q + r * z)))
    (hc.comp ((c.continuousOn_symm.mono (sphere_subset_closedBall.trans hball)).comp (by fun_prop)
        hm)
      fun z hz => mem_image_of_mem _ (hm hz))
      fun z hz => h0 _ (mem_image_of_mem _ (hm (mem_sphere_zero_iff_norm.2 hz)))
  have he := ((((hY.mul hY).mul (hY.mul hY)).mul hk).congr fun z hz => ?_).unique hσ
  · rwa [show k = m - 4 * l by linarith] at hk
  · have hne : Y (c.symm (c q + r * z)) ≠ 0 := fun h => h0 _
      (mem_image_of_mem _ (hm (mem_sphere_zero_iff_norm.2 hz))) (by simp [h])
    simp only [IND.quarticComponent, TransverseField.component]
    field_simp

variable [CompactSpace S] {d : ℕ} {a b : Fin d → Circle → S}

open scoped Classical in
/-- **The Euler measure from a field, for arcs.**  A function constant on the regions that jumps
by the passages of arcs, those of the second family beginning and ending at crossings, has as
`2π` times its Euler measure `2π` times the indices of the field weighted by its values, plus the
changes of the angle of the velocities against the field along the arcs, plus at the ends of the
arcs of the second family the angles from the lines of the first. -/
theorem eulerMeasure_eq_sum_of_field_arcs (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) {g : S → ℤ}
    (hg : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R, g s = regionValue g R)
    {Z : Finset S} (hZ : ↑Z ⊆ offCurves (range ∘ a) (range ∘ b)) {Y : S → ℂ}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y φ) (φ.source \ ↑Z))
    (hY0 : ∀ p ∉ Z, Y p ≠ 0) {j : S → ℤ}
    (hj : ∀ q ∈ Z, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => TransverseField.component Y (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (j q))
    {La Lb : Fin d → ℝ → ℂ} (hLa : ∀ i, Continuous (La i)) (hLb : ∀ i, Continuous (Lb i))
    (hea : ∀ i θ, Complex.exp (La i θ) =
      velocity (a i) (Circle.exp θ) / Y (a i (Circle.exp θ)))
    (heb : ∀ i θ, Complex.exp (Lb i θ) =
      velocity (b i) (Circle.exp θ) / Y (b i (Circle.exp θ)))
    {sa ta sb tb : Fin d → ℝ}
    (hA : ∀ i θ, (∀ k, a i (Circle.exp θ) ∉ range (b k)) →
      HasJump g (a i) θ (crossCount θ (sa i) (ta i)))
    (hB : ∀ i θ, (∀ k, b i (Circle.exp θ) ∉ range (a k)) →
      HasJump g (b i) θ (crossCount θ (sb i) (tb i)))
    {is it : Fin d → Fin d} {us ut : Fin d → Circle}
    (hs : ∀ k, a (is k) (us k) = b k (Circle.exp (sb k)))
    (ht : ∀ k, a (it k) (ut k) = b k (Circle.exp (tb k))) :
    2 * π * (eulerMeasure (range ∘ a) (range ∘ b) g : ℝ) =
      2 * π * ((∑ q ∈ Z, j q * g q : ℤ) : ℝ) + ∑ i, ((La i (ta i)).im - (La i (sa i)).im) +
        ∑ k, ((Lb k (tb k)).im - (Lb k (sb k)).im +
          (lineAngle (velocity (a (is k)) (us k)) (velocity (b k) (Circle.exp (sb k))) -
            lineAngle (velocity (a (it k)) (ut k)) (velocity (b k) (Circle.exp (tb k))))) := by
  obtain ⟨σ, Zσ, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψc, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  have hopen : IsOpen (offCurves (range ∘ a) (range ∘ b)) :=
    isOpen_offCurves ha.isClosed_range hb.isClosed_range
  have hZσ := IND.zeros_subset_offCurves ha hb hzero hσa hσb
  set P := Z ∪ Zσ
  have hP : ∀ q ∈ P, q ∈ offCurves (range ∘ a) (range ∘ b) := fun q hq =>
    (Finset.mem_union.1 hq).elim (fun h => hZ h) fun h => hZσ h
  have hh : ∀ p ∉ P, ContinuousAt (fun x => σ x / Y x ^ 4) p ∧ σ p / Y p ^ 4 ≠ 0 := fun p hp => by
    rw [Finset.mem_union, not_or] at hp
    refine ⟨?_, div_ne_zero (fun e => hp.2 ((hzero p).1 e)) (pow_ne_zero _ (hY0 p hp.1))⟩
    set c := chartAt ℂ p
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
    have hps := mem_chart_source ℂ p
    refine (((hσ c hc).continuousAt (c.open_source.mem_nhds hps)).div
      (((hY c hc).continuousAt ((c.open_source.sdiff Z.finite_toSet.isClosed).mem_nhds
        ⟨hps, hp.1⟩)).pow 4) (pow_ne_zero _ (mul_ne_zero (ChartChange.deriv_ne_zero hc hc hps hps)
          (hY0 p hp.1)))).congr ?_
    filter_upwards [c.open_source.mem_nhds hps] with x hx
    simp only [IND.quarticComponent, TransverseField.component, Pi.div_apply, Pi.pow_apply, mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (ChartChange.deriv_ne_zero
      (IsManifold.chart_mem_maximalAtlas x) hc (mem_chart_source ℂ x) hx))
  -- small discs round the points
  obtain ⟨O, hO, hOdisj⟩ := P.finite_toSet.t2_separation
  have hrad : ∀ q : P, ∃ r : ℝ, 0 < r ∧ closedBall (chartAt ℂ (q : S) q) r ⊆
      (chartAt ℂ (q : S)).target ∩
        (chartAt ℂ (q : S)).symm ⁻¹' (O q ∩ offCurves (range ∘ a) (range ∘ b)) ∧
      ((q : S) ∈ Z → Winds (fun θ => TransverseField.component Y (chartAt ℂ (q : S))
        ((chartAt ℂ (q : S)).symm (chartAt ℂ (q : S) q + r * rim θ))) (j q)) := fun q => by
    set c := chartAt ℂ (q : S)
    have hn : c.target ∩ c.symm ⁻¹' (O q ∩ offCurves (range ∘ a) (range ∘ b)) ∈ 𝓝 (c q) :=
      inter_mem (c.open_target.mem_nhds (mem_chart_target ℂ _))
        ((c.continuousAt_symm (mem_chart_target ℂ _)).preimage_mem_nhds
          (((hO q).2.inter hopen).mem_nhds (by
            rw [c.left_inv (mem_chart_source ℂ _)]
            exact ⟨(hO q).1, hP q q.2⟩)))
    obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 hn
    by_cases hqZ : (q : S) ∈ Z
    · obtain ⟨r, hr, hw⟩ := (Filter.Eventually.and (p := fun r => r ∈ Ioc 0 ρ)
        (Ioc_mem_nhdsGT hρ) (hj q hqZ)).exists
      exact ⟨r, hr.1, (closedBall_subset_closedBall hr.2).trans hρs, fun _ => hw⟩
    · exact ⟨ρ, hρ, hρs, fun h => absurd h hqZ⟩
  choose rP hr0 hrs hwind using hrad
  set r : S → ℝ := fun q => if h : q ∈ P then rP ⟨q, h⟩ else 1
  have hrP : ∀ q : P, r q = rP q := fun q => dif_pos q.2
  have hball : ∀ q ∈ P, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target :=
    fun q hq => by
      rw [hrP ⟨q, hq⟩]
      exact ⟨hr0 _, (hrs ⟨q, hq⟩).trans inter_subset_left⟩
  have hdisc : ∀ q ∈ P, (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) ⊆
      O q ∩ offCurves (range ∘ a) (range ∘ b) := fun q hq => by
    rw [hrP ⟨q, hq⟩]
    exact image_subset_iff.2 ((hrs ⟨q, hq⟩).trans inter_subset_right)
  have honly : ∀ q ∈ P, ∀ p ∈ P,
      p ∈ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) → p = q := fun q hq p hp hpq =>
    by_contra fun hne => Set.disjoint_left.1 (hOdisj hp hq hne) (hO p).1 (hdisc q hq hpq).1
  have hwindh : ∀ q ∈ P, HasWinding (fun z => (fun x => σ x / Y x ^ 4)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z)))
      ((if q ∈ Zσ then sgn q else 0) - 4 * if q ∈ Z then j q else 0) := by
    intro q hq
    set c := chartAt ℂ q
    obtain ⟨hr, hb'⟩ := hball q hq
    have hsph : ∀ x ∈ c.symm '' sphere (c q) (r q), x ∉ P := by
      rintro _ ⟨w, hw, rfl⟩ hP'
      have := congrArg c (honly q hq _ hP' ⟨w, sphere_subset_closedBall hw, rfl⟩)
      rw [c.right_inv (hb' (sphere_subset_closedBall hw))] at this
      exact ne_of_mem_sphere hw hr.ne' this
    refine hasWinding_div_pow_four hr.le hb'
      (hasWinding_quarticComponent hσ hzero hsgn hr hb' fun p hp hpq =>
        honly q hq p (Finset.mem_union_right _ hp) hpq) ?_
      (fun x hx => (hh x (hsph x hx)).1.continuousWithinAt) fun x hx => (hh x (hsph x hx)).2
    split_ifs with hqZ
    · rw [hrP ⟨q, hq⟩]
      exact hasWinding_of_winds (hwind ⟨q, hq⟩ hqZ)
    · have hm : MapsTo (fun z : ℂ => c q + r q * z) (closedBall 0 1) (closedBall (c q) (r q)) :=
        fun z hz => by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr]
          exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
      have hnZ : ∀ z ∈ closedBall (0 : ℂ) 1, c.symm (c q + r q * z) ∉ Z := fun z hz hzZ => hqZ
        (honly q hq _ (Finset.mem_union_left _ hzZ) ⟨_, hm hz, rfl⟩ ▸ hzZ)
      exact hasWinding_zero_of_forall_ne_zero
        ((hY c (IsManifold.chart_mem_maximalAtlas q)).comp
          ((c.continuousOn_symm.mono hb').comp (by fun_prop) hm)
          fun z hz => ⟨c.map_target (hb' (hm hz)), hnZ z hz⟩) fun z hz =>
        mul_ne_zero (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _)
          (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source ℂ _)
          (c.map_target (hb' (hm hz)))) (hY0 _ (hnZ z hz))
  -- the angle of the section over the field along the circles
  set ϑ : Fin d ⊕ Fin d → ℝ → ℝ := Sum.elim (fun i θ => 4 * (La i θ).im)
    fun k θ => 4 * (Lb k θ).im + ψ (b k (Circle.exp θ))
  have hϑ : ∀ k, Continuous (ϑ k) := by
    rintro (k | k)
    · exact continuous_const.mul (Complex.continuous_im.comp (hLa k))
    · exact (continuous_const.mul (Complex.continuous_im.comp (hLb k))).add
        (hψ.comp ((hb.continuous k).comp Circle.exp.continuous))
  have hang : ∀ k θ, Complex.exp (ϑ k θ * Complex.I) =
      (fun x => σ x / Y x ^ 4) (Sum.elim a b k (Circle.exp θ)) /
        ‖(fun x => σ x / Y x ^ 4) (Sum.elim a b k (Circle.exp θ))‖ := by
    have key : ∀ (c : Circle → S) (L : ℂ) (x : ℝ) (t : Circle) (ρ : ℝ), 0 < ρ →
        σ (c t) = ρ * velocity c t ^ 4 * Complex.exp (x * Complex.I) →
        Complex.exp L = velocity c t / Y (c t) →
        Complex.exp ((4 * L.im + x : ℝ) * Complex.I) =
          σ (c t) / Y (c t) ^ 4 / ‖σ (c t) / Y (c t) ^ 4‖ := fun c L x t ρ hρ e eL => by
      have hv : σ (c t) / Y (c t) ^ 4 =
          Complex.exp (Real.log ρ + (4 : ℕ) * L + x * Complex.I) := by
        rw [Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, eL, ← Complex.ofReal_exp,
          Real.exp_log hρ, div_pow, e]
        ring
      rw [hv, Complex.exp_div_norm_exp]
      congr 3
      simp
    rintro (k | k) θ
    · obtain ⟨ρ, hρ, e⟩ := hσa k (Circle.exp θ)
      simpa [ϑ] using key (a k) (La k θ) 0 (Circle.exp θ) ρ hρ (by simpa using e) (hea k θ)
    · obtain ⟨ρ, hρ, e⟩ := hσb k (Circle.exp θ)
      exact key (b k) (Lb k θ) _ (Circle.exp θ) ρ hρ e (heb k θ)
  have hoffc : ∀ p, p ∉ ⋃ k, range (Sum.elim a b k) → p ∈ offCurves (range ∘ a) (range ∘ b) := by
    rintro p hp (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exacts [hp (mem_iUnion.2 ⟨Sum.inl k, hk⟩), hp (mem_iUnion.2 ⟨Sum.inr k, hk⟩)]
  have hgoff : ∀ p ∉ ⋃ k, range (Sum.elim a b k), ∀ᶠ z in 𝓝 p, g z = g p := fun p hp => by
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    filter_upwards [(hopen.connectedComponentIn (x := p)).mem_nhds
      (mem_connectedComponentIn (hoffc p hp))] with z hz
    rw [hg _ ⟨p, hoffc p hp, rfl⟩ z hz,
      hg _ ⟨p, hoffc p hp, rfl⟩ p (mem_connectedComponentIn (hoffc p hp))]
  have hdc : ∀ q ∈ P, ∀ k, Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
      (range (Sum.elim a b k)) := by
    refine fun q hq k => Set.disjoint_left.2 fun p hp hk => (hdisc q hq hp).2 ?_
    rcases k with k | k
    exacts [Or.inl (mem_iUnion.2 ⟨k, hk⟩), Or.inr (mem_iUnion.2 ⟨k, hk⟩)]
  have hmain := sum_winding_mul_eq_sum_angle (isArrangement_sum_elim ha hb hab) hgoff
    (s := Sum.elim sa sb) (t := Sum.elim ta tb) (fun k θ hk _ _ => by
      rcases k with k | k
      exacts [hA k θ fun i => hk (Sum.inr i) Sum.inr_ne_inl,
        hB k θ fun i => hk (Sum.inl i) Sum.inl_ne_inr])
    (fun p hp => (hh p hp).1.continuousWithinAt) (fun p hp => (hh p hp).2) hball
    (fun p hp q hq hne => (hOdisj hp hq hne).mono (fun z hz => (hdisc p hp hz).1)
      fun z hz => (hdisc q hq hz).1) hdc hwindh hϑ hang
  have hends : ∀ k, ψ (b k (Circle.exp (tb k))) - ψ (b k (Circle.exp (sb k))) =
      4 * (lineAngle (velocity (a (is k)) (us k)) (velocity (b k) (Circle.exp (sb k))) -
        lineAngle (velocity (a (it k)) (ut k)) (velocity (b k) (Circle.exp (tb k)))) := fun k => by
    rw [hψc _ _ _ _ (hs k), hψc _ _ _ _ (ht k)]
    ring
  have h4 : ((∑ q ∈ Zσ, sgn q * g q : ℤ) : ℝ) =
      4 * (eulerMeasure (range ∘ a) (range ∘ b) g : ℝ) := by
    exact_mod_cast IND.sum_mul_eq_four_mul_eulerMeasure hg hZσ hsum
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul,
    Finset.sum_ite_mem, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ϑ, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat] at hmain
  rw [Finset.inter_eq_right.2 Finset.subset_union_right,
    Finset.inter_eq_right.2 Finset.subset_union_left, h4] at hmain
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hmain ⊢
  have hd := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin d)) = _) fun k _ => hends k
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hd hmain
  linarith

end FloerTheory.TorsionNonvanishing
