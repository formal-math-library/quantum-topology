/-
The Euler term of a periodic domain does not depend on the quartic section.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.ChernValue
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.TripleArrangement
import Canon.Lemmas.FloerAnalysis.CLS.SectionDegree
import Canon.Lemmas.Topology.DiscBoundary

/-!
# The Euler term and the quartic section

The quotient of two quartic sections is a function on the surface that winds round the zeros of
the one by their signs and round those of the other by minus their signs.  Its windings, weighted
by a periodic domain, are its turns along the circles, weighted by the boundary of the domain.  So
the Euler term of the domain is the same for both sections.

## Main results

* `FurtherNotions.TriangleChern.exists_turn`: the turns of a function along a circle.
* `FurtherNotions.TriangleChern.eulerValue_eq`: the Euler term does not depend on the section.
-/

noncomputable section

open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
  FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherNotions.TriangleChern

/-- **The turns of a periodic function without zeros**, read from an angle and from the
increment of its logarithm. -/
theorem exists_turn {f : ℝ → ℂ} (hf : Continuous f) (h0 : ∀ θ, f θ ≠ 0) (hper : f (2 * π) = f 0) :
    ∃ N : ℤ, (∃ ϑ : ℝ → ℝ, Continuous ϑ ∧
        (∀ θ, Complex.exp (ϑ θ * Complex.I) = f θ / ‖f θ‖) ∧ ϑ (2 * π) - ϑ 0 = 2 * π * N) ∧
      increment f 0 (2 * π) = (N : ℂ) * (2 * π * Complex.I) := by
  obtain ⟨L, hL, hLe⟩ := Complex.exists_continuousOn_log_of_starConvex
    (starConvex_univ (0 : ℝ)) (mem_univ 0) hf.continuousOn fun θ _ => h0 θ
  rw [continuousOn_univ] at hL
  obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (L (2 * π) - L 0) = 1 by
    rw [Complex.exp_sub, hLe _ (mem_univ _), hLe _ (mem_univ _), hper]
    exact div_self (h0 0))
  refine ⟨N, ⟨fun θ => (L θ).im, Complex.continuous_im.comp hL, fun θ => ?_, ?_⟩, ?_⟩
  · rw [← hLe θ (mem_univ θ), Complex.exp_div_norm_exp]
  · have := congrArg Complex.im hN
    simp at this
    linarith
  · rw [increment_eq (L := L) hL.continuousOn fun θ _ => hLe θ (mem_univ θ), hN]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S}

open scoped Classical in
/-- **The Euler term does not depend on the quartic section.** -/
theorem eulerValue_eq (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hac : Crosses a c) (hbc : Crosses b c) {V : S → ℂ}
    (hV : IsContinuousField V) {sa sb sc : Fin d → ℝ} (hPa : PointsTo a sa V)
    (hPb : PointsTo b sb V) (hPc : PointsTo c sc V) {σ σ' : S → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hσ' : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ' φ) φ.source)
    {Z Z' : Finset S} {sgn sgn' : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hzero' : ∀ p, σ' p = 0 ↔ p ∈ Z')
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hsgn' : ∀ q ∈ Z', (sgn' q = 1 ∨ sgn' q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => quarticComponent σ' (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
        (chartAt ℂ q q) ∧ 0 < sgn' q * L.det)
    (hZoff : ∀ q ∈ Z, q ∈ offTriple a b c) (hZoff' : ∀ q ∈ Z', q ∈ offTriple a b c) {P : S → ℤ}
    {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    eulerValue a b c V σ Z sgn P ja jb jc = eulerValue a b c V σ' Z' sgn' P ja jb jc := by
  set e : (Fin d ⊕ Fin d) ⊕ Fin d → Circle → S := Sum.elim (Sum.elim a b) c with he
  have hoff : ∀ k t, e k t ∉ offTriple a b c := fun k t h =>
    notMem_iUnion_triple_iff.2 h (mem_iUnion.2 ⟨k, mem_range_self t⟩)
  have hopen : IsOpen (offTriple a b c) :=
    ((((isClosed_iUnion_of_finite ha.isClosed_range).union
      (isClosed_iUnion_of_finite hb.isClosed_range)).union
        (isClosed_iUnion_of_finite hc.isClosed_range)).isOpen_compl :)
  have harr := isArrangement_triple ha hb hc hab hac hbc
  -- discs round the zeros
  set Q := Z ∪ Z' with hQ
  have hQoff : ∀ q ∈ Q, q ∈ offTriple a b c := fun q hq =>
    (Finset.mem_union.1 hq).elim (hZoff q) (hZoff' q)
  obtain ⟨O, hO, hOdisj⟩ := Q.finite_toSet.t2_separation
  have hrad : ∀ q : S, ∃ r : ℝ, q ∈ Q → 0 < r ∧
      closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∩
        (chartAt ℂ q).symm ⁻¹' (O q ∩ offTriple a b c) := by
    intro q
    by_cases hq : q ∈ Q
    · obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
        ((chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q))
        (((chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)).preimage_mem_nhds
          (((hO q).2.inter hopen).mem_nhds (by
            rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
            exact ⟨(hO q).1, hQoff q hq⟩))))
      exact ⟨ρ, fun _ => ⟨hρ, hρs⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose r hr using hrad
  have hball : ∀ q ∈ Q, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target :=
    fun q hq => ⟨(hr q hq).1, (hr q hq).2.trans inter_subset_left⟩
  have hdisc : ∀ q ∈ Q, (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) ⊆
      O q ∩ offTriple a b c :=
    fun q hq => image_subset_iff.2 ((hr q hq).2.trans inter_subset_right)
  have honly : ∀ q ∈ Q, ∀ p ∈ Q,
      p ∈ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) → p = q := by
    intro q hq p hp hpq
    by_contra hne
    exact Set.disjoint_left.1 (hOdisj hp hq hne) (hO p).1 (hdisc q hq hpq).1
  -- the quotient
  set h : S → ℂ := fun p => σ p / σ' p with hh_def
  have hd : ∀ {ψ : OpenPartialHomeomorph S ℂ}, ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S →
      ∀ x ∈ ψ.source, deriv (ψ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := fun {ψ} hψ x hx =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas x) hψ (mem_chart_source ℂ x) hx
  have hh : ContinuousOn h (Q : Set S)ᶜ := fun p hp => by
    refine ContinuousAt.continuousWithinAt ?_
    set ψ := chartAt ℂ p
    have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
    have hs : ψ.source ∈ 𝓝 p := ψ.open_source.mem_nhds (mem_chart_source ℂ p)
    have hp0 : σ' p ≠ 0 := fun h' => hp (Finset.mem_union_right _ ((hzero' p).1 h'))
    refine (((hσ ψ hψ).continuousAt hs).div ((hσ' ψ hψ).continuousAt hs)
      (mul_ne_zero (pow_ne_zero _ (hd hψ p (mem_chart_source ℂ p))) hp0)).congr ?_
    filter_upwards [hs] with x hx
    simp only [h, quarticComponent, Pi.div_apply]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (hd hψ x hx))
  have h0 : ∀ p ∉ Q, h p ≠ 0 := fun p hp => div_ne_zero
    (fun e => hp (Finset.mem_union_left _ ((hzero p).1 e)))
    fun e => hp (Finset.mem_union_right _ ((hzero' p).1 e))
  have hwind : ∀ q ∈ Q, HasWinding
      (fun w => h ((chartAt ℂ q).symm (chartAt ℂ q q + r q * w)))
      ((if q ∈ Z then sgn q else 0) - if q ∈ Z' then sgn' q else 0) := by
    intro q hq
    set ψ := chartAt ℂ q
    have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
    obtain ⟨hr0, hb'⟩ := hball q hq
    have hw := hasWinding_quarticComponent hσ hzero hsgn hr0 hb' fun p hp hpq =>
      honly q hq p (Finset.mem_union_left _ hp) hpq
    have hw' := hasWinding_quarticComponent hσ' hzero' hsgn' hr0 hb' fun p hp hpq =>
      honly q hq p (Finset.mem_union_right _ hp) hpq
    have hm : MapsTo (fun w : ℂ => ψ q + r q * w) (closedBall 0 1) (closedBall (ψ q) (r q)) :=
      fun w hw => by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hr0]
        exact mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.1 hw)
    have hoffQ : ∀ w : ℂ, ‖w‖ = 1 → ψ.symm (ψ q + r q * w) ∉ Q := fun w hw hwQ => by
      have hw1 : w ∈ closedBall (0 : ℂ) 1 := by simp [hw]
      have := congrArg ψ (honly q hq _ hwQ ⟨_, hm hw1, rfl⟩)
      rw [ψ.right_inv (hb' (hm hw1)), add_eq_left, mul_eq_zero,
        or_iff_right (Complex.ofReal_ne_zero.2 hr0.ne')] at this
      simp [this] at hw
    obtain ⟨n, hn⟩ := exists_hasWinding (g := fun w => h (ψ.symm (ψ q + r q * w)))
      (hh.comp ((ψ.continuousOn_symm.mono hb').comp (by fun_prop)
        fun w hw => hm (sphere_subset_closedBall hw))
        fun w hw => hoffQ w (mem_sphere_zero_iff_norm.1 hw))
      fun w hw => h0 _ (hoffQ w hw)
    have hu := ((hw'.mul hn).congr fun w hw => ?_).unique hw
    · convert hn using 1
      linarith
    · have hp0 : σ' (ψ.symm (ψ q + r q * w)) ≠ 0 := fun e =>
        hoffQ w hw (Finset.mem_union_right _ ((hzero' _).1 e))
      simp only [h, quarticComponent]
      rw [mul_assoc, mul_div_cancel₀ _ hp0]
  -- the turns along the circles
  have hturn : ∀ k, ∃ N : ℤ, (∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ (∀ θ, Complex.exp (ϑ θ * Complex.I) =
        h (e k (Circle.exp θ)) / ‖h (e k (Circle.exp θ))‖) ∧ ϑ (2 * π) - ϑ 0 = 2 * π * N) ∧
      increment (fun θ => h (e k (Circle.exp θ))) 0 (2 * π) = (N : ℂ) * (2 * π * Complex.I) :=
    fun k => exists_turn (hh.comp_continuous ((harr.contMDiff k).continuous) fun θ hθ =>
      hoff k _ (hQoff _ hθ)) (fun θ => h0 _ fun hθ => hoff k _ (hQoff _ hθ)) (by simp)
  choose N hN hNi using hturn
  have hinc : ∀ k, (∀ t, V (e k t) ≠ 0) →
      increment (fun θ => V (e k (Circle.exp θ)) ^ 4 / σ' (e k (Circle.exp θ))) 0 (2 * π) =
        increment (fun θ => V (e k (Circle.exp θ)) ^ 4 / σ (e k (Circle.exp θ))) 0 (2 * π) +
          (N k : ℂ) * (2 * π * Complex.I) := by
    intro k hVk
    have hσ0 : ∀ t, σ (e k t) ≠ 0 := fun t h' => hoff k t (hZoff _ ((hzero _).1 h'))
    have hcirc : Continuous fun θ : ℝ => e k (Circle.exp θ) := (harr.contMDiff k).continuous
    rw [← hNi k, ← increment_mul
      (f := fun θ : ℝ => V (e k (Circle.exp θ)) ^ 4 / σ (e k (Circle.exp θ)))
      (g := fun θ : ℝ => h (e k (Circle.exp θ)))
      ((continuousOn_fieldRatio hV hσ (C := {p | σ p ≠ 0}) fun p hp => hp).comp_continuous hcirc
        fun θ => hσ0 _).continuousOn
      (fun θ _ => div_ne_zero (pow_ne_zero 4 (hVk _)) (hσ0 _))
      (hh.comp_continuous hcirc fun θ hθ => hoff k _ (hQoff _ hθ)).continuousOn
      fun θ _ => h0 _ fun hθ => hoff k _ (hQoff _ hθ)]
    exact increment_congr fun θ _ => (div_mul_div_cancel₀ (hσ0 _)).symm
  have hmain := sum_winding_mul_eq_sum_turn harr
    (fun p hp => eventually_eq_triple ha hb hc hP hp) (fun k θ hk => hasJump_triple hP k θ hk) hh h0
    hball (fun p hp q hq hne => (hOdisj hp hq hne).mono (fun w hw => (hdisc p hp hw).1)
      fun w hw => (hdisc q hq hw).1)
    (fun q hq k => Set.disjoint_left.2 fun p hp ⟨t, ht⟩ =>
      hoff k t ((show e k t = p from ht) ▸ (hdisc q hq hp).2))
    hwind hN
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_mem,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hmain
  rw [Finset.inter_eq_right.2 Finset.subset_union_left,
    Finset.inter_eq_right.2 Finset.subset_union_right] at hmain
  have hmain' := congrArg (fun n : ℤ => (n : ℂ) * (2 * π * Complex.I)) hmain
  have hta := fun k => hinc (Sum.inl (Sum.inl k)) fun t => hPa.ne_zero k t
  have htb := fun k => hinc (Sum.inl (Sum.inr k)) fun t => hPb.ne_zero k t
  have htc := fun k => hinc (Sum.inr k) fun t => hPc.ne_zero k t
  simp only [he, Sum.elim_inl, Sum.elim_inr] at hta htb htc
  simp only [eulerValue, turnSum, hta, htb, htc, mul_add, Finset.sum_add_distrib, ← mul_assoc,
    ← Finset.sum_mul] at hmain' ⊢
  push_cast at hmain' ⊢
  linear_combination hmain'

end FurtherNotions.TriangleChern

end
