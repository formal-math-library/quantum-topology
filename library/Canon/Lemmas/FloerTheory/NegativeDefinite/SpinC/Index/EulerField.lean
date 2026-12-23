/-
The Euler term of a periodic domain from the zeros and turns of a tangent field.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.ChernValue
import Canon.Lemmas.FloerAnalysis.SpinPairing.CurveTurns
import Canon.Lemmas.FloerAnalysis.SpinPairing.EulerField

/-!
# The Euler term from a tangent field

The quartic section divided by the fourth power of a tangent field is a function on the surface:
round the zeros it winds by their signs less four times the indices of the field, and along a
circle it turns four times as often as the velocity against the field, less the turns of the ratio
of the transverse field to the section, as that field does not turn against the velocity.  So the
Euler term of a periodic domain is four times the sum of its values at the zeros of the field
times the indices and of the jumps times the turns.

## Main results

* `FloerTheory.NegativeDefinite.winds_velocity_div_field`: the velocity and a transverse field.
* `FloerTheory.NegativeDefinite.exists_angle_ratio`: the turns along one circle.
* `FloerTheory.NegativeDefinite.eulerValue_eq_sum_of_field`: the Euler term.
-/

noncomputable section

open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk PoleDegree
  FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The velocity of a curve does not turn against a field transverse to it. -/
theorem winds_velocity_div_field {V : S → ℂ} (hV : IsContinuousField V) {e : Circle → S}
    (hec : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => e (Circle.exp θ)) {se : ℝ}
    (hVe : ∀ t, 0 < se * (conj (velocity e t) * V (e t)).im) :
    Winds (fun θ => velocity e (Circle.exp θ) / V (e (Circle.exp θ))) 0 := by
  have hV0 : ∀ t, V (e t) ≠ 0 := fun t h => by simpa [h] using hVe t
  have hq : Continuous fun θ : ℝ => velocity e (Circle.exp θ) / V (e (Circle.exp θ)) :=
    SpinPairing.continuous_velocity_div hec (O := {p | V p ≠ 0})
      (fun φ hφ => (hV φ hφ).mono inter_subset_left) (fun p hp => hp) fun θ => hV0 _
  set w : ℝ → ℂ := fun θ =>
    se * Complex.I * (velocity e (Circle.exp θ) / V (e (Circle.exp θ))) with hw
  have hwre : ∀ θ, 0 < (w θ).re := fun θ => by
    set A := velocity e (Circle.exp θ)
    set B := V (e (Circle.exp θ))
    have hpos : 0 < Complex.normSq B := Complex.normSq_pos.2 (hV0 _)
    have h : (w θ).re = se * (conj A * B).im / Complex.normSq B := by
      simp only [hw, A, B, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.div_re, Complex.div_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [h]
    exact div_pos (hVe _) hpos
  have hse : (se : ℂ) * Complex.I ≠ 0 := by
    have := hVe 1
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 fun h => ?_) Complex.I_ne_zero
    simp [h] at this
  refine ⟨fun θ => Complex.log (w θ) - Complex.log (se * Complex.I), (Continuous.clog
    (continuous_const.mul hq) fun θ => Or.inl (hwre θ)).sub continuous_const, fun θ => ?_, ?_⟩
  · rw [Complex.exp_sub, Complex.exp_log fun h => by simpa [h] using hwre θ,
      Complex.exp_log hse, hw, mul_div_cancel_left₀ _ hse]
  · simp only [hw, Circle.exp_two_pi, Circle.exp_zero]
    simp

/-- **The turns along one circle.**  The angle of the section over the fourth power of the field
comes back after a turn increased by the turns of the velocity, four times, less those of the
transverse field against the section. -/
theorem exists_angle_ratio {V σ Y : S → ℂ} (hV : IsContinuousField V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {e : Circle → S} (hec : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => e (Circle.exp θ))
    (hev : ∀ t, velocity e t ≠ 0) {se : ℝ}
    (hVe : ∀ t, 0 < se * (conj (velocity e t) * V (e t)).im) (hσe : ∀ t, σ (e t) ≠ 0) {T : ℤ}
    (hT : Winds (fun θ => velocity e (Circle.exp θ) / Y (e (Circle.exp θ))) T) :
    ∃ (N : ℤ) (ϑ : ℝ → ℝ), Continuous ϑ ∧ (∀ θ, Complex.exp (ϑ θ * Complex.I) =
        σ (e (Circle.exp θ)) / Y (e (Circle.exp θ)) ^ 4 /
          ‖σ (e (Circle.exp θ)) / Y (e (Circle.exp θ)) ^ 4‖) ∧
      ϑ (2 * π) - ϑ 0 = 2 * π * (4 * T - N : ℤ) ∧
      increment (fun t => V (e (Circle.exp t)) ^ 4 / σ (e (Circle.exp t))) 0 (2 * π) =
        (N : ℂ) * (2 * π * Complex.I) := by
  obtain ⟨ℓ, hℓ, hℓe, hℓn⟩ := hT
  have he : Continuous fun θ : ℝ => e (Circle.exp θ) := hec.continuous
  have hV0 : ∀ t, V (e t) ≠ 0 := fun t h => by simpa [h] using hVe t
  -- the ratio of the transverse field and the section
  have hfc : Continuous fun θ : ℝ => V (e (Circle.exp θ)) ^ 4 / σ (e (Circle.exp θ)) :=
    (continuousOn_fieldRatio hV hσ (C := {p | σ p ≠ 0}) fun p hp => hp).comp_continuous he
      fun θ => hσe _
  have hf0 : ∀ θ : ℝ, V (e (Circle.exp θ)) ^ 4 / σ (e (Circle.exp θ)) ≠ 0 := fun θ =>
    div_ne_zero (pow_ne_zero 4 (hV0 _)) (hσe _)
  obtain ⟨L, hL, hLe⟩ := Complex.exists_continuousOn_log_of_starConvex
    (starConvex_univ (0 : ℝ)) (mem_univ 0) hfc.continuousOn fun θ _ => hf0 θ
  rw [continuousOn_univ] at hL
  obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (L (2 * π) - L 0) = 1 by
    rw [Complex.exp_sub, hLe _ (mem_univ _), hLe _ (mem_univ _), Circle.exp_two_pi,
      Circle.exp_zero]
    exact div_self (by simpa using hf0 0))
  obtain ⟨m, hm, hme, hmn⟩ := winds_velocity_div_field hV hec hVe
  refine ⟨N, fun θ => (4 * ℓ θ - 4 * m θ - L θ).im, ?_, fun θ => ?_, ?_, ?_⟩
  · exact Complex.continuous_im.comp
      (((continuous_const.mul hℓ).sub (continuous_const.mul hm)).sub hL)
  · have hv := hev (Circle.exp θ)
    have hV' := hV0 (Circle.exp θ)
    rw [show σ (e (Circle.exp θ)) / Y (e (Circle.exp θ)) ^ 4 =
        Complex.exp (4 * ℓ θ - 4 * m θ - L θ) by
      rw [Complex.exp_sub, Complex.exp_sub, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num,
        Complex.exp_nat_mul, Complex.exp_nat_mul, hℓe, hme, hLe _ (mem_univ _)]
      field_simp, Complex.exp_div_norm_exp]
  · have e₁ := congrArg Complex.im hℓn
    have e₂ := congrArg Complex.im hN
    have e₃ : m (2 * π) = m 0 := sub_eq_zero.1 (by simpa using hmn)
    simp at e₁ e₂
    simp [e₃]
    linarith
  · rw [increment_eq (L := L) hL.continuousOn fun θ _ => hLe θ (mem_univ θ), hN]

variable [CompactSpace S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S}

open scoped Classical in
/-- **The Euler term from a tangent field.**  For a transverse field and a quartic section the
Euler term of a periodic domain is four times the indices of a tangent field times the values of
the domain at its zeros plus the jumps times the turns of the velocities against that field. -/
theorem eulerValue_eq_sum_of_field (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c) (hbc : Crosses b c)
    {V σ : S → ℂ} (hV : IsContinuousField V) {sa sb sc : Fin d → ℝ} (hPa : PointsTo a sa V)
    (hPb : PointsTo b sb V) (hPc : PointsTo c sc V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hZoff : ∀ q ∈ Z, q ∈ offTriple a b c) {ZY : Finset S}
    (hZY : ∀ q ∈ ZY, q ∈ offTriple a b c) {Y : S → ℂ}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (component Y φ) (φ.source \ ↑ZY))
    (hY0 : ∀ p ∉ ZY, Y p ≠ 0) {ind : S → ℤ}
    (hind : ∀ q ∈ ZY, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component Y (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (ind q))
    {Ta Tb Tc : Fin d → ℤ}
    (hTa : ∀ i, Winds (fun θ => velocity (a i) (Circle.exp θ) / Y (a i (Circle.exp θ))) (Ta i))
    (hTb : ∀ i, Winds (fun θ => velocity (b i) (Circle.exp θ) / Y (b i (Circle.exp θ))) (Tb i))
    (hTc : ∀ i, Winds (fun θ => velocity (c i) (Circle.exp θ) / Y (c i (Circle.exp θ))) (Tc i))
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    eulerValue a b c V σ Z sgn P ja jb jc =
      ((4 * (∑ q ∈ ZY, ind q * P q + ∑ i, ja i * Ta i + ∑ i, jb i * Tb i + ∑ i, jc i * Tc i) :
        ℤ) : ℂ) * (2 * π * Complex.I) := by
  set e : (Fin d ⊕ Fin d) ⊕ Fin d → Circle → S := Sum.elim (Sum.elim a b) c with he
  set K : Set S := ⋃ i, range (e i) with hK
  have hKoff : ∀ p, p ∉ K ↔ p ∈ offTriple a b c := fun p => by
    simp [hK, he, offTriple, Manifold3.circleSet, and_assoc]
  have hopen : IsOpen (offTriple a b c) :=
    ((((isClosed_iUnion_of_finite ha.isClosed_range).union
      (isClosed_iUnion_of_finite hb.isClosed_range)).union
        (isClosed_iUnion_of_finite hc.isClosed_range)).isOpen_compl :)
  have harr : IsArrangement e := by
    have hfin : ∀ {g g' : Fin d → Circle → S}, IsCurveFamily g → IsCurveFamily g' →
        Crosses g g' → ∀ i j, (range (g i) ∩ range (g' j)).Finite := fun {g g'} hg hg' hgg' i j =>
      (finite_curves_inter hg hg' hgg').subset (inter_subset_inter
        (subset_iUnion (fun j => range (g j)) i) (subset_iUnion (fun j => range (g' j)) j))
    have hsame : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → ∀ i j, i ≠ j →
        (range (g i) ∩ range (g j)).Finite := fun hg i j hne =>
      finite_empty.subset (hg.disjoint hne).inter_eq.subset
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ((k | k) | k)
      exacts [ha.injective k, hb.injective k, hc.injective k]
    · rintro ((k | k) | k)
      exacts [ha.contMDiff k, hb.contMDiff k, hc.contMDiff k]
    · rintro ((k | k) | k)
      exacts [ha.velocity_ne_zero k, hb.velocity_ne_zero k, hc.velocity_ne_zero k]
    · rintro ((i | i) | i) ((j | j) | j) hij <;> simp only [he, Sum.elim_inl, Sum.elim_inr]
      exacts [hsame ha i j fun h => hij (by rw [h]), hfin ha hb hab i j, hfin ha hc hac i j,
        inter_comm (range (a j)) _ ▸ hfin ha hb hab j i, hsame hb i j fun h => hij (by rw [h]),
        hfin hb hc hbc i j, inter_comm (range (a j)) _ ▸ hfin ha hc hac j i,
        inter_comm (range (b j)) _ ▸ hfin hb hc hbc j i, hsame hc i j fun h => hij (by rw [h])]
  -- the turns along the circles
  have hσ0 : ∀ {g : Circle → S}, range g ⊆ K → ∀ t, σ (g t) ≠ 0 := fun {g} hg t h =>
    (hKoff _).2 (hZoff _ ((hzero _).1 h)) (hg (mem_range_self t))
  have hturn : ∀ {g : Fin d → Circle → S} {sg : Fin d → ℝ} {T : Fin d → ℤ}, IsCurveFamily g →
      PointsTo g sg V → (∀ i, range (g i) ⊆ K) →
      (∀ i, Winds (fun θ => velocity (g i) (Circle.exp θ) / Y (g i (Circle.exp θ))) (T i)) →
      ∃ N : Fin d → ℤ, ∀ i, (∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ (∀ θ, Complex.exp (ϑ θ * Complex.I) =
          σ (g i (Circle.exp θ)) / Y (g i (Circle.exp θ)) ^ 4 /
            ‖σ (g i (Circle.exp θ)) / Y (g i (Circle.exp θ)) ^ 4‖) ∧
          ϑ (2 * π) - ϑ 0 = 2 * π * (4 * T i - N i : ℤ)) ∧
        increment (fun t => V (g i (Circle.exp t)) ^ 4 / σ (g i (Circle.exp t))) 0 (2 * π) =
          (N i : ℂ) * (2 * π * Complex.I) := by
    intro g sg T hg hPg hgK hT
    choose N ϑ h₁ h₂ h₃ h₄ using fun i => exists_angle_ratio hV hσ (hg.contMDiff i)
      (hg.velocity_ne_zero i) (hPg i) (hσ0 (hgK i)) (hT i)
    exact ⟨N, fun i => ⟨⟨ϑ i, h₁ i, h₂ i, h₃ i⟩, h₄ i⟩⟩
  have hsub : ∀ k, range (e k) ⊆ K := fun k => subset_iUnion (fun k => range (e k)) k
  obtain ⟨Na, hNa⟩ := hturn ha hPa (fun i => hsub (Sum.inl (Sum.inl i))) hTa
  obtain ⟨Nb, hNb⟩ := hturn hb hPb (fun i => hsub (Sum.inl (Sum.inr i))) hTb
  obtain ⟨Nc, hNc⟩ := hturn hc hPc (fun i => hsub (Sum.inr i)) hTc
  -- the discs
  set Q := ZY ∪ Z with hQ
  have hQoff : ∀ q ∈ Q, q ∈ offTriple a b c := fun q hq =>
    (Finset.mem_union.1 hq).elim (hZY q) (hZoff q)
  obtain ⟨O, hO, hOdisj⟩ := Q.finite_toSet.t2_separation
  have hrad : ∀ q : S, ∃ r : ℝ, q ∈ Q → 0 < r ∧
      closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∩
        (chartAt ℂ q).symm ⁻¹' (O q ∩ offTriple a b c) ∧
      (q ∈ ZY → Winds (fun θ => component Y (chartAt ℂ q)
        ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (ind q)) := by
    intro q
    by_cases hq : q ∈ Q
    · obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
        ((chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q))
        (((chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)).preimage_mem_nhds
          ((((hO q).2.inter hopen).mem_nhds
            (by
              rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
              exact ⟨(hO q).1, hQoff q hq⟩)))))
      have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, q ∈ ZY → Winds (fun θ => component Y (chartAt ℂ q)
          ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (ind q) := by
        by_cases hqZ : q ∈ ZY
        · exact (hind q hqZ).mono fun r hr _ => hr
        · exact Eventually.of_forall fun r h => absurd h hqZ
      obtain ⟨r, hr, hw⟩ :=
        (Filter.Eventually.and (p := fun r => r ∈ Ioc 0 ρ) (Ioc_mem_nhdsGT hρ) hev).exists
      exact ⟨r, fun _ => ⟨hr.1, (closedBall_subset_closedBall hr.2).trans hρs, hw⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose r hr using hrad
  have hball : ∀ q ∈ Q, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target :=
    fun q hq => ⟨(hr q hq).1, (hr q hq).2.1.trans inter_subset_left⟩
  have hdisc : ∀ q ∈ Q, (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) ⊆
      O q ∩ offTriple a b c :=
    fun q hq => image_subset_iff.2 ((hr q hq).2.1.trans inter_subset_right)
  have honly : ∀ q ∈ Q, ∀ p ∈ Q,
      p ∈ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) → p = q := by
    intro q hq p hp hpq
    by_contra hne
    exact Set.disjoint_left.1 (hOdisj hp hq hne) (hO p).1 (hdisc q hq hpq).1
  -- the quotient
  set h : S → ℂ := fun p => σ p / Y p ^ 4 with hh_def
  have hh : ContinuousOn h (Q : Set S)ᶜ := fun p hp => by
    refine ContinuousAt.continuousWithinAt ?_
    set ψ := chartAt ℂ p
    have hs : ψ.source ∈ 𝓝 p := ψ.open_source.mem_nhds (mem_chart_source ℂ p)
    have hpZ : p ∉ ZY := fun e => hp (Finset.mem_union_left _ e)
    have hsY : ψ.source \ ↑ZY ∈ 𝓝 p := (ψ.open_source.sdiff ZY.finite_toSet.isClosed).mem_nhds
      ⟨mem_chart_source ℂ p, hpZ⟩
    have hd : ∀ x ∈ ψ.source, deriv (ψ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := fun x hx =>
      ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas x)
        (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ x) hx
    refine ((((hσ ψ (IsManifold.chart_mem_maximalAtlas p)).continuousAt hs).div
      (((hY ψ (IsManifold.chart_mem_maximalAtlas p)).continuousAt hsY).pow 4) ?_)).congr ?_
    · exact pow_ne_zero _ (mul_ne_zero (hd p (mem_chart_source ℂ p)) (hY0 p hpZ))
    · filter_upwards [hs] with x hx
      simp only [h, quarticComponent, component, Pi.div_apply, Pi.pow_apply, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (hd x hx))
  have h0 : ∀ p ∉ Q, h p ≠ 0 := fun p hp => div_ne_zero
    (fun e => hp (Finset.mem_union_right _ ((hzero p).1 e)))
    (pow_ne_zero _ (hY0 p fun e => hp (Finset.mem_union_left _ e)))
  have hwind : ∀ q ∈ Q, HasWinding
      (fun w => h ((chartAt ℂ q).symm (chartAt ℂ q q + r q * w)))
      ((if q ∈ Z then sgn q else 0) - 4 * if q ∈ ZY then ind q else 0) := by
    intro q hq
    set ψ := chartAt ℂ q
    obtain ⟨hr0, hb'⟩ := hball q hq
    have hw := hasWinding_quarticComponent hσ hzero hsgn hr0 hb' fun p hp hpq =>
      honly q hq p (Finset.mem_union_right _ hp) hpq
    have hm : MapsTo (fun w : ℂ => ψ q + r q * w) (closedBall 0 1) (closedBall (ψ q) (r q)) :=
      fun w hw => by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hr0]
        exact mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.1 hw)
    have hoff : ∀ w : ℂ, ‖w‖ = 1 → ψ.symm (ψ q + r q * w) ∉ Q := fun w hw hwQ => by
      have hw1 : w ∈ closedBall (0 : ℂ) 1 := by simp [hw]
      have := congrArg ψ (honly q hq _ hwQ ⟨_, hm hw1, rfl⟩)
      rw [ψ.right_inv (hb' (hm hw1)), add_eq_left, mul_eq_zero,
        or_iff_right (Complex.ofReal_ne_zero.2 hr0.ne')] at this
      simp [this] at hw
    have hwY : HasWinding (fun w => component Y ψ (ψ.symm (ψ q + r q * w)))
        (if q ∈ ZY then ind q else 0) := by
      split_ifs with hqZ
      · exact hasWinding_of_winds ((hr q hq).2.2 hqZ)
      · have hnZ : ∀ w ∈ closedBall (0 : ℂ) 1, ψ.symm (ψ q + r q * w) ∉ ZY := fun w hw hwZ => hqZ
          (honly q hq _ (Finset.mem_union_left _ hwZ) ⟨_, hm hw, rfl⟩ ▸ hwZ)
        refine hasWinding_zero_of_forall_ne_zero
          ((hY ψ (IsManifold.chart_mem_maximalAtlas q)).comp
            ((ψ.continuousOn_symm.mono hb').comp (by fun_prop) hm)
            fun w hw => ⟨ψ.map_target (hb' (hm hw)), hnZ w hw⟩) fun w hw => ?_
        exact mul_ne_zero (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _)
          (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source ℂ _)
          (ψ.map_target (hb' (hm hw)))) (hY0 _ (hnZ w hw))
    obtain ⟨n, hn⟩ := exists_hasWinding (g := fun w => h (ψ.symm (ψ q + r q * w)))
      (hh.comp ((ψ.continuousOn_symm.mono hb').comp (by fun_prop)
        fun w hw => hm (sphere_subset_closedBall hw))
        fun w hw => hoff w (mem_sphere_zero_iff_norm.1 hw))
      fun w hw => h0 _ (hoff w hw)
    have hu := ((((hwY.mul hwY).mul (hwY.mul hwY)).mul hn).congr fun w hw => ?_).unique hw
    · convert hn using 1
      linarith
    · have key : ∀ D y s : ℂ, y ≠ 0 →
          D * y * (D * y) * (D * y * (D * y)) * (s / y ^ 4) = D ^ 4 * s :=
        fun D y s hy => by field_simp
      exact key _ _ _ (hY0 _ fun e => hoff w hw (Finset.mem_union_left _ e))
  -- the domain
  have hgoff : ∀ p ∉ K, ∀ᶠ w in 𝓝 p, P w = P p := fun p hp => by
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    filter_upwards [(hopen.connectedComponentIn (x := p)).mem_nhds
      (mem_connectedComponentIn ((hKoff p).1 hp))] with w hw
    exact hP.1 p ((hKoff p).1 hp) w hw
  have hjump : ∀ k θ, (∀ k', k' ≠ k → e k (Circle.exp θ) ∉ range (e k')) →
      HasJump P (e k) θ (Sum.elim (Sum.elim ja jb) jc k) := by
    rintro ((k | k) | k) θ hk
    · refine Translates.hasJump_of_hasCircleJump (hP.2.2.1 k) ?_
      rintro ((h' | h') | h')
      · exact (mem_iUnion.1 h').elim fun j => hk (Sum.inl (Sum.inr j)) (by simp)
      · exact (mem_iUnion.1 h').elim fun j => hk (Sum.inr j) (by simp)
      · obtain ⟨j, hj, h''⟩ := mem_iUnion₂.1 h'
        exact hk (Sum.inl (Sum.inl j)) (by simpa using hj) h''
    · refine Translates.hasJump_of_hasCircleJump (hP.2.2.2.1 k) ?_
      rintro ((h' | h') | h')
      · exact (mem_iUnion.1 h').elim fun j => hk (Sum.inl (Sum.inl j)) (by simp)
      · exact (mem_iUnion.1 h').elim fun j => hk (Sum.inr j) (by simp)
      · obtain ⟨j, hj, h''⟩ := mem_iUnion₂.1 h'
        exact hk (Sum.inl (Sum.inr j)) (by simpa using hj) h''
    · refine Translates.hasJump_of_hasCircleJump (hP.2.2.2.2 k) ?_
      rintro ((h' | h') | h')
      · exact (mem_iUnion.1 h').elim fun j => hk (Sum.inl (Sum.inl j)) (by simp)
      · exact (mem_iUnion.1 h').elim fun j => hk (Sum.inl (Sum.inr j)) (by simp)
      · obtain ⟨j, hj, h''⟩ := mem_iUnion₂.1 h'
        exact hk (Sum.inr j) (by simpa using hj) h''
  have hN : ∀ k, ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ (∀ θ, Complex.exp (ϑ θ * Complex.I) =
      h (e k (Circle.exp θ)) / ‖h (e k (Circle.exp θ))‖) ∧
      ϑ (2 * π) - ϑ 0 = 2 * π * (4 * Sum.elim (Sum.elim Ta Tb) Tc k -
        Sum.elim (Sum.elim Na Nb) Nc k : ℤ) := by
    rintro ((k | k) | k)
    exacts [(hNa k).1, (hNb k).1, (hNc k).1]
  have hdc : ∀ q ∈ Q, ∀ k, Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
      (range (e k)) := fun q hq k => Set.disjoint_left.2 fun p hp hk =>
    (hKoff p).2 (hdisc q hq hp).2 (hsub k hk)
  have hmain := sum_winding_mul_eq_sum_turn harr hgoff hjump hh h0 hball
    (fun p hp q hq hne => (hOdisj hp hq hne).mono (fun w hw => (hdisc p hp hw).1)
      fun w hw => (hdisc q hq hw).1) hdc hwind hN
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul,
    zero_mul, Finset.sum_ite_mem, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_left_comm (b := (4 : ℤ))] at hmain
  rw [Finset.inter_eq_right.2 Finset.subset_union_right,
    Finset.inter_eq_right.2 Finset.subset_union_left] at hmain
  have hint : ∑ q ∈ Z, sgn q * P q + (∑ i, ja i * Na i + ∑ i, jb i * Nb i + ∑ i, jc i * Nc i) =
      4 * (∑ q ∈ ZY, ind q * P q + ∑ i, ja i * Ta i + ∑ i, jb i * Tb i + ∑ i, jc i * Tc i) := by
    linarith
  have hint' := congrArg (fun n : ℤ => (n : ℂ) * (2 * π * Complex.I)) hint
  simp only [eulerValue, turnSum, fun i => (hNa i).2, fun i => (hNb i).2, fun i => (hNc i).2,
    ← mul_assoc, ← Finset.sum_mul] at hint' ⊢
  push_cast at hint' ⊢
  linear_combination hint'

end FloerTheory.NegativeDefinite

end
