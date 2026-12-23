/-
Labels of the ends of curves: they exist and are determined up to turns.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Cylinder
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.EmbeddedContact.ReebFlow
import Canon.Lemmas.FloerApplications.Taubes.GivenSign
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends
import Canon.Lemmas.Manifold3.ReebFlow

/-!
# Labels of ends

Every puncture of a curve is an end at a cover of an orbit.  Orientation data give the orbit a
starting point, and a turn of the angle at the puncture matches it.  So curves have labels, and
their ends can be listed in the order of their orbits.  In other coordinates of the curve the sign,
the orbit and the cover of an end are the same, and the coordinates of the end differ in the limit
by a constant, whose imaginary part is the difference of the turns up to a part of a full turn.

## Main results

* `FarFloer.Taubes.exists_isOrderedLabelling`: labels and lists of the ends exist.
* `FarFloer.Taubes.EndLabels.IsLabelling.exists_tendsto`: labels of a reparametrised curve.
-/

open Complex EmbeddedContact Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*}

/-- The coordinate of the end determines the point up to multiples of `i`. -/
theorem endMap_congr (v : Parametrisation M) (p : v.Domain) (s : ℤˣ) {ζ ζ' : ℂ}
    (h : exp (2 * Real.pi * ζ) = exp (2 * Real.pi * ζ')) : endMap v p s ζ = endMap v p s ζ' := by
  have h1 (ζ : ℂ) : exp (-(2 * Real.pi * (s : ℤ) * ζ)) = exp (2 * Real.pi * ζ) ^ (-(s : ℤ)) := by
    rw [← exp_int_mul]
    congr 1
    push_cast
    ring
  rw [endMap_eq, endMap_eq, h1, h1, h]

/-- The coordinates of an end in two parametrisations of a curve differ in the limit by a
constant. -/
theorem exists_tendsto_exp_endCoordinate {v v' : Parametrisation M} {f : v.Domain ≃ₜ v'.Domain}
    (h : IsReparametrisation v v' f) (q : v.Domain) (σ : ℤˣ) :
    ∃ A : ℂ, Tendsto (fun z => exp (2 * Real.pi * (endCoordinate v' (f q) σ (f z) -
      endCoordinate v q σ z))) (𝓝[≠] q) (𝓝 (exp (2 * Real.pi * A))) := by
  obtain ⟨a, ha, -, h1⟩ := exists_hasMFDerivAt_symm h.contMDiff h.contMDiff_symm (f q)
  rw [f.symm_apply_apply] at h1
  let G (ζ : ℂ) : ℂ := chartAt ℂ (f q) (f ((chartAt ℂ q).symm ζ))
  have hG : HasDerivAt G a⁻¹ (chartAt ℂ q q) := by
    have h2 : HasFDerivAt G (a⁻¹ • ContinuousLinearMap.id ℂ ℂ) (chartAt ℂ q q) :=
      h1.2.hasFDerivAt (by simp)
    simpa using h2.hasDerivAt
  have hs : ∀ᶠ z in 𝓝[≠] q, z ∈ (chartAt ℂ q).source :=
    nhdsWithin_le_nhds ((chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q))
  have hc : Tendsto (chartAt ℂ q) (𝓝[≠] q) (𝓝[≠] (chartAt ℂ q q)) :=
    tendsto_nhdsWithin_iff.2 ⟨((chartAt ℂ q).continuousAt (mem_chart_source ℂ q)).tendsto.mono_left
      nhdsWithin_le_nhds, by
        filter_upwards [hs, self_mem_nhdsWithin] with z hz hzq
        exact fun e => hzq ((chartAt ℂ q).injOn hz (mem_chart_source ℂ q) e)⟩
  have h2 := hG.tendsto_slope.comp hc
  have h3 : ∀ᶠ z in 𝓝[≠] q, exp (2 * Real.pi * (endCoordinate v' (f q) σ (f z) -
      endCoordinate v q σ z)) = (slope G (chartAt ℂ q q) (chartAt ℂ q z)) ^ (-(σ : ℤ)) := by
    filter_upwards [hs, h2.eventually_ne (inv_ne_zero ha)] with z hz hne
    have h4 : slope G (chartAt ℂ q q) (chartAt ℂ q z) =
        (chartAt ℂ (f q) (f z) - chartAt ℂ (f q) (f q)) / (chartAt ℂ q z - chartAt ℂ q q) := by
      rw [slope_def_field]
      simp only [G, (chartAt ℂ q).left_inv hz, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
    rw [Function.comp_apply, h4, div_ne_zero_iff] at hne
    rw [h4, ← exp_log hne.1, ← exp_log hne.2, ← exp_sub, ← exp_int_mul]
    congr 1
    rw [endCoordinate, endCoordinate]
    field_simp
    push_cast
    ring
  refine ⟨log (a⁻¹ ^ (-(σ : ℤ))) / (2 * Real.pi), ?_⟩
  rw [mul_div_cancel₀ _ (by simp), exp_log (zpow_ne_zero _ (inv_ne_zero ha))]
  exact (h2.zpow₀ _ (.inl (inv_ne_zero ha))).congr' (h3.mono fun z hz => hz.symm)

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type*} {u u' : ι → Parametrisation M}

/-- A turn of the angle at an end matches it with the orbit as the data parametrise it. -/
theorem OrientationData.exists_turn [T2Space M] (hα : IsContactForm o α) (d : OrientationData α J)
    {v : Parametrisation M} {p : v.Domain} {σ : ℤˣ} {C : Set M} {m : ℕ} (h : v.IsEnd α p σ C m) :
    ∃ τ : ℝ, ∀ φ, IsReebFlow α φ → ∀ x ∈ d.start C, ∀ W ∈ 𝓝ˢ (diagonal M),
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        ((v.map (v.endPoint p σ (r, t))).2, φ (m * d.period C * (t + τ)) x) ∈ W := by
  obtain ⟨hm, γ, T, c, hγ, hC, -, hW⟩ := h
  obtain ⟨γ', hγ', hC', hx'⟩ := d.isReebOrbit C ⟨γ, T, hγ, hC⟩
  obtain ⟨hT, a, ha⟩ := exists_shift hα hγ' hγ (hC.trans hC'.symm)
  have hmT : (m : ℝ) * d.period C ≠ 0 := (mul_pos (by exact_mod_cast hm) hγ'.1).ne'
  refine ⟨(c + a) / (m * d.period C), fun φ hφ x hx W hW' => (hW W hW').mono fun r hr t => ?_⟩
  obtain rfl : γ' 0 = x := Option.some.inj (hx'.symm.trans hx)
  have h1 : γ (c + m * T * t) = γ' (m * d.period C * (t + (c + a) / (m * d.period C)) + 0) := by
    rw [ha, hT, mul_add, mul_div_cancel₀ _ hmT]
    ring_nf
  rw [flow_trajectory hα hφ hγ'.2.1, ← h1]
  exact hr t

/-- The ends of one sign can be listed in the order of their orbits. -/
theorem EndLabels.exists_isListing [Finite ι] (d : OrientationData α J) (lab : EndLabels u)
    (σ : ℤˣ) : ∃ L, lab.IsListing d σ L := by
  classical
  let r (e e' : Σ k, (u k).Domain) : Prop :=
    Precedes d.order (lab.orbit e.1 e.2) (lab.orbit e'.1 e'.2)
  have : Std.Total r := ⟨fun e e' => d.order.le_total _ _⟩
  have : IsTrans _ r := ⟨fun e e' e'' => d.order.le_trans _ _ _⟩
  have hf : {e : Σ k, (u k).Domain | e.2 ∈ (u e.1).punctures ∧ lab.sign e.1 e.2 = σ}.Finite := by
    have := Fintype.ofFinite ι
    exact (Finset.univ.sigma fun k => (u k).punctures).finite_toSet.subset fun e he => by
      simpa using he.1
  have hp := hf.toFinset.toList.perm_insertionSort r
  exact ⟨hf.toFinset.toList.insertionSort r, hp.nodup_iff.2 (Finset.nodup_toList _),
    fun e => by simp, List.pairwise_insertionSort r _⟩

/-- **Labels and lists of the ends exist.** -/
theorem exists_isOrderedLabelling [T2Space M] [Finite ι] (hα : IsContactForm o α)
    (d : OrientationData α J) (hu : ∀ k, (u k).IsCurve α J) :
    ∃ (lab : EndLabels u) (neg pos : List (Σ k, (u k).Domain)),
      lab.IsOrderedLabelling d neg pos := by
  have key (k) (p) (hp : p ∈ (u k).punctures) : ∃ l : ℤˣ × Set M × ℕ × ℝ,
      (u k).IsEnd α p l.1 l.2.1 l.2.2.1 ∧ ∀ φ, IsReebFlow α φ → ∀ x ∈ d.start l.2.1,
        ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
          (((u k).map ((u k).endPoint p l.1 (r, t))).2,
            φ (l.2.2.1 * d.period l.2.1 * (t + l.2.2.2)) x) ∈ W := by
    obtain ⟨σ, C, m, h⟩ := (hu k).2.2.2.2.2.2.1 p hp
    obtain ⟨τ, hτ⟩ := d.exists_turn hα h
    exact ⟨(σ, C, m, τ), h, hτ⟩
  choose! lab hlab using key
  obtain ⟨neg, hneg⟩ := EndLabels.exists_isListing d lab (-1)
  obtain ⟨pos, hpos⟩ := EndLabels.exists_isListing d lab 1
  exact ⟨lab, neg, pos, hlab, hneg, hpos⟩

/-- The turns of an end in two parametrisations of a curve. -/
theorem exists_im_eq [T2Space M] {v v' : Parametrisation M} {f : v.Domain ≃ₜ v'.Domain}
    (h : IsReparametrisation v v' f) {q : v.Domain} {γ : ℝ → M} {P : ℝ} (hγ : IsReebOrbit α γ P)
    {m : ℕ} (hm : 0 < m) {τ τ' : ℝ} {σ : ℤˣ}
    (h1 : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ((v.map (v.endPoint q σ (r, t))).2, γ (m * P * (t + τ))) ∈ W)
    (h2 : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ((v'.map (v'.endPoint (f q) σ (r, t))).2, γ (m * P * (t + τ'))) ∈ W) {A : ℂ}
    (hA : Tendsto (fun z => exp (2 * Real.pi * (endCoordinate v' (f q) σ (f z) -
      endCoordinate v q σ z))) (𝓝[≠] q) (𝓝 (exp (2 * Real.pi * A)))) :
    ∃ j : ℤ, A.im = τ - τ' + j / m := by
  have : T1Space v.Domain := ChartedSpace.t1Space ℂ _
  have : T1Space v'.Domain := ChartedSpace.t1Space ℂ _
  let D (z : v.Domain) : ℂ := log (exp (2 * Real.pi * (endCoordinate v' (f q) σ (f z) -
      endCoordinate v q σ z)) / exp (2 * Real.pi * A))
  have hD : Tendsto D (𝓝[≠] q) (𝓝 0) := by
    have h3 := (hA.div_const (exp (2 * Real.pi * A))).clog (by simp)
    rwa [div_self (exp_ne_zero _), log_one] at h3
  let Z (z : v.Domain) : ℂ := endCoordinate v q σ z + A + D z / (2 * Real.pi)
  have hZ (z : v.Domain) :
      exp (2 * Real.pi * Z z) = exp (2 * Real.pi * endCoordinate v' (f q) σ (f z)) := by
    have h3 : 2 * Real.pi * Z z = 2 * Real.pi * endCoordinate v q σ z + 2 * Real.pi * A + D z := by
      simp only [Z]
      field_simp
    rw [h3, exp_add, exp_add, exp_log (div_ne_zero (exp_ne_zero _) (exp_ne_zero _)), mul_assoc,
      mul_div_cancel₀ _ (exp_ne_zero _), ← exp_add]
    ring_nf
  have hf : Tendsto f (𝓝[≠] q) (𝓝[≠] (f q)) := tendsto_nhdsWithin_iff.2
    ⟨f.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun e => hz (f.injective e)⟩
  have hfz : ∀ᶠ z in 𝓝[≠] q, endMap v' (f q) σ (Z z) = f z := by
    filter_upwards [hf.eventually self_mem_nhdsWithin, hf.eventually (nhdsWithin_le_nhds
      ((chartAt ℂ (f q)).open_source.mem_nhds (mem_chart_source ℂ (f q))))] with z h3 h4
    rw [endMap_congr v' (f q) σ (hZ z), endMap_endCoordinate σ h4 h3]
  have hR : Tendsto (fun z => Real.exp (-(2 * Real.pi * (σ : ℤ) * (Z z).re))) (𝓝[≠] q)
      (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot.comp ?_, .of_forall fun z =>
      Real.exp_pos _⟩
    have h3 := ((tendsto_re_endCoordinate (f q) σ).comp hf).const_mul_atTop_of_neg
      (show -(2 * Real.pi) < 0 by simp [Real.pi_pos])
    refine h3.congr fun z => ?_
    have h4 := congrArg norm (hZ z)
    rw [norm_exp, norm_exp, Real.exp_eq_exp, show (2 * Real.pi : ℂ) = (2 * Real.pi : ℝ) by simp,
      re_ofReal_mul, re_ofReal_mul] at h4
    simp only [Function.comp_apply]
    linear_combination (σ : ℤ) * h4
  have he (r : ℝ) : v.endPoint q σ (r, 0) = (chartAt ℂ q).symm (chartAt ℂ q q + r) := by
    simp [Parametrisation.endPoint]
  have hr : Tendsto (fun r : ℝ => chartAt ℂ q q + r) (𝓝[>] 0) (𝓝 (chartAt ℂ q q)) := by
    have h3 : Continuous fun r : ℝ => chartAt ℂ q q + r := by fun_prop
    have h4 := h3.tendsto 0
    rw [ofReal_zero, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, chartAt ℂ q q + r ∈ (chartAt ℂ q).target :=
    hr.eventually ((chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q))
  have hz : Tendsto (fun r : ℝ => v.endPoint q σ (r, 0)) (𝓝[>] 0) (𝓝[≠] q) := by
    simp only [he]
    refine tendsto_nhdsWithin_iff.2
      ⟨((chartAt ℂ q).tendsto_symm (mem_chart_source ℂ q)).comp hr, ?_⟩
    filter_upwards [ht, self_mem_nhdsWithin] with r h3 (h4 : 0 < r) h5
    have h6 := congrArg (chartAt ℂ q) h5
    rw [(chartAt ℂ q).right_inv h3, add_eq_left, ofReal_eq_zero] at h6
    exact h4.ne' h6
  have him : ∀ᶠ r in 𝓝[>] (0 : ℝ), (endCoordinate v q σ (v.endPoint q σ (r, 0))).im = 0 := by
    filter_upwards [ht, self_mem_nhdsWithin] with r h3 (h4 : 0 < r)
    rw [he, endCoordinate, (chartAt ℂ q).right_inv h3, add_sub_cancel_left, ← ofReal_log h4.le]
    exact_mod_cast ofReal_im (-((σ : ℤ) / (2 * Real.pi)) * Real.log r)
  have hi : ∀ᶠ z in 𝓝[≠] q, z ∈ v.interior := by
    have h1 : ((v.punctures : Set v.Domain) \ {q})ᶜ ∈ 𝓝 q :=
      (v.punctures.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hzp
    exact fun h => hz ⟨h, hzp⟩
  have key : γ (m * P * τ) = γ (m * P * (A.im + τ')) := by
    refine Parametrisation.eq_of_eventually_mem (l := 𝓝[>] (0 : ℝ))
      (f := fun r => (v.map (v.endPoint q σ (r, 0))).2) (fun W hW => ?_) fun W hW => ?_
    · filter_upwards [h1 W hW] with r hr
      simpa using hr 0
    · obtain ⟨W', hW', δ, hδ, h3⟩ :=
        exists_mem_nhdsSet_diagonal hγ.2.1.1.continuous hγ.1 hγ.2.2.1 hW
      have h4 : ∀ᶠ z in 𝓝[≠] q, |m * P * (D z / (2 * Real.pi)).im| < δ := by
        have h5 := ((continuous_im.tendsto _).comp (hD.div_const (2 * Real.pi))).const_mul (m * P)
        rw [zero_div, zero_im, mul_zero] at h5
        have h6 := h5.abs
        rw [abs_zero] at h6
        exact h6.eventually (gt_mem_nhds hδ)
      filter_upwards [(hR.comp hz).eventually (h2 W' hW'), hz.eventually hfz, hz.eventually hi,
        hz.eventually h4, him] with r h5 h6 h7 h8 h9
      have h10 : ((v'.map (endMap v' (f q) σ (Z (v.endPoint q σ (r, 0))))).2,
          γ (m * P * ((Z (v.endPoint q σ (r, 0))).im + τ'))) ∈ W' := h5 _
      rw [h6, h.map_eq _ h7] at h10
      refine h3 _ _ _ ?_ h10
      rw [← abs_neg] at h8
      convert h8 using 2
      simp only [Z, add_im, h9]
      ring
  obtain ⟨n, hn⟩ := exists_eq_add_zsmul hγ key
  refine ⟨-n, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [zsmul_eq_mul] at hn
  have h3 : m * τ = m * (A.im + τ') + n := mul_right_cancel₀ hγ.1.ne' (by linear_combination hn)
  field_simp
  push_cast
  linear_combination -h3

/-- **Labels of a reparametrised curve.**  The sign, the orbit and the cover of an end are the same,
and the coordinates of the end differ in the limit by a constant. -/
theorem EndLabels.IsLabelling.exists_tendsto [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) {d : OrientationData α J}
    {φ : (k : ι) → (u k).Domain ≃ₜ (u' k).Domain}
    (hφ : ∀ k, IsReparametrisation (u k) (u' k) (φ k)) {lab : EndLabels u} {lab' : EndLabels u'}
    (h : lab.IsLabelling d) (h' : lab'.IsLabelling d) {k : ι} {q : (u k).Domain}
    (hq : q ∈ (u k).punctures) :
    lab'.sign k (φ k q) = lab.sign k q ∧ lab'.orbit k (φ k q) = lab.orbit k q ∧
      lab'.cover k (φ k q) = lab.cover k q ∧ ∃ (c : ℝ) (j : ℤ), Tendsto
        (fun z => exp (2 * Real.pi * (endCoordinate (u' k) (φ k q) (lab.sign k q) (φ k z) -
          endCoordinate (u k) q (lab.sign k q) z))) (𝓝[≠] q)
        (𝓝 (exp (2 * Real.pi * (c + (lab.turn k q - lab'.turn k (φ k q) + j / lab.cover k q) *
          I)))) := by
  obtain ⟨h1, h2⟩ := h k q hq
  obtain ⟨h1', h2'⟩ := h' k (φ k q) (((hφ k).mem_punctures_iff q).2 hq)
  obtain ⟨hσ, hC, hm⟩ := h1'.unique ((hφ k).isEnd (by rwa [Homeomorph.symm_apply_apply]))
  refine ⟨hσ, hC, hm, ?_⟩
  rw [hσ, hC, hm] at h2'
  obtain ⟨A, hA⟩ := exists_tendsto_exp_endCoordinate (hφ k) q (lab.sign k q)
  obtain ⟨hc, γ₀, T, -, hγ₀, hC₀, -⟩ := h1
  obtain ⟨γ, hγ, -, hx⟩ := d.isReebOrbit _ ⟨γ₀, T, hγ₀, hC₀⟩
  obtain ⟨ψ, hψ⟩ := Reeb.exists_isReebFlow hα
  have h3 (t : ℝ) : ψ t (γ 0) = γ t := (flow_trajectory hα hψ hγ.2.1 t 0).trans (by rw [add_zero])
  obtain ⟨j, hj⟩ := exists_im_eq (hφ k) hγ hc
    (fun W hW => by simpa only [h3] using h2 ψ hψ _ hx W hW)
    (fun W hW => by simpa only [h3] using h2' ψ hψ _ hx W hW) hA
  refine ⟨A.re, j, ?_⟩
  convert hA using 4
  rw [← re_add_im A, hj]
  simp

end FarFloer.Taubes
