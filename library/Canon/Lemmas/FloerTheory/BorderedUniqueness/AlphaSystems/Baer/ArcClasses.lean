/-
Systems with one lower body have arcs of the same classes in the capped surface.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Capped
import Canon.Lemmas.Topology.CircleDegree

/-!
# Classes of the arcs in the capped surface

A map of the capped surface to the circle is pushed to one which is constant near the centres, so
it pulls back to a cocycle of the surface that the circles kill.  Hence it has the same winding
along the arcs of two systems with the same lower body.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.degree_eq_of_lift_Icc`: a degree read off on one period.
* `FloerTheory.BorderedUniqueness.Baer.degree_capped_arc_eq`: the windings agree.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function BorderedFloer FloerAnalysis Sutured.Slides IsLocalCocycle

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer

/-- A degree is read off from a lift over one period. -/
theorem degree_eq_of_lift_Icc {g : C(Circle, Circle)} {h : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn h (Icc a (a + 2 * π)))
    (he : ∀ t ∈ Icc a (a + 2 * π), Circle.exp (h t) = g (Circle.exp t)) {d : ℤ}
    (hd : h (a + 2 * π) = h a + d * (2 * π)) : Circle.degree g = d := by
  obtain ⟨F, hF⟩ := Circle.exists_lift g
  have hle : a ≤ a + 2 * π := by linarith [Real.two_pi_pos]
  have : PreconnectedSpace (Icc a (a + 2 * π)) := Subtype.preconnectedSpace isPreconnected_Icc
  have : Nonempty (Icc a (a + 2 * π)) := ⟨⟨a, le_rfl, hle⟩⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := Icc a (a + 2 * π))
    (F := fun t => F t) (G := fun t => h t) (F.continuous.comp continuous_subtype_val)
    (continuousOn_iff_continuous_domRestrict.1 hc) fun t => by rw [hF, he t t.2]
  refine Circle.degree_eq_of_lift F.continuous hF (t := a) ?_
  have e1 := hm ⟨a, le_rfl, hle⟩
  have e2 := hm ⟨a + 2 * π, hle, le_rfl⟩
  simp only at e1 e2
  linarith

/-- A map of degree one which is one near each of finitely many given points. -/
theorem exists_pinch {S : Set Circle} (hS : S.Finite) :
    ∃ ρ : C(Circle, Circle), Circle.degree ρ = 1 ∧ ∀ v ∈ S, ∀ᶠ w in 𝓝 v, ρ w = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : Circle, a ∉ S := by
    by_contra hh
    simp only [not_exists, not_not] at hh
    have hinf : Set.Infinite (Circle.exp '' Ioo (0 : ℝ) π) :=
      (Ioo_infinite Real.pi_pos).image fun x hx y hy h => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
        have h1 : -1 < (m : ℝ) := by nlinarith [hx.1, hy.2, Real.pi_pos]
        have h2 : (m : ℝ) < 1 := by nlinarith [hx.2, hy.1, Real.pi_pos]
        have h1' : -1 < m := by exact_mod_cast h1
        have h2' : m < 1 := by exact_mod_cast h2
        obtain rfl : m = 0 := by omega
        simpa using hm
    exact hinf (hS.subset fun v _ => hh v)
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective a
  let sn : Circle → ℝ := fun w => ((w : ℂ) * (Circle.exp t₀ : ℂ)⁻¹).im
  let cs : Circle → ℝ := fun w => ((w : ℂ) * (Circle.exp t₀ : ℂ)⁻¹).re
  have hsn : Continuous sn := by fun_prop
  have hcs : Continuous cs := by fun_prop
  have hsq : ∀ w, cs w ^ 2 + sn w ^ 2 = 1 := fun w => by
    have h : Complex.normSq ((w : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) = 1 := by
      simp [Complex.normSq_eq_norm_sq, Circle.norm_coe]
    rw [← h, Complex.normSq_apply]
    ring
  have hone : ∀ v ∈ S, cs v < 0 ∨ sn v ≠ 0 := fun v hv => by
    by_contra hh
    simp only [not_or, not_lt, not_not] at hh
    have h1 : cs v = 1 := by
      have := hsq v
      rw [hh.2] at this
      nlinarith [hh.1]
    have h2 : (v : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ = 1 := Complex.ext h1 hh.2
    refine ha ((?_ : v = Circle.exp t₀) ▸ hv)
    exact Circle.coe_injective ((mul_inv_eq_one₀ (Circle.coe_ne_zero _)).1 h2)
  obtain ⟨η, hη, hηS⟩ : ∃ η ∈ Ioo (0 : ℝ) 1, ∀ v ∈ S, cs v < 0 ∨ η < |sn v| := by
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) 1 ∧ ∀ v ∈ S, cs v < 0 ∨ η < |sn v| := by
      refine Filter.Eventually.and (Ioo_mem_nhdsGT one_pos) (hS.eventually_all.2 fun v hv => ?_)
      rcases hone v hv with h | h
      · exact Eventually.of_forall fun _ => Or.inl h
      · exact ((eventually_lt_nhds (abs_pos.2 h)).filter_mono nhdsWithin_le_nhds).mono
          fun _ h => Or.inr h
    exact hev.exists
  let ang : Circle → ℝ := fun w =>
    if 0 ≤ cs w then π * (max (-1) (min 1 (sn w / η)) + 1) else 2 * π
  let ρ : Circle → Circle := fun w => Circle.exp (ang w)
  have hclamp : ∀ w, η ≤ |sn w| →
      Circle.exp (π * (max (-1) (min 1 (sn w / η)) + 1)) = 1 := fun w hw => by
    rcases le_abs.1 hw with h | h
    · rw [min_eq_left ((one_le_div hη.1).2 h), max_eq_right (by norm_num)]
      rw [show π * (1 + 1) = 2 * π by ring, Circle.exp_two_pi]
    · have h' : sn w / η ≤ -1 := by rw [div_le_iff₀ hη.1]; linarith
      rw [min_eq_right (by linarith), max_eq_left h']
      simp
  have hρc : Continuous ρ := by
    have hif : ρ = fun w => if 0 ≤ cs w then
        Circle.exp (π * (max (-1) (min 1 (sn w / η)) + 1)) else 1 := funext fun w => by
      simp only [ρ, ang]; split_ifs <;> simp
    rw [hif]
    refine continuous_if (fun w hw => ?_) (Continuous.continuousOn (by fun_prop))
      continuousOn_const
    have h0 : cs w = 0 :=
      (frontier_le_subset_eq continuous_const hcs hw).symm
    refine hclamp w ?_
    have := hsq w
    rw [h0] at this
    nlinarith [hη.2, sq_abs (sn w), abs_nonneg (sn w)]
  refine ⟨⟨ρ, hρc⟩, ?_, fun v hv => ?_⟩
  · have hcsn : ∀ t, cs (Circle.exp t) = Real.cos (t - t₀) ∧
        sn (Circle.exp t) = Real.sin (t - t₀) := fun t => by
      have : (Circle.exp t : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ = (Circle.exp (t - t₀) : ℂ) := by
        rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.coe_mul, Circle.coe_inv]
      refine ⟨?_, ?_⟩
      · show (_ : ℂ).re = _
        rw [this, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      · show (_ : ℂ).im = _
        rw [this, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    set a := t₀ - π / 2
    let h : ℝ → ℝ := fun t => if t ≤ t₀ + π / 2 then
      π * (max (-1) (min 1 (Real.sin (t - t₀) / η)) + 1) else 2 * π
    have hhc : Continuous h := by
      refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
        fun t ht => ?_
      rw [show t - t₀ = π / 2 by linarith [(show t = t₀ + π / 2 from ht)], Real.sin_pi_div_two,
        min_eq_left ((one_le_div hη.1).2 hη.2.le), max_eq_right (by norm_num)]
      ring
    refine degree_eq_of_lift_Icc (g := ⟨ρ, hρc⟩) (a := a) hhc.continuousOn (fun t ht => ?_) ?_
    · show Circle.exp (h t) = Circle.exp (ang (Circle.exp t))
      have ht : t ∈ Icc (t₀ - π / 2) (t₀ - π / 2 + 2 * π) := ht
      obtain ⟨hc1, hs1⟩ := hcsn t
      simp only [h, ang, hc1, hs1]
      by_cases hle : t ≤ t₀ + π / 2
      · rw [if_pos hle, if_pos (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [ht.1], by linarith⟩)]
      · rw [if_neg hle]
        by_cases hcn : 0 ≤ Real.cos (t - t₀)
        · -- only at the end of the period
          have hend : t - t₀ = 3 * π / 2 := by
            rcases eq_or_lt_of_le (show t - t₀ ≤ 3 * π / 2 by linarith [ht.2]) with e | e
            · exact e
            · exact absurd hcn (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt
                (by linarith [not_le.1 hle]) (by linarith)))
          rw [if_pos hcn, hend, show (3 * π / 2) = π / 2 + π by ring, Real.sin_add_pi,
            Real.sin_pi_div_two, min_eq_right (by
              rw [div_le_iff₀ hη.1]; linarith [hη.1]),
            max_eq_left (by rw [div_le_iff₀ hη.1]; linarith [hη.2])]
          simp
        · rw [if_neg hcn]
    · have h1 : h a = 0 := by
        simp only [h, a, if_pos (show t₀ - π / 2 ≤ t₀ + π / 2 by linarith [Real.pi_pos]),
          show t₀ - π / 2 - t₀ = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
        rw [min_eq_right (by rw [div_le_iff₀ hη.1]; linarith [hη.1]),
          max_eq_left (by rw [div_le_iff₀ hη.1]; linarith [hη.2])]
        ring
      have h2 : h (a + 2 * π) = 2 * π := by
        simp only [h, a, if_neg (show ¬ t₀ - π / 2 + 2 * π ≤ t₀ + π / 2 by linarith [Real.pi_pos])]
      rw [h1, h2]; simp
  · have hop : IsOpen {w | cs w < 0 ∨ η < |sn w|} :=
      (isOpen_lt hcs continuous_const).union (isOpen_lt continuous_const hsn.abs)
    filter_upwards [hop.mem_nhds (hηS v hv)] with w hw
    show Circle.exp (ang w) = 1
    simp only [ang]
    split_ifs with h
    · exact hclamp w (hw.resolve_left (not_lt.2 h)).le
    · exact Circle.exp_two_pi

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  {n : ℕ} {γ : Fin n → Circle → X}

/-- A map of the capped surface which is one near the centres extends by one over the circles. -/
theorem continuous_capExtend (C : Capping γ) (f : C(C.Surface, Circle))
    (hf : ∀ p, ∀ᶠ z in 𝓝 (C.centre p), f z = 1) [DecidablePred (· ∈ ⋃ i, range (γ i))] :
    Continuous fun x => if x ∈ ⋃ i, range (γ i) then (1 : Circle) else f (C.incl x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ ⋃ i, range (γ i)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hδ : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ b, f (C.cap (i, b) z) = 1 := eventually_all.2 fun b =>
      ((C.contMDiff_cap (i, b)).continuous.tendsto 0).eventually (hf (i, b))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hδ
    rw [← C.range_core i] at hi
    obtain ⟨t, rfl⟩ := hi
    have hN : C.band i '' (univ ×ˢ Ioo (-δ) δ) ∈ 𝓝 (C.band i (t, 0)) :=
      ((C.isOpenMap_band i) _ (isOpen_univ.prod isOpen_Ioo)).mem_nhds
        ⟨(t, 0), ⟨trivial, by simpa using hδ, hδ⟩, rfl⟩
    refine Tendsto.congr' (f₁ := fun _ => (1 : Circle)) ?_ ?_
    · filter_upwards [hN] with y hy
      obtain ⟨⟨u, v⟩, ⟨-, hv⟩, rfl⟩ := hy
      split_ifs with h
      · rfl
      have hv0 : v ≠ 0 := fun e => h (mem_iUnion.2 ⟨i, (C.band_mem_circle_iff i).2 e⟩)
      rcases hv0.lt_or_gt with hneg | hpos
      · have := C.incl_band i false u (-v) (neg_pos.2 hneg)
        simp only [cond_false, neg_neg] at this
        rw [this, hδ']
        rw [dist_zero_right, norm_capPolar, abs_of_pos (neg_pos.2 hneg)]
        linarith [hv.1]
      · have := C.incl_band i true u v hpos
        simp only [cond_true] at this
        rw [this, hδ']
        rw [dist_zero_right, norm_capPolar, abs_of_pos hpos]
        exact hv.2
    · show Tendsto _ _ (𝓝 (if C.band i (t, 0) ∈ ⋃ l, range (γ l) then (1 : Circle) else _))
      rw [if_pos hx]
      exact tendsto_const_nhds
  · have hev : ∀ᶠ y in 𝓝 x, y ∉ ⋃ i, range (γ i) := C.isClosed_circles.isOpen_compl.mem_nhds hx
    refine (ContinuousAt.congr ?_ (hev.mono fun y hy => (if_neg hy).symm))
    exact f.continuous.continuousAt.comp (C.contMDiffOn_incl.continuousOn.continuousAt
      (C.isClosed_circles.isOpen_compl.mem_nhds hx))

omit [ChartedSpace ℂ X] [T2Space X] in
/-- The angle of the quotient of two nearby values of a map to the circle is a local cocycle. -/
theorem isLocalCocycle_angle {W : X → Circle} (hW : Continuous W) :
    IsLocalCocycle fun x y =>
      Multiplicative.ofAdd (Complex.arg ((W y / W x : Circle) : ℂ)) where
  self x := by simp
  trans x := by
    have hsmall : ∀ x, ∀ᶠ y in 𝓝 x, |Complex.arg ((W y / W x : Circle) : ℂ)| < π / 2 := fun x => by
      have hc : ContinuousAt (fun y => ((W y / W x : Circle) : ℂ)) x := by fun_prop
      have h1 : ((W x / W x : Circle) : ℂ) = 1 := by simp
      have ha : ContinuousAt Complex.arg (((W x / W x : Circle) : ℂ)) := by
        rw [h1]
        exact Complex.continuousAt_arg (by simp [Complex.slitPlane])
      exact (ha.comp (f := fun y => ((W y / W x : Circle) : ℂ)) hc).abs.eventually
        (Iio_mem_nhds (show |Complex.arg ((W x / W x : Circle) : ℂ)| < π / 2 by
          rw [h1, Complex.arg_one, abs_zero]; exact half_pos Real.pi_pos))
    filter_upwards [hsmall x] with y hy
    filter_upwards [hsmall y] with z hz
    show Multiplicative.ofAdd _ = _
    rw [← ofAdd_add]
    congr 1
    rw [← Complex.arg_mul (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
      ⟨by linarith [(abs_lt.1 hy).1, (abs_lt.1 hz).1],
        by linarith [(abs_lt.1 hy).2, (abs_lt.1 hz).2]⟩, ← Circle.coe_mul, mul_comm (W y / W x),
      div_mul_div_cancel]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The loop of an arc of a system with the same circles in the capped surface. -/
def capLoop {A : AlphaSystem H} (C : Capping A.2.alpha) (A' : AlphaSystem H)
    (hU : ⋃ i, range (A'.2.alpha i) = ⋃ i, range (A.2.alpha i)) (i : Fin (2 * k)) :
    C(Circle, C.Surface) :=
  ⟨fun w => C.incl (A'.2.arc i w), C.contMDiffOn_incl.continuousOn.comp_continuous
    (A'.2.arc_spec.1 i).1.continuous fun w => hU ▸ A'.arc_notMem_circles i w⟩

/-- **The windings agree.** -/
theorem degree_capped_arc_eq {A A' : AlphaSystem H}
    (hU : ⋃ i, range (A'.2.alpha i) = ⋃ i, range (A.2.alpha i)) (hL : HaveSameLower A A')
    (C : Capping A.2.alpha) (f : C(C.Surface, Circle)) {q : Fin (4 * k)} {s s' : ℝ}
    (hs : StartsBy A q s) (hs' : StartsBy A' q s') :
    s * (Circle.degree (f.comp (capLoop C A rfl (Z.matching q))) : ℝ) =
      s' * (Circle.degree (f.comp (capLoop C A' hU (Z.matching q))) : ℝ) := by
  classical
  obtain ⟨ρ, hρd, hρ⟩ := exists_pinch ((finite_range C.centre).image f)
  set Φ : C(C.Surface, Circle) := ρ.comp f
  have hΦ : ∀ p, ∀ᶠ z in 𝓝 (C.centre p), Φ z = 1 := fun p =>
    (f.continuous.tendsto _).eventually (hρ _ (mem_image_of_mem f (mem_range_self p)))
  set W : H.Surface → Circle := fun x =>
    if x ∈ ⋃ i, range (A.2.alpha i) then (1 : Circle) else Φ (C.incl x) with hWdef
  have hW : Continuous W := continuous_capExtend C Φ hΦ
  set φ : H.Surface → H.Surface → Multiplicative ℝ := fun x y =>
    Multiplicative.ofAdd (Complex.arg ((W y / W x : Circle) : ℂ))
  have hφ : IsLocalCocycle φ := isLocalCocycle_angle hW
  have hkill : ∀ S ⊆ ⋃ i, range (A.2.alpha i), Killed φ S := fun S hS =>
    ⟨fun _ => 1, fun x hx => eventually_of_mem self_mem_nhdsWithin fun y hy => by
      simp only [φ, W, if_pos (hS hx), if_pos (hS hy), div_self', Circle.coe_one, Complex.arg_one,
        ofAdd_zero, mul_one]⟩
  -- the values along a run
  have hrun : ∀ (B : AlphaSystem H)
      (hB : ⋃ i, range (B.2.alpha i) = ⋃ i, range (A.2.alpha i)) (σ : ℝ), |σ| = 1 →
      ∃ ν : ℝ → Multiplicative ℝ, Follows φ (arcRun B q σ) ν ∧
        Multiplicative.toAdd (ν 1 * (ν 0)⁻¹) =
          -(σ * (Circle.degree (Φ.comp (capLoop C B hB (Z.matching q))) : ℝ) * (2 * π)) := by
    intro B hB σ hσ
    set g := Φ.comp (capLoop C B hB (Z.matching q))
    obtain ⟨G, hG⟩ := Circle.exists_lift g
    let L : ℝ → ℝ := fun t => G (2 * π * (σ * t))
    have hL : ∀ t, Circle.exp (L t) = W (arcRun B q σ t) := fun t => by
      simp only [L, hG, W, arcRun]
      rw [if_neg (hB ▸ B.arc_notMem_circles _ _)]
      rfl
    refine ⟨fun t => Multiplicative.ofAdd (-L t), fun t => ?_, ?_⟩
    · have hLc : Continuous L := by fun_prop
      filter_upwards [(hLc.tendsto t).eventually (Ioo_mem_nhds
        (show L t - π < L t by linarith [Real.pi_pos])
        (show L t < L t + π by linarith [Real.pi_pos]))] with t' ht'
      show Multiplicative.ofAdd (-L t) = Multiplicative.ofAdd _ * Multiplicative.ofAdd (-L t')
      rw [← ofAdd_add, ← hL, ← hL, ← Circle.exp_sub,
        Circle.arg_exp (by linarith [ht'.1]) (by linarith [ht'.2])]
      congr 1
      ring
    · simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, L]
      rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
      · have := Circle.lift_add_int_mul G.continuous hG 0 1
        simp only [zero_add, Int.cast_one, one_mul] at this
        simp only [mul_one, mul_zero, one_mul, this]
        ring
      · have := Circle.lift_add_int_mul G.continuous hG 0 (-1)
        simp only [zero_add, Int.cast_neg, Int.cast_one] at this
        rw [mul_zero, mul_zero, show 2 * π * (-1 * 1) = -1 * (2 * π) by ring, this]
        ring
  obtain ⟨ν, hν, hν1⟩ := hrun A rfl s hs.1
  obtain ⟨ν', hν', hν1'⟩ := hrun A' hU s' hs'.1
  have h := congrArg Multiplicative.toAdd (hL.2.2 (Multiplicative ℝ) φ hφ
    (fun i => hkill _ (subset_iUnion (fun i => range (A.2.alpha i)) i))
    (fun j => hkill _ (hU ▸ subset_iUnion (fun i => range (A'.2.alpha i)) j)) q s s' hs hs' ν ν'
    hν hν')
  rw [hν1, hν1', neg_inj] at h
  have h' := mul_right_cancel₀ Real.two_pi_pos.ne' h
  rwa [show Φ.comp (capLoop C A rfl (Z.matching q)) =
      ρ.comp (f.comp (capLoop C A rfl (Z.matching q))) from rfl,
    show Φ.comp (capLoop C A' hU (Z.matching q)) =
      ρ.comp (f.comp (capLoop C A' hU (Z.matching q))) from rfl,
    Circle.degree_comp, Circle.degree_comp, hρd, one_mul, one_mul] at h'

end FloerTheory.BorderedUniqueness.Baer

end
