/-
The turns of the field and the crossing value do not depend on the field.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CrossingValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.PushIndependence

/-!
# Independence of the field

Two fields that point to the left of two systems of circles have a quotient off the closed negative
axis on them, so that the two logarithms change by four times its logarithm at the points, which is
the same for both systems: the turns between them agree, as do the terms at the points.  With the
independence of the push and of the time the crossing value depends on the section and the tethers
alone.

## Main results

* `FloerTheory.AbsoluteGrading.fieldTurns_field_eq`: the turns agree.
* `FloerTheory.AbsoluteGrading.crossingValue_congr`: the crossing values agree.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- The quotient of two continuous fields is continuous where the second has no zero. -/
theorem continuousAt_field_div {V V' : S → ℂ} (hV : IsContinuousField V)
    (hV' : IsContinuousField V') {p : S} (hp : V p ≠ 0) :
    ContinuousAt (fun q => V' q / V q) p := by
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hs := (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)
  refine (((hV' _ hφ).continuousAt hs).div ((hV _ hφ).continuousAt hs)
    (by rwa [component_chartAt])).congr ?_
  filter_upwards [hs] with q hq
  have h := ChartChange.deriv_mul_deriv (IsManifold.chart_mem_maximalAtlas q) hφ
    (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source ℂ q) hq (mem_chart_source ℂ q)
  rw [ChartChange.deriv_self (mem_chart_source ℂ q)] at h
  have h0 : deriv (chartAt ℂ p ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) ≠ 0 := fun e => by
    rw [e, mul_zero] at h
    exact zero_ne_one h
  rw [Pi.div_apply, component, component, mul_div_mul_left _ _ h0]

/-- A field to the left of a vector has quotient by it in the upper half plane. -/
theorem im_div_pos {v w : ℂ} (h : 0 < (conj v * w).im) : 0 < (w / v).im := by
  have hv : v ≠ 0 := fun e => by simp [e] at h
  have : w / v = conj v * w / (Complex.normSq v : ℂ) := by
    rw [← Complex.mul_conj, mul_comm v, mul_div_mul_left _ _ ((map_ne_zero _).2 hv)]
  rw [this, Complex.div_ofReal_im]
  exact div_pos h (Complex.normSq_pos.2 hv)

/-- In the upper half plane the logarithm of a quotient is the difference of the logarithms, and
the quotient is off the closed negative axis. -/
theorem log_div_of_im_pos {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    Complex.log (a / b) = Complex.log a - Complex.log b ∧ a / b ∈ Complex.slitPlane := by
  have ha0 : a ≠ 0 := fun e => by simp [e] at ha
  have hb0 : b ≠ 0 := fun e => by simp [e] at hb
  have h1 := Complex.arg_nonneg_iff.2 ha.le
  have h2 := Complex.arg_nonneg_iff.2 hb.le
  have h3 := Complex.arg_lt_pi_iff.2 (Or.inr ha.ne')
  have h4 := Complex.arg_lt_pi_iff.2 (Or.inr hb.ne')
  have e : Complex.log (a / b) = Complex.log a - Complex.log b := by
    conv_lhs => rw [← Complex.exp_log ha0, ← Complex.exp_log hb0, ← Complex.exp_sub]
    exact Complex.log_exp (by rw [Complex.sub_im, Complex.log_im, Complex.log_im]; linarith)
      (by rw [Complex.sub_im, Complex.log_im, Complex.log_im]; linarith)
  refine ⟨e, Complex.mem_slitPlane_iff_arg.2 ⟨?_, div_ne_zero ha0 hb0⟩⟩
  rw [← Complex.log_im, e, Complex.sub_im, Complex.log_im, Complex.log_im]
  intro h
  linarith

variable {V V' σ : S → ℂ} {g g' : Fin d → Circle → S} {base base' θ θ' : Fin d → ℝ}

/-- The logarithms for two fields to the left of the circles differ by four times the logarithms
of their quotient at the points. -/
theorem fieldLog_field_eq (hg : IsCurveFamily g) (hV : IsContinuousField V)
    (hV' : IsContinuousField V')
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hp : PointsTo g (fun _ => 1) V) (hp' : PointsTo g (fun _ => 1) V')
    (hσ0 : ∀ k t, σ (g k t) ≠ 0) :
    fieldLog V' σ g base θ = fieldLog V σ g base θ +
      ∑ k, 4 * Complex.log (V' (g k (Circle.exp (θ k))) / V (g k (Circle.exp (θ k)))) := by
  rw [fieldLog, fieldLog, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hw : ∀ t, 0 < (V (g k t) / velocity (g k) t).im := fun t =>
    im_div_pos (by simpa using hp k t)
  have hw' : ∀ t, 0 < (V' (g k t) / velocity (g k) t).im := fun t =>
    im_div_pos (by simpa using hp' k t)
  have hlog : ∀ t, Complex.log (V' (g k t) / V (g k t)) =
      Complex.log (V' (g k t) / velocity (g k) t) - Complex.log (V (g k t) / velocity (g k) t) ∧
      V' (g k t) / V (g k t) ∈ Complex.slitPlane := fun t => by
    simpa [div_div_div_cancel_right₀ (hg.velocity_ne_zero k t)] using
      log_div_of_im_pos (hw' t) (hw t)
  set L : ℝ → ℂ := fun t =>
    4 * Complex.log (V' (g k (Circle.exp t)) / V (g k (Circle.exp t))) with hL
  have hLc : Continuous L := continuous_const.mul (continuous_iff_continuousAt.2 fun t => by
    have h1 : ContinuousAt (fun t : ℝ => V' (g k (Circle.exp t)) / V (g k (Circle.exp t))) t :=
      ContinuousAt.comp (g := fun q => V' q / V q) (f := fun t : ℝ => g k (Circle.exp t))
        (continuousAt_field_div hV hV' (hp.ne_zero k _))
        ((hg.continuous k).comp Circle.exp.continuous).continuousAt
    exact h1.clog (hlog _).2)
  have hn : ∀ t, fieldRatio V σ (g k) t ≠ 0 := fun t =>
    div_ne_zero (pow_ne_zero _ (hp.ne_zero k _)) (hσ0 k _)
  have hexp : ∀ t, Complex.exp (L t) =
      (V' (g k (Circle.exp t)) / V (g k (Circle.exp t))) ^ 4 := fun t => by
    rw [hL, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
      Complex.exp_log (div_ne_zero (hp'.ne_zero k _) (hp.ne_zero k _))]
  have hmul : fieldRatio V' σ (g k) = fun t => fieldRatio V σ (g k) t * Complex.exp (L t) := by
    funext t
    have h1 := hp.ne_zero k (Circle.exp t)
    have h2 := hσ0 k (Circle.exp t)
    rw [hexp, fieldRatio, fieldRatio]
    field_simp
  rw [hmul, increment_mul (continuous_fieldRatio hV hσ (hg.continuous k) (hσ0 k)).continuousOn
      (fun t _ => hn t) (Complex.continuous_exp.comp' hLc).continuousOn
      (fun t _ => Complex.exp_ne_zero _),
    increment_eq (f := fun t => Complex.exp (L t)) hLc.continuousOn fun _ _ => rfl]
  simp only [hL, (hlog (Circle.exp (base k))).1]
  ring

/-- **The turns do not depend on the field.** -/
theorem fieldTurns_field_eq (hg : IsCurveFamily g) (hg' : IsCurveFamily g')
    (hV : IsContinuousField V) (hV' : IsContinuousField V')
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hp : PointsTo g (fun _ => 1) V) (hp' : PointsTo g (fun _ => 1) V')
    (hq : PointsTo g' (fun _ => 1) V) (hq' : PointsTo g' (fun _ => 1) V')
    (hσ0 : ∀ k t, σ (g k t) ≠ 0) (hσ0' : ∀ k t, σ (g' k t) ≠ 0)
    (hm : mk (fun k => g k (Circle.exp (θ k))) = mk fun k => g' k (Circle.exp (θ' k))) :
    fieldTurns V' σ g g' base base' θ θ' = fieldTurns V σ g g' base base' θ θ' := by
  refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [fieldTurns_mul hg hg' hV' hσ hp'.ne_zero hσ0 hq'.ne_zero hσ0' hm,
    fieldTurns_mul hg hg' hV hσ hp.ne_zero hσ0 hq.ne_zero hσ0' hm,
    fieldLog_field_eq hg hV hV' hσ hp hp' hσ0, fieldLog_field_eq hg' hV hV' hσ hq hq' hσ0',
    sum_eq_of_mk_eq (fun p => 4 * Complex.log (V' p / V p)) hm]
  exact add_sub_add_right_eq_sub _ _ _

omit [RiemannSurface S] in
/-- The term at a point does not depend on the field. -/
theorem turnTerm_field_eq (hp : PointsTo g (fun _ => 1) V) (hp' : PointsTo g (fun _ => 1) V')
    (hq : PointsTo g' (fun _ => 1) V) (hq' : PointsTo g' (fun _ => 1) V') (p : S) :
    Index.turnTerm g g' V' p = Index.turnTerm g g' V p := by
  have flip : ∀ v w : ℂ, (conj w * v).im = -(conj v * w).im := fun v w => by
    simp [Complex.mul_im]
    ring
  have iff_of : ∀ {W : S → ℂ}, PointsTo g (fun _ => 1) W → PointsTo g' (fun _ => 1) W →
      ((∃ i s j t, g i s = p ∧ g' j t = p ∧
          (conj (velocity (g i) s) * velocity (g' j) t).im * (conj (W p) * velocity (g i) s).im *
            (conj (W p) * velocity (g' j) t).im < 0) ↔
        ∃ i s j t, g i s = p ∧ g' j t = p ∧
          (conj (velocity (g i) s) * velocity (g' j) t).im < 0) := by
    intro W h h'
    refine exists_congr fun i => exists_congr fun s => exists_congr fun j =>
      exists_congr fun t => and_congr_right fun hi => and_congr_right fun hj => ?_
    have h1 : 0 < (conj (velocity (g i) s) * W p).im := by simpa [hi] using h i s
    have h2 : 0 < (conj (velocity (g' j) t) * W p).im := by simpa [hj] using h' j t
    rw [flip (velocity (g i) s) (W p), flip (velocity (g' j) t) (W p)]
    constructor <;> intro hx <;> nlinarith [mul_pos h1 h2]
  classical
  simp only [Index.turnTerm]
  exact if_congr ((iff_of hp' hq').trans (iff_of hp hq).symm) rfl rfl

variable [Nonempty S] {I I' : IndexData S} {W U : Set S} {z : S} {τ τ' : Tether S d}

/-- **The crossing value depends only on the section and the tethers**: two choices of push, time
and field with the sides of the systems agree, once a time below both keeps the ends apart under
composites of the two pushes. -/
theorem crossingValue_congr (hI : IsIndexData I W z) (hI' : IsIndexData I' W z)
    (hsect : I'.sect = I.sect) (hg : IsSystemData I W z g) (hg' : IsSystemData I W z g')
    (hg₂ : IsSystemData I' W z g) (hg₂' : IsSystemData I' W z g')
    (hτ : IsTether I.push I.time W g z τ) (hτ' : IsTether I.push I.time W g' z τ')
    (hτ₂ : IsTether I'.push I'.time W g z τ) (hτ₂' : IsTether I'.push I'.time W g' z τ')
    (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) (hθ' : ∀ k, g' k (Circle.exp (θ' k)) ∈ W)
    (hm : mk (fun k => g k (Circle.exp (θ k))) = mk fun k => g' k (Circle.exp (θ' k)))
    {t : ℝ} (ht : t ≠ 0) (ht₁ : |t| ≤ |I.time|) (ht₂ : |t| ≤ |I'.time|)
    (hU : (⋃ k, range (g k)) ∪ (⋃ k, range (g' k)) ⊆ U)
    (hτU : ∀ γ ∈ τ.chain.support, range γ ⊆ U) (hτU' : ∀ γ ∈ τ'.chain.support, range γ ⊆ U)
    (hWU : PushApartTwo I.push I'.push W U t) (hUW : PushApartTwo I.push I'.push U W t) :
    crossingValue I' τ τ' g g' θ θ' = crossingValue I τ τ' g g' θ θ' := by
  classical
  have arcsU : ∀ {g : Fin d → Circle → S}, (⋃ k, range (g k)) ⊆ U → ∀ (p q : Fin d → ℝ),
      ∀ γ ∈ (arcs g p q).support, range γ ⊆ U := by
    intro g hsub p q γ hγ
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hγ)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
    exact (range_arc_subset _ _ _).trans ((subset_iUnion (fun k => range (g k)) k).trans hsub)
  have posU : ∀ {g : Fin d → Circle → S} {τ : Tether S d}, (⋃ k, range (g k)) ⊆ U →
      (∀ γ ∈ τ.chain.support, range γ ⊆ U) → ∀ θ : Fin d → ℝ,
        ∀ γ ∈ (position τ g θ).support, range γ ⊆ U := fun {g τ} hsub hτ θ γ hγ => by
    rcases Finset.mem_union.1 (Finsupp.support_add hγ) with h | h
    exacts [hτ γ h, arcsU hsub _ _ γ h]
  have key : ∀ {P Q : Chain S}, IsPushable I.push I.time W P → IsPushable I.push I.time W Q →
      IsPushable I'.push I'.time W P → IsPushable I'.push I'.time W Q →
      (∀ γ ∈ P.support, range γ ⊆ U) → (∀ γ ∈ Q.support, range γ ⊆ U) →
      pairing I'.push I'.time P Q = pairing I.push I.time P Q := by
    intro P Q hP hQ hP' hQ' hPU hQU
    rw [← pairing_time_eq hI'.push hI'.ne_zero ht ht₂ hP' hQ',
      ← pairing_time_eq hI.push hI.ne_zero ht ht₁ hP hQ,
      pairing_push_eq hI.push hI'.push ht hWU hUW hP hQ hPU hQU]
  have sU := (subset_union_left.trans hU : (⋃ k, range (g k)) ⊆ U)
  have sU' := (subset_union_right.trans hU : (⋃ k, range (g' k)) ⊆ U)
  simp only [crossingValue, interiorValue, tetherShift, hsect,
    key (hτ.isPushable_position hg.family.continuous hg.points hθ)
      (hτ'.isPushable_position hg'.family.continuous hg'.points hθ')
      (hτ₂.isPushable_position hg.family.continuous hg₂.points hθ)
      (hτ₂'.isPushable_position hg'.family.continuous hg₂'.points hθ')
      (posU sU hτU θ) (posU sU' hτU' θ'),
    key hτ.pushable (isPushable_arcs hg.family.continuous hg.points hτ.base_mem hθ) hτ₂.pushable
      (isPushable_arcs hg.family.continuous hg₂.points hτ.base_mem hθ) hτU (arcsU sU _ _),
    key hτ'.pushable (isPushable_arcs hg'.family.continuous hg'.points hτ'.base_mem hθ')
      hτ₂'.pushable (isPushable_arcs hg'.family.continuous hg₂'.points hτ'.base_mem hθ') hτU'
      (arcsU sU' _ _),
    fieldTurns_field_eq hg.family hg'.family hI.field hI'.field hI.sect hg.pointsTo hg₂.pointsTo
      hg'.pointsTo hg₂'.pointsTo hg.sect_ne_zero hg'.sect_ne_zero hm,
    turnTerm_field_eq hg.pointsTo hg₂.pointsTo hg'.pointsTo hg₂'.pointsTo]

end FloerTheory.AbsoluteGrading
