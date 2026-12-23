/-
Winding numbers of the peripheral loops of the punctured plane.
-/
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.FundamentalGroup.PuncturedPlaneLoop
import Canon.Lemmas.FundamentalGroup.WindingSign
import Canon.Surface.Peripheral

/-!
# Peripheral loops of the punctured plane

The punctured plane `ℂ ∖ {0}` is a sphere with two punctures.  A simple closed curve round one of
them winds round `0` an odd number of times.
-/

open Topology Metric unitInterval Complex

namespace Published2.PuncturedPlane

/-- Two nowhere vanishing functions on the circle that are joined by a nowhere vanishing homotopy
have directions of the same degree. -/
private theorem degree_eq {a b : Circle → ℂ} {ha : Continuous a} {hb : Continuous b}
    {ha0 : ∀ z, a z ≠ 0} {hb0 : ∀ z, b z ≠ 0} (k : I → Circle → ℂ)
    (hk : Continuous fun p : I × Circle => k p.1 p.2) (h0 : ∀ t z, k t z ≠ 0)
    (hka : ∀ z, k 0 z = a z) (hkb : ∀ z, k 1 z = b z) :
    Circle.degree (Circle.unitVectorMap a ha ha0) =
      Circle.degree (Circle.unitVectorMap b hb hb0) :=
  Circle.degree_eq_of_homotopic
    ⟨⟨Circle.unitVectorMap _ hk fun p => h0 p.1 p.2,
      fun z => Circle.unitVector_congr (hka z) (h0 0 z) (ha0 z),
      fun z => Circle.unitVector_congr (hkb z) (h0 1 z) (hb0 z)⟩⟩

/-- The point of the unit disc without its centre at the distance `r` from the centre in the
direction `z`. -/
private def polar (p : Set.Ioc (0 : ℝ) 1 × Circle) : ↥(closedBall (0 : ℂ) 1 \ {0}) :=
  ⟨(p.1 : ℝ) * p.2, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos p.1.2.1]
    exact p.1.2.2, by simp [p.1.2.1.ne']⟩

private theorem continuous_polar : Continuous polar := by
  unfold polar
  fun_prop

private theorem polar_one_ne (z : Circle) (r : Set.Ioc (0 : ℝ) 1) :
    polar (⟨1, by norm_num, le_rfl⟩, z) ≠ polar (r, -z) := by
  intro h
  have h1 : ((1 : ℝ) : ℂ) * (z : ℂ) = (r : ℝ) * ((-z : Circle) : ℂ) := congrArg Subtype.val h
  have h2 : ((1 + r : ℝ) : ℂ) * (z : ℂ) = 0 := by
    have h3 : ((-z : Circle) : ℂ) = -(z : ℂ) := rfl
    rw [h3] at h1
    push_cast at h1 ⊢
    linear_combination h1
  have h4 : (0 : ℝ) < 1 + r := by linarith [r.2.1]
  rcases mul_eq_zero.1 h2 with h5 | h5
  · exact h4.ne' (by exact_mod_cast h5)
  · exact Circle.coe_ne_zero z h5

/-- The point at the distance `1 - t + t r` from the centre. -/
private def radius (r : Set.Ioc (0 : ℝ) 1) (t : I) : Set.Ioc (0 : ℝ) 1 :=
  ⟨1 - t + t * r, by
    nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 r.2.2), r.2.1], by
    nlinarith [t.2.1, t.2.2, r.2.2]⟩

private theorem continuous_radius (r : Set.Ioc (0 : ℝ) 1) : Continuous (radius r) := by
  unfold radius
  fun_prop

private theorem radius_zero (r : Set.Ioc (0 : ℝ) 1) : radius r 0 = ⟨1, by norm_num, le_rfl⟩ :=
  Subtype.ext (by simp [radius])

private theorem radius_one (r : Set.Ioc (0 : ℝ) 1) : radius r 1 = r :=
  Subtype.ext (by simp [radius])

/-- Near the puncture, a once-punctured disc that is closed in the punctured plane leaves every
annulus round `0`. -/
private theorem exists_ring (h : ↥(closedBall (0 : ℂ) 1 \ {0}) → {z : ℂ // z ≠ 0})
    (hh : IsClosedEmbedding h) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∃ r : Set.Ioc (0 : ℝ) 1, (∀ z, ‖(h (polar (r, z)) : ℂ)‖ < m) ∨
      ∀ z, M < ‖(h (polar (r, z)) : ℂ)‖ := by
  have hK : IsCompact {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ ∈ Set.Icc m M} := by
    rw [Subtype.isCompact_iff]
    have e : Subtype.val '' {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ ∈ Set.Icc m M} =
        {z : ℂ | ‖z‖ ∈ Set.Icc m M} := by
      ext z
      refine ⟨fun ⟨x, hx, hxz⟩ => hxz ▸ hx, fun hz => ⟨⟨z, ?_⟩, hz, rfl⟩⟩
      exact norm_pos_iff.1 (hm.trans_le hz.1)
    rw [e]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_norm) ?_
    exact isBounded_iff_forall_norm_le.2 ⟨M, fun z hz => hz.2⟩
  have hK' := hh.isCompact_preimage hK
  obtain ⟨r, hr⟩ : ∃ r : Set.Ioc (0 : ℝ) 1, ∀ z, ‖(h (polar (r, z)) : ℂ)‖ ∉ Set.Icc m M := by
    by_contra hne
    push Not at hne
    have hcont : ContinuousOn (fun w : ↥(closedBall (0 : ℂ) 1 \ {0}) => ‖(w : ℂ)‖)
        (h ⁻¹' {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ ∈ Set.Icc m M}) :=
      (continuous_norm.comp continuous_subtype_val).continuousOn
    obtain ⟨z₁, hz₁⟩ := hne ⟨1, by norm_num, le_rfl⟩
    obtain ⟨w, -, hw⟩ := hK'.exists_isMinOn ⟨_, hz₁⟩ hcont
    have hw0 : 0 < ‖(w : ℂ)‖ := norm_pos_iff.2 w.2.2
    have hw1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2.1
    obtain ⟨z, hz⟩ := hne ⟨‖(w : ℂ)‖ / 2, by linarith, by linarith⟩
    have h2 : ‖(w : ℂ)‖ ≤ ‖(polar (⟨‖(w : ℂ)‖ / 2, by linarith, by linarith⟩, z) : ℂ)‖ := hw hz
    have h3 : ‖(polar (⟨‖(w : ℂ)‖ / 2, by linarith, by linarith⟩, z) : ℂ)‖ = ‖(w : ℂ)‖ / 2 := by
      show ‖((‖(w : ℂ)‖ / 2 : ℝ) : ℂ) * z‖ = _
      rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hw0)]
    linarith
  refine ⟨r, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨⟨z₁, hz₁⟩, z₂, hz₂⟩ := hne
  have hc : Continuous fun z => ‖(h (polar (r, z)) : ℂ)‖ :=
    (continuous_subtype_val.comp (hh.continuous.comp (continuous_polar.comp (by fun_prop)))).norm
  have h1 : M < ‖(h (polar (r, z₁)) : ℂ)‖ := by
    by_contra h
    exact hr z₁ ⟨hz₁, not_lt.1 h⟩
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨z₂, hz₂⟩ ⟨z₁, h1.le⟩
  exact hr z ⟨hmM.trans_eq hz.symm, hz.le⟩

/-- The boundary circle of a once-punctured disc that is closed in the punctured plane winds round
`0` an odd number of times. -/
private theorem odd_degree_boundary (h : ↥(closedBall (0 : ℂ) 1 \ {0}) → {z : ℂ // z ≠ 0})
    (hh : IsClosedEmbedding h) :
    Odd (Circle.degree (FundamentalGroup.radialPlane.comp
      ⟨fun z => h (polar (⟨1, by norm_num, le_rfl⟩, z)),
        hh.continuous.comp (continuous_polar.comp (by fun_prop))⟩)) := by
  set one : Set.Ioc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩ with hone
  let u : Set.Ioc (0 : ℝ) 1 × Circle → ℂ := fun p => h (polar p)
  have hu : Continuous u := continuous_subtype_val.comp (hh.continuous.comp continuous_polar)
  have hu0 : ∀ p, u p ≠ 0 := fun p => (h _).2
  have hu1 : Continuous fun z => u (one, z) := hu.comp (by fun_prop)
  have hu1' : Continuous fun p : I × Circle => u (one, p.2) := hu1.comp continuous_snd
  have hneg : ∀ r : Set.Ioc (0 : ℝ) 1, Continuous fun z => u (r, -z) := fun r =>
    hu.comp (by fun_prop)
  have hneg' : ∀ r : Set.Ioc (0 : ℝ) 1, Continuous fun p : I × Circle => u (r, -p.2) := fun r =>
    (hneg r).comp continuous_snd
  have hne : ∀ r z, u (one, z) - u (r, -z) ≠ 0 := fun r z h0 =>
    polar_one_ne z r (hh.injective (Subtype.ext (sub_eq_zero.1 h0)))
  have hrad : ∀ r : Set.Ioc (0 : ℝ) 1, Continuous fun p : I × Circle => u (radius r p.1, -p.2) :=
    fun r => hu.comp (((continuous_radius r).comp continuous_fst).prodMk (by fun_prop))
  -- the difference with the reflected curve is odd
  have hodd : ∀ r, Odd (Circle.degree (Circle.unitVectorMap (fun z => u (one, z) - u (r, -z))
      (hu1.sub (hneg r)) (hne r))) := by
    intro r
    rw [← degree_eq (a := fun z => u (one, z) - u (one, -z)) (ha := hu1.sub (hneg one))
      (ha0 := hne one) (fun t z => u (one, z) - u (radius r t, -z)) (hu1'.sub (hrad r))
      (fun t z => hne _ _) (fun z => by simp only [radius_zero, hone])
      fun z => by simp only [radius_one]]
    refine Circle.odd_degree_of_antipodal _ fun z => Circle.ext ?_
    have h1 : ((-Circle.unitVector (u (one, z) - u (one, -z)) (hne one z) : Circle) : ℂ) =
      -(Circle.unitVector (u (one, z) - u (one, -z)) (hne one z) : ℂ) := rfl
    rw [Circle.unitVectorMap_apply, Circle.unitVectorMap_apply, h1, Circle.coe_unitVector,
      Circle.coe_unitVector, neg_neg, ← neg_sub (u (one, z)), norm_neg, neg_div]
  obtain ⟨z₁, -, hz₁⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hu1.norm.continuousOn
  obtain ⟨z₂, -, hz₂⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hu1.norm.continuousOn
  obtain ⟨r, hr⟩ := exists_ring h hh (norm_pos_iff.2 (hu0 (one, z₁)))
    (show ‖u (one, z₁)‖ ≤ ‖u (one, z₂)‖ from hz₁ (Set.mem_univ _))
  have hr1 := hodd r
  rcases hr with hr | hr
  · rwa [← degree_eq (a := fun z => u (one, z)) (ha := hu1) (ha0 := fun z => hu0 _)
      (fun t z => u (one, z) - (t : ℝ) * u (r, -z))
      (hu1'.sub ((continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (hneg' r))) (fun t z h0 => ?_) (fun z => by simp) fun z => by simp] at hr1
    have h1 : ‖u (one, z)‖ ≤ ‖u (r, -z)‖ := by
      rw [sub_eq_zero.1 h0, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    exact absurd (h1.trans_lt (hr (-z))) (not_lt.2 (hz₁ (Set.mem_univ z)))
  · rw [← degree_eq (a := fun z => -u (r, -z)) (ha := (hneg r).neg)
      (ha0 := fun z => neg_ne_zero.2 (hu0 _)) (fun t z => (t : ℝ) * u (one, z) - u (r, -z))
      (((continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul hu1').sub
        (hneg' r)) (fun t z h0 => ?_) (fun z => by simp) fun z => by simp,
      ← degree_eq (a := fun z => -u (one, -z)) (ha := (hneg one).neg)
        (ha0 := fun z => neg_ne_zero.2 (hu0 _)) (fun t z => -u (radius r t, -z)) (hrad r).neg
        (fun t z => neg_ne_zero.2 (hu0 _)) (fun z => by simp only [radius_zero, hone])
        fun z => by simp only [radius_one]] at hr1
    · let neg : C(Circle, Circle) := ⟨fun z => -z, continuous_neg⟩
      let g : C(Circle, Circle) := Circle.unitVectorMap (fun z => u (one, z)) hu1 fun z => hu0 _
      have e : Circle.unitVectorMap (fun z => -u (one, -z)) (hneg one).neg
          (fun z => neg_ne_zero.2 (hu0 _)) = neg.comp (g.comp neg) := by
        ext z
        show -u (one, -z) / (‖-u (one, -z)‖ : ℂ) = -(u (one, -z) / (‖u (one, -z)‖ : ℂ))
        rw [norm_neg, neg_div]
      rw [e, Circle.degree_comp, Circle.degree_comp] at hr1
      exact (Int.odd_mul.1 (Int.odd_mul.1 hr1).2).1
    have h1 : ‖u (r, -z)‖ ≤ ‖u (one, z)‖ := by
      rw [← sub_eq_zero.1 h0, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    exact absurd ((hr (-z)).trans_le h1) (not_lt.2 (hz₂ (Set.mem_univ z)))

/-- A simple closed curve of the punctured plane round one of its two punctures winds round `0` an
odd number of times. -/
theorem odd_degree_of_isPeripheralLoop (f : C(Circle, {z : ℂ // z ≠ 0}))
    (hf : Function.Injective f) (h : Surface.IsPeripheralLoop (Set.range f)) :
    Odd (Circle.degree (FundamentalGroup.radialPlane.comp f)) := by
  obtain ⟨h, hh, hr⟩ := h
  have hb : ∀ z, ∃ w : Circle, h (polar (⟨1, by norm_num, le_rfl⟩, w)) = f z := by
    intro z
    obtain ⟨w, hw, hwz⟩ : f z ∈ h '' {z | ‖(z : ℂ)‖ = 1} := hr ▸ Set.mem_range_self z
    refine ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, ?_⟩
    rw [← hwz]
    exact congrArg h (Subtype.ext (by simp [polar]))
  choose s hs using hb
  let b : C(Circle, {z : ℂ // z ≠ 0}) := ⟨fun z => h (polar (⟨1, by norm_num, le_rfl⟩, z)),
    hh.continuous.comp (continuous_polar.comp (by fun_prop))⟩
  have hbi : Function.Injective b := fun z w hzw => by
    have h1 := congrArg Subtype.val (hh.injective hzw)
    exact Circle.ext (by simpa [polar] using h1)
  have hsc : Continuous s := by
    refine (b.continuous.isClosedEmbedding hbi).isEmbedding.continuous_iff.2 ?_
    rw [show b ∘ s = f from funext hs]
    exact f.continuous
  have hsi : Function.Injective s := fun z w hzw => hf (by rw [← hs, ← hs, hzw])
  have e : FundamentalGroup.radialPlane.comp f =
      (FundamentalGroup.radialPlane.comp b).comp ⟨s, hsc⟩ := by
    ext z
    exact congrArg (fun x => (FundamentalGroup.radialPlane x : ℂ)) (hs z).symm
  rw [e, Circle.degree_comp]
  refine (odd_degree_boundary h hh).mul ?_
  rcases Circle.degree_eq_one_or_neg_one_of_injective ⟨s, hsc⟩ hsi with h1 | h1 <;> rw [h1] <;>
    decide

end Published2.PuncturedPlane
