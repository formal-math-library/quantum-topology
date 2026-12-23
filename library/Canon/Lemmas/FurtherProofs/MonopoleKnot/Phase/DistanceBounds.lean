/-
The distance of pairs of a form and a spinor and the norm in `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Smooth
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.DistanceGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.JetBounds

/-!
# The distance of pairs and the norm in `L²_2`

The distance of pairs is the norm in `L²` of the difference of their covariant derivatives, each for
the connection which the pair gives.  Near a bounded pair it is equivalent to the norm in `L²_2`: in
dimension four the products of the terms of lower order are controlled by the inequality of Sobolev.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.distance_triangle`: the triangle inequality.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_isSecondJet`: near pairs differ by a small pair
  of class `L²_2`.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_distance_le`: small pairs of class `L²_2` give
  near pairs.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Lp

variable {X W W₀ W₁ : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup W]
  [NormedAddCommGroup W₀] [NormedAddCommGroup W₁] {f : X → W} {f₀ : X → W₀}

/-- A bound by two functions. -/
private theorem eLpNorm_le_add {p : ℝ≥0∞} (hp : 1 ≤ p) {f₁ : X → W₁} (K : ℝ≥0)
    (h₀ : AEStronglyMeasurable f₀ μ) (h₁ : AEStronglyMeasurable f₁ μ)
    (h : ∀ x, ‖f x‖ ≤ ‖f₀ x‖ + K * ‖f₁ x‖) :
    eLpNorm f p μ ≤ eLpNorm f₀ p μ + K * eLpNorm f₁ p μ := by
  refine (eLpNorm_mono_real h).trans ((eLpNorm_add_le h₀.norm (h₁.norm.const_mul K) hp).trans_eq ?_)
  have h2 : eLpNorm ((K : ℝ) • fun x => ‖f₁ x‖) p μ = K * eLpNorm f₁ p μ := by
    rw [eLpNorm_const_smul, eLpNorm_norm]
    simp
  rw [eLpNorm_norm]
  exact congrArg _ h2

/-- A bound by products of functions in `L⁴`. -/
private theorem eLpNorm_two_le {g h : X → ℝ} (K : ℝ≥0) (h₀ : AEStronglyMeasurable f₀ μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ)
    (hle : ∀ x, ‖f x‖ ≤ ‖f₀ x‖ + K * ‖g x + h x * g x‖) : eLpNorm f 2 μ ≤
      eLpNorm f₀ 2 μ + K * (eLpNorm g 2 μ + eLpNorm h 4 μ * eLpNorm g 4 μ) := by
  have := SeibergWitten.holderTriple_four
  have h1 : eLpNorm (h • g) 2 μ ≤ eLpNorm h 4 μ * eLpNorm g 4 μ :=
    eLpNorm_smul_le_mul_eLpNorm hg hh
  have h2 := eLpNorm_add_le hg (hh.smul hg) one_le_two
  have h3 := eLpNorm_le_add one_le_two K h₀ (hg.add (hh.smul hg)) hle
  exact h3.trans (add_le_add le_rfl (mul_le_mul_right (h2.trans (add_le_add le_rfl h1)) _))

end Lp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {C : ℝ≥0} {τ : M → ℝ}

/-- A section `v` which is small in `L²` with a part `D` of its derivative and a part `D₂` of the
derivative of `D`. -/
private theorem eLpNorm_products_le [T2Space M] {T : MetricFrame I M 4}
    {F : MetricBundle T PairSpace} (hτ : PropertyP.IsExhaustion T.frame τ)
    (hS : PropertyP.IsSobolevPiece I T.frame univ C) {L : ℝ≥0} {v : M → PairSpace}
    {D : M → PiLp 2 fun _ : Fin 4 => PairSpace}
    {D₂ : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => PairSpace} {N : ℝ≥0∞}
    (hv : F.IsSmooth v) (hD : F.forms.IsSmooth D) (hD₂ : AEStronglyMeasurable D₂ T.volume)
    (hN : N ≤ 1) (hvN : eLpNorm v 2 T.volume ≤ N) (hDN : eLpNorm D 2 T.volume ≤ N)
    (hD₂N : eLpNorm D₂ 2 T.volume ≤ N) (h1 : ∀ x, ‖F.gradient v x‖ ≤ ‖D x‖ + L * ‖v x‖)
    (h2 : ∀ x, ‖F.forms.gradient D x‖ ≤ ‖D₂ x‖ + L * ‖v x‖) :
    let A := (C + 1) * (2 + L)
    eLpNorm (fun x => ‖D x‖ + ‖v x‖) 2 T.volume +
      eLpNorm (fun x => ‖v x‖ + ‖v x‖ ^ 2) 4 T.volume *
        eLpNorm (fun x => ‖D x‖ + ‖v x‖) 4 T.volume ≤
      (2 + 2 * A * (A + (C + 1) * A ^ 2 * (3 + 2 * L)) : ℝ≥0) * N := by
  intro A
  simp only [← real_inner_self_eq_norm_sq]
  have hvm := hv.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  have hDm := hD.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  have e1 : eLpNorm (F.gradient v) 2 T.volume ≤ N + L * N :=
    (eLpNorm_le_add one_le_two L hDm hvm h1).trans (add_le_add hDN (mul_le_mul_right hvN _))
  have e2 : eLpNorm (F.forms.gradient D) 2 T.volume ≤ N + L * N :=
    (eLpNorm_le_add one_le_two L hD₂ hvm h2).trans (add_le_add hD₂N (mul_le_mul_right hvN _))
  have hA : (C + 1) * (N + (N + L * N)) = A * N := by
    simp only [A]
    push_cast
    ring
  have e3 : eLpNorm v 4 T.volume ≤ A * N := (hv.eLpNorm_four_le_of_isExhaustion hτ hS).trans
    ((mul_le_mul_right (add_le_add hvN e1) _).trans_eq hA)
  have e4 : eLpNorm D 4 T.volume ≤ A * N := (hD.eLpNorm_four_le_of_isExhaustion hτ hS).trans
    ((mul_le_mul_right (add_le_add hDN e2) _).trans_eq hA)
  have e5 : eLpNorm (F.gradient v) 4 T.volume ≤ A * N + L * (A * N) :=
    (eLpNorm_le_add (by norm_num) L hDm hvm h1).trans (add_le_add e4 (mul_le_mul_right e3 _))
  set B : ℝ≥0 := (C + 1) * A ^ 2 * (3 + 2 * L)
  have e6 : eLpNorm (fun x => ⟪v x, v x⟫) 4 T.volume ≤ B * N := by
    refine (hv.eLpNorm_inner_self_le hτ hS).trans ((mul_le_mul_right (mul_le_mul' e3
      (add_le_add e3 (mul_le_mul_right e5 _))) _).trans ?_)
    have h3 : (C + 1) * (A * N * (A * N + 2 * (A * N + L * (A * N)))) = B * (N * N) := by
      simp only [B]
      push_cast
      ring
    exact h3.trans_le (mul_le_mul_right (mul_le_of_le_one_left' hN) _)
  have e7 : eLpNorm (fun x => ‖D x‖ + ‖v x‖) 2 T.volume ≤ N + N := by
    refine (eLpNorm_add_le hDm.norm hvm.norm one_le_two).trans ?_
    rw [eLpNorm_norm, eLpNorm_norm]
    exact add_le_add hDN hvN
  have e8 : eLpNorm (fun x => ‖D x‖ + ‖v x‖) 4 T.volume ≤ A * N + A * N := by
    refine (eLpNorm_add_le hDm.norm hvm.norm (by norm_num)).trans ?_
    rw [eLpNorm_norm, eLpNorm_norm]
    exact add_le_add e4 e3
  have e9 : eLpNorm (fun x => ‖v x‖ + ⟪v x, v x⟫) 4 T.volume ≤ A + B := by
    refine (eLpNorm_add_le hvm.norm (hvm.inner hvm) (by norm_num)).trans ?_
    rw [eLpNorm_norm]
    exact add_le_add (e3.trans (mul_le_of_le_one_right' hN)) (e6.trans (mul_le_of_le_one_right' hN))
  refine (add_le_add e7 (mul_le_mul' e9 e8)).trans_eq ?_
  push_cast
  ring

namespace SpincBundle

variable {T : MetricFrame I M 4} {S : SpincBundle T} {u v w : M → PairSpace}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem stronglyMeasurable_covariantJet_snd_snd (hu : S.pairs.IsSmooth u) :
    StronglyMeasurable fun x => (S.covariantJet u x).snd.snd := by
  have ha := (MetricBundle.isSmooth_prod.1 hu).1
  have h := (MetricBundle.isSmooth_gradient (isSmooth_charged ha hu)).stronglyMeasurable_gradient
  rwa [forms_gradient_charged, gradient_charged] at h

theorem aestronglyMeasurable_covariantJet (hu : S.pairs.IsSmooth u) :
    AEStronglyMeasurable (S.covariantJet u) T.volume :=
  ((prod_continuous_toLp 2 _ _).comp_stronglyMeasurable (hu.stronglyMeasurable.prodMk
    ((prod_continuous_toLp 2 _ _).comp_stronglyMeasurable
      ((isSmooth_covariantJet_snd_fst hu).stronglyMeasurable.prodMk
        (stronglyMeasurable_covariantJet_snd_snd hu))))).aestronglyMeasurable

theorem distance_self (u : M → PairSpace) : S.distance u u = 0 := by
  simp [distance]

theorem distance_comm (u v : M → PairSpace) : S.distance u v = S.distance v u :=
  eLpNorm_sub_comm _ _ _ _

theorem distance_triangle (hu : S.pairs.IsSmooth u) (hv : S.pairs.IsSmooth v)
    (hw : S.pairs.IsSmooth w) : S.distance u w ≤ S.distance u v + S.distance v w := by
  have hu' := aestronglyMeasurable_covariantJet hu
  have hv' := aestronglyMeasurable_covariantJet hv
  have hw' := aestronglyMeasurable_covariantJet hw
  have h := eLpNorm_add_le (hu'.sub hv') (hv'.sub hw') one_le_two
  rwa [sub_add_sub_cancel] at h

private theorem distance_eq (u v : M → PairSpace) : S.distance u v =
    eLpNorm (fun x => ‖S.covariantJet u x - S.covariantJet v x‖) 2 T.volume :=
  (eLpNorm_norm _).symm

private theorem eLpNorm_le_distance {W : Type*} [NormedAddCommGroup W] {f : M → W}
    (h : ∀ x, ‖f x‖ ≤ ‖S.covariantJet u x - S.covariantJet v x‖) :
    eLpNorm f 2 T.volume ≤ S.distance u v :=
  (eLpNorm_mono_real h).trans_eq (distance_eq u v).symm

/-- Near pairs. -/
private theorem exists_eLpNorm_le [T2Space M] (hτ : PropertyP.IsExhaustion T.frame τ)
    (hu : S.pairs.IsBounded u) (hS : PropertyP.IsSobolevPiece I T.frame univ C) :
    ∃ K : ℝ≥0, ∀ w, S.pairs.IsSmooth w → S.distance w u ≤ 1 →
      eLpNorm (S.pairs.gradient fun x => w x - u x) 2 T.volume ≤ K * S.distance w u ∧
        eLpNorm (S.pairs.forms.gradient (S.pairs.gradient fun x => w x - u x)) 2 T.volume ≤
          K * S.distance w u := by
  obtain ⟨L, hL1, hL⟩ := exists_norm_covariantJet_le hu
  have hus := hu.isSmooth
  set A := (C + 1) * (2 + L)
  set B : ℝ≥0 := 2 + 2 * A * (A + (C + 1) * A ^ 2 * (3 + 2 * L))
  refine ⟨1 + 36 * L ^ 2 * B, fun w hw hN => ?_⟩
  have hvs : S.pairs.IsSmooth fun x => w x - u x := hw.sub hus
  have hDs := (isSmooth_covariantJet_snd_fst hw).sub (isSmooth_covariantJet_snd_fst hus)
  have hD₂ := ((stronglyMeasurable_covariantJet_snd_snd hw).sub
    (stronglyMeasurable_covariantJet_snd_snd hus)).aestronglyMeasurable (μ := T.volume)
  have i1 := eLpNorm_le_distance (norm_snd_fst_sub_le (S := S) w u)
  have i2 := eLpNorm_le_distance (norm_snd_snd_sub_le (S := S) w u)
  have h := eLpNorm_products_le (F := S.charged (MetricBundle.isSmooth_prod.1 hw).1)
    (v := fun x => w x - u x)
    (D := fun x => (S.covariantJet w x).snd.fst - (S.covariantJet u x).snd.fst)
    (D₂ := fun x => (S.covariantJet w x).snd.snd - (S.covariantJet u x).snd.snd) hτ hS
    (isSmooth_charged _ hvs) (isSmooth_forms_charged _ hDs) hD₂ hN
    (eLpNorm_le_distance (norm_fst_sub_le (S := S) w u)) i1 i2
    (fun x => (norm_gradient_charged_le hw hus x).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hL x).1 (norm_nonneg _))))
    (fun x => (norm_forms_gradient_charged_le hw hus x).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hL x).2.2 (norm_nonneg _))))
  have hm := hDs.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  have hm' := hvs.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  have hg := hm.norm.add hm'.norm
  have hh := hm'.norm.add (hm'.norm.pow 2)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hle (x : M) := norm_gradient_sub_le hL1' hw hus (hL x).1 (hL x).2.1
  have hc (a : ℝ) : 36 * (L : ℝ) ^ 2 * a ≤ (36 * L ^ 2 : ℝ≥0) * ‖a‖ := by
    push_cast
    exact mul_le_mul_of_nonneg_left (le_abs_self a) (by positivity)
  have j1 := eLpNorm_two_le (36 * L ^ 2) hm hg hh
    fun x => (hle x).1.trans (add_le_add le_rfl (hc _))
  have j2 := eLpNorm_two_le (36 * L ^ 2) hD₂ hg hh
    fun x => (hle x).2.trans (add_le_add le_rfl (hc _))
  have hB : S.distance w u + (36 * L ^ 2 : ℝ≥0) * (B * S.distance w u) =
      (1 + 36 * L ^ 2 * B : ℝ≥0) * S.distance w u := by
    push_cast
    ring
  exact ⟨j1.trans ((add_le_add i1 (mul_le_mul_right h _)).trans_eq hB),
    j2.trans ((add_le_add i2 (mul_le_mul_right h _)).trans_eq hB)⟩

/-- **Small pairs of class `L²_2` give near pairs.** -/
theorem exists_distance_le (hu : S.pairs.IsBounded u)
    (hS : PropertyP.IsSobolevPiece I T.frame univ C) : ∃ K : ℝ≥0,
      ∀ v w (J J' : S.pairs.secondJets), S.pairs.IsSecondJet J.1 v → S.pairs.IsSecondJet J'.1 w →
        ‖J‖ ≤ 1 → ‖J'‖ ≤ 1 → S.distance (u + v) (u + w) ≤ K * ‖J - J'‖ₑ := by
  obtain ⟨L, hL1, hL⟩ := exists_norm_covariantJet_le hu
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  refine ⟨1 + 18 * L ^ 2 * (2 + (3 * (C + 1) + 6 * (C + 1) ^ 3) * (2 * (C + 1))),
    fun v w J J' hJ hJ' h1 h1' => ?_⟩
  have hv := hJ.fst.isSmooth
  have hw := hJ'.fst.isSmooth
  have hz : S.pairs.IsSecondJet (J - J').1 fun x => v x - w x := by
    simpa [sub_eq_add_neg] using hJ.add (hJ'.smul (-1))
  have hzs := hz.fst.isSmooth
  have hg (x : M) : ‖S.pairs.gradient (u + w) x‖ ≤ L + ‖S.pairs.gradient w x‖ := by
    have h : S.pairs.gradient (u + w) x = S.pairs.gradient u x + S.pairs.gradient w x :=
      MetricBundle.gradient_add (hu.isSmooth.isDiffAt x) (hw.isDiffAt x)
    rw [h]
    exact norm_add_le_of_le (hL x).2.1 le_rfl
  have hle (x : M) := norm_covariantJet_sub_le_of_le (u := u + v) (v := u + w) hL1'
    (norm_nonneg (v x)) (norm_nonneg (w x)) (norm_nonneg (S.pairs.gradient w x))
    (hu.isSmooth.add hv) (hu.isSmooth.add hw) (x := x)
    (norm_add_le_of_le (hL x).1 le_rfl) (norm_add_le_of_le (hL x).1 le_rfl) (hg x)
  simp only [Pi.add_apply, add_sub_add_left_eq_sub] at hle
  have hc (a : ℝ) : 18 * (L : ℝ) ^ 2 * a ≤ (18 * L ^ 2 : ℝ≥0) * ‖a‖ := by
    push_cast
    exact mul_le_mul_of_nonneg_left (le_abs_self a) (by positivity)
  have m1 := hzs.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  have m2 := hzs.stronglyMeasurable_gradient.aestronglyMeasurable (μ := T.volume)
  have m3 := (MetricBundle.isSmooth_gradient hzs).stronglyMeasurable_gradient.aestronglyMeasurable
    (μ := T.volume)
  have m4 := hv.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  have m5 := hw.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  have m6 := hw.stronglyMeasurable_gradient.aestronglyMeasurable (μ := T.volume)
  have mg := m1.norm.add m2.norm
  have mh := (((m4.norm.add m5.norm).add m6.norm).add (m4.norm.pow 2)).add (m5.norm.pow 2)
  have h2 := eLpNorm_two_le (f := fun x => ‖S.covariantJet (u + v) x - S.covariantJet (u + w) x‖)
    (18 * L ^ 2) m3 mg mh fun x => (norm_norm _).trans_le
      ((hle x).trans (add_le_add le_rfl (hc _)))
  have hJ1 : ‖J‖ₑ ≤ 1 := (ofReal_norm J).symm.trans_le (ENNReal.ofReal_le_one.2 h1)
  have hJ1' : ‖J'‖ₑ ≤ 1 := (ofReal_norm J').symm.trans_le (ENNReal.ofReal_le_one.2 h1')
  have n1 := hz.eLpNorm_two_le
  have n2 := hz.eLpNorm_four_le hS
  have n3 := (hJ.eLpNorm_four_le hS).1.trans (mul_le_of_le_one_right' hJ1)
  have n4 := (hJ'.eLpNorm_four_le hS).1.trans (mul_le_of_le_one_right' hJ1')
  have n5 := (hJ'.eLpNorm_four_le hS).2.trans (mul_le_of_le_one_right' hJ1')
  have n6 := hJ.eLpNorm_norm_sq_le hS h1
  have n7 := hJ'.eLpNorm_norm_sq_le hS h1'
  have k1 := eLpNorm_add_le m1.norm m2.norm one_le_two
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have k2 := eLpNorm_add_le m1.norm m2.norm h4
  have k3 := (eLpNorm_add_le (((m4.norm.add m5.norm).add m6.norm).add (m4.norm.pow 2))
    (m5.norm.pow 2) h4).trans (add_le_add_left ((eLpNorm_add_le ((m4.norm.add m5.norm).add m6.norm)
      (m4.norm.pow 2) h4).trans (add_le_add_left ((eLpNorm_add_le (m4.norm.add m5.norm)
        m6.norm h4).trans (add_le_add_left (eLpNorm_add_le m4.norm m5.norm h4) _)) _)) _)
  simp only [eLpNorm_norm] at k1 k2 k3
  rw [distance_eq]
  refine h2.trans ((add_le_add n1.2.2 (mul_le_mul_right (add_le_add
    (k1.trans (add_le_add n1.1 n1.2.1)) (mul_le_mul' (k3.trans (add_le_add
      (add_le_add (add_le_add (add_le_add n3 n4) n5) n6) n7))
        (k2.trans (add_le_add n2.1 n2.2)))) _)).trans_eq ?_)
  push_cast
  ring

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Near pairs differ by a small pair of class `L²_2`.** -/
theorem exists_isSecondJet (hτ : IsSecondExhaustion T τ) (hu : S.pairs.IsBounded u)
    (hS : PropertyP.IsSobolevPiece I T.frame univ C) : ∃ K δ : ℝ≥0, 0 < δ ∧
      ∀ v, S.pairs.IsSmooth v → S.distance (u + v) u ≤ δ → ∃ J : S.pairs.secondJets,
        S.pairs.IsSecondJet J.1 v ∧ ‖J‖ₑ ≤ K * S.distance (u + v) u := by
  obtain ⟨K, hK⟩ := exists_eLpNorm_le hτ.toIsExhaustion hu hS
  refine ⟨1 + K + (K + K), 1, one_pos, fun v hv hN => ?_⟩
  have h0 : (fun x => (u + v) x - u x) = v := funext fun x => add_sub_cancel_left _ _
  have h1 : eLpNorm v 2 T.volume ≤ S.distance (u + v) u := by
    have h := eLpNorm_le_distance (norm_fst_sub_le (S := S) (u + v) u)
    rwa [h0] at h
  have h2 := hK (u + v) (hu.isSmooth.add hv) hN
  rw [h0] at h2
  have hN' : S.distance (u + v) u < ⊤ := hN.trans_lt ENNReal.one_lt_top
  have hKN := ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := K)) hN'
  obtain ⟨J, hJ⟩ := MetricBundle.exists_isSecondJet_of_memLp hτ hv
    ⟨hv.stronglyMeasurable.aestronglyMeasurable, h1.trans_lt hN'⟩
    ⟨hv.stronglyMeasurable_gradient.aestronglyMeasurable, h2.1.trans_lt hKN⟩
    ⟨(MetricBundle.isSmooth_gradient hv).stronglyMeasurable_gradient.aestronglyMeasurable,
      h2.2.trans_lt hKN⟩
  refine ⟨J, hJ, hJ.enorm_le.trans ((add_le_add (add_le_add h1 h2.1)
    (add_le_add h2.1 h2.2)).trans_eq ?_)⟩
  push_cast
  ring

end SpincBundle

end FurtherProofs.MonopoleKnot
