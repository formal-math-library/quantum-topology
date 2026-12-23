/-
Bounds of twisted connections in twisted gauges, on a closed framed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Calculus
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedMean

/-!
# Twisted gauges

Let twisted connections be bounded with all derivatives in gauges which are not twisted.  The
changes between such a gauge and its translates by the group are bounded, so along a subsequence
they are uniformly close to those of one member of the sequence.  The gauge relative to that member
is then nearly twisted, and its mean over the group is a twisted gauge in which the connections are
bounded.

## Main results

* `FurtherProofs.PropertyP.exists_subseq_twistedGauge`: the twisted gauges.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [Fintype ι] in
/-- The derivative of a gauge transformation in terms of the connections. -/
theorem frameDeriv_eq_of_gaugeTransform {u : M → ℍ[ℝ]} {A : ι → M → ℍ[ℝ]} {x : M} (hu : u x ≠ 0)
    (i : ι) : frameDeriv e i u x = u x * gaugeTransform e u A i x - A i x * u x := by
  rw [gaugeTransform, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hu, one_mul,
    one_mul, add_sub_cancel_left]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [Fintype ι] in
/-- **Normalisation.**  A twisted function without zeros, divided by its length, is a gauge
transformation. -/
theorem normalise_mem_gaugeGroup (ht : IsTwist e q) {a : M → ℍ[ℝ]}
    (ha : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ a) (ha0 : ∀ x, a x ≠ 0) (haq : IsTwisted q a) :
    (fun x => ‖a x‖⁻¹ • a x) ∈ gaugeGroup I q := by
  refine ⟨fun x => ?_, fun x => ?_, fun g x => ?_⟩
  · have h : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) (a x) :=
      ((contDiffAt_norm ℝ (ha0 x)).inv (norm_ne_zero_iff.2 (ha0 x))).smul contDiffAt_id
    exact h.contMDiffAt.comp x (ha x)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (ha0 x))]
  · have h : ‖a (g • x)‖ = ‖a x‖ := by
      rw [haq g x, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, one_mul, inv_one, mul_one]
    simp only [h, smul_mul_assoc, mul_smul_comm]
    rw [haq g x, mul_assoc, inv_mul_cancel₀ (ht.ne_zero g), mul_one]

omit [Fintype ι] in
/-- The transform of a connection by a normalised function. -/
theorem gaugeTransform_normalise (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    {A : ι → M → ℍ[ℝ]} (hA : IsConnection I q A) {a : M → ℍ[ℝ]}
    (ha : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ a) (ha0 : ∀ x, a x ≠ 0) (haq : IsTwisted q a) (i : ι) (x : M) :
    gaugeTransform e (fun y => ‖a y‖⁻¹ • a y) A i x = (gaugeTransform e a A i x).im := by
  have h1 := ((hA.gaugeTransform ht he (normalise_mem_gaugeGroup ht ha ha0 haq)) i).2.1 x
  rw [← eq_im h1]
  have hs : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => ‖a y‖⁻¹) x := by
    have h : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => ‖z‖⁻¹) (a x) :=
      (contDiffAt_norm ℝ (ha0 x)).inv (norm_ne_zero_iff.2 (ha0 x))
    exact (h.contMDiffAt.comp x (ha x)).mdifferentiableAt (by simp)
  have h2 := frameDeriv_fun_smul e i hs (ha.mdifferentiableAt (x := x) (by simp))
  have hn : ‖a x‖ ≠ 0 := norm_ne_zero_iff.2 (ha0 x)
  have h3 : gaugeTransform e (fun y => ‖a y‖⁻¹ • a y) A i x = gaugeTransform e a A i x +
      ((‖a x‖ * frameDeriv e i (fun y => ‖a y‖⁻¹) x : ℝ) : ℍ[ℝ]) := by
    have h4 : (‖a x‖⁻¹ • a x)⁻¹ = ‖a x‖ • (a x)⁻¹ := by
      refine inv_eq_of_mul_eq_one_left ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hn, inv_mul_cancel₀ (ha0 x), one_smul]
    have h5 : ∀ (s : ℝ) (v : ℍ[ℝ]), ‖a x‖ • (a x)⁻¹ * (s • v) = (‖a x‖ * s) • ((a x)⁻¹ * v) :=
      fun s v => smul_mul_smul_comm _ _ _ _
    rw [gaugeTransform, gaugeTransform, h2, h4, mul_add, h5, h5, mul_inv_cancel₀ hn, one_smul,
      inv_mul_cancel₀ (ha0 x), smul_mul_assoc, smul_mul_smul_comm, mul_inv_cancel₀ hn, one_smul,
      add_assoc, Algebra.smul_def, mul_one]
    rfl
  rw [h3, Quaternion.im_add, Quaternion.im_coe, add_zero]

variable [Finite G] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- **Twisted gauges.**  If twisted connections are bounded with all derivatives in any gauges, then
a subsequence is bounded with all derivatives in twisted gauges. -/
theorem exists_subseq_twistedGauge (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hE : finrank ℝ E = 3) {A : ℕ → ι → M → ℍ[ℝ]} (hA : ∀ n, IsConnection I q (A n))
    {h : ℕ → M → ℍ[ℝ]} (hh : ∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (h n)) (h1 : ∀ n x, ‖h n x‖ = 1)
    (hB : ∀ i, IsJetBounded e fun n => gaugeTransform e (h n) (A n) i) :
    ∃ (φ : ℕ → ℕ) (w : ℕ → M → ℍ[ℝ]), StrictMono φ ∧ (∀ n, w n ∈ gaugeGroup I q) ∧
      ∀ i, IsJetBounded e fun n => gaugeTransform e (w n) (A (φ n)) i := by
  have := Fintype.ofFinite G
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h0 : ∀ n x, h n x ≠ 0 := fun n x => norm_ne_zero_iff.1 (by simp [h1 n x])
  have hinv : ∀ n, IsJetBounded e fun (_ : ℕ) x => (h n x)⁻¹ := fun n =>
    (IsJetBounded.const (hh n)).inv he fun _ x => h1 n x
  have hd : ∀ {u : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u → MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) u :=
    fun hu => hu.mdifferentiable (by simp)
  -- the changes to the translated gauges
  set r : G → ℕ → M → ℍ[ℝ] := fun g n x => (h n x)⁻¹ * translate q g (h n) x with hr_def
  have hr1 : ∀ g n x, ‖r g n x‖ = 1 := fun g n x => by
    rw [hr_def]
    simp only [norm_mul, norm_inv, h1, norm_translate ht.ne_zero, inv_one, mul_one]
  have hr0 : ∀ g n x, r g n x ≠ 0 := fun g n x => norm_ne_zero_iff.1 (by simp [hr1 g n x])
  have hrs : ∀ g n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (r g n) := fun g n =>
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) ((hinv n).contMDiff 0)
      (ht.contMDiff_translate (hh n) g)
  have hhr : ∀ g n x, translate q g (h n) x = h n x * r g n x := fun g n x => by
    rw [hr_def]
    simp only [mul_inv_cancel_left₀ (h0 n x)]
  have hr : ∀ g, IsJetBounded e (r g) := fun g => by
    refine IsJetBounded.of_frameDeriv he hE (hrs g) (fun n x => (hr1 g n x).le) hB
      (fun i => ht.isJetBounded_translate he (hB i) g) fun i n x => ?_
    have h2 : gaugeTransform e (r g n) (gaugeTransform e (h n) (A n)) =
        gaugeTransform e (translate q g (h n)) (A n) := by
      rw [← gaugeTransform_mul (hd (hh n)) (hd (hrs g n)) (h0 n)]
      exact congrArg (fun u => gaugeTransform e u (A n)) (funext fun x => (hhr g n x).symm)
    rw [frameDeriv_eq_of_gaugeTransform (hr0 g n x) (A := gaugeTransform e (h n) (A n)), h2,
      ht.translate_gaugeTransform (hh n) (hA n i).2.2]
  -- along a subsequence they are close to those of one member
  obtain ⟨ψ, F, hψ, hF, hlim⟩ := exists_subseq_tendsto he hr
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) he hE
  have h2 : ∀ g, ∀ᶠ n in atTop, ∀ x, ‖r g (ψ n) x - F g x‖ < 1 / 16 := fun g => by
    have h2 := (hlim g 2).const_mul K
    rw [mul_zero] at h2
    filter_upwards [h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with n hn x
    exact (hK _ ((hrs g _).sub (hF g)) x).trans_lt hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 h2)
  set φ : ℕ → ℕ := fun n => ψ (n + N) with hφ_def
  have hφ : StrictMono φ := fun a b hab => hψ (Nat.add_lt_add_right hab N)
  have h3 : ∀ g n x, ‖r g (φ n) x - r g (φ 0) x‖ ≤ 1 / 8 := fun g n x => by
    have h3 := hN (n + N) (Nat.le_add_left N n) g x
    have h4 := hN (0 + N) (Nat.le_add_left N 0) g x
    have h5 := norm_sub_le (r g (φ n) x - F g x) (r g (φ 0) x - F g x)
    rw [sub_sub_sub_cancel_right] at h5
    exact h5.trans (by simp only [hφ_def]; linarith)
  -- the relative gauge and its mean
  set k : M → ℍ[ℝ] := fun x => (h (φ 0) x)⁻¹ with hk_def
  have hks : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ k := (hinv (φ 0)).contMDiff 0
  have hk0 : ∀ x, k x ≠ 0 := fun x => inv_ne_zero (h0 _ x)
  set T : ℕ → M → ℍ[ℝ] := fun n x => (Fintype.card G : ℝ)⁻¹ •
    ∑ g : G, h (φ 0) x * (r g (φ n) x * ((r g (φ 0) x)⁻¹ * k x)) with hT_def
  have hT : IsJetBounded e T := by
    have h4 : ∀ g ∈ (Finset.univ : Finset G), IsJetBounded e fun n x =>
        h (φ 0) x * (r g (φ n) x * ((r g (φ 0) x)⁻¹ * k x)) := fun g _ =>
      (IsJetBounded.const (hh (φ 0))).mul he hE (((hr g).comp φ).mul he hE
        (((IsJetBounded.const (hrs g (φ 0))).inv he fun _ x => hr1 g _ x).mul he hE
          (IsJetBounded.const hks)))
    have h5 := (IsJetBounded.sum he h4).clm he
      ((Fintype.card G : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ])
    simpa only [hT_def, Finset.sum_apply, smul_apply, ContinuousLinearMap.id_apply] using h5
  have hT1 : ∀ n x, ‖T n x - 1‖ ≤ 1 / 8 := fun n x => by
    have h4 : T n x - 1 = (Fintype.card G : ℝ)⁻¹ • ∑ g : G,
        h (φ 0) x * ((r g (φ n) x - r g (φ 0) x) * ((r g (φ 0) x)⁻¹ * k x)) := by
      have h5 : ∀ g : G, h (φ 0) x * ((r g (φ n) x - r g (φ 0) x) * ((r g (φ 0) x)⁻¹ * k x)) =
          h (φ 0) x * (r g (φ n) x * ((r g (φ 0) x)⁻¹ * k x)) - 1 := fun g => by
        rw [sub_mul, mul_inv_cancel_left₀ (hr0 g _ x), mul_sub, mul_inv_cancel₀ (h0 _ x)]
      simp only [h5, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hG, one_smul]
    rw [h4, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 / 8) fun g _ => ?_).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ]))
    simp only [norm_mul, norm_inv, h1, hr1, hk_def, inv_one, mul_one, one_mul]
    exact h3 g n x
  have hT0 : ∀ n x, 7 / 8 ≤ ‖T n x‖ := fun n x => by
    have h4 := norm_sub_norm_le (1 : ℍ[ℝ]) (T n x)
    rw [norm_one, norm_sub_rev] at h4
    linarith [hT1 n x]
  have hT' : ∀ n x, T n x ≠ 0 := fun n x => norm_pos_iff.1 (by linarith [hT0 n x])
  have hT2 : ∀ n, twistedMean q (h (φ n) * k) = h (φ n) * k * T n := fun n => funext fun x => by
    have h4 : ∀ g, translate q g k x = (r g (φ 0) x)⁻¹ * k x := fun g => by
      rw [show translate q g k x = (translate q g (h (φ 0)) x)⁻¹ by
        simp only [translate, hk_def, mul_inv_rev, inv_inv, mul_assoc], hhr, mul_inv_rev]
    have h5 : ∀ g, translate q g (h (φ n) * k) x =
        h (φ n) x * (r g (φ n) x * ((r g (φ 0) x)⁻¹ * k x)) := fun g =>
      (translate_mul ht.ne_zero g x).trans (by rw [h4, hhr, mul_assoc])
    have h6 : ∀ v, k x * (h (φ 0) x * v) = v := fun v => inv_mul_cancel_left₀ (h0 (φ 0) x) v
    simp only [twistedMean, h5, hT_def, Pi.mul_apply, mul_smul_comm, Finset.mul_sum, mul_assoc, h6]
  -- the twisted gauge
  have hfs : ∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (h (φ n) * k) := fun n =>
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hh (φ n)) hks
  have hf0 : ∀ n x, (h (φ n) * k) x ≠ 0 := fun n x => mul_ne_zero (h0 _ x) (hk0 x)
  have ha0 : ∀ n x, twistedMean q (h (φ n) * k) x ≠ 0 := fun n x => by
    rw [hT2]
    exact mul_ne_zero (hf0 n x) (hT' n x)
  refine ⟨φ, fun n x => ‖twistedMean q (h (φ n) * k) x‖⁻¹ • twistedMean q (h (φ n) * k) x, hφ,
    fun n => normalise_mem_gaugeGroup ht (ht.contMDiff_twistedMean (hfs n)) (ha0 n)
      (ht.isTwisted_twistedMean _), fun i => ?_⟩
  have hC : IsJetBounded e fun n => gaugeTransform e (h (φ n) * k) (A (φ n)) i := by
    have h4 : ∀ n, gaugeTransform e (h (φ n) * k) (A (φ n)) i = (fun x =>
        h (φ 0) x * (gaugeTransform e (h (φ n)) (A (φ n)) i x * k x)) + fun x =>
          h (φ 0) x * frameDeriv e i k x := fun n => funext fun x => by
      rw [gaugeTransform_mul (hd (hh _)) (hd hks) (h0 _), gaugeTransform, hk_def]
      simp only [inv_inv, mul_assoc, Pi.add_apply]
    simp only [h4]
    have h5 : IsJetBounded e fun _ : ℕ => k := IsJetBounded.const hks
    exact ((IsJetBounded.const (hh (φ 0))).mul he hE (((hB i).comp φ).mul he hE h5)).add he
      ((IsJetBounded.const (hh (φ 0))).mul he hE (h5.frameDeriv he i))
  refine IsJetBounded.of_smul he hE (ρ := fun n x => ‖T n x‖ ^ 2) ?_
    (fun n x => by nlinarith [hT0 n x]) (fun n => ?_) ?_
  · have h4 := hT.bilin he hE (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hT
    have h5 : ∀ n x, ‖T n x‖ ^ 2 = (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) (T n x) (T n x) :=
      fun n x => (real_inner_self_eq_norm_sq _).symm
    simpa only [h5] using h4
  · exact ((hA (φ n)).gaugeTransform ht he (normalise_mem_gaugeGroup ht
      (ht.contMDiff_twistedMean (hfs n)) (ha0 n) (ht.isTwisted_twistedMean _)) i).1
  · have h4 := ((((hT.clm he conjugation).mul he hE (hC.mul he hE hT)).add he
      ((hT.clm he conjugation).mul he hE (hT.frameDeriv he i))).clm he imaginaryPart)
    have h5 : ∀ v : ℍ[ℝ], v ≠ 0 → ∀ c : ℍ[ℝ], ‖v‖ ^ 2 • (v⁻¹ * c) = star v * c := fun v hv c => by
      rw [← smul_mul_assoc]
      congr 1
      rw [← mul_left_inj' hv, smul_mul_assoc, inv_mul_cancel₀ hv, Quaternion.star_mul_self,
        Quaternion.normSq_eq_norm_mul_self, sq, Algebra.smul_def, mul_one]
      rfl
    convert h4 using 3 with n x
    rw [gaugeTransform_normalise ht he (hA _) (ht.contMDiff_twistedMean (hfs n)) (ha0 n)
      (ht.isTwisted_twistedMean _), hT2, gaugeTransform_mul (hd (hfs n)) (hd (hT.contMDiff n))
        (hf0 n), gaugeTransform, ← imaginaryPart_apply, ← map_smul, smul_add, mul_assoc,
      h5 _ (hT' n x), h5 _ (hT' n x)]
    rfl

end FurtherProofs.PropertyP
