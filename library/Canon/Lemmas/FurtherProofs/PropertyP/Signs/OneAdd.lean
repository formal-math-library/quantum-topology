/-
The sign of the determinant of the identity plus a compact operator.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Approximable
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.FiniteRank
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Instances.Sign

/-!
# The sign of the determinant of `1 + K`

For a limit `K` of operators of finite rank with `1 + K` invertible, all operators `A` of finite
rank near `K` give determinants of `1 + A` of one sign.

## Main definitions and results

* `FurtherProofs.PropertyP.signOneAdd K`: this sign.
* `FurtherProofs.PropertyP.signOneAdd_mul`: it is multiplicative.
* `FurtherProofs.PropertyP.signOneAdd_comp_comm`: `1 + K L` and `1 + L K` have the same sign.
* `FurtherProofs.PropertyP.signOneAdd_eq_of_mem_ball`: it is locally constant.
* `FurtherProofs.PropertyP.signOneAdd_eq_one`: it is `1` if `K` commutes with a complex
  structure.
-/

open Filter Topology Set

namespace FurtherProofs.PropertyP

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The sign of the determinant of `1 + A` does not change along a segment of operators of finite
rank for which `1 + A` is injective. -/
theorem sign_detOneAdd_eq {A B : E →L[ℝ] E} (hA : A ∈ finiteRank E E) (hB : B ∈ finiteRank E E)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x + (A x + t • (B x - A x)) = 0 → x = 0) :
    SignType.sign (detOneAdd A.toLinearMap) = SignType.sign (detOneAdd B.toLinearMap) := by
  rw [mem_finiteRank_iff] at hA hB
  set W := A.range ⊔ B.range with hW
  set C : ℝ → E →ₗ[ℝ] E := fun t => A + t • (B - A : E →ₗ[ℝ] E) with hC
  have hCW : ∀ t x, C t x ∈ W := fun t x => add_mem (le_sup_left (a := A.range) ⟨x, rfl⟩)
    (W.smul_mem t (sub_mem (le_sup_right (b := B.range) ⟨x, rfl⟩)
      (le_sup_left (a := A.range) ⟨x, rfl⟩)))
  have hr : ∀ t, (C t).range ≤ W := by
    rintro t _ ⟨x, rfl⟩
    exact hCW t x
  have hfin : ∀ t, FiniteDimensional ℝ (C t).range := fun t =>
    Submodule.finiteDimensional_of_le (hr t)
  have hm : ∀ t, ∀ x ∈ W, (LinearMap.id + C t : E →ₗ[ℝ] E) x ∈ W :=
    fun t x hx => add_mem hx (hCW t x)
  have hdet : ∀ t, detOneAdd (C t) = LinearMap.det
      (((LinearMap.id + C 0).restrict (hm 0)) + t • ((B - A : E →ₗ[ℝ] E).restrict
        (p := W) (q := W) fun x _ => sub_mem (le_sup_right (b := B.range) ⟨x, rfl⟩)
          (le_sup_left (a := A.range) ⟨x, rfl⟩))) := fun t => by
    rw [← det_restrict_eq_detOneAdd (C t) (hr t) (hm t)]
    congr 1
    ext x
    simp [hC, add_assoc]
  have hcont : Continuous fun t => detOneAdd (C t) := by
    simp_rw [hdet, ← LinearMap.det_toMatrix (Module.finBasis ℝ W), map_add, map_smul]
    fun_prop
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, detOneAdd (C t) ≠ 0 := fun t ht =>
    detOneAdd_ne_zero_iff.2 fun x hx => h t ht x (by simpa [hC] using hx)
  have hsign : ContinuousOn (fun t => SignType.sign (detOneAdd (C t))) (Icc 0 1) := fun t ht =>
    (ContinuousAt.comp (f := fun t => detOneAdd (C t)) (continuousAt_sign_of_ne_zero (hne t ht))
      hcont.continuousAt).continuousWithinAt
  have := isPreconnected_Icc.constant hsign (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  simpa [hC] using this

/-- The sign of the determinant of `1 + K` for a limit `K` of operators of finite rank with
`1 + K` invertible: that of `1 + A` for all operators `A` of finite rank near `K`. -/
noncomputable def signOneAdd (K : E →L[ℝ] E) : ℤ :=
  limUnder (𝓝[finiteRank E E] K) fun A => (SignType.sign (detOneAdd A.toLinearMap) : ℤ)

theorem exists_pos_le_norm {T : E →L[ℝ] F} (hT : T.IsInvertible) :
    ∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖T x‖ := by
  refine ⟨(‖T.inverse‖ + 1)⁻¹, by positivity, fun x => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ‖x‖ = ‖T.inverse (T x)‖ := by rw [hT.inverse_apply_self]
    _ ≤ ‖T.inverse‖ * ‖T x‖ := T.inverse.le_opNorm _
    _ ≤ (‖T.inverse‖ + 1) * ‖T x‖ := by gcongr; linarith

/-- Near `K` the operators of finite rank have the sign of `K`. -/
theorem sign_detOneAdd_eq_signOneAdd {K A : E →L[ℝ] E} (hK : K ∈ approximable E E) {c : ℝ}
    (hc : ∀ x, c * ‖x‖ ≤ ‖x + K x‖) (hA : A ∈ finiteRank E E) (hAK : A ∈ Metric.ball K c) :
    (SignType.sign (detOneAdd A.toLinearMap) : ℤ) = signOneAdd K ∧
      detOneAdd A.toLinearMap ≠ 0 := by
  have hinj : ∀ B ∈ Metric.ball K c, ∀ x, x + B x = 0 → x = 0 := fun B hB x hx => by
    by_contra h
    have h1 : x + K x = -((B - K) x) := by
      rw [eq_neg_iff_add_eq_zero, ← hx, sub_apply]
      abel
    have h2 := (hc x).trans_eq (congrArg norm h1)
    rw [norm_neg] at h2
    exact absurd (h2.trans ((B - K).le_opNorm x))
      (not_le.2 (mul_lt_mul_of_pos_right (mem_ball_iff_norm.1 hB) (norm_pos_iff.2 h)))
  have hev : ∀ B ∈ finiteRank E E, B ∈ Metric.ball K c →
      (SignType.sign (detOneAdd B.toLinearMap) : ℤ) = SignType.sign (detOneAdd A.toLinearMap) :=
    fun B hB hBK => congrArg _ <| sign_detOneAdd_eq hB hA fun t ht x hx =>
      hinj _ ((convex_ball K c).add_smul_sub_mem hBK hAK ht) x hx
  rw [mem_finiteRank_iff] at hA
  refine ⟨?_, detOneAdd_ne_zero_iff.2 (hinj A hAK)⟩
  have : (𝓝[(finiteRank E E : Set (E →L[ℝ] E))] K).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hK
  refine (Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (Metric.pos_of_mem_ball hAK)))] with B hB hB'
  exact (hev B hB hB').symm

/-- Near `K` the operators of finite rank have the sign of `K`. -/
theorem eventually_sign_detOneAdd_eq {K : E →L[ℝ] E} (hK : K ∈ approximable E E)
    (hK' : (.id ℝ E + K : E →L[ℝ] E).IsInvertible) :
    ∀ᶠ A in 𝓝[finiteRank E E] K, (SignType.sign (detOneAdd A.toLinearMap) : ℤ) = signOneAdd K ∧
      detOneAdd A.toLinearMap ≠ 0 := by
  obtain ⟨c, hc, h⟩ := exists_pos_le_norm hK'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hc))] with A hA hA'
  exact sign_detOneAdd_eq_signOneAdd hK h hA hA'

theorem nhdsWithin_finiteRank_neBot {K : E →L[ℝ] F} (hK : K ∈ approximable E F) :
    (𝓝[(finiteRank E F : Set (E →L[ℝ] F))] K).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 hK

theorem signOneAdd_of_finiteRank {A : E →L[ℝ] E} (hA : A ∈ finiteRank E E)
    (hA' : (.id ℝ E + A : E →L[ℝ] E).IsInvertible) :
    signOneAdd A = SignType.sign (detOneAdd A.toLinearMap) := by
  obtain ⟨c, hc, h⟩ := exists_pos_le_norm hA'
  exact (sign_detOneAdd_eq_signOneAdd (finiteRank_le_approximable hA) h hA
    (Metric.mem_ball_self hc)).1.symm

@[simp]
theorem signOneAdd_zero : signOneAdd (0 : E →L[ℝ] E) = 1 := by
  rw [signOneAdd_of_finiteRank (zero_mem _) ⟨.refl ℝ E, by ext; simp⟩]
  simp

theorem signOneAdd_eq_one_or {K : E →L[ℝ] E} (hK : K ∈ approximable E E)
    (hK' : (.id ℝ E + K : E →L[ℝ] E).IsInvertible) : signOneAdd K = 1 ∨ signOneAdd K = -1 := by
  have := nhdsWithin_finiteRank_neBot hK
  obtain ⟨A, hA, hA'⟩ := (eventually_sign_detOneAdd_eq hK hK').exists
  rw [← hA]
  rcases lt_or_gt_of_ne hA' with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

/-- The sign of a perturbation of rank one. -/
theorem signOneAdd_smulRight {φ : E →L[ℝ] ℝ} {v : E}
    (h : (.id ℝ E + φ.smulRight v : E →L[ℝ] E).IsInvertible) :
    signOneAdd (φ.smulRight v) = SignType.sign (1 + φ v) := by
  have h1 : (φ.smulRight v).toLinearMap =
      (LinearMap.toSpanSingleton ℝ E v) ∘ₗ φ.toLinearMap := by
    ext
    simp
  rw [signOneAdd_of_finiteRank (smulRight_mem_finiteRank φ v) h, h1, detOneAdd_comp]
  congr 2
  rw [LinearMap.det_ring]
  simp

/-- The sign is locally constant. -/
theorem signOneAdd_eq_of_mem_ball {K L : E →L[ℝ] E} (hK : K ∈ approximable E E)
    (hL : L ∈ approximable E E) {c : ℝ} (hc : ∀ x, c * ‖x‖ ≤ ‖x + K x‖)
    (hKL : L ∈ Metric.ball K c) : signOneAdd L = signOneAdd K := by
  have h : ∀ x, (c - ‖L - K‖) * ‖x‖ ≤ ‖x + L x‖ := fun x => by
    have h1 : x + K x = (x + L x) - (L - K) x := by
      rw [sub_apply]
      abel
    have h2 := (hc x).trans_eq (congrArg norm h1)
    linarith [norm_sub_le (x + L x) ((L - K) x), (L - K).le_opNorm x]
  obtain ⟨A, ⟨hAK, hAL⟩, hA⟩ := mem_closure_iff_nhds.1 hL _ (inter_mem
    (Metric.isOpen_ball.mem_nhds hKL) (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (sub_pos.2 (mem_ball_iff_norm.1 hKL)))))
  exact (sign_detOneAdd_eq_signOneAdd hL h hA hAL).1.symm.trans
    (sign_detOneAdd_eq_signOneAdd hK hc hA hAK).1

/-- The sign is multiplicative. -/
theorem signOneAdd_mul {K L : E →L[ℝ] E} (hK : K ∈ approximable E E)
    (hK' : (.id ℝ E + K : E →L[ℝ] E).IsInvertible) (hL : L ∈ approximable E E)
    (hL' : (.id ℝ E + L : E →L[ℝ] E).IsInvertible) :
    signOneAdd (K + L + K ∘L L) = signOneAdd K * signOneAdd L := by
  have hM : K + L + K ∘L L ∈ approximable E E :=
    add_mem (add_mem hK hL) (comp_mem_approximable K hL)
  have hM' : (.id ℝ E + (K + L + K ∘L L) : E →L[ℝ] E).IsInvertible := by
    convert hK'.comp hL' using 1
    ext x
    simp
    abel
  have := nhdsWithin_finiteRank_neBot hK
  have := nhdsWithin_finiteRank_neBot hL
  set φ : (E →L[ℝ] E) × (E →L[ℝ] E) → E →L[ℝ] E := fun p => p.1 + p.2 + p.1 ∘L p.2
  have hφ : ∀ p : (E →L[ℝ] E) × (E →L[ℝ] E), p.1 ∈ finiteRank E E → p.2 ∈ finiteRank E E →
      φ p ∈ finiteRank E E := fun p h1 h2 => add_mem (add_mem h1 h2) (comp_mem_finiteRank _ h2)
  have hlim : Tendsto φ (𝓝[(finiteRank E E : Set (E →L[ℝ] E))] K ×ˢ
      𝓝[(finiteRank E E : Set (E →L[ℝ] E))] L)
      (𝓝[(finiteRank E E : Set (E →L[ℝ] E))] (K + L + K ∘L L)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous φ := by fun_prop
      exact (h.tendsto (K, L)).mono_left
        ((Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans_eq nhds_prod_eq.symm)
    · filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
      exact hφ p hp.1 hp.2
  obtain ⟨p, ⟨⟨h1, h1'⟩, h2, h2'⟩, h3, -⟩ :=
    ((((eventually_sign_detOneAdd_eq hK hK').and self_mem_nhdsWithin).prod_mk
      ((eventually_sign_detOneAdd_eq hL hL').and self_mem_nhdsWithin)).and
      (hlim.eventually (eventually_sign_detOneAdd_eq hM hM'))).exists
  have := mem_finiteRank_iff.1 h1'
  have := mem_finiteRank_iff.1 h2'
  rw [← h1.1, ← h2.1, ← h3]
  have : (φ p).toLinearMap = p.1.toLinearMap + p.2.toLinearMap +
      p.1.toLinearMap ∘ₗ p.2.toLinearMap := rfl
  rw [this, detOneAdd_mul, sign_mul]
  simp

/-- The signs of `1 + K L` and of `1 + L K` agree. -/
theorem signOneAdd_comp_comm {K : E →L[ℝ] F} {L : F →L[ℝ] E} (hK : K ∈ approximable E F)
    (h : (.id ℝ F + K ∘L L : F →L[ℝ] F).IsInvertible)
    (h' : (.id ℝ E + L ∘L K : E →L[ℝ] E).IsInvertible) :
    signOneAdd (K ∘L L) = signOneAdd (L ∘L K) := by
  have := nhdsWithin_finiteRank_neBot hK
  have h1 : Tendsto (fun A : E →L[ℝ] F => A ∘L L) (𝓝[(finiteRank E F : Set (E →L[ℝ] F))] K)
      (𝓝[(finiteRank F F : Set (F →L[ℝ] F))] (K ∘L L)) :=
    (Continuous.continuousWithinAt (by fun_prop)).tendsto_nhdsWithin
      fun _ hA => mem_finiteRank_comp hA L
  have h2 : Tendsto (fun A : E →L[ℝ] F => L ∘L A) (𝓝[(finiteRank E F : Set (E →L[ℝ] F))] K)
      (𝓝[(finiteRank E E : Set (E →L[ℝ] E))] (L ∘L K)) :=
    (Continuous.continuousWithinAt (by fun_prop)).tendsto_nhdsWithin
      fun _ hA => comp_mem_finiteRank L hA
  obtain ⟨A, ⟨⟨hA1, -⟩, hA2, -⟩, hA⟩ :=
    (((h1.eventually (eventually_sign_detOneAdd_eq (mem_approximable_comp hK L) h)).and
      (h2.eventually (eventually_sign_detOneAdd_eq (comp_mem_approximable L hK) h'))).and
      self_mem_nhdsWithin).exists
  have := mem_finiteRank_iff.1 hA
  rw [← hA1, ← hA2, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    detOneAdd_comp_comm]

/-- The sign of a direct sum. -/
theorem signOneAdd_prodMap {K : E →L[ℝ] E} {L : F →L[ℝ] F} (hK : K ∈ approximable E E)
    (hK' : (.id ℝ E + K : E →L[ℝ] E).IsInvertible) (hL : L ∈ approximable F F)
    (hL' : (.id ℝ F + L : F →L[ℝ] F).IsInvertible) :
    signOneAdd (K.prodMap L) = signOneAdd K * signOneAdd L := by
  have := nhdsWithin_finiteRank_neBot hK
  have := nhdsWithin_finiteRank_neBot hL
  have hcont : Continuous fun p : (E →L[ℝ] E) × (F →L[ℝ] F) => p.1.prodMap p.2 :=
    continuous_fst.prod_mapL ℝ continuous_snd
  have hM : K.prodMap L ∈ approximable (E × F) (E × F) := prodMap_mem_approximable hK hL
  have hM' : (.id ℝ (E × F) + K.prodMap L : E × F →L[ℝ] E × F).IsInvertible := by
    obtain ⟨e, he⟩ := hK'
    obtain ⟨f, hf⟩ := hL'
    refine ⟨e.prodCongr f, ?_⟩
    ext x
    · simpa using DFunLike.congr_fun he x
    · simp
    · simp
    · simpa using DFunLike.congr_fun hf x
  have hlim : Tendsto (fun p : (E →L[ℝ] E) × (F →L[ℝ] F) => p.1.prodMap p.2)
      (𝓝[(finiteRank E E : Set (E →L[ℝ] E))] K ×ˢ 𝓝[(finiteRank F F : Set (F →L[ℝ] F))] L)
      (𝓝[(finiteRank (E × F) (E × F) : Set (E × F →L[ℝ] E × F))] (K.prodMap L)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (hcont.tendsto (K, L)).mono_left
        ((Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans_eq nhds_prod_eq.symm)
    · filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
      exact prodMap_mem_finiteRank hp.1 hp.2
  obtain ⟨p, ⟨⟨h1, h1'⟩, h2, h2'⟩, h3, -⟩ :=
    ((((eventually_sign_detOneAdd_eq hK hK').and self_mem_nhdsWithin).prod_mk
      ((eventually_sign_detOneAdd_eq hL hL').and self_mem_nhdsWithin)).and
      (hlim.eventually (eventually_sign_detOneAdd_eq hM hM'))).exists
  have := mem_finiteRank_iff.1 h1'
  have := mem_finiteRank_iff.1 h2'
  rw [← h1.1, ← h2.1, ← h3]
  have : (p.1.prodMap p.2).toLinearMap = p.1.toLinearMap.prodMap p.2.toLinearMap := rfl
  rw [this, detOneAdd_prodMap, sign_mul]
  simp

/-- The sign of `1 + K` is positive if `K` commutes with a complex structure. -/
theorem signOneAdd_eq_one {J K : E →L[ℝ] E} (hJ : J ∘L J = -.id ℝ E) (hJK : K ∘L J = J ∘L K)
    (hK : K ∈ approximable E E) (hK' : (.id ℝ E + K : E →L[ℝ] E).IsInvertible) :
    signOneAdd K = 1 := by
  have := nhdsWithin_finiteRank_neBot hK
  have hK2 : (2⁻¹ : ℝ) • (K - J ∘L K ∘L J) = K := by
    rw [hJK, ← ContinuousLinearMap.comp_assoc, hJ]
    ext x
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, sub_neg_eq_add, smul_add, ← add_smul]
    norm_num
  have h1 : Tendsto (fun A : E →L[ℝ] E => (2⁻¹ : ℝ) • (A - J ∘L A ∘L J))
      (𝓝[(finiteRank E E : Set (E →L[ℝ] E))] K) (𝓝[(finiteRank E E : Set (E →L[ℝ] E))] K) := by
    have h : Continuous fun A : E →L[ℝ] E => (2⁻¹ : ℝ) • (A - J ∘L A ∘L J) := by fun_prop
    have := h.continuousWithinAt (s := (finiteRank E E : Set (E →L[ℝ] E))) (x := K)
      |>.tendsto_nhdsWithin (t := (finiteRank E E : Set (E →L[ℝ] E))) fun A hA =>
        Submodule.smul_mem _ _ (sub_mem hA (comp_mem_finiteRank J (mem_finiteRank_comp hA J)))
    rwa [hK2] at this
  obtain ⟨A, hA, hA'⟩ := (h1.eventually (eventually_sign_detOneAdd_eq hK hK')).exists
  rw [← hA]
  have hpos : 0 ≤ detOneAdd ((2⁻¹ : ℝ) • (A - J ∘L A ∘L J)).toLinearMap := by
    refine detOneAdd_nonneg (J := J.toLinearMap) ?_ ?_
    · ext x
      exact DFunLike.congr_fun hJ x
    · ext x
      have h := fun y => DFunLike.congr_fun hJ y
      simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply] at h
      simp [h, add_comm]
  rw [sign_pos (lt_of_le_of_ne hpos (Ne.symm hA'))]
  rfl

end FurtherProofs.PropertyP
