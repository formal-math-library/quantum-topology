/-
Difference quotients of transports.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TransportFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Section
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback

/-!
# Difference quotients of transports

Let `A + w n` and `A + w' n` be connections which tend to `A` with their first derivatives, and let
`x n` and `x' n` be points which tend to a point `x`.  If the difference quotients
`t n (w n - w' n)` and `t n (x n - x' n)` tend to a form and to a tangent vector, then those of the
transports from a base point to the points tend to the derivative of the transport in the form and
in the vector.

## Main results

* `FurtherProofs.PropertyP.PathSystem.tendsto_smul_holonomy_sub`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {D : Type*} {𝓕 : Filter D}

/-- Difference quotients of a strictly differentiable map. -/
theorem _root_.HasStrictFDerivAt.tendsto_smul_sub {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {f' : X →L[ℝ] Y} {x : X}
    (hf : HasStrictFDerivAt f f' x) {a b : D → X} {t : D → ℝ} {v : X} (ha : Tendsto a 𝓕 (𝓝 x))
    (hb : Tendsto b 𝓕 (𝓝 x)) (h : Tendsto (fun n => t n • (a n - b n)) 𝓕 (𝓝 v)) :
    Tendsto (fun n => t n • (f (a n) - f (b n))) 𝓕 (𝓝 (f' v)) := by
  have h1 := (hf.isLittleO.comp_tendsto (ha.prodMk_nhds hb))
  have h2 : (fun n => t n • (f (a n) - f (b n) - f' (a n - b n))) =o[𝓕] fun _ => (1 : ℝ) :=
    ((Asymptotics.isBigO_refl t 𝓕).smul_isLittleO h1).trans_isBigO (h.isBigO_one ℝ)
  have h3 := ((Asymptotics.isLittleO_one_iff ℝ).1 h2).add ((f'.continuous.tendsto v).comp h)
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply, map_smul, ← smul_add, sub_add_cancel]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative of a function along a smooth map is bounded by the derivatives along the
frame. -/
theorem exists_norm_fderiv_comp_le (he : IsLocalFrameOn I E ∞ e univ) {p : P → M} {W Q : Set P}
    (hW : IsOpen W) (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p W) (hQ : IsCompact Q) (hQW : Q ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : M → ℍ[ℝ]), ∀ z ∈ Q, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f (p z) →
      ∀ ε, 0 ≤ ε → (∀ j, ‖frameDeriv e j f (p z)‖ ≤ ε) → ‖fderiv ℝ (f ∘ p) z‖ ≤ C * ε := by
  classical
  set c : ι → P → P →L[ℝ] ℝ := fun j z =>
    realPart ∘L formPullback he p (fun k _ => if k = j then (1 : ℍ[ℝ]) else 0) z
  have hc : ∀ j z v, c j z v = he.coeff j (p z) (mfderiv 𝓘(ℝ, P) I p z v) := fun j z v => by
    simp [c, formPullback_apply, smul_ite]
  choose C hC using fun j => hQ.exists_bound_of_continuousOn (f := c j)
    (continuousOn_const.clm_comp ((contDiffOn_formPullback hW hp
      fun k => contMDiff_const).continuousOn.mono hQW))
  refine ⟨∑ j, |C j|, Finset.sum_nonneg fun j _ => abs_nonneg _, fun f z hz hf ε hε0 hε => ?_⟩
  have hpz : MDifferentiableAt 𝓘(ℝ, P) I p z :=
    (hp.contMDiffAt (hW.mem_nhds (hQW hz))).mdifferentiableAt (by simp)
  have h1 : ∀ v, fderiv ℝ (f ∘ p) z v = ∑ j, c j z v • frameDeriv e j f (p z) := fun v => by
    have h := mfderiv_comp z hf hpz
    rw [mfderiv_eq_fderiv] at h
    refine (DFunLike.congr_fun h v).trans ?_
    refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f (p z)) (eq_sum_coeff he _)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (by rw [hc]; rfl)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Finset.sum_nonneg fun j _ =>
    abs_nonneg _) hε0) fun v => ?_
  rw [h1, mul_right_comm, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_mul (((c j z).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((hC j z hz).trans (le_abs_self _)) (norm_nonneg v))) (hε j) (norm_nonneg _) (by positivity)

variable [FiniteDimensional ℝ P] {G : Type*} [Group G] [MulAction G M] {x₀ : M}
  {γ : PathSystem e G x₀} {ψ : P → M} {O : Set M}

namespace PathSystem

/-- Small forms give small functions on the unit interval, which are Lipschitz in the end point if
the derivatives of the form are small. -/
theorem exists_norm_along_le (he : IsLocalFrameOn I E ∞ e univ) {ρ : ℝ} (hρ : 0 < ρ)
    (hψ : ContMDiffOn 𝓘(ℝ, P) I ∞ ψ (Metric.ball 0 ρ)) (hx : MapsTo ψ (Metric.ball 0 ρ) γ.source)
    (hO : ∀ x ∈ γ.source, ∀ s, γ.point (s, x) ∈ O) :
    ∃ (C : ℝ) (K : Set M), 0 ≤ C ∧ IsCompact K ∧ K ⊆ O ∧ ∀ (a : ι → M → ℍ[ℝ]) (ε : ℝ),
      0 ≤ ε → (∀ i, ∀ x ∈ K, ‖a i x‖ ≤ ε) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Metric.closedBall 0 (ρ / 2), ‖γ.along a (ψ v) s‖ ≤ C * ε) ∧
        ((∀ i, ∀ x ∈ K, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) x ∧
            ∀ j, ‖frameDeriv e j (a i) x‖ ≤ ε) →
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Metric.closedBall 0 (ρ / 2),
            ∀ v' ∈ Metric.closedBall 0 (ρ / 2),
              ‖γ.along a (ψ v) s - γ.along a (ψ v') s‖ ≤ C * ε * ‖v - v'‖) := by
  have := FiniteDimensional.complete ℝ E
  set W : Set (ℝ × P) := univ ×ˢ Metric.ball 0 ρ
  have hW : IsOpen W := isOpen_univ.prod Metric.isOpen_ball
  set Q : Set (ℝ × P) := Icc 0 1 ×ˢ Metric.closedBall 0 (ρ / 2)
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hQW : Q ⊆ W := prod_mono (subset_univ _) (Metric.closedBall_subset_ball (half_lt_self hρ))
  have hmap : ContMDiffOn 𝓘(ℝ, ℝ × P) (𝓘(ℝ, ℝ).prod I) ∞ (fun z : ℝ × P => (z.1, ψ z.2)) W :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hψ.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2)
  have hmaps : MapsTo (fun z : ℝ × P => (z.1, ψ z.2)) W (univ ×ˢ γ.source) :=
    fun z hz => ⟨mem_univ _, hx hz.2⟩
  set p : ℝ × P → M := fun z => γ.point (z.1, ψ z.2)
  have hp : ContMDiffOn 𝓘(ℝ, ℝ × P) I ∞ p W := γ.contMDiffOn_point.comp hmap hmaps
  set c : ι → ℝ × P → ℝ := fun i z => γ.velocity i (z.1, ψ z.2)
  have hc : ∀ i, ContDiffOn ℝ ∞ (c i) W := fun i =>
    ((γ.contMDiffOn_velocity i).comp hmap hmaps).contDiffOn
  choose C₁ hC₁ using fun i => hQ.exists_bound_of_continuousOn ((hc i).continuousOn.mono hQW)
  choose C₂ hC₂ using fun i => hQ.exists_bound_of_continuousOn
    (((hc i).continuousOn_fderiv_of_isOpen hW (by simp)).mono hQW)
  obtain ⟨C₃, hC₃, hp'⟩ := exists_norm_fderiv_comp_le he hW hp hQ hQW
  have hC : ∀ i, |C₁ i| ≤ |C₁ i| + |C₁ i| * C₃ + |C₂ i| := fun i => by
    have := mul_nonneg (abs_nonneg (C₁ i)) hC₃
    linarith [abs_nonneg (C₂ i)]
  refine ⟨∑ i, (|C₁ i| + |C₁ i| * C₃ + |C₂ i|), p '' Q,
    Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (hC i),
    hQ.image_of_continuousOn (hp.continuousOn.mono hQW), ?_, fun a ε hε ha =>
      ⟨fun s hs v hv => ?_, fun ha' s hs v hv v' hv' => ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hO _ (hx (hQW hz).2) _
  · rw [along, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    have hz : (s, v) ∈ Q := ⟨hs, hv⟩
    exact mul_le_mul (((hC₁ i _ hz).trans (le_abs_self _)).trans (hC i))
      (ha i _ (mem_image_of_mem p hz)) (norm_nonneg _) ((abs_nonneg _).trans (hC i))
  · set S : Set (ℝ × P) := {s} ×ˢ Metric.closedBall 0 (ρ / 2)
    have hSQ : S ⊆ Q := prod_mono (singleton_subset_iff.2 hs) subset_rfl
    have hd : ∀ z ∈ S, HasFDerivAt (fun z : ℝ × P => ∑ i, c i z • a i (p z))
        (∑ i, (c i z • fderiv ℝ (a i ∘ p) z + (fderiv ℝ (c i) z).smulRight (a i (p z)))) z :=
      fun z hz => HasFDerivAt.fun_sum fun i _ => by
        have h1 := (((hc i).contDiffAt (hW.mem_nhds (hQW (hSQ hz)))).differentiableAt
          (by simp)).hasFDerivAt
        have h2 : DifferentiableAt ℝ (a i ∘ p) z := MDifferentiableAt.differentiableAt
          ((ha' i _ (mem_image_of_mem p (hSQ hz))).1.comp z ((hp.contMDiffAt (hW.mem_nhds
            (hQW (hSQ hz)))).mdifferentiableAt (by simp)))
        exact h1.smul h2.hasFDerivAt
    have hb : ∀ z ∈ S, ‖∑ i, (c i z • fderiv ℝ (a i ∘ p) z +
        (fderiv ℝ (c i) z).smulRight (a i (p z)))‖ ≤
          (∑ i, (|C₁ i| + |C₁ i| * C₃ + |C₂ i|)) * ε := fun z hz => by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Finset.sum_nonneg fun i _ =>
        (abs_nonneg _).trans (hC i)) hε) fun u => ?_
      have hz' := hSQ hz
      rw [sum_apply, mul_assoc, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun i _ => (norm_add_le _ _).trans ?_
      have h1 := (fderiv ℝ (a i ∘ p) z).le_of_opNorm_le (hp' (a i) z hz'
        (ha' i _ (mem_image_of_mem p hz')).1 ε hε (ha' i _ (mem_image_of_mem p hz')).2) u
      have h2 := (hC₁ i z hz').trans (le_abs_self _)
      have h3 := (fderiv ℝ (c i) z).le_of_opNorm_le ((hC₂ i z hz').trans (le_abs_self _)) u
      show ‖c i z • fderiv ℝ (a i ∘ p) z u‖ + ‖fderiv ℝ (c i) z u • a i (p z)‖ ≤ _
      rw [norm_smul, norm_smul]
      have h4 := mul_le_mul h2 h1 (norm_nonneg _) (abs_nonneg _)
      have h5 := mul_le_mul h3 (ha i _ (mem_image_of_mem p hz')) (norm_nonneg _) (by positivity)
      nlinarith [mul_nonneg (abs_nonneg (C₁ i)) (mul_nonneg hε (norm_nonneg u))]
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hd z hz).hasFDerivWithinAt) hb
      ((convex_singleton s).prod (convex_closedBall 0 (ρ / 2))) (x := (s, v')) (y := (s, v))
      ⟨rfl, hv'⟩ ⟨rfl, hv⟩
    rwa [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at h

variable {A a : ι → M → ℍ[ℝ]} {x : M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]

private theorem along_add (A a : ι → M → ℍ[ℝ]) (x : M) (s : ℝ) :
    γ.along (A + a) x s = γ.along A x s + γ.along a x s := by
  simp [along, Finset.sum_add_distrib]

/-- Forms which are continuous near the paths give continuous functions on the line. -/
theorem isImaginaryPath_along_of_mapsTo (hO : ∀ x ∈ γ.source, ∀ s, γ.point (s, x) ∈ O)
    (ha : ∀ i, ContinuousOn (a i) O) (hre : ∀ i, ∀ x ∈ O, (a i x).re = 0) (hx : x ∈ γ.source) :
    IsImaginaryPath (γ.along a x) :=
  ⟨continuous_finsetSum _ fun i _ => (continuous_velocity hx i).smul
    ((ha i).comp_continuous (continuous_point hx) fun s => hO x hx s), fun s => by
    rw [along, ← realPart_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by simp [hre _ _ (hO x hx s)]⟩

omit [FiniteDimensional ℝ P] in
/-- The functions on the unit interval of a form are as smooth in the end point as the form. -/
theorem exists_contDiffAt_along (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hψ : ContMDiffOn 𝓘(ℝ, P) I ∞ ψ (Metric.ball 0 ρ)) (hx : MapsTo ψ (Metric.ball 0 ρ) γ.source)
    (hO : ∀ x ∈ γ.source, ∀ s, γ.point (s, x) ∈ O) (hOo : IsOpen O)
    (ha : ∀ i, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) n (a i) O) : ∃ B : P → C(unitInterval, ℍ[ℝ]),
      ContDiffAt ℝ n B 0 ∧ ∀ᶠ v in 𝓝 0, ∀ s : unitInterval, B v s = γ.along a (ψ v) s := by
  have h0 : (0 : P) ∈ Metric.ball 0 ρ := Metric.mem_ball_self hρ
  refine exists_contDiffAt_path n fun s _ => ?_
  exact contDiffAt_along (Z := ℝ) (A := fun _ => a) (ζ := fun _ => 0) contDiffAt_const
    (hψ.contMDiffAt (Metric.isOpen_ball.mem_nhds h0)) (hx h0) fun i =>
      ((ha i).contMDiffAt (hOo.mem_nhds (hO _ (hx h0) s))).comp (0, γ.point (s, ψ 0))
        contMDiffAt_snd

end PathSystem

/-- Functions on the unit interval which tend to zero uniformly. -/
private theorem tendsto_zero_of_forall_norm_le {R : D → C(unitInterval, ℍ[ℝ])}
    (h : ∀ ε > 0, ∀ᶠ n in 𝓕, ∀ s, ‖R n s‖ ≤ ε) : Tendsto R 𝓕 (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h (ε / 2) (half_pos hε)] with n hn
  rw [dist_zero_right]
  exact ((ContinuousMap.norm_le _ (half_pos hε).le).2 hn).trans_lt (half_lt_self hε)

variable (e O 𝓕) in
/-- Forms with imaginary values on the open set `O` which tend to zero on compact subsets together
with their first derivatives. -/
structure IsSmallFamily (w : D → ι → M → ℍ[ℝ]) : Prop where
  contMDiffOn : ∀ᶠ n in 𝓕, ∀ i, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) 1 (w n i) O
  re_eq_zero : ∀ᶠ n in 𝓕, ∀ i, ∀ x ∈ O, (w n i x).re = 0
  norm_le {K : Set M} : IsCompact K → K ⊆ O → ∀ ε > 0, ∀ᶠ n in 𝓕, ∀ i, ∀ x ∈ K,
    ‖w n i x‖ ≤ ε ∧ ∀ j, ‖frameDeriv e j (w n i) x‖ ≤ ε

variable (O 𝓕) in
/-- The forms `a n` tend to zero on compact subsets of `O`. -/
def IsVanishingFamily (a : D → ι → M → ℍ[ℝ]) : Prop :=
  ∀ K : Set M, IsCompact K → K ⊆ O → ∀ ε > 0, ∀ᶠ n in 𝓕, ∀ i, ∀ x ∈ K, ‖a n i x‖ ≤ ε

namespace PathSystem

variable {A l : ι → M → ℍ[ℝ]} {w w' : D → ι → M → ℍ[ℝ]} {v v' : D → P} {ξ : P} {t : D → ℝ}
  {q : G → ℍ[ℝ]} {W : M → ℝ}

/-- **Difference quotients of transports** with a weight. -/
theorem tendsto_smul_holonomy_sub (he : IsLocalFrameOn I E ∞ e univ) {ρ : ℝ} (hρ : 0 < ρ)
    (hψ : ContMDiffOn 𝓘(ℝ, P) I ∞ ψ (Metric.ball 0 ρ)) (hx : MapsTo ψ (Metric.ball 0 ρ) γ.source)
    (hO : ∀ x ∈ γ.source, ∀ s, γ.point (s, x) ∈ O) (hOo : IsOpen O)
    (hA : ∀ i, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i) O) (hA0 : ∀ i, ∀ x ∈ O, (A i x).re = 0)
    (hl : ∀ i, ContinuousOn (l i) O) (hl0 : ∀ i, ∀ x ∈ O, (l i x).re = 0)
    (hW : ContMDiff I 𝓘(ℝ, ℝ) ∞ W) (hw : IsSmallFamily 𝓕 e O w) (hw' : IsSmallFamily 𝓕 e O w')
    (hwl : IsVanishingFamily 𝓕 O fun n i x => t n • (w n i x - w' n i x) - l i x)
    (hv : Tendsto v 𝓕 (𝓝 0)) (hv' : Tendsto v' 𝓕 (𝓝 0))
    (hξ : Tendsto (fun n => t n • (v n - v' n)) 𝓕 (𝓝 ξ)) :
    ∃ D : P →L[ℝ] ℍ[ℝ], HasFDerivAt (fun v => W (ψ v) • γ.holonomy q A (ψ v)) D 0 ∧
      Tendsto (fun n => t n • (W (ψ (v n)) • γ.holonomy q (A + w n) (ψ (v n)) -
        W (ψ (v' n)) • γ.holonomy q (A + w' n) (ψ (v' n)))) 𝓕
          (𝓝 (W (ψ 0) • γ.holonomyDeriv q A l (ψ 0) + D ξ)) := by
  have h0 : (0 : P) ∈ Metric.ball 0 ρ := Metric.mem_ball_self hρ
  obtain ⟨B, hB, hBA⟩ := exists_contDiffAt_along 1 hρ hψ hx hO hOo
    fun i => (hA i).of_le (by simp)
  obtain ⟨L, hL, hLl⟩ := exists_contDiffAt_along 0 hρ hψ hx hO hOo
    fun i => contMDiffOn_zero_iff.2 (hl i)
  obtain ⟨C, K, hC, hK, hKO, hb⟩ := exists_norm_along_le he hρ hψ hx hO
  have hball : ∀ {v : D → P}, Tendsto v 𝓕 (𝓝 0) → ∀ᶠ n in 𝓕, v n ∈ Metric.closedBall 0 (ρ / 2) :=
    fun hv => hv.eventually (Metric.closedBall_mem_nhds _ (half_pos hρ))
  have hsub : Metric.closedBall (0 : P) (ρ / 2) ⊆ Metric.ball 0 ρ :=
    Metric.closedBall_subset_ball (half_lt_self hρ)
  -- the functions on the unit interval
  have hpath : ∀ {w : D → ι → M → ℍ[ℝ]} {v : D → P}, IsSmallFamily 𝓕 e O w → Tendsto v 𝓕 (𝓝 0) →
      ∀ᶠ n in 𝓕, IsImaginaryPath (γ.along (A + w n) (ψ (v n))) := fun hw hv => by
    filter_upwards [hw.contMDiffOn, hw.re_eq_zero, hball hv] with n h1 h2 h3
    exact isImaginaryPath_along_of_mapsTo hO (fun i => (hA i).continuousOn.add (h1 i).continuousOn)
      (fun i x hx => by simp [hA0 i x hx, h2 i x hx]) (hx (hsub h3))
  set β : (D → ι → M → ℍ[ℝ]) → (D → P) → D → C(unitInterval, ℍ[ℝ]) := fun w v n =>
    FurtherTheory.Faithful.onCompact unitInterval (γ.along (A + w n) (ψ (v n)))
  have hβ : ∀ {w : D → ι → M → ℍ[ℝ]} {v : D → P}, IsSmallFamily 𝓕 e O w → Tendsto v 𝓕 (𝓝 0) →
      ∀ᶠ n in 𝓕, ∀ s : unitInterval, β w v n s = γ.along (A + w n) (ψ (v n)) s := fun hw hv =>
    (hpath hw hv).mono fun n hn s =>
      FurtherTheory.Faithful.onCompact_apply hn.continuous.continuousOn s
  have hβ0 : ∀ {w : D → ι → M → ℍ[ℝ]} {v : D → P}, IsSmallFamily 𝓕 e O w → Tendsto v 𝓕 (𝓝 0) →
      Tendsto (β w v) 𝓕 (𝓝 (B 0)) := fun {w v} hw hv => by
    have h1 : Tendsto (fun n => β w v n - B (v n)) 𝓕 (𝓝 0) := by
      refine tendsto_zero_of_forall_norm_le fun ε hε => ?_
      filter_upwards [hβ hw hv, hv.eventually hBA, hball hv,
        hw.norm_le hK hKO (ε / (C + 1)) (by positivity)] with n h1 h2 h3 h4 s
      rw [ContinuousMap.sub_apply, h1, h2, along_add, add_sub_cancel_left]
      refine ((hb (w n) _ (by positivity) fun i x hx => (h4 i x hx).1).1 s s.2 _ h3).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    simpa using h1.add (hB.continuousAt.tendsto.comp hv)
  have hβ1 : Tendsto (fun n => t n • (β w v n - β w' v' n)) 𝓕 (𝓝 (fderiv ℝ B 0 ξ + L 0)) := by
    have h1 := (hB.hasStrictFDerivAt one_ne_zero).tendsto_smul_sub hv hv' hξ
    have h2 := (hL.continuousAt.tendsto.comp hv)
    have h3 : Tendsto (fun n => t n • (β w v n - β w' v' n) -
        (t n • (B (v n) - B (v' n)) + L (v n))) 𝓕 (𝓝 0) := by
      refine tendsto_zero_of_forall_norm_le fun ε hε => ?_
      filter_upwards [hβ hw hv, hβ hw' hv', hv.eventually hBA, hv'.eventually hBA,
        hv.eventually hLl, hball hv, hball hv', hwl K hK hKO (ε / (2 * (C + 1))) (by positivity),
        hw'.norm_le hK hKO (ε / (2 * ((C + 1) * (‖ξ‖ + 1)))) (by positivity),
        hξ.norm.eventually_le_const (lt_add_one ‖ξ‖), hw'.contMDiffOn]
        with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 s
      set r : ι → M → ℍ[ℝ] := fun i x => t n • (w n i x - w' n i x) - l i x
      have e1 : γ.along r (ψ (v n)) s = t n • (γ.along (w n) (ψ (v n)) s -
          γ.along (w' n) (ψ (v n)) s) - γ.along l (ψ (v n)) s := by
        simp only [along, r, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
        simp only [smul_comm (t n)]
      have e2 : (t n • (β w v n - β w' v' n) - (t n • (B (v n) - B (v' n)) + L (v n))) s =
          γ.along r (ψ (v n)) s +
            t n • (γ.along (w' n) (ψ (v n)) s - γ.along (w' n) (ψ (v' n)) s) := by
        simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply, h1,
          h2, h3, h4, h5, along_add, e1]
        module
      have e3 := (hb r _ (by positivity) h8).1 s s.2 _ h6
      have e4 := (hb (w' n) _ (by positivity) fun i x hx => (h9 i x hx).1).2
        (fun i x hx => ⟨((h11 i).contMDiffAt (hOo.mem_nhds (hKO hx))).mdifferentiableAt (by simp),
          (h9 i x hx).2⟩) s s.2 _ h6 _ h7
      have e5 : ‖t n • (γ.along (w' n) (ψ (v n)) s - γ.along (w' n) (ψ (v' n)) s)‖ ≤
          C * (ε / (2 * ((C + 1) * (‖ξ‖ + 1)))) * (‖ξ‖ + 1) := by
        rw [norm_smul]
        refine (mul_le_mul_of_nonneg_left e4 (norm_nonneg _)).trans ?_
        rw [mul_left_comm, ← norm_smul]
        exact mul_le_mul_of_nonneg_left h10 (by positivity)
      have e6 : C * (ε / (2 * (C + 1))) +
          C * (ε / (2 * ((C + 1) * (‖ξ‖ + 1)))) * (‖ξ‖ + 1) = C / (C + 1) * ε := by
        field_simp
        ring
      rw [e2]
      refine (norm_add_le_of_le e3 e5).trans (e6.trans_le (mul_le_of_le_one_left hε.le ?_))
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have h4 := h3.add (h1.add h2)
    simpa using h4
  -- the transport as a function on the space of continuous functions
  set F : C(unitInterval, ℍ[ℝ]) × P → ℍ[ℝ] := fun z =>
    W (ψ z.2) • ((q γ.element)⁻¹ * transportMap z.1 1)
  have hψ0 := hψ.contMDiffAt (Metric.isOpen_ball.mem_nhds h0)
  have hF : ContDiffAt ℝ 1 F (B 0, 0) := by
    have h1 : ContDiffAt ℝ 1 (fun v => W (ψ v)) 0 :=
      ((hW.contMDiffAt.comp 0 hψ0).contDiffAt).of_le (by simp)
    have h2 : ContDiff ℝ 1 fun z : C(unitInterval, ℍ[ℝ]) × P => transportMap z.1 1 :=
      (ContinuousMap.evalCLM ℝ (1 : unitInterval)).contDiff.comp
        ((mod_cast contDiff_transportMap 1 : ContDiff ℝ 1 transportMap).comp contDiff_fst)
    exact (h1.comp (B 0, (0 : P)) contDiffAt_snd).smul (contDiffAt_const.mul h2.contDiffAt)
  have hFβ : ∀ {w : D → ι → M → ℍ[ℝ]} {v : D → P}, IsSmallFamily 𝓕 e O w → Tendsto v 𝓕 (𝓝 0) →
      ∀ᶠ n in 𝓕, F (β w v n, v n) = W (ψ (v n)) • γ.holonomy q (A + w n) (ψ (v n)) :=
    fun hw hv => by
    filter_upwards [hβ hw hv, hpath hw hv] with n h1 h2
    exact congrArg (fun z => W (ψ _) • ((q γ.element)⁻¹ * z)) (h2.transportMap_apply h1 1)
  have hlim := (hF.hasStrictFDerivAt one_ne_zero).tendsto_smul_sub
    ((hβ0 hw hv).prodMk_nhds hv) ((hβ0 hw' hv').prodMk_nhds hv') (t := t)
    (hβ1.prodMk_nhds hξ)
  have hd := (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hA1 : ∀ x ∈ γ.source, IsImaginaryPath (γ.along A x) := fun x hx =>
    isImaginaryPath_along_of_mapsTo hO (fun i => (hA i).continuousOn) hA0 hx
  have hl1 := isImaginaryPath_along_of_mapsTo hO hl hl0 (hx h0)
  have h1 := HasFDerivAt.comp (f := fun v => (B v, v)) (0 : P) hd
    ((hB.differentiableAt one_ne_zero).hasFDerivAt.prodMk (hasFDerivAt_id (0 : P)))
  refine ⟨_, h1.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hBA, Metric.ball_mem_nhds (0 : P) hρ] with v h3 h4
    exact congrArg (fun z => W (ψ v) • ((q γ.element)⁻¹ * z))
      ((hA1 _ (hx h4)).transportMap_apply h3 1).symm
  have h2 : fderiv ℝ F (B 0, 0) (L 0, 0) = W (ψ 0) • γ.holonomyDeriv q A l (ψ 0) := by
    have h3 : HasDerivAt (fun r : ℝ => ((B 0, 0) + r • (L 0, 0) : C(unitInterval, ℍ[ℝ]) × P))
        (L 0, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (L 0, (0 : P))).const_add (B 0, (0 : P))
    have h4 := (show HasFDerivAt F _ ((B 0, 0) + (0 : ℝ) • (L 0, 0)) by
      simpa using hd).comp_hasDerivAt (0 : ℝ) h3
    have h5 := (((hA1 _ (hx h0)).hasDerivAt_transport_add_smul hl1).const_mul
      (q γ.element)⁻¹).const_smul (W (ψ 0))
    refine h4.unique (h5.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
    have h6 := ((hA1 _ (hx h0)).add (hl1.smul r)).transportMap_apply (β := B 0 + r • L 0)
      (fun s => by simp [hBA.self_of_nhds s, hLl.self_of_nhds s]) 1
    simp only [Function.comp_apply, F, Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero, h6]
    rfl
  have h3 : fderiv ℝ F (B 0, 0) (fderiv ℝ B 0 ξ + L 0, ξ) = W (ψ 0) • γ.holonomyDeriv q A l (ψ 0) +
      fderiv ℝ F (B 0, 0) (fderiv ℝ B 0 ξ, ξ) := by
    rw [← h2, ← map_add, Prod.mk_add_mk, add_comm (L 0), zero_add]
  rw [h3] at hlim
  refine hlim.congr' ?_
  filter_upwards [hFβ hw hv, hFβ hw' hv'] with n h1 h2
  rw [h1, h2]

end PathSystem

variable {κ : Type*} [Fintype κ] {δ : κ → PathSystem e G x₀} {W : κ → M → ℝ} {A l : ι → M → ℍ[ℝ]}
  {w w' : D → ι → M → ℍ[ℝ]} {v v' : D → P} {ξ : P} {t : D → ℝ} {q : G → ℍ[ℝ]}

/-- **Difference quotients of weighted sums of transports.** -/
theorem IsTransportWeight.tendsto_smul_transportSum_sub (hW : IsTransportWeight δ W)
    (he : IsLocalFrameOn I E ∞ e univ) {ρ : ℝ} (hρ : 0 < ρ)
    (hψ : ContMDiffOn 𝓘(ℝ, P) I ∞ ψ (Metric.ball 0 ρ))
    (hO : ∀ k, ∀ x ∈ (δ k).source, ∀ s, (δ k).point (s, x) ∈ O) (hOo : IsOpen O)
    (hA : ∀ i, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i) O) (hA0 : ∀ i, ∀ x ∈ O, (A i x).re = 0)
    (hl : ∀ i, ContinuousOn (l i) O) (hl0 : ∀ i, ∀ x ∈ O, (l i x).re = 0)
    (hw : IsSmallFamily 𝓕 e O w) (hw' : IsSmallFamily 𝓕 e O w')
    (hwl : IsVanishingFamily 𝓕 O fun n i x => t n • (w n i x - w' n i x) - l i x)
    (hv : Tendsto v 𝓕 (𝓝 0)) (hv' : Tendsto v' 𝓕 (𝓝 0))
    (hξ : Tendsto (fun n => t n • (v n - v' n)) 𝓕 (𝓝 ξ)) :
    ∃ D : P →L[ℝ] ℍ[ℝ], HasFDerivAt (fun v => transportSum q δ W A (ψ v)) D 0 ∧
      Tendsto (fun n => t n • (transportSum q δ W (A + w n) (ψ (v n)) -
        transportSum q δ W (A + w' n) (ψ (v' n)))) 𝓕
          (𝓝 (transportSumDeriv q δ W A l (ψ 0) + D ξ)) := by
  have h0 : (0 : P) ∈ Metric.ball 0 ρ := Metric.mem_ball_self hρ
  have hψc : ContinuousAt ψ 0 :=
    (hψ.contMDiffAt (Metric.isOpen_ball.mem_nhds h0)).continuousAt
  have key : ∀ k, ∃ D : P →L[ℝ] ℍ[ℝ],
      HasFDerivAt (fun v => W k (ψ v) • (δ k).holonomy q A (ψ v)) D 0 ∧
        Tendsto (fun n => t n • (W k (ψ (v n)) • (δ k).holonomy q (A + w n) (ψ (v n)) -
          W k (ψ (v' n)) • (δ k).holonomy q (A + w' n) (ψ (v' n)))) 𝓕
            (𝓝 (W k (ψ 0) • (δ k).holonomyDeriv q A l (ψ 0) + D ξ)) := fun k => by
    by_cases hk : ψ 0 ∈ tsupport (W k)
    · obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (hψc.preimage_mem_nhds
        ((δ k).isOpen_source.mem_nhds (hW.tsupport_subset k hk)))
      exact PathSystem.tendsto_smul_holonomy_sub he (lt_min hρ hr)
        (hψ.mono (Metric.ball_subset_ball (min_le_left _ _)))
        (fun v hv => hrs (Metric.ball_subset_ball (min_le_right _ _) hv)) (hO k) hOo hA hA0 hl hl0
        (hW.contMDiff k) hw hw' hwl hv hv' hξ
    · have h1 : ∀ᶠ v in 𝓝 (0 : P), W k (ψ v) = 0 := by
        filter_upwards [hψc.eventually ((isClosed_tsupport (W k)).isOpen_compl.mem_nhds hk)]
          with v hv using image_eq_zero_of_notMem_tsupport hv
      refine ⟨0, (hasFDerivAt_const (0 : ℍ[ℝ]) (0 : P)).congr_of_eventuallyEq ?_, ?_⟩
      · filter_upwards [h1] with v h2
        rw [h2, zero_smul]
      · rw [h1.self_of_nhds, zero_smul, zero_apply, add_zero]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hv.eventually h1, hv'.eventually h1] with n h2 h3
        rw [h2, h3, zero_smul, zero_smul, sub_self, smul_zero]
  choose D hD hD' using key
  refine ⟨∑ k, D k, HasFDerivAt.fun_sum fun k _ => hD k, ?_⟩
  have h1 := tendsto_finsetSum Finset.univ fun k _ => hD' k
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib] at h1
  rwa [sum_apply]

end FurtherProofs.PropertyP
