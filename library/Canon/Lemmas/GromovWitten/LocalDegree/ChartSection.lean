/-
Principal parts of functions with moved critical values.
-/
import Canon.Lemmas.GromovWitten.BranchMap.MarkPowerSum
import Canon.Lemmas.GromovWitten.LocalDegree.ChartFamily
import Canon.Lemmas.GromovWitten.LocalDegree.CurvePoles

/-!
# Principal parts of functions with moved critical values

The functions with moved critical values on the curves of a chart have principal parts at the marks
whose coefficients tend to those of the given function, when the Taylor coefficients of the
coordinates at the marks are continuous.

## Main results

* `GromovWitten.CurveChart.exists_section`.
-/

open Set Filter Topology Metric StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold

noncomputable section

namespace GromovWitten

/-- The derivative of a coordinate given by Taylor coefficients is continuous in these. -/
theorem continuous_deriv_taylorCoord (N : ℕ) :
    Continuous fun q : (ℕ → ℂ) × ℂ => deriv (taylorCoord N q.1 0) q.2 := by
  have h : ∀ (c : ℕ → ℂ) (s : ℂ), deriv (taylorCoord N c 0) s =
      ∑ j ∈ Finset.range N, c (j + 1) * ((j + 1 : ℕ) * s ^ j) := fun c s => by
    have h1 : taylorCoord N c 0 = fun s => ∑ j ∈ Finset.range N, c (j + 1) * s ^ (j + 1) :=
      funext fun s => by
        simp only [taylorCoord, sub_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    exact (HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow (j + 1) s).const_mul (c (j + 1))).deriv
  simp only [h]
  fun_prop

/-- Coefficients of poles converge when the functions do on the circle. -/
theorem tendsto_contourCoefficient {ι : Type*} {l : Filter ι} {N : ℕ} {c : ι → ℕ → ℂ} {c₀ : ℕ → ℂ}
    (hc : ∀ j ≤ N, Tendsto (fun a => c a j) l (𝓝 (c₀ j))) {φ : ι → ℂ → ℂ} {φ₀ : ℂ → ℂ}
    (hφ : ∀ s ∈ sphere (0 : ℂ) (7 / 4),
      Tendsto (fun y : ι × ℂ => φ y.1 y.2) (l ×ˢ 𝓝 s) (𝓝 (φ₀ s)))
    (hφ₀ : ContinuousOn φ₀ (sphere 0 (7 / 4)))
    (hφc : ∀ᶠ a in l, ContinuousOn (φ a) (sphere 0 (7 / 4))) (j : ℕ) :
    Tendsto (fun a => contourCoefficient N (c a) (φ a) j) l (𝓝 (contourCoefficient N c₀ φ₀ j)) := by
  -- only finitely many coefficients matter
  obtain ⟨t, ht, ht'⟩ : ∃ t : (ℕ → ℂ) → ℕ → ℂ, (∀ c, taylorCoord N c 0 = taylorCoord N (t c) 0) ∧
      Tendsto (fun a => t (c a)) l (𝓝 (t c₀)) :=
    ⟨fun c j => if j ≤ N then c j else 0, fun c => funext fun s => congrArg _
      (Finset.sum_congr rfl fun j hj => congrArg (· * _) (if_pos (Finset.mem_range.1 hj)).symm),
      tendsto_pi_nhds.2 fun j => by
        by_cases hj : j ≤ N
        · simpa only [if_pos hj] using hc j hj
        · simpa only [if_neg hj] using tendsto_const_nhds⟩
  have hT : Continuous fun q : (ℕ → ℂ) × ℂ => taylorCoord N q.1 0 q.2 :=
    (continuous_taylorCoord N).comp (f := fun q : (ℕ → ℂ) × ℂ => ((q.1, 0), q.2)) (by fun_prop)
  have hG : Continuous fun q : (ℕ → ℂ) × ℂ =>
      taylorCoord N q.1 0 q.2 ^ j * deriv (taylorCoord N q.1 0) q.2 :=
    (hT.pow j).mul (continuous_deriv_taylorCoord N)
  obtain ⟨G, hG, hGe⟩ : ∃ G : (ℕ → ℂ) × ℂ → ℂ, Continuous G ∧ ∀ c φ,
      contourCoefficient N c φ j = (2 * Real.pi * Complex.I)⁻¹ * ∮ s in C(0, 7 / 4),
        φ s * G (t c, s) := by
    refine ⟨_, hG, fun c φ => ?_⟩
    simp only [contourCoefficient, mul_assoc, ← ht]
  simp only [hGe]
  have hGc : ∀ c, Continuous fun s => G (c, s) := fun c => hG.comp (by fun_prop)
  refine (tendsto_circleIntegral (by norm_num) (fun s hs => ?_) (hφ₀.mul (hGc _).continuousOn)
    (hφc.mono fun a ha => ha.mul (hGc _).continuousOn)).const_mul _
  exact (hφ s hs).mul ((hG.tendsto (t c₀, s)).comp
    ((ht'.comp tendsto_fst).prodMk_nhds (tendsto_snd (f := l) (g := 𝓝 s))))

variable {g n d k : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)}

/-- **Moved critical values in a chart, with the principal parts.** -/
theorem CurveChart.exists_section (K : CurveChart c) (hg : 2 < 2 * g + n) (hk : 0 < k)
    {a₀ : Fin K.discs.paramDim → ℂ} (ha₀ : a₀ = 0)
    (hC : (K.discs.curveFamily K.normalises a₀).nodes = 0)
    {z : ∀ a, Fin n → (K.discs.curveFamily K.normalises a).carrier → ℂ}
    (hz : ∀ a i, ∀ᶠ y in 𝓝 ((K.discs.curveFamily K.normalises a).mark i),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z a i) y)
    (hz0 : ∀ a i, z a i ((K.discs.curveFamily K.normalises a).mark i) = 0)
    (hz1 : ∀ a i, curveDeriv (z a i) ((K.discs.curveFamily K.normalises a).mark i) 1 ≠ 0) {m : ℕ}
    (hzc : ∀ i, ∀ j ≤ m + 1, ContinuousAt (fun a => iteratedDeriv j (fun ζ => z a i
      (discPoint K.discs (K.discs.familyParam a) (K.discs.norm_familyParam_lt a) i ζ))
        ((K.discs.familyParam a).2.2 i)) 0) {μ : Fin n → ℕ} (hm : ∀ i, μ i ≤ m)
    {f : (K.discs.curveFamily K.normalises a₀).carrier → ℂ}
    {x : Fin k → (K.discs.curveFamily K.normalises a₀).carrier}
    (h : IsSimpleCover (K.discs.curveFamily K.normalises a₀).mark μ f x) {p₀ : ∀ i, Fin (μ i) → ℂ}
    (hf : IsPolarFunction (K.discs.curveFamily K.normalises a₀) (principalParts p₀ (z a₀)) f) :
    ∃ (ε : ℂ) (ψ : (Fin k → ℂ) → Fin d → ℂ) (p : (Fin k → ℂ) → ∀ i, Fin (μ i) → ℂ), ε ≠ 0 ∧
      ψ 0 = 0 ∧ Tendsto p (𝓝 0) (𝓝 p₀) ∧ ∀ᶠ b in 𝓝 0, DifferentiableAt ℂ ψ b ∧ ψ b ∈ c.source ∧
        (K.discs.curveFamily K.normalises (K.param (ψ b))).nodes = 0 ∧ ∃ Φ, ∃ x' : Fin k → _,
          IsSimpleCover (K.discs.curveFamily K.normalises (K.param (ψ b))).mark μ Φ x' ∧
            IsPolarFunction (K.discs.curveFamily K.normalises (K.param (ψ b)))
              (principalParts (p b) (z (K.param (ψ b)))) Φ ∧
            ∀ j, Φ (x' j) = f (x j) + ε * b j := by
  classical
  obtain ⟨ε, ψ, Φ, hε, hψ0, hψ, hΦ⟩ := K.exists_moved hg hk ha₀ hC h
  have hex : ∀ b, ∃ (p : ∀ i, Fin (μ i) → ℂ)
      (f' : (K.discs.curveFamily K.normalises (K.param (ψ b))).carrier → ℂ),
      (K.discs.curveFamily K.normalises (K.param (ψ b))).nodes = 0 → (∃ x' : Fin k → _,
        IsSimpleCover (K.discs.curveFamily K.normalises (K.param (ψ b))).mark μ (Φ b) x') →
      (∀ y, (∀ i, (K.discs.curveFamily K.normalises (K.param (ψ b))).mark i ≠ y) → f' y = Φ b y) ∧
        IsPolarFunction (K.discs.curveFamily K.normalises (K.param (ψ b)))
          (principalParts p (z (K.param (ψ b)))) f' := fun b => by
    by_cases h1 : (K.discs.curveFamily K.normalises (K.param (ψ b))).nodes = 0 ∧ ∃ x' : Fin k → _,
        IsSimpleCover (K.discs.curveFamily K.normalises (K.param (ψ b))).mark μ (Φ b) x'
    · obtain ⟨h2, x', h3⟩ := h1
      obtain ⟨p, f', h4⟩ := h3.exists_isPolarFunction h2 (hz _) (hz0 _) (hz1 _)
      exact ⟨p, f', fun _ _ => h4⟩
    · exact ⟨0, 0, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose p Φ' hp using hex
  refine ⟨ε, ψ, p, hε, hψ0, ?_, ?_⟩
  swap
  · filter_upwards [hψ] with b ⟨h₁, h₂, h₃, x', h₄, h₅⟩
    obtain ⟨h₆, h₇⟩ := hp b h₃ ⟨x', h₄⟩
    exact ⟨h₁, h₂, h₃, Φ' b, x', h₄.congr h₆, h₇, fun j =>
      (h₆ _ fun i => h₄.mark_ne i j).trans (h₅ j)⟩
  -- the coefficients are integrals
  subst ha₀
  set F := K.discs
  have h0 : (0 : Fin d → ℂ) ∈ c.source := by
    have := hψ.self_of_nhds.2.1
    rwa [hψ0] at this
  have hψc : Tendsto ψ (𝓝 0) (𝓝 0) := by
    have := hψ.self_of_nhds.1.continuousAt.tendsto
    rwa [hψ0] at this
  have hparam : Tendsto (fun b => K.param (ψ b)) (𝓝 0) (𝓝 0) := by
    have := (K.continuousOn_param.continuousAt (c.isOpen_source.mem_nhds h0)).tendsto
    rw [K.param_zero] at this
    exact this.comp hψc
  have hfam : ContinuousAt F.familyParam 0 := by
    have h1 : ContinuousAt F.paramEquiv 0 := F.paramEquiv.continuous.continuousAt
    refine h1.congr ?_
    have h2 : ‖F.paramEquiv 0‖ < 1 / 8 := by simp
    filter_upwards [h1.norm.eventually_lt continuousAt_const h2] with a ha
    exact (F.familyParam_eq ha).symm
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hmark : Tendsto (fun b => (F.familyParam (K.param (ψ b))).2.2 i) (𝓝 0)
      (𝓝 ((F.familyParam 0).2.2 i)) :=
    ((by fun_prop : Continuous fun v : Param F.crit K.centre.nodes n => v.2.2 i).tendsto _).comp
      (hfam.tendsto.comp hparam)
  rw [← IsPolarFunction.contourCoefficient_eq (F := F) hf (hz 0) (hz0 0) (hz1 0) hm i j]
  refine Tendsto.congr' ?_ (tendsto_contourCoefficient (N := m + 1)
    (c := fun b j => iteratedDeriv j (fun ζ => z (K.param (ψ b)) i (discPoint F
      (F.familyParam (K.param (ψ b))) (F.norm_familyParam_lt _) i ζ))
        ((F.familyParam (K.param (ψ b))).2.2 i) / j.factorial)
    (φ := fun b s => Φ' b (discPoint F (F.familyParam (K.param (ψ b))) (F.norm_familyParam_lt _) i
      ((F.familyParam (K.param (ψ b))).2.2 i + s))) (fun j hj => ?_) (fun s hs => ?_) ?_ ?_ j)
  · filter_upwards [hψ] with b ⟨h₁, h₂, h₃, x', h₄, h₅⟩
    exact IsPolarFunction.contourCoefficient_eq (F := F) (hp b h₃ ⟨x', h₄⟩).2 (hz _) (hz0 _) (hz1 _)
      hm i j
  · exact ((hzc i j hj).tendsto.comp hparam).div_const _
  · have hs' : ‖s‖ = 7 / 4 := mem_sphere_zero_iff_norm.1 hs
    have hs'' : ‖s‖ < 15 / 8 := hs'.trans_lt (by norm_num)
    have hs2 := norm_mark_add_lt_two (F.norm_familyParam_lt 0) i hs''
    have htest : (F.coord (.inr i)).symm ((F.familyParam 0).2.2 i + s) ∈ F.testSet (3 / 2) := by
      rintro s' ⟨ζ, hζ, he⟩
      have hζ' := mem_closedBall_zero_iff.1 hζ
      obtain ⟨-, rfl⟩ := F.eq_of_symm_eq (hζ'.trans (by norm_num)) hs2.le he
      have h1 := norm_sub_le ((F.familyParam 0).2.2 i + s) ((F.familyParam 0).2.2 i)
      rw [add_sub_cancel_left, hs'] at h1
      linarith [Param.norm_mark_lt (F.norm_familyParam_lt 0) i]
    have hcoord : ContinuousAt (F.coord (.inr i)).symm ((F.familyParam 0).2.2 i + s) :=
      (F.coord _).continuousAt_symm (F.closedBall_subset _ (mem_closedBall_zero_iff.2 hs2.le))
    have hq : Tendsto (fun y : (Fin k → ℂ) × ℂ => (y.1, (F.coord (.inr i)).symm
        ((F.familyParam (K.param (ψ y.1))).2.2 i + y.2))) (𝓝 0 ×ˢ 𝓝 s)
        (𝓝 (0, (F.coord (.inr i)).symm ((F.familyParam 0).2.2 i + s))) :=
      tendsto_fst.prodMk_nhds (hcoord.tendsto.comp ((hmark.comp tendsto_fst).add tendsto_snd))
    refine ((hΦ _ htest).comp hq).congr' ?_
    have hs0 : s ≠ 0 := fun h => by norm_num [h] at hs'
    filter_upwards [tendsto_fst.eventually hψ, tendsto_snd.eventually
      ((continuous_norm.tendsto s).eventually_lt_const hs''),
      tendsto_snd.eventually (isOpen_ne.mem_nhds hs0)] with y ⟨h₁, h₂, h₃, x', h₄, h₅⟩ hy hy0
    exact ((hp y.1 h₃ ⟨x', h₄⟩).1 _ fun l => markPoint_ne_discPoint (F.norm_familyParam_lt _) i l
      hy hy0).symm
  · exact (IsPolarFunction.differentiableOn_disc (F := F) hf i).continuousOn.mono fun s hs =>
      ⟨sphere_subset_closedBall hs, ne_of_mem_sphere hs (by norm_num)⟩
  · filter_upwards [hψ] with b ⟨h₁, h₂, h₃, x', h₄, h₅⟩
    exact (IsPolarFunction.differentiableOn_disc (F := F) (hp b h₃ ⟨x', h₄⟩).2 i).continuousOn.mono
      fun s hs => ⟨sphere_subset_closedBall hs, ne_of_mem_sphere hs (by norm_num)⟩

end GromovWitten
