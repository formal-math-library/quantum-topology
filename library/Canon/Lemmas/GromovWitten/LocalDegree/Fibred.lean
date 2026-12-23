/-
The degree of maps that are holomorphic along the fibres only.
-/
import Canon.Lemmas.GromovWitten.LocalDegree.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveHolomorphic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The degree of maps holomorphic along fibres

A map `(s, θ)` on a product `T × V` which is continuous, and holomorphic in `V`, has a zero of
degree one when its derivative along `V` is injective there, `s` is a submersion along `V`, and the
values of `θ` on the zeros of `s` have a right inverse whose component in `T` is holomorphic.

## Main results

* `GromovWitten.continuousAt_fderiv_fibre`: derivatives along the fibres are continuous.
* `GromovWitten.hasDegreeOneAt_of_section`.
-/

open Set Filter Topology Metric Function Module
open StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {T V G W : Type} [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- The map is near `x` continuous and holomorphic along `V`. -/
def IsFibreHolomorphicAt (Θ : T × V → W) (x : T × V) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt Θ y ∧ DifferentiableAt ℂ (fun v => Θ (y.1, v)) y.2

omit [NormedSpace ℂ T] [FiniteDimensional ℂ T] in
/-- **Derivatives along the fibres are continuous.** -/
theorem continuousAt_fderiv_fibre {Θ : T × V → W} {x : T × V} (h : IsFibreHolomorphicAt Θ x) :
    ContinuousAt (fun y : T × V => fderiv ℂ (fun v => Θ (y.1, v)) y.2) x := by
  have := FiniteDimensional.proper ℂ V
  obtain ⟨t₀, v₀⟩ := x
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨r, hr, hrB⟩ := nhds_basis_closedBall.mem_iff.1 hB
  have hd : ∀ t ∈ A, ∀ v ∈ closedBall v₀ r, DifferentiableAt ℂ (fun v => Θ (t, v)) v :=
    fun t ht v hv => (hAB (mk_mem_prod ht (hrB hv))).2
  have ht₀ : t₀ ∈ A := mem_of_mem_nhds hA
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  -- the function at `t` is uniformly near that at `t₀`
  have hnear : ∀ᶠ t in 𝓝 t₀, ∀ v ∈ closedBall v₀ r,
      ‖Θ (t, v) - Θ (t₀, v)‖ ≤ ε / 2 * (r / 2) / 2 := by
    refine (isCompact_closedBall v₀ r).eventually_forall_of_forall_eventually fun v hv => ?_
    have hc : ContinuousAt (fun q : T × V => ‖Θ q - Θ (t₀, q.2)‖) (t₀, v) := by
      have h₁ := (hAB (mk_mem_prod ht₀ (hrB hv))).1
      have h₂ : ContinuousAt (fun q : T × V => Θ (t₀, q.2)) (t₀, v) :=
        ContinuousAt.comp (g := Θ) (f := fun q : T × V => (t₀, q.2)) h₁ (by fun_prop)
      exact (h₁.sub h₂).norm
    refine (hc.eventually_lt_const (u := ε / 2 * (r / 2) / 2) ?_).mono fun q hq => hq.le
    simp only [sub_self, norm_zero]
    positivity
  have hstrict : ContinuousAt (fderiv ℂ fun v => Θ (t₀, v)) v₀ :=
    (differentiableOn_fderiv isOpen_ball fun v hv =>
      (hd t₀ ht₀ v (ball_subset_closedBall hv)).differentiableWithinAt).continuousOn.continuousAt
        (ball_mem_nhds v₀ hr)
  have h₁ : ∀ᶠ y : T × V in 𝓝 (t₀, v₀), y.1 ∈ A ∧ ∀ v ∈ closedBall v₀ r,
      ‖Θ (y.1, v) - Θ (t₀, v)‖ ≤ ε / 2 * (r / 2) / 2 :=
    (continuous_fst.tendsto (t₀, v₀)).eventually ((eventually_mem_set.2 hA).and hnear)
  have h₂ : ∀ᶠ y : T × V in 𝓝 (t₀, v₀), y.2 ∈ ball v₀ (r / 2) ∧
      dist (fderiv ℂ (fun v => Θ (t₀, v)) y.2) (fderiv ℂ (fun v => Θ (t₀, v)) v₀) < ε / 2 :=
    (continuous_snd.tendsto (t₀, v₀)).eventually
      ((eventually_mem_set.2 (ball_mem_nhds v₀ (half_pos hr))).and
        (Metric.continuousAt_iff'.1 hstrict _ (half_pos hε)))
  filter_upwards [h₁, h₂] with y ⟨hyA, hy₁⟩ ⟨hyr, hy₂⟩
  have hsub : closedBall y.2 (r / 2) ⊆ closedBall v₀ r :=
    closedBall_subset_closedBall' (by linarith [mem_ball.1 hyr])
  have hle := norm_fderiv_le_of_norm_le (f := fun v => Θ (y.1, v) - Θ (t₀, v)) (x := y.2)
    (half_pos hr) (by positivity : 0 ≤ ε / 2 * (r / 2) / 2)
    (fun v hv => (hd _ hyA v (hsub hv)).sub (hd _ ht₀ v (hsub hv))) fun v hv => hy₁ v (hsub hv)
  have hmem : y.2 ∈ closedBall v₀ r := hsub (mem_closedBall_self (half_pos hr).le)
  rw [fderiv_fun_sub (hd _ hyA _ hmem) (hd _ ht₀ _ hmem)] at hle
  have h₃ : ε / 2 * (r / 2) / 2 / (r / 2) < ε / 2 := by
    rw [div_lt_iff₀ (half_pos hr)]
    have : 0 < ε / 2 * (r / 2) := by positivity
    linarith
  calc dist _ _ ≤ dist (fderiv ℂ (fun v => Θ (y.1, v)) y.2) (fderiv ℂ (fun v => Θ (t₀, v)) y.2) +
        dist (fderiv ℂ (fun v => Θ (t₀, v)) y.2) (fderiv ℂ (fun v => Θ (t₀, v)) v₀) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [dist_eq_norm]
        exact add_lt_add (hle.trans_lt h₃) hy₂
    _ = ε := add_halves ε

omit [NormedSpace ℂ T] [FiniteDimensional ℂ T] in
/-- **Where the derivative along the fibre is injective the map is injective on nearby fibres**, on
a neighbourhood that does not depend on the fibre. -/
theorem eventually_eq_of_injective_fderiv {Θ : T × V → W} {t₀ : T} {v₀ : V}
    (h : IsFibreHolomorphicAt Θ (t₀, v₀))
    (hinj : Injective (fderiv ℂ (fun v => Θ (t₀, v)) v₀)) :
    ∀ᶠ q : T × V × V in 𝓝 (t₀, v₀, v₀), Θ (q.1, q.2.1) = Θ (q.1, q.2.2) → q.2.1 = q.2.2 := by
  set A := fderiv ℂ (fun v => Θ (t₀, v)) v₀
  obtain ⟨K, hK, hKA⟩ := (A : V →ₗ[ℂ] W).injective_iff_antilipschitz.1 hinj
  have hc := Metric.continuousAt_iff'.1 (continuousAt_fderiv_fibre h) (1 / (2 * K))
    (by positivity)
  obtain ⟨S, hS, B, hB, hSB⟩ := mem_nhds_prod_iff.1 (h.and hc)
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  have hev : ∀ᶠ q : T × V × V in 𝓝 (t₀, v₀, v₀),
      q.1 ∈ S ∧ q.2.1 ∈ ball v₀ r ∧ q.2.2 ∈ ball v₀ r := by
    have h₁ : ∀ᶠ q : T × V × V in 𝓝 (t₀, v₀, v₀), q.1 ∈ S :=
      (continuous_fst.tendsto (t₀, v₀, v₀)).eventually hS
    have h₂ : ∀ᶠ q : T × V × V in 𝓝 (t₀, v₀, v₀), q.2.1 ∈ ball v₀ r :=
      ((continuous_fst.comp continuous_snd).tendsto (t₀, v₀, v₀)).eventually (ball_mem_nhds v₀ hr)
    have h₃ : ∀ᶠ q : T × V × V in 𝓝 (t₀, v₀, v₀), q.2.2 ∈ ball v₀ r :=
      ((continuous_snd.comp continuous_snd).tendsto (t₀, v₀, v₀)).eventually (ball_mem_nhds v₀ hr)
    exact h₁.and (h₂.and h₃)
  filter_upwards [hev] with ⟨t, v, w⟩ ⟨ht, hv, hw⟩ he
  have hall := fun y (hy : y ∈ ball v₀ r) => hSB (mk_mem_prod ht (hrB hy))
  have hle := (convex_ball v₀ r).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℂ)
    (f := fun v => Θ (t, v)) (φ := A) (C := 1 / (2 * K)) (fun y hy => (hall y hy).1.2)
    (fun y hy => by
      have := (hall y hy).2
      rw [dist_eq_norm] at this
      exact this.le) hw hv
  simp only at he
  rw [he, sub_self, zero_sub, norm_neg] at hle
  have h₁ := hKA.le_mul_dist v w
  rw [dist_eq_norm, dist_eq_norm] at h₁
  have h₂ : ‖(A : V →ₗ[ℂ] W) v - (A : V →ₗ[ℂ] W) w‖ = ‖A (v - w)‖ := by simp
  rw [h₂] at h₁
  have hK' : (0 : ℝ) < K := hK
  have h₃ : ‖v - w‖ ≤ 1 / 2 * ‖v - w‖ := by
    calc ‖v - w‖ ≤ K * (1 / (2 * K) * ‖v - w‖) := h₁.trans (by gcongr)
      _ = 1 / 2 * ‖v - w‖ := by field_simp
  have h₄ : ‖v - w‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h₄)

/-- **The degree at a zero of a map with a holomorphic section.**  The map `(s, θ)` is continuous
and holomorphic along `V`, `s` is a submersion along `V`, the derivative along `V` is injective, and
on the zeros of `s` the map `θ` has a right inverse `(ψ, κ)` with `ψ` holomorphic. -/
theorem hasDegreeOneAt_of_section {s : T × V → G} {θ : T × V → W} {t₀ : T} {v₀ : V} {b₀ : W}
    {ψ : W → T} {κ : W → V}
    (hdim : finrank ℂ T + finrank ℂ V = finrank ℂ G + finrank ℂ W)
    (hs : IsFibreHolomorphicAt s (t₀, v₀)) (hθ : IsFibreHolomorphicAt θ (t₀, v₀))
    (hs₀ : s (t₀, v₀) = 0) (hθ₀ : θ (t₀, v₀) = b₀)
    (hsurj : Surjective (fderiv ℂ (fun v => s (t₀, v)) v₀))
    (hinj : ∀ v, fderiv ℂ (fun v => s (t₀, v)) v₀ v = 0 →
      fderiv ℂ (fun v => θ (t₀, v)) v₀ v = 0 → v = 0)
    (hψ : ∀ᶠ b in 𝓝 b₀, DifferentiableAt ℂ ψ b) (hψ₀ : ψ b₀ = t₀) (hκ : Tendsto κ (𝓝 b₀) (𝓝 v₀))
    (hsec : ∀ᶠ b in 𝓝 b₀, s (ψ b, κ b) = 0 ∧ θ (ψ b, κ b) = b) :
    HasDegreeOneAt (fun x => (s x, θ x - b₀)) (t₀, v₀) := by
  set S := fderiv ℂ (fun v => s (t₀, v)) v₀
  set A := fderiv ℂ (fun v => θ (t₀, v)) v₀
  have hsd : HasFDerivAt (fun v => s (t₀, v)) S v₀ := hs.self_of_nhds.2.hasFDerivAt
  have hθd : HasFDerivAt (fun v => θ (t₀, v)) A v₀ := hθ.self_of_nhds.2.hasFDerivAt
  set K : Submodule ℂ V := LinearMap.ker (S : V →ₗ[ℂ] G)
  set I : Submodule ℂ W := K.map (A : V →ₗ[ℂ] W)
  obtain ⟨N, hIN⟩ := I.exists_isCompl
  set pr : W →L[ℂ] I := LinearMap.toContinuousLinearMap (I.projectionOnto N hIN)
  have hprI : ∀ i : I, pr i = i := fun i => Submodule.projectionOnto_apply_left hIN i
  have hprN : ∀ w, pr w = 0 ↔ w ∈ N := fun w => Submodule.projectionOnto_apply_eq_zero_iff hIN
  -- dimensions
  have hdK : finrank ℂ G + finrank ℂ K = finrank ℂ V := by
    rw [← (S : V →ₗ[ℂ] G).finrank_range_add_finrank_ker, LinearMap.range_eq_top.2 hsurj,
      finrank_top]
  have hdI : finrank ℂ I = finrank ℂ K := by
    have h : I = LinearMap.range ((A : V →ₗ[ℂ] W) ∘ₗ K.subtype) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [h]
    refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun k hk => ?_)
    exact Subtype.ext (hinj k k.2 hk)
  have hdN : finrank ℂ I + finrank ℂ N = finrank ℂ W := Submodule.finrank_add_eq_of_isCompl hIN
  -- the map with values in `G × I` is injective along the fibres
  have hΘ : IsFibreHolomorphicAt (fun x => (s x, pr (θ x))) (t₀, v₀) := by
    filter_upwards [hs, hθ] with x hx hx'
    exact ⟨hx.1.prodMk (pr.continuous.continuousAt.comp hx'.1),
      hx.2.prodMk (pr.differentiableAt.comp _ hx'.2)⟩
  have hΘd : HasFDerivAt (fun v => (s (t₀, v), pr (θ (t₀, v)))) (S.prod (pr.comp A)) v₀ :=
    hsd.prodMk (pr.hasFDerivAt.comp v₀ hθd)
  have hΘi : ∀ v, S v = 0 → pr (A v) = 0 → v = 0 := fun v h₁ h₂ => by
    have h₃ : A v ∈ I := Submodule.mem_map_of_mem (f := (A : V →ₗ[ℂ] W)) (show v ∈ K from h₁)
    have h₄ := hprI ⟨A v, h₃⟩
    rw [h₂] at h₄
    exact hinj v h₁ (congrArg Subtype.val h₄).symm
  have hfib := eventually_eq_of_injective_fderiv hΘ (by
    rw [hΘd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    exact hΘi v (congrArg Prod.fst hv) (congrArg Prod.snd hv))
  obtain ⟨O₁, hO₁, O₂, hO₂, hO₁₂⟩ := mem_nhds_prod_iff.1 hfib
  obtain ⟨O₃, hO₃, O₄, hO₄, hO₃₄⟩ := mem_nhds_prod_iff.1 hO₂
  replace hfib : ∀ t ∈ O₁, ∀ v ∈ O₃ ∩ O₄, ∀ v' ∈ O₃ ∩ O₄, s (t, v) = s (t, v') →
      pr (θ (t, v)) = pr (θ (t, v')) → v = v' := fun t ht v hv v' hv' h₁ h₂ =>
    hO₁₂ (mk_mem_prod ht (hO₃₄ (mk_mem_prod hv.1 hv'.2))) (Prod.ext h₁ h₂)
  have hO : O₃ ∩ O₄ ∈ 𝓝 v₀ := inter_mem hO₃ hO₄
  have hψc : Tendsto ψ (𝓝 b₀) (𝓝 t₀) := hψ₀ ▸ hψ.self_of_nhds.continuousAt
  have hgood : ∀ᶠ b in 𝓝 b₀, DifferentiableAt ℂ ψ b ∧ (s (ψ b, κ b) = 0 ∧ θ (ψ b, κ b) = b) ∧
      ψ b ∈ O₁ ∧ κ b ∈ O₃ ∩ O₄ :=
    hψ.and (hsec.and ((hψc.eventually hO₁).and (hκ.eventually hO)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hgood
  -- the derivative of `ψ` along `N`
  have hψN : Injective ((fderiv ℂ ψ b₀).comp N.subtypeL) := by
    set f : N → T := fun k => ψ (b₀ + k)
    have hsub : ∀ k ∈ ball (0 : N) ρ, b₀ + (k : W) ∈ ball b₀ ρ := fun k hk => by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.1 hk
    have hd : DifferentiableOn ℂ f (ball 0 ρ) := fun k hk =>
      (DifferentiableAt.comp (g := ψ) (f := fun k : N => b₀ + (k : W)) k (hball (hsub k hk)).1
        (N.subtypeL.differentiableAt.const_add b₀)).differentiableWithinAt
    have hi : InjOn f (ball 0 ρ) := fun k hk k' hk' he => by
      obtain ⟨-, ⟨h₁, h₂⟩, h₃, h₄⟩ := hball (hsub k hk)
      obtain ⟨-, ⟨h₁', h₂'⟩, -, h₄'⟩ := hball (hsub k' hk')
      replace he : ψ (b₀ + k) = ψ (b₀ + k') := he
      rw [← he] at h₁' h₂'
      have hκ := hfib _ h₃ _ h₄ _ h₄' (h₁.trans h₁'.symm) (by
        rw [h₂, h₂', map_add, map_add, (hprN k).2 k.2, (hprN k').2 k'.2])
      rw [← hκ, h₂] at h₂'
      exact Subtype.ext (add_left_cancel h₂')
    have hb := (bijective_fderiv_of_injOn (by omega) isOpen_ball hd hi (mem_ball_self hρ)).1
    have hc : HasFDerivAt f ((fderiv ℂ ψ b₀).comp N.subtypeL) 0 := by
      refine HasFDerivAt.comp (g := ψ) (f := fun k : N => b₀ + (k : W)) 0 ?_
        (N.subtypeL.hasFDerivAt.const_add b₀)
      simpa using hψ.self_of_nhds.hasFDerivAt
    rwa [hc.fderiv] at hb
  -- coordinates of the values
  set M₀ : W →L[ℂ] T × I := (fderiv ℂ ψ b₀).prod pr
  have hM₀i : Injective M₀ := (injective_iff_map_eq_zero _).2 fun w hw => by
    have hwN := (hprN w).1 (congrArg Prod.snd hw)
    have := (injective_iff_map_eq_zero _).1 hψN ⟨w, hwN⟩ (congrArg Prod.fst hw)
    exact congrArg Subtype.val this
  obtain ⟨M, hM⟩ : ∃ M : W ≃L[ℂ] T × I, (M : W →L[ℂ] T × I) = M₀ :=
    ⟨(LinearEquiv.ofInjectiveOfFinrankEq (M₀ : W →ₗ[ℂ] T × I) hM₀i
      (by rw [finrank_prod]; omega)).toContinuousLinearEquiv, rfl⟩
  set Ψ : W → T × I := fun b => (ψ b, pr b)
  have hΨd : HasStrictFDerivAt Ψ (M : W →L[ℂ] T × I) b₀ := by
    rw [hM]
    refine HasStrictFDerivAt.prodMk ?_ pr.hasStrictFDerivAt
    exact ((contDiffOn_of_differentiableOn isOpen_ball fun b hb =>
      (hball hb).1.differentiableWithinAt).contDiffAt (ball_mem_nhds b₀ hρ)).hasStrictFDerivAt
        (by simp)
  have hΨ₀ : Ψ b₀ = (t₀, pr b₀) := Prod.ext hψ₀ rfl
  have hc₁ : Tendsto Prod.fst (𝓝 (t₀, v₀)) (𝓝 t₀) := continuous_fst.tendsto (t₀, v₀)
  have hc₂ : Tendsto Prod.snd (𝓝 (t₀, v₀)) (𝓝 v₀) := continuous_snd.tendsto (t₀, v₀)
  have hθc : Tendsto θ (𝓝 (t₀, v₀)) (𝓝 b₀) := hθ₀ ▸ hθ.self_of_nhds.1
  have hpr₀ : Tendsto (fun x => pr (θ x)) (𝓝 (t₀, v₀)) (𝓝 (pr b₀)) :=
    (pr.continuous.tendsto b₀).comp hθc
  -- on the zeros of `s` the map `ψ` recovers the first coordinate
  have hfst : ∀ᶠ x in 𝓝 (t₀, v₀), s x = 0 → ψ (θ x) = x.1 := by
    have hO' : Ψ '' ball b₀ ρ ∈ 𝓝 (t₀, pr b₀) := by
      have h := image_mem_map (m := Ψ) (ball_mem_nhds b₀ hρ)
      rwa [hΨd.map_nhds_eq_of_equiv, hΨ₀] at h
    filter_upwards [hc₁.eventually hO₁, hc₂.eventually hO, (hc₁.prodMk_nhds hpr₀).eventually hO']
      with x h₁ h₂ ⟨b, hb, hbx⟩ h₀
    obtain ⟨-, ⟨h₃, h₄⟩, h₅, h₆⟩ := hball hb
    have hbx₁ : ψ b = x.1 := congrArg Prod.fst hbx
    rw [hbx₁] at h₃ h₄
    have hκ := hfib x.1 h₁ x.2 h₂ (κ b) h₆ (h₀.trans h₃.symm) (by
      rw [h₄]
      exact (congrArg Prod.snd hbx).symm)
    rw [← hκ] at h₄
    rw [show θ x = b from h₄, hbx₁]
  have hzero : ∀ᶠ x in 𝓝 (t₀, v₀), x.1 = t₀ → s (t₀, x.2) = 0 → pr (θ (t₀, x.2)) = pr b₀ →
      x = (t₀, v₀) := by
    filter_upwards [hc₂.eventually hO] with x hx h₁ h₂ h₃
    exact Prod.ext h₁ (hfib t₀ (mem_of_mem_nhds hO₁) _ hx _ (mem_of_mem_nhds hO) (h₂.trans hs₀.symm)
      (by rw [h₃, hθ₀]))
  have hsc : ∀ᶠ x in 𝓝 (t₀, v₀), ContinuousAt s x := hs.mono fun x hx => hx.1
  have hθc' : ∀ᶠ x in 𝓝 (t₀, v₀), ContinuousAt θ x := hθ.mono fun x hx => hx.1
  have hprc : ∀ᶠ x in 𝓝 (t₀, v₀), ContinuousAt (fun x => pr (θ x)) x :=
    hθc'.mono fun x hx => pr.continuous.continuousAt.comp hx
  have hψc' : ∀ᶠ x in 𝓝 (t₀, v₀), ContinuousAt (fun x => ψ (θ x)) x := by
    filter_upwards [hθc', hθc.eventually hψ] with x h₁ h₂
    exact h₂.continuousAt.comp h₁
  -- the product of the fibre at `t₀` and `T`
  have h₄ : HasDegreeOneAt (fun x : T × V => (s (t₀, x.2), (x.1 - t₀, pr (θ (t₀, x.2)) - pr b₀)))
      (t₀, v₀) := by
    set D : T × V →L[ℂ] G × (T × I) := (S.comp (ContinuousLinearMap.snd ℂ T V)).prod
      ((ContinuousLinearMap.fst ℂ T V).prod ((pr.comp A).comp (ContinuousLinearMap.snd ℂ T V)))
    have hDi : Injective D := (injective_iff_map_eq_zero _).2 fun x hx => by
      have h₁ : S x.2 = 0 := congrArg Prod.fst hx
      have h₂ : x.1 = 0 := congrArg (fun q => q.2.1) hx
      have h₃ : pr (A x.2) = 0 := congrArg (fun q => q.2.2) hx
      exact Prod.ext h₂ (hΘi _ h₁ h₃)
    obtain ⟨L, hL⟩ : ∃ L : (T × V) ≃L[ℂ] G × (T × I), (L : T × V →L[ℂ] G × (T × I)) = D :=
      ⟨(LinearEquiv.ofInjectiveOfFinrankEq (D : T × V →ₗ[ℂ] G × (T × I)) hDi
        (by simp only [finrank_prod]; omega)).toContinuousLinearEquiv, rfl⟩
    refine hasDegreeOneAt_of_hasFDerivAt (L := L) ?_ (by simp [hs₀, hθ₀]) ?_
    · rw [hL]
      refine (hsd.comp (t₀, v₀) (hasFDerivAt_snd (𝕜 := ℂ) (p := (t₀, v₀)))).prodMk
        ((hasFDerivAt_fst.sub_const t₀).prodMk (((pr.hasFDerivAt.comp v₀ hθd).comp (t₀, v₀)
          (hasFDerivAt_snd (𝕜 := ℂ) (p := (t₀, v₀)))).sub_const (pr b₀)))
    · have h : Tendsto (fun x : T × V => (t₀, x.2)) (𝓝 (t₀, v₀)) (𝓝 (t₀, v₀)) :=
        tendsto_const_nhds.prodMk_nhds hc₂
      filter_upwards [h.eventually hsc, h.eventually hprc] with x h₁ h₂
      exact (ContinuousAt.comp (f := fun x : T × V => (t₀, x.2)) h₁ (by fun_prop)).prodMk
        ((by fun_prop : ContinuousAt (fun x : T × V => x.1 - t₀) x).prodMk
          ((ContinuousAt.comp (f := fun x : T × V => (t₀, x.2)) h₂ (by fun_prop)).sub
            continuousAt_const))
  have h₃ : HasDegreeOneAt (fun x : T × V => (s x, (x.1 - t₀, pr (θ x) - pr b₀))) (t₀, v₀) := by
    refine h₄.of_homotopy (H := fun q => (s (t₀ + (1 - q.1 : ℂ) • (q.2.1 - t₀), q.2.2),
      (q.2.1 - t₀, pr (θ (t₀ + (1 - q.1 : ℂ) • (q.2.1 - t₀), q.2.2)) - pr b₀))) ?_ (by simp)
      (by simp)
    obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.1 (hsc.and (hprc.and hzero))
    filter_upwards [ball_mem_nhds (t₀, v₀) hr, hzero] with x hx hzx t ht
    have hmem : (t₀ + (1 - t : ℂ) • (x.1 - t₀), x.2) ∈ ball (t₀, v₀) r := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hx ⊢
      refine ⟨?_, hx.2⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) (dist_eq_norm x.1 t₀ ▸ hx.1)
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.2])]
      linarith [ht.1]
    obtain ⟨h₁, h₂, -⟩ := hrb hmem
    refine ⟨?_, fun h => ?_⟩
    · have hc : ContinuousAt (fun q : ℝ × T × V => (t₀ + (1 - q.1 : ℂ) • (q.2.1 - t₀), q.2.2))
        (t, x) := by fun_prop
      exact (ContinuousAt.comp (f := fun q : ℝ × T × V =>
        (t₀ + (1 - q.1 : ℂ) • (q.2.1 - t₀), q.2.2)) h₁ hc).prodMk
          ((by fun_prop : ContinuousAt (fun q : ℝ × T × V => q.2.1 - t₀) (t, x)).prodMk
            ((ContinuousAt.comp (f := fun q : ℝ × T × V =>
              (t₀ + (1 - q.1 : ℂ) • (q.2.1 - t₀), q.2.2)) h₂ hc).sub continuousAt_const))
    · simp only [Prod.mk_eq_zero] at h
      obtain ⟨h₅, h₆, h₇⟩ := h
      rw [h₆, smul_zero, add_zero] at h₅ h₇
      exact hzx (sub_eq_zero.1 h₆) h₅ (sub_eq_zero.1 h₇)
  have h₂ : HasDegreeOneAt (fun x : T × V => (s x, (ψ (θ x) - t₀, pr (θ x) - pr b₀))) (t₀, v₀) := by
    refine h₃.of_segment ?_ ?_ ?_
    · filter_upwards [hsc, hψc', hprc] with x h₁ h₂ h₃
      exact h₁.prodMk ((h₂.sub continuousAt_const).prodMk (h₃.sub continuousAt_const))
    · filter_upwards [hsc, hprc] with x h₁ h₂
      exact h₁.prodMk ((by fun_prop : ContinuousAt (fun x : T × V => x.1 - t₀) x).prodMk
        (h₂.sub continuousAt_const))
    · filter_upwards [hfst, h₃.eventually_eq] with x h₁ h₂ t ht h
      have h₅ : s x = 0 := by
        have := congrArg Prod.fst h
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, ← add_smul, sub_add_cancel,
          one_smul] at this
        exact this
      refine h₂ ?_
      rw [h₁ h₅, ← add_smul, sub_add_cancel, one_smul] at h
      exact h
  -- linear coordinates
  refine HasDegreeOneAt.of_comp ((ContinuousLinearEquiv.refl ℂ G).prodCongr M) ?_
  refine h₂.of_segment ?_ ?_ ?_
  · filter_upwards [hsc, hθc'] with x h₁ h₂
    exact h₁.prodMk (M.continuous.continuousAt.comp (h₂.sub continuousAt_const))
  · filter_upwards [hsc, hψc', hprc] with x h₁ h₂ h₃
    exact h₁.prodMk ((h₂.sub continuousAt_const).prodMk (h₃.sub continuousAt_const))
  · have hseg := eventually_segment_ne_zero (F := fun b => Ψ b - Ψ b₀) (L := M) (x := b₀)
      (hΨd.hasFDerivAt.sub_const _) (sub_self _)
    filter_upwards [hθc.eventually hseg, h₂.eventually_eq] with x h₁ h₅ t ht h
    have h₆ : s x = 0 := by
      have := congrArg Prod.fst h
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at this
      rw [← one_smul ℂ (s x), ← sub_add_cancel (1 : ℂ) t, add_smul]
      exact this
    have h₇ : θ x = b₀ := by
      refine h₁ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_
      have := congrArg Prod.snd h
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero] at this
      rw [add_comm, hΨ₀]
      push_cast
      rw [sub_sub_cancel]
      exact this
    exact h₅ (by simp [h₆, h₇, hψ₀])

end GromovWitten
