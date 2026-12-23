/-
Curves with two solutions of the normal equation exist for few structures.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.KernelFunctions
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SmallImageDirections
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SmallIndex

/-!
# Curves with two independent solutions of the normal equation

Near an immersed curve whose linear equation has index one, each curve is a small motion of it.  If
the normal equation of the near curve has two independent solutions, then one of their combinations
is a direction in which the motion changes while its equation changes only to second order.  So the
structures that have such a curve are a countable union of nowhere dense sets.

## Main definitions

* `FarFloer.Taubes.HasTwoSolutions`: the normal equation has two independent solutions.

## Main results

* `FarFloer.Taubes.IsFramedCurve.exists_nhds_meagre`: there are few structures with such curves.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {E : TangentBundle (𝓡 3) M → M} {N : ℕ} {ι : M → EuclideanSpace ℝ (Fin N)}

variable (α) in
/-- The normal equation of the curve `v` has two independent solutions. -/
def HasTwoSolutions (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
    (v : Parametrisation M) : Prop :=
  ∃ ξ : Fin 2 → SectionAlong fun _ : Unit => v, ∀ c : Fin 2 → ℝ,
    ∑ i, c i • ξ i ∈ normalSections α J (fun _ : Unit => v) ∧
      normalOperator α J (fun _ : Unit => v) 0 (∑ i, c i • ξ i) = 0 ∧
      (c ≠ 0 → ∃ z ∈ v.interior, (∑ i, c i • ξ i) () z ≠ 0)

/-- Near a curve with two independent solutions of the normal equation a small motion changes in the
direction of a solution. -/
private theorem exists_direction [CompactSpace M] [T2Space M] (hv : IsFramedCurve α J.1 v σ l e X T A)
    (hU : IsOpen (immersedPart v)) {z₀ : v.Domain} {θ : ℂ → ℂ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' immersedPart v)
    {δ₀ : ℝ} {q : ℕ} {P : (v.Domain → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin q)} {h : v.Domain → ℂ}
    {J' : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
    (hP : ∀ (h₁ : v.Domain → ℂ) (c : ℝ), IsSmallFunction α J.1 v (c • heightWeight v δ₀) h₁ →
      chartPairing z₀ θ h₁ = 0 → (∀ᶠ t in 𝓝 (0 : ℝ), IsNearlyHolomorphic α J'.1
          (moved E v (frameSection α J.1 v e (h + t • h₁) ())) X
            ((c * t ^ 2) • heightWeight v δ₀)) →
        P h₁ = 0 → ∀ z ∈ immersedPart v, h₁ z = 0)
    {v' : Parametrisation M} (hv' : HasTwoSolutions α J'.1 v')
    {K : SectionAlong (fun _ : Unit => v') →ₗ[ℝ] (v.Domain → ℂ)}
    (hK : ∀ ξ ∈ normalSections α J'.1 fun _ : Unit => v',
      normalOperator α J'.1 (fun _ : Unit => v') 0 ξ = 0 →
        ((∀ z ∈ v.interior, K ξ z = 0) → ∀ z ∈ v'.interior, ξ () z = 0) ∧
        ∃ C : ℝ, IsSmallFunction α J.1 v (C • heightWeight v δ₀) (K ξ) ∧
          ∀ᶠ t in 𝓝 (0 : ℝ), IsNearlyHolomorphic α J'.1
            (moved E v (frameSection α J.1 v e (h + t • K ξ) ())) X
              ((C * t ^ 2) • heightWeight v δ₀)) :
    ∃ (h₁ : v.Domain → ℂ) (C : ℝ), IsSmallFunction α J.1 v (C • heightWeight v δ₀) h₁ ∧
      chartPairing z₀ θ h₁ = 0 ∧ ‖P h₁‖ = 1 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), IsNearlyHolomorphic α J'.1
        (moved E v (frameSection α J.1 v e (h + t • h₁) ())) X
          ((C * t ^ 2) • heightWeight v δ₀) := by
  obtain ⟨ξ, hξ⟩ := hv'
  have h1 (i : Fin 2) : ContinuousOn (K (ξ i)) (immersedPart v) := by
    have h2 := hξ (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h2
    obtain ⟨C, hC, -⟩ := (hK _ h2.1 h2.2.1).2
    exact hC.contMDiffOn.continuousOn
  obtain ⟨c, hc, h2⟩ : ∃ c : Fin 2 → ℝ, c ≠ 0 ∧
      c 0 * chartPairing z₀ θ (K (ξ 0)) + c 1 * chartPairing z₀ θ (K (ξ 1)) = 0 := by
    by_cases h3 : chartPairing z₀ θ (K (ξ 0)) = 0
    · exact ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), by simp [h3]⟩
    · exact ⟨![-chartPairing z₀ θ (K (ξ 1)), chartPairing z₀ θ (K (ξ 0))],
        fun h => h3 (congrFun h 1), by simp [mul_comm]⟩
  obtain ⟨h3, h4, h5⟩ := hξ c
  obtain ⟨z, hz, hz0⟩ := h5 hc
  set η := ∑ i, c i • ξ i
  obtain ⟨h6, C, hC, h7⟩ := hK η h3 h4
  have h8 : chartPairing z₀ θ (K η) = 0 := by
    rw [show K η = c 0 • K (ξ 0) + c 1 • K (ξ 1) by simp [η, Fin.sum_univ_two],
      chartPairing_add hθ.continuous hθc hθs hU ((h1 0).const_smul _) ((h1 1).const_smul _),
      chartPairing_smul, chartPairing_smul, h2]
  have h9 : P (K η) ≠ 0 := fun h => hz0 (h6 (fun z hz => hP _ C hC h8 h7 h z
    ⟨hz, hv.injective_curveDeriv z hz⟩) z hz)
  have hr : 0 < ‖P (K η)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h9)
  set r := ‖P (K η)‖⁻¹
  refine ⟨r • K η, |C| * (r + r ^ 2), (hC.smul hU r).mono fun z _ => ?_, by
    rw [chartPairing_smul, h8, mul_zero], ?_, ?_⟩
  · rw [abs_of_pos hr, smul_smul]
    refine mul_le_mul_of_nonneg_right ?_ (heightWeight_pos v δ₀ z).le
    nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg r]
  · rw [map_smul, norm_smul, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 h9)
  · have h10 : Tendsto (fun t : ℝ => t * r) (𝓝 0) (𝓝 0) :=
      (continuous_mul_const r).tendsto' 0 0 (zero_mul r)
    filter_upwards [h10.eventually h7] with t ht
    rw [smul_smul]
    refine ht.mono fun z _ => mul_le_mul_of_nonneg_right ?_ (heightWeight_pos v δ₀ z).le
    have h11 : 0 ≤ t ^ 2 * r * |C| := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg (t * r))]

/-- Near an immersed curve with an operator of index one, the structures with a curve whose normal
equation has two independent solutions are meagre. -/
theorem IsFramedCurve.exists_nhds_meagre [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι x))
    {t : TopologicalSpace {v : Parametrisation M // ∃ J, IsCompatibleStructure α J ∧
      v.IsCurve α J}}
    (ht : ∀ v, ∃ δ₁ > 0, ∀ δ₀ ∈ Ioc 0 δ₁, ∀ δ > (0 : ℝ), {v' | ∃ w φ,
      IsNear ι v.1 w (δ • heightWeight v.1 δ₀) ∧
        IsCarried { v.1 with map := w } v'.1 φ} ∈ @nhds _ t v)
    (hv : IsFramedCurve α J.1 v σ l e X T A) (h0 : ¬ IsOrbitCylinder α v)
    (hi : HasSurfaceIndex v σ X T 1) :
    ∃ N ∈ 𝓝 (J, (⟨v, J.1, J.2, hv.isCurve⟩ :
      {v : Parametrisation M // ∃ J, IsCompatibleStructure α J ∧ v.IsCurve α J})),
      ∃ D : ℕ → Set {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J},
        (∀ i, interior (closure (D i)) = ∅) ∧
        Prod.fst '' {s ∈ N | s.2.1.IsCurve α s.1.1 ∧ HasTwoSolutions α s.1.1 s.2.1} ⊆
          ⋃ i, D i := by
  have hT := hv.isTransverseFrame hα J.2
  have hτ := hv.isCriticalFamily
  have hU := isOpen_immersedPart hα hv.isCurve
  obtain ⟨z₀, θ, hθ, hθc, hθs, hθτ, hθv⟩ := hT.exists_chartPairing_ne_zero hα hn hτ h0
  obtain ⟨q, B, Y, hB, hY, hBY, hYs⟩ := hT.exists_fields hα hn h0
  obtain ⟨δ₁, hδ₁, h1⟩ := hT.exists_estimate hα hn hE hτ hi hB hY hBY hYs hθ hθc hθs hθv
  obtain ⟨δ₂, hδ₂, h2⟩ := hT.mem_nhds_motion hα hn hE hι hι1 hι2 ht hτ hθ hθc hθs hθτ hθv
  obtain ⟨δ₃, hδ₃, h3⟩ := hv.exists_kernelFunctions hα hn hE
  have hδ₀ : 0 < min δ₁ (min δ₂ δ₃) := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  obtain ⟨d, hd, C, C', C'', ε, δ, P, K, L, U, hC, hε, hCε, hδ, hUo, hJU, hP, h4, h5⟩ :=
    h1 (min δ₁ (min δ₂ δ₃)) ⟨hδ₀, min_le_left _ _⟩
  obtain rfl : d = q := by
    push_cast at hd
    omega
  obtain ⟨δ₄, hδ₄, h6⟩ := h3 (min δ₁ (min δ₂ δ₃))
    ⟨hδ₀, (min_le_right _ _).trans (min_le_right _ _)⟩
  have h7 := h2 (min δ₁ (min δ₂ δ₃)) ⟨hδ₀, (min_le_right _ _).trans (min_le_left _ _)⟩
    (min (δ / 2) δ₄) (lt_min (half_pos hδ) hδ₄)
  generalize min δ₁ (min δ₂ δ₃) = δ₀ at *
  have hmot (h : v.Domain → ℂ) (κ : EuclideanSpace ℝ (Fin 0)) :
      motion α J.1 v e (k := 0) Fin.elim0 h κ = frameSection α J.1 v e h () :=
    funext fun z => by simp [motion]
  let ρ (j : ℕ) : ℝ := min 1 (δ / 2) / (j + 1)
  let Q (j : ℕ) (J' : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J})
      (h h₁ : v.Domain → ℂ) : Prop :=
    IsSmallMotion α J v e X (k := 0) Fin.elim0 E z₀ θ (heightWeight v δ₀) (δ / 2) J'.1 0 h 0 ∧
      IsSmallFunction α J.1 v ((j : ℝ) • heightWeight v δ₀) h₁ ∧ chartPairing z₀ θ h₁ = 0 ∧
      ‖P h₁‖ = 1 ∧ ∀ t ∈ Icc 0 (ρ j), IsNearlyHolomorphic α J'.1
        (moved E v (frameSection α J.1 v e (h + t • h₁) ())) X ((j * t ^ 2) • heightWeight v δ₀)
  have hw (z : v.Domain) := (heightWeight_pos v δ₀ z).le
  have h8 (j : ℕ) : interior (closure {J' ∈ U | ∃ h h₁, Q j J' h h₁}) = ∅ := by
    have hρ : 0 < ρ j := by positivity
    have hρ1 : ρ j * j ≤ δ / 2 := by
      rw [div_mul_eq_mul_div]
      exact div_le_of_le_mul₀ (by positivity) (by positivity) (mul_le_mul (min_le_right _ _)
        (lt_add_one _).le (by positivity) (by positivity))
    refine interior_closure_eq_empty (U := U) (fun J' hJ' => hJ'.1) ?_
    choose! h h₁ hQ using fun J' (hJ' : J' ∈ {J' ∈ U | ∃ h h₁, Q j J' h h₁}) => hJ'.2
    rw [← image_id {J' ∈ U | ∃ h h₁, Q j J' h h₁}]
    refine disjoint_interior_closure_image_of_directions (f := id) (κ := fun J' => P (h J'))
      (e := fun J' => P (h₁ J')) ?_ (fun J' hJ' => (hQ J' hJ').2.2.2.1) L
      (B := |C'| * j + 2 / (C * ρ j ^ 2)) (R := fun J' J'' x a => ‖x‖ ≤ 2 ∧ 0 ≤ a ∧
        ∀ h' h'' b, 0 ≤ b →
          IsSmallMotion α J v e X (k := 0) Fin.elim0 E z₀ θ (heightWeight v δ₀) δ J'.1 b h' 0 →
          IsSmallMotion α J v e X (k := 0) Fin.elim0 E z₀ θ (heightWeight v δ₀) δ J''.1 b h'' 0 →
            ‖x‖ ≤ C * (a + C' * b + ‖P (h'' - h') + L x‖)) hCε ?_ ?_
    · refine isBounded_iff_forall_norm_le.2 ⟨C'', forall_mem_image.2 fun J' hJ' => hP _ ?_⟩
      exact (hQ J' hJ').1.isSmallFunction.mono fun z _ =>
        mul_le_mul_of_nonneg_right (half_le_self hδ.le) (hw z)
    · rintro J' hJ' J'' hJ'' x a ⟨hx, ha, hR⟩ t ht
      obtain ⟨h9, h10, h11, -, h12⟩ := hQ J' hJ'
      obtain ⟨h13, -⟩ := hQ J'' hJ''
      rcases le_or_gt t (ρ j) with h14 | h14
      · have h15 := h12 t ⟨ht.1, h14⟩
        have h16 := hR (h J' + t • h₁ J') (h J'') (j * t ^ 2) (by positivity)
          ⟨(h9.isSmallFunction.add (h10.smul hU t) hU).mono fun z _ => ?_, by
            rw [norm_zero]; exact hδ.le, ?_, by rwa [hmot]⟩
          ⟨h13.isSmallFunction.mono fun z _ => ?_, by rw [norm_zero]; exact hδ.le,
            h13.chartPairing_eq, h13.isNearlyHolomorphic.mono fun z _ => ?_⟩
        · refine h16.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right ?_ a)
            (le_of_eq (congrArg norm ?_))) hC.le)
          · rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
            have h17 : 0 ≤ 2 / (C * ρ j ^ 2) := by positivity
            nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C') (Nat.cast_nonneg (α := ℝ) j)]
          · rw [map_sub, map_add, map_smul, sub_sub]
        · have h17 : t * j ≤ δ / 2 := (mul_le_mul_of_nonneg_right h14 (Nat.cast_nonneg j)).trans hρ1
          rw [abs_of_nonneg ht.1, smul_smul, ← add_smul]
          exact mul_le_mul_of_nonneg_right (by linarith) (hw z)
        · rw [chartPairing_add hθ.continuous hθc hθs hU h9.isSmallFunction.contMDiffOn.continuousOn
            (h10.contMDiffOn.continuousOn.const_smul t), chartPairing_smul, h9.chartPairing_eq, h11,
            mul_zero, add_zero]
        · exact mul_le_mul_of_nonneg_right (half_le_self hδ.le) (hw z)
        · exact mul_le_mul_of_nonneg_right (by positivity) (hw _)
      · have h15 : 2 ≤ C * (2 / (C * ρ j ^ 2) * t ^ 2) := by
          have h16 : ρ j ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hρ.le h14.le 2
          rw [show C * (2 / (C * ρ j ^ 2) * t ^ 2) = 2 * (t ^ 2 / ρ j ^ 2) by field_simp]
          have h17 : 1 ≤ t ^ 2 / ρ j ^ 2 := (one_le_div₀ (by positivity)).2 h16
          linarith
        refine hx.trans (h15.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
        have h16 : 0 ≤ |C'| * j * t ^ 2 := by positivity
        have h17 := norm_nonneg (P (h J'') - P (h J') - t • P (h₁ J') + L x)
        rw [add_mul]
        linarith
    · intro p hp
      obtain ⟨r, γ, hr, hγ0, hγ, h8⟩ := h4 p hp
      refine ⟨min r 1, γ, lt_min hr one_pos, hγ0, hγ.mono (ball_subset_ball (min_le_left _ _)),
        fun x hx y hy η hη => ?_⟩
      have hx' := ball_subset_ball (min_le_left r 1) hx
      have hy' := ball_subset_ball (min_le_left r 1) hy
      refine (h8 x hx' y hy' η hη).mono fun J' h9 => h9.mono fun J'' h10 => ⟨?_, ?_, ?_⟩
      · have h11 := ball_subset_ball (min_le_right r 1) hx
        have h12 := ball_subset_ball (min_le_right r 1) hy
        rw [mem_ball_zero_iff] at h11 h12
        exact (norm_sub_le y x).trans (by linarith)
      · exact add_nonneg (mul_nonneg hε.le (norm_nonneg _)) (le_of_lt hη)
      · intro h' h'' b hb hm' hm''
        simpa using h10 h' h'' 0 0 b hb hm' hm''
  refine ⟨_, prod_mem_nhds (inter_mem (hUo.mem_nhds hJU) h6) h7,
    fun j => {J' ∈ U | ∃ h h₁, Q j J' h h₁}, h8, ?_⟩
  rintro _ ⟨⟨J', v', hv'⟩, ⟨⟨⟨hJ', h9⟩, c, h, κ, φ, hφ, h10⟩, hv'J, hv'2⟩, rfl⟩
  obtain rfl : κ = 0 := Subsingleton.elim _ _
  have hm := h10 J' hv'J
  have hm' : IsSmallMotion α J v e X (k := 0) Fin.elim0 E z₀ θ (heightWeight v δ₀) (δ / 2) J'.1 0
      h 0 :=
    ⟨hm.isSmallFunction.mono fun z _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (hw z),
      by rw [norm_zero]; positivity, hm.chartPairing_eq, hm.isNearlyHolomorphic⟩
  rw [hmot] at hφ
  obtain ⟨K', hK'⟩ := h9 v' c h φ hv'J (hm.isSmallFunction.mono fun z _ =>
    mul_le_mul_of_nonneg_right (min_le_right _ _) (hw z)) hφ
  obtain ⟨h₁, C₁, h11, h12, h13, h14⟩ := exists_direction hv hU hθ hθc hθs (P := P) (h := h)
    (fun h₁ c hh₁ hp ht => (h5 J' hJ').1 h h₁ 0 c hm' hh₁ hp (ht.mono fun t ht => by rwa [hmot]))
    hv'2 hK'
  obtain ⟨r, hr, h15⟩ := Metric.eventually_nhds_iff.1 h14
  obtain ⟨j, hj⟩ := exists_nat_ge (max |C₁| (1 / r))
  have hj1 : C₁ ≤ j := (le_abs_self C₁).trans ((le_max_left _ _).trans hj)
  refine mem_iUnion.2 ⟨j, hJ', h, h₁, hm', h11.mono fun z _ =>
    mul_le_mul_of_nonneg_right hj1 (hw z), h12, h13, fun t ht => (h15 ?_).mono fun z _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj1 (sq_nonneg t)) (hw _)⟩
  have h16 : 1 / r < j + 1 := ((le_max_right _ _).trans hj).trans_lt (lt_add_one _)
  rw [dist_zero_right, Real.norm_of_nonneg ht.1]
  refine ht.2.trans_lt ((div_lt_iff₀ (by positivity)).2 ((min_le_left _ _).trans_lt ?_))
  rwa [div_lt_iff₀' hr] at h16

end FarFloer.Taubes
