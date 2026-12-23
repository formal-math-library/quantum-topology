/-
Curves on a surface in `ℝ × S³` with given velocity.
-/
import Canon.Lemmas.InstantonFloer.SurfaceEquation
import Canon.Lemmas.InstantonFloer.TangentField
import Mathlib.Analysis.Calculus.Implicit

/-!
# Tangent vectors of surfaces as velocities

A tangent vector of a surface in `ℝ × S³`, on which the differential of a defining function
vanishes, is the velocity of a curve on the surface.

## Main results

* `SingularInstanton.IsSurfaceFunctionOn.exists_curve`: the curve.
* `SingularInstanton.IsSurfaceFunctionOn.surfaceDeriv_velocity`: velocities are tangent.
-/

open Filter Function Set Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SingularInstanton

variable {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} {p : ℝ × ℍ[ℝ]}

theorem ofComponents_eq (p : ℝ × ℍ[ℝ]) (w : Fin 4 → ℝ) : ofComponents p w =
    w 0 • ((1 : ℝ), (0 : ℍ[ℝ])) + ∑ k : Fin 3, w k.succ • ((0 : ℝ), p.2 * imUnit k) := by
  ext : 1 <;> simp [ofComponents, Prod.fst_sum, Prod.snd_sum]

/-- Every tangent vector of `ℝ × S³` has components. -/
theorem exists_ofComponents_eq (hp : ‖p.2‖ = 1) {v : ℝ × ℍ[ℝ]} (h : ⟪p.2, v.2⟫ = 0) :
    ∃ w, ofComponents p w = v ∧ w 0 = v.1 :=
  ⟨Fin.cons v.1 fun k => ⟪v.2, p.2 * imUnit k⟫, Prod.ext rfl (sum_inner_smul_mul_imUnit hp h), rfl⟩

/-- The differential in the frame of a function that is given on `ℝ × ℍ`. -/
theorem surfaceDeriv_eq_of_hasFDerivAt {D : ℝ × ℍ[ℝ] →L[ℝ] ℂ}
    (hD : HasFDerivAt (fun q : ℝ × ℍ[ℝ] => ζ q.1 q.2) D p) (w : Fin 4 → ℝ) :
    surfaceDeriv ζ p w = D (ofComponents p w) := by
  have h1 : deriv (fun s => ζ s p.2) p.1 = D (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℍ[ℝ] => ζ q.1 q.2) (f := fun s => (s, p.2)) p.1
      hD ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have h2 (k : Fin 3) : frameDeriv k (ζ p.1) p.2 = D (0, p.2 * imUnit k) :=
    frameDeriv_eq_of_hasFDerivAt k (HasFDerivAt.comp (g := fun q : ℝ × ℍ[ℝ] => ζ q.1 q.2)
      (f := fun x => (p.1, x)) p.2 hD (hasFDerivAt_prodMk_right p.1 p.2))
  simp only [surfaceDeriv, h1, h2, ofComponents_eq, map_add, map_smul, map_sum]

theorem inner_ofComponents (p : ℝ × ℍ[ℝ]) (w : Fin 4 → ℝ) : ⟪p.2, (ofComponents p w).2⟫ = 0 :=
  inner_self_sum_smul_mul_imUnit p.2 fun k => w k.succ

section

variable (h : IsSurfaceFunctionOn S U ζ) (hp : p ∈ U) (h1 : ‖p.2‖ = 1)
include h hp h1

/-- Near a point of its domain the defining function is smooth. -/
theorem IsSurfaceFunctionOn.eventually_mem : ∀ᶠ q : ℝ × ℍ[ℝ] in 𝓝 p,
    q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U := by
  have h2 : p.2 ≠ 0 := fun h2 => by simp [h2] at h1
  have h3 : ContinuousAt (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) p :=
    continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 h2)).smul
      continuousAt_snd)
  exact (continuousAt_snd.eventually_ne h2).and (h3.eventually (h.1.mem_nhds
    (by simpa [h1] using hp)))

theorem IsSurfaceFunctionOn.contDiffAt :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => ζ q.1 (‖q.2‖⁻¹ • q.2)) p :=
  h.2.1.contDiffAt (h.eventually_mem hp h1)

/-- **Tangent vectors are velocities** of curves on the surface. -/
theorem IsSurfaceFunctionOn.exists_curve (hS : p ∈ S) {w : Fin 4 → ℝ}
    (hw : surfaceDeriv ζ p w = 0) : ∃ γ : ℝ → ℝ × ℍ[ℝ], γ 0 = p ∧ (∀ s, γ s ∈ S) ∧
      HasDerivAt γ (ofComponents p w) 0 := by
  classical
  set g : ℝ × ℍ[ℝ] → ℂ := fun q => ζ q.1 (‖q.2‖⁻¹ • q.2) with hg
  have hD := (h.contDiffAt hp h1).hasStrictFDerivAt (by simp)
  set D := fderiv ℝ g p
  have hs (w) : surfaceDeriv ζ p w = D (ofComponents p w) :=
    surfaceDeriv_eq_fderiv h1 hD.differentiableAt w
  have hΦ := hD.prodMk ((hasStrictFDerivAt_norm_sq p.2).comp p hasStrictFDerivAt_snd)
  set Φ' := D.prod ((2 • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ]))
  have hr : Φ'.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun z => ?_
    obtain ⟨w', hw'⟩ := h.2.2.2 p ⟨hS, hp⟩ (z.1 - D (0, (z.2 / 2) • p.2))
    refine ⟨ofComponents p w' + (0, (z.2 / 2) • p.2), Prod.ext ?_ ?_⟩
    · change D _ = _
      rw [map_add, ← hs, hw', sub_add_cancel]
    · change (2 • innerSL ℝ p.2) ((ofComponents p w').2 + (z.2 / 2) • p.2) = _
      simp [inner_add_right, inner_ofComponents, inner_smul_right, h1]
      ring
  have hk : ofComponents p w ∈ Φ'.ker := by
    refine LinearMap.mem_ker.2 (Prod.ext ((hs w).symm.trans hw) ?_)
    change (2 • innerSL ℝ p.2) (ofComponents p w).2 = 0
    simp [inner_ofComponents]
  -- the curve of the implicit function theorem
  set F := hΦ.implicitFunction _ Φ' hr (g p, ‖p.2‖ ^ 2)
  let γ : ℝ → ℝ × ℍ[ℝ] := fun s => F (s • ⟨_, hk⟩)
  have hv : HasDerivAt (fun s : ℝ => s • (⟨_, hk⟩ : Φ'.ker)) ⟨_, hk⟩ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (⟨_, hk⟩ : Φ'.ker)
  have hF : HasStrictFDerivAt F Φ'.ker.subtypeL 0 := hΦ.to_implicitFunction hr
  have h0 : γ 0 = p := by
    change F _ = p
    rw [zero_smul]
    exact hΦ.implicitFunction_apply_image hr
  have hγ : HasDerivAt γ (ofComponents p w) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (zero_smul ℝ _).symm
  have hS' : ∀ᶠ s in 𝓝 0, γ s ∈ S := by
    have h2 : Tendsto (fun s : ℝ => ((g p, ‖p.2‖ ^ 2), s • (⟨_, hk⟩ : Φ'.ker))) (𝓝 0)
        (𝓝 ((g p, ‖p.2‖ ^ 2), 0)) :=
      tendsto_const_nhds.prodMk_nhds (by simpa using hv.continuousAt.tendsto)
    have h3 := hγ.continuousAt.tendsto
    rw [h0] at h3
    filter_upwards [h2.eventually (hΦ.map_implicitFunction_eq hr),
      h3.eventually (h.eventually_mem hp h1)] with s h4 h5
    have h6 : ‖(γ s).2‖ = 1 := by
      have h7 : ‖(γ s).2‖ ^ 2 = ‖p.2‖ ^ 2 := congrArg Prod.snd h4
      rw [h1] at h7
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h7
    have h7 : g (γ s) = g p := congrArg Prod.fst h4
    simp only [hg, h6, h1, inv_one, one_smul] at h7 h5
    exact (h.2.2.1 _ _ h6 h5.2).1 (h7.trans ((h.2.2.1 _ _ h1 hp).2 hS))
  refine ⟨fun s => if γ s ∈ S then γ s else p, by simp [h0, hS], fun s => ?_,
    hγ.congr_of_eventuallyEq (hS'.mono fun s hs => if_pos hs)⟩
  dsimp only
  split_ifs <;> assumption

/-- **Velocities are tangent** to the surface. -/
theorem IsSurfaceFunctionOn.surfaceDeriv_velocity {γ : ℝ → ℝ × ℍ[ℝ]} {w : Fin 4 → ℝ}
    (h0 : γ 0 = p) (hγ : ∀ s, γ s ∈ S) (hS : ∀ q ∈ S, ‖q.2‖ = 1)
    (hw : HasDerivAt γ (ofComponents p w) 0) : surfaceDeriv ζ p w = 0 := by
  have hD := (h.contDiffAt hp h1).differentiableAt (by simp)
  rw [surfaceDeriv_eq_fderiv h1 hD]
  have h2 := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw h0.symm
  refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
  have h3 := hw.continuousAt.tendsto
  rw [h0] at h3
  filter_upwards [h3.eventually (h.eventually_mem hp h1)] with s h4
  have h5 := hS _ (hγ s)
  simp only [h5, inv_one, one_smul] at h4
  simp only [comp_apply, h5, inv_one, one_smul]
  exact (h.2.2.1 _ _ h5 h4.2).2 (hγ s)

/-- **Horizontal tangent planes.**  All curves on the surface through a point have velocities
without a component in the direction of time if and only if all tangent vectors have none. -/
theorem IsSurfaceFunctionOn.forall_curve_iff (hp' : p ∈ S) (hS : ∀ q ∈ S, ‖q.2‖ = 1) :
    (∀ (γ : ℝ → ℝ × ℍ[ℝ]) (w : ℝ × ℍ[ℝ]), γ 0 = p → (∀ s, γ s ∈ S) → HasDerivAt γ w 0 → w.1 = 0) ↔
      ∀ c, surfaceDeriv ζ p c = 0 → c 0 = 0 := by
  refine ⟨fun h2 c hc => ?_, fun h2 γ w h0 hγ hw => ?_⟩
  · obtain ⟨γ, h0, hγ, hw⟩ := h.exists_curve hp h1 hp' hc
    exact h2 γ _ h0 hγ hw
  · have h3 : HasDerivAt (fun s => ‖(γ s).2‖ ^ 2) (2 * ⟪p.2, w.2⟫) 0 := by
      have h' : HasDerivAt (fun s => (γ s).2) w.2 0 :=
        (hasFDerivAt_snd (𝕜 := ℝ) (p := γ 0)).comp_hasDerivAt 0 hw
      rw [← h0]
      exact h'.norm_sq
    have h4 : ⟪p.2, w.2⟫ = 0 := by
      have h5 := h3.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun s => by simp [hS _ (hγ s)]))
      linarith
    obtain ⟨c, rfl, h5⟩ := exists_ofComponents_eq h1 h4
    exact h2 c (h.surfaceDeriv_velocity hp h1 h0 hγ hS hw)

end

end SingularInstanton
