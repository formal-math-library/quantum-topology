/-
The change of the local curvature of a connection between trivialisations.
-/
import Canon.Gauge.MatrixBundle
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# The curvature on overlaps

* `Manifold.mfderiv_tangentCoordChange_eq`: the derivative of a map read in a chart.
* `Gauge.MatrixBundle.mul_curvatureWithin_eq_of_eventually`: the law on a vector space.
* `Gauge.MatrixBundle.Connection.mul_curvature_of_eqOn`: the curvature under a change `γ` of the
  local forms.
* `Gauge.MatrixBundle.Connection.transition_mul_curvature`: `g i j F j = F i g i j`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The derivative of a map read in another chart. -/
theorem mfderiv_tangentCoordChange_eq {f : M → 𝔸} {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hf : MDifferentiableAt I 𝓘(ℝ, 𝔸) f ((extChartAt I x₀).symm z)) (w : E) :
    NormedSpace.fromTangentSpace (f ((extChartAt I x₀).symm z))
      (mfderiv I 𝓘(ℝ, 𝔸) f ((extChartAt I x₀).symm z)
        (tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) w)) =
      fderivWithin ℝ (fun z' => f ((extChartAt I x₀).symm z')) (range I) z w := by
  set p := (extChartAt I x₀).symm z with hp
  set c : E → E := extChartAt I p ∘ (extChartAt I x₀).symm
  have hps : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hcz : c z = extChartAt I p p := rfl
  have hd : fderivWithin ℝ c (range I) z = tangentCoordChange I x₀ p p := by
    rw [tangentCoordChange_def, hp, (extChartAt I x₀).right_inv hz]
  have hc : DifferentiableWithinAt ℝ c (range I) z := by
    have h := hasFDerivWithinAt_tangentCoordChange (I := I) (x := x₀) (y := p) (z := p)
      ⟨hps, mem_extChartAt_source p⟩
    rw [hp, (extChartAt I x₀).right_inv hz] at h
    exact h.differentiableWithinAt
  have hF : DifferentiableWithinAt ℝ (f ∘ (extChartAt I p).symm) (range I) (extChartAt I p p) :=
    (mdifferentiableAt_iff _ _).1 hf |>.2
  have hmaps : MapsTo c (range I) (range I) := fun y _ =>
    ⟨_, (congrFun (extChartAt_coe (I := I) p) _).symm⟩
  have hu : UniqueDiffWithinAt ℝ (range I) z :=
    I.uniqueDiffOn _ (extChartAt_target_subset_range x₀ hz)
  have heq : (fun z' => f ((extChartAt I x₀).symm z')) =ᶠ[𝓝[range I] z]
      (f ∘ (extChartAt I p).symm) ∘ c := by
    have h1 : (extChartAt I x₀).target ∈ 𝓝[range I] z := by
      have := extChartAt_target_mem_nhdsWithin' (I := I) hps
      rwa [hp, (extChartAt I x₀).right_inv hz] at this
    have hcont : ContinuousWithinAt (extChartAt I x₀).symm (range I) z :=
      (continuousOn_extChartAt_symm x₀ z hz).mono_of_mem_nhdsWithin h1
    filter_upwards [hcont.tendsto.eventually
      ((isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source (I := I) p))] with y hy
    exact congrArg f ((extChartAt I p).left_inv hy).symm
  rw [heq.fderivWithin_eq (congrArg f ((extChartAt I p).left_inv (mem_extChartAt_source (I := I) p)).symm),
    fderivWithin_comp z (hcz ▸ hF) hc hmaps hu, hd, hcz, hf.mfderiv]
  rfl

end Manifold

namespace Gauge.MatrixBundle

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The law of change of the curvature on a vector space: if `γ a' = a γ + dγ` near `x` within `s`,
then `γ (da' + a' ∧ a') = (da + a ∧ a) γ` at `x`. -/
theorem mul_curvatureWithin_eq_of_eventually {a a' : E → E [⋀^Fin 1]→L[ℝ] 𝔸} {γ : E → 𝔸}
    {s : Set E} {x : E} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hx' : x ∈ closure (interior s))
    (ha : DifferentiableWithinAt ℝ a s x) (ha' : DifferentiableWithinAt ℝ a' s x)
    (hγ : ContDiffWithinAt ℝ 2 γ s x)
    (h : ∀ᶠ z in 𝓝[s] x, ∀ w : E, γ z * a' z ![w] = a z ![w] * γ z + fderivWithin ℝ γ s z w)
    (u v : E) :
    γ x * (extDerivWithin a' s x ![u, v] + (a' x ![u] * a' x ![v] - a' x ![v] * a' x ![u])) =
      (extDerivWithin a s x ![u, v] + (a x ![u] * a x ![v] - a x ![v] * a x ![u])) * γ x := by
  have hsx : UniqueDiffWithinAt ℝ s x := hs x hx
  have hγd : DifferentiableWithinAt ℝ γ s x := hγ.differentiableWithinAt (by norm_num)
  have hγ2 : DifferentiableWithinAt ℝ (fderivWithin ℝ γ s) s x :=
    (hγ.fderivWithin_right hs (by norm_num) hx).differentiableWithinAt one_ne_zero
  have hsymm : fderivWithin ℝ (fderivWithin ℝ γ s) s x u v =
      fderivWithin ℝ (fderivWithin ℝ γ s) s x v u :=
    hγ.isSymmSndFDerivWithinAt (by simp) hs hx' hx u v
  -- the relation at `x`
  have h0 : ∀ w : E, γ x * a' x ![w] = a x ![w] * γ x + fderivWithin ℝ γ s x w :=
    h.self_of_nhdsWithin hx
  -- derivatives of both sides of the relation, for a fixed vector `w`
  have key : ∀ w t : E, γ x * fderivWithin ℝ a' s x t ![w] + fderivWithin ℝ γ s x t * a' x ![w] =
      a x ![w] * fderivWithin ℝ γ s x t + fderivWithin ℝ a s x t ![w] * γ x +
        fderivWithin ℝ (fderivWithin ℝ γ s) s x t w := by
    intro w t
    have e1 := hγd.hasFDerivWithinAt.mul'
      (ha'.hasFDerivWithinAt.continuousAlternatingMap_apply_const ![w])
    have e2 := ((ha.hasFDerivWithinAt.continuousAlternatingMap_apply_const ![w]).mul'
      hγd.hasFDerivWithinAt).add
        (hγ2.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const w x s))
    have e3 : (fun z => γ z * a' z ![w]) =ᶠ[𝓝[s] x]
        fun z => a z ![w] * γ z + fderivWithin ℝ γ s z w := h.mono fun z hz => hz w
    have e4 := hsx.eq e1 (e2.congr_of_eventuallyEq e3 (h0 w))
    have e5 := congrArg (fun L : E →L[ℝ] 𝔸 => L t) e4
    simpa using e5
  have hd : ∀ b : E → E [⋀^Fin 1]→L[ℝ] 𝔸, DifferentiableWithinAt ℝ b s x →
      extDerivWithin b s x ![u, v] = fderivWithin ℝ b s x u ![v] - fderivWithin ℝ b s x v ![u] := by
    intro b hb
    have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
      funext j
      fin_cases j
      rfl
    have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
      funext j
      fin_cases j
      rfl
    rw [extDerivWithin_apply hb hsx]
    simp [Fin.sum_univ_two, h0, h1, sub_eq_add_neg,
      fderivWithin_continuousAlternatingMap_apply_const_apply hsx hb]
  rw [hd a ha, hd a' ha']
  have hu0 := h0 u
  have hv0 := h0 v
  have K1 := key v u
  have K2 := key u v
  rw [hsymm] at K1
  generalize fderivWithin ℝ (fderivWithin ℝ γ s) s x v u = c at K1 K2
  generalize fderivWithin ℝ a' s x u ![v] = P at K1 ⊢
  generalize fderivWithin ℝ a' s x v ![u] = Q at K2 ⊢
  generalize fderivWithin ℝ a s x u ![v] = R at K1 ⊢
  generalize fderivWithin ℝ a s x v ![u] = S at K2 ⊢
  generalize fderivWithin ℝ γ s x u = m at K1 K2 hu0 hv0
  generalize fderivWithin ℝ γ s x v = n at K1 K2 hu0 hv0
  generalize a' x ![u] = p at K1 K2 hu0 hv0 ⊢
  generalize a' x ![v] = q at K1 K2 hu0 hv0 ⊢
  generalize a x ![u] = r at K1 K2 hu0 hv0 ⊢
  generalize a x ![v] = t at K1 K2 hu0 hv0 ⊢
  generalize γ x = g at K1 K2 hu0 hv0 ⊢
  have K1' : g * P = t * m + R * g + c - m * q := eq_sub_of_add_eq K1
  have K2' : g * Q = r * n + S * g + c - n * p := eq_sub_of_add_eq K2
  calc g * (P - Q + (p * q - q * p)) = g * P - g * Q + (g * p) * q - (g * q) * p := by
        noncomm_ring
    _ = (t * m + R * g + c - m * q) - (r * n + S * g + c - n * p) + (r * g + m) * q -
          (t * g + n) * p := by rw [K1', K2', hu0, hv0]
    _ = t * m + R * g - r * n - S * g + r * (g * q) - t * (g * p) := by noncomm_ring
    _ = t * m + R * g - r * n - S * g + r * (t * g + n) - t * (r * g + m) := by rw [hu0, hv0]
    _ = (R - S + (r * t - t * r)) * g := by noncomm_ring

end VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {P : MatrixBundle I M G}

/-- The law of change of the curvature: if `γ a' = a γ + dγ` on an open set for a local form `a`
of one connection and a local form `a'` of another, then `γ F' = F γ` there. -/
theorem Connection.mul_curvature_of_eqOn (A A' : P.Connection) (i j : P.ι) {U : Set M}
    (hU : IsOpen U) (hUi : U ⊆ P.baseSet i) (hUj : U ⊆ P.baseSet j) {γ : M → 𝔸}
    (hγ : ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ γ U)
    (h : ∀ y ∈ U, ∀ v : TangentSpace I y, γ y * A'.form j y ![v] = A.form i y ![v] * γ y +
      NormedSpace.fromTangentSpace (γ y) (mfderiv I 𝓘(ℝ, 𝔸) γ y v))
    {x : M} (hx : x ∈ U) (u v : TangentSpace I x) :
    γ x * A'.curvature j x ![u, v] = A.curvature i x ![u, v] * γ x := by
  have hzT : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hT : (extChartAt I x).target ∈ 𝓝[range I] (extChartAt I x x) :=
    extChartAt_target_mem_nhdsWithin x
  have hpre : (extChartAt I x).symm ⁻¹' U ∈ 𝓝[range I] (extChartAt I x x) :=
    nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
      (hU.mem_nhds (by rwa [extChartAt_to_inv])))
  have hdiff : ∀ (B : P.Connection) (k : P.ι), x ∈ P.baseSet k → DifferentiableWithinAt ℝ
      (Manifold.formInChartB I x (B.form k)) (range I) (extChartAt I x x) := fun B k hk => by
    refine ((B.smoothOn k x _ ⟨hzT, by simpa using hk⟩).differentiableWithinAt
      (by simp)).mono_of_mem_nhdsWithin ?_
    exact inter_mem hT (nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
      ((P.isOpen_baseSet k).mem_nhds (by simpa using hk))))
  have hγ2 : ContDiffWithinAt ℝ 2 (fun z => γ ((extChartAt I x).symm z)) (range I)
      (extChartAt I x x) := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ (γ ∘ (extChartAt I x).symm)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :=
      hγ.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left) fun _ hz => hz.2
    exact (((contMDiffOn_iff_contDiffOn.mp h1) _ ⟨hzT, by simpa using hx⟩).mono_of_mem_nhdsWithin
      (inter_mem hT hpre)).of_le (by decide)
  have hzR : extChartAt I x x ∈ range I := extChartAt_target_subset_range x hzT
  have key := mul_curvatureWithin_eq_of_eventually
    (a := Manifold.formInChartB I x (A.form i)) (a' := Manifold.formInChartB I x (A'.form j))
    (γ := fun z => γ ((extChartAt I x).symm z)) I.uniqueDiffOn hzR
    (I.range_subset_closure_interior hzR) (hdiff A i (hUi hx)) (hdiff A' j (hUj hx)) hγ2 (by
      filter_upwards [inter_mem hT hpre] with z hz w
      have hp : (extChartAt I x).symm z ∈ U := hz.2
      have hm : MDifferentiableAt I 𝓘(ℝ, 𝔸) γ ((extChartAt I x).symm z) :=
        (hγ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
      rw [← Manifold.mfderiv_tangentCoordChange_eq hz.1 hm w]
      have h2 : ∀ η : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] 𝔸,
          Manifold.formInChartB I x η z ![w] = η ((extChartAt I x).symm z)
            ![tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z) w] := by
        intro η
        rw [Manifold.formInChart_apply]
        exact congrArg _ (funext fun t => by fin_cases t; rfl)
      rw [h2, h2]
      exact h _ hp _) u v
  have hself : ∀ η : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] 𝔸,
      Manifold.formInChartB I x η (extChartAt I x x) = η x := by
    intro η
    ext w
    rw [Manifold.formInChart_apply, extChartAt_to_inv]
    congr 1
    funext t
    exact tangentCoordChange_self (mem_extChartAt_source x)
  rw [hself, hself, extChartAt_to_inv] at key
  simp only [Connection.curvature, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_one, ContinuousLinearMap.mul_apply']
  exact key

/-- On an overlap the local curvatures are conjugate by the transition function:
`g i j F j = F i g i j`. -/
theorem Connection.transition_mul_curvature (A : P.Connection) (i j : P.ι) {x : M}
    (hx : x ∈ P.baseSet i ∩ P.baseSet j) (u v : TangentSpace I x) :
    P.transition i j x * A.curvature j x ![u, v] = A.curvature i x ![u, v] * P.transition i j x :=
  A.mul_curvature_of_eqOn A i j ((P.isOpen_baseSet i).inter (P.isOpen_baseSet j))
    inter_subset_left inter_subset_right (P.contMDiffOn_transition i j) (fun y hy w => by
      rw [A.compatible i j y hy w, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        P.transition_mul i j i y ⟨hy, hy.1⟩, P.transition_self i y hy.1, one_mul, one_mul])
    hx u v

end Gauge.MatrixBundle
