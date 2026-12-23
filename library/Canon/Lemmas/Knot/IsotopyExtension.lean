/-
Topological isotopy extension for smooth families of links in a finite-dimensional space.
-/
import Canon.Lemmas.Analysis.LipschitzFlow
import Canon.Lemmas.Analysis.ParametricMcShane
import Canon.Lemmas.Knot.IsotopyTrack
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Isotopy extension, topological form

A smooth isotopy of links in a finite-dimensional real normed space is induced by an isotopy of the
ambient space through homeomorphisms: if `F u i t` is a family of closed curves as in
`IsotopyTrack.exists_lipschitz_on_track`, there are homeomorphisms `h u` of the ambient space,
depending continuously on `u`, with `h 0 = id` and `h u (F 0 i t) = F u i t` for `u ∈ [0, 1]`.

The velocity `∂F/∂u` on the moving curves is extended, coordinate by coordinate, by McShane's
formula to a bounded vector field that is Lipschitz in space and continuous in time; `h u` is the
flow of this field from time `0` to time `u`.

The homeomorphisms obtained are Lipschitz with Lipschitz inverses.  Nothing is said about their
differentiability.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace IsotopyExtension

open IsotopyTrack

/-- A function of three variables whose middle variable runs over a discrete space is jointly
continuous as soon as it is jointly continuous in the other two for each value of the middle
one. -/
theorem continuous_uncurry_of_discrete {X Y Z ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace ι] [DiscreteTopology ι] (f : X → ι → Y → Z)
    (h : ∀ i, Continuous fun q : X × Y => f q.1 i q.2) :
    Continuous fun q : X × (ι × Y) => f q.1 q.2.1 q.2.2 := by
  have h1 : Continuous fun r : ι × (X × Y) => f r.2.1 r.1 r.2.2 :=
    continuous_prod_of_discrete_left.2 fun i => h i
  exact h1.comp (by fun_prop : Continuous fun q : X × (ι × Y) => (q.2.1, (q.1, q.2.2)))

/-- The nearest point of the interval `[0, 1]`. -/
noncomputable def clamp (u : ℝ) : ℝ := max 0 (min 1 u)

/-- The clamped parameter lies in `[0, 1]`. -/
theorem clamp_mem (u : ℝ) : clamp u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Clamping does nothing on `[0, 1]`. -/
theorem clamp_of_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : clamp u = u := by
  rw [clamp, min_eq_right hu.2, max_eq_right hu.1]

/-- Clamping is continuous. -/
theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Finite ι]

/-- **Extension of the velocity of an isotopy.** For a family of links `F u i t` as in
`IsotopyTrack.exists_lipschitz_on_track`, in a finite-dimensional space, there is a bounded
time-dependent vector field on the whole space, Lipschitz in space uniformly in time and jointly
continuous, that on the curves `F u` with `u ∈ [0, 1]` is the velocity `∂F/∂u`. -/
theorem exists_velocity_field {P : ℝ} (hP : 0 < P) {F : ℝ → ι → ℝ → E}
    (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2)
    (hper : ∀ u i t, F u i (t + P) = F u i t)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, F u i s = F u j t → i = j ∧ ∃ k : ℤ, s - t = k * P)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, velT F u i t ≠ 0) :
    ∃ (v : ℝ → E → E) (K C : ℝ≥0), (∀ u, LipschitzWith K (v u)) ∧
      Continuous (fun q : ℝ × E => v q.1 q.2) ∧ (∀ u x, ‖v u x‖ ≤ C) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, v u (F u i t) = velU F u i t := by
  classical
  obtain ⟨L, hL⟩ := exists_lipschitz_on_track hP hF hper hinj himm
  obtain ⟨G, hG0, hG⟩ := exists_norm_le (velU F) (fun i => (contDiff_velU hF i).continuous) 0 P
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  let p : ℝ → ι × Icc (0 : ℝ) P → E := fun u σ => F (clamp u) σ.1 σ.2
  let g : Fin (Module.finrank ℝ E) → ℝ → ι × Icc (0 : ℝ) P → ℝ :=
    fun k u σ => e (velU F (clamp u) σ.1 σ.2) k
  have hp : Continuous fun q : ℝ × (ι × Icc (0 : ℝ) P) => p q.1 q.2 :=
    continuous_uncurry_of_discrete (fun (u : ℝ) (i : ι) (t : Icc (0 : ℝ) P) => F (clamp u) i t)
      fun i => (hF i).continuous.comp
        ((continuous_clamp.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hvel : Continuous fun q : ℝ × (ι × Icc (0 : ℝ) P) => velU F (clamp q.1) q.2.1 q.2.2 :=
    continuous_uncurry_of_discrete
      (fun (u : ℝ) (i : ι) (t : Icc (0 : ℝ) P) => velU F (clamp u) i t)
      fun i => (contDiff_velU hF i).continuous.comp
        ((continuous_clamp.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hg : ∀ k, Continuous fun q : ℝ × (ι × Icc (0 : ℝ) P) => g k q.1 q.2 := fun k =>
    (continuous_apply k).comp (e.continuous.comp hvel)
  let L' : ℝ≥0 := ‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖₊ * L
  have hgL : ∀ k u (σ σ' : ι × Icc (0 : ℝ) P),
      g k u σ - g k u σ' ≤ L' * dist (p u σ) (p u σ') := by
    intro k u σ σ'
    have h1 : g k u σ - g k u σ' =
        e (velU F (clamp u) σ.1 σ.2 - velU F (clamp u) σ'.1 σ'.2) k := by
      simp only [g, map_sub, Pi.sub_apply]
    have h2 : e (velU F (clamp u) σ.1 σ.2 - velU F (clamp u) σ'.1 σ'.2) k ≤
        ‖e (velU F (clamp u) σ.1 σ.2 - velU F (clamp u) σ'.1 σ'.2)‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ k))
    have h3 : ‖e (velU F (clamp u) σ.1 σ.2 - velU F (clamp u) σ'.1 σ'.2)‖ ≤
        ‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ *
          ‖velU F (clamp u) σ.1 σ.2 - velU F (clamp u) σ'.1 σ'.2‖ :=
      (e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).le_opNorm _
    have h4 := hL (clamp u) (clamp_mem u) σ.1 σ'.1 σ.2 σ'.2
    rw [h1]
    refine h2.trans (h3.trans ?_)
    have h5 : ((L' : ℝ≥0) : ℝ) = ‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ * L := by
      simp [L']
    rw [h5, mul_assoc, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
  set G' : ℝ := ‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ * G with hG'
  have hG'0 : 0 ≤ G' := mul_nonneg (norm_nonneg _) hG0
  let w : ℝ → E → Fin (Module.finrank ℝ E) → ℝ :=
    fun u x k => max (-G') (min G' (ParametricMcShane.infExt p (g k) L' u x))
  refine ⟨fun u x => e.symm (w u x),
    ‖(e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖₊ * L',
    ‖(e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖₊ * Real.toNNReal G', ?_, ?_, ?_, ?_⟩
  · intro u
    have hw : LipschitzWith L' (w u) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [dist_pi_le_iff (by positivity)]
      intro k
      exact (((ParametricMcShane.lipschitzWith_infExt hp (hg k) u).const_min G').const_max
        (-G')).dist_le_mul x y
    exact (e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).lipschitz.comp hw
  · refine e.symm.continuous.comp (continuous_pi fun k => ?_)
    exact continuous_const.max
      (continuous_const.min (ParametricMcShane.continuous_infExt hp (hg k)))
  · intro u x
    have h1 : ‖w u x‖ ≤ G' := by
      rw [pi_norm_le_iff_of_nonneg hG'0]
      intro k
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    calc ‖e.symm (w u x)‖
        ≤ ‖(e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖ * ‖w u x‖ :=
          (e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).le_opNorm _
      _ ≤ ‖(e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖ * G' :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by simp [Real.coe_toNNReal _ hG'0]
  · intro u hu i t
    have hperF : Function.Periodic (F u i) P := fun t => hper u i t
    have hperV : Function.Periodic (velU F u i) P := velU_periodic hF hper u i
    set t₀ := toIcoMod hP 0 t with ht₀
    have ht₀m : t₀ ∈ Ico 0 P := by simpa using toIcoMod_mem_Ico hP 0 t
    have ht₀I : t₀ ∈ Icc 0 P := ⟨ht₀m.1, ht₀m.2.le⟩
    have eF : F u i t = F u i t₀ := by
      rw [ht₀, ← self_sub_toIcoDiv_zsmul, hperF.sub_zsmul_eq]
    have eV : velU F u i t = velU F u i t₀ := by
      rw [ht₀, ← self_sub_toIcoDiv_zsmul, hperV.sub_zsmul_eq]
    have hpσ : F u i t = p u (i, ⟨t₀, ht₀I⟩) := by
      simp only [p, clamp_of_mem hu]
      exact eF
    have hval : ∀ k, w u (F u i t) k = e (velU F u i t₀) k := by
      intro k
      have h1 : ParametricMcShane.infExt p (g k) L' u (F u i t) = g k u (i, ⟨t₀, ht₀I⟩) := by
        rw [hpσ]
        exact ParametricMcShane.infExt_apply hp (hg k) (hgL k u) _
      have h2 : g k u (i, ⟨t₀, ht₀I⟩) = e (velU F u i t₀) k := by
        simp only [g, clamp_of_mem hu]
      have h3 : |e (velU F u i t₀) k| ≤ G' := by
        calc |e (velU F u i t₀) k| ≤ ‖e (velU F u i t₀)‖ :=
              (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ k)
          _ ≤ ‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ * ‖velU F u i t₀‖ :=
            (e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).le_opNorm _
          _ ≤ G' := mul_le_mul_of_nonneg_left (hG i u hu t₀ ht₀I) (norm_nonneg _)
      have h4 := abs_le.1 h3
      simp only [w]
      rw [h1, h2, min_eq_right h4.2, max_eq_right h4.1]
    have : w u (F u i t) = e (velU F u i t₀) := funext hval
    show e.symm (w u (F u i t)) = velU F u i t
    rw [this, eV, ContinuousLinearEquiv.symm_apply_apply]

/-- **Isotopy extension, topological form.** Let `F u i t` be a family of closed curves in a
finite-dimensional real normed space, twice continuously differentiable in `(u, t)`, of period `P`
in `t`, such that for each `u ∈ [0, 1]` the curves `F u i` are immersed, have no
self-intersections and are pairwise disjoint.  Then there are homeomorphisms `h u` of the space,
depending continuously on `u` together with their inverses, with `h 0` the identity and
`h u (F 0 i t) = F u i t` for all `u ∈ [0, 1]`. -/
theorem exists_homeomorph_family {P : ℝ} (hP : 0 < P) {F : ℝ → ι → ℝ → E}
    (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2)
    (hper : ∀ u i t, F u i (t + P) = F u i t)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, F u i s = F u j t → i = j ∧ ∃ k : ℤ, s - t = k * P)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, velT F u i t ≠ 0) :
    ∃ h : ℝ → E ≃ₜ E, Continuous (fun q : ℝ × E => h q.1 q.2) ∧
      Continuous (fun q : ℝ × E => (h q.1).symm q.2) ∧ (∀ x, h 0 x = x) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, h u (F 0 i t) = F u i t := by
  obtain ⟨v, K, C, hlip, hcont, hbd, hv⟩ := exists_velocity_field hP hF hper hinj himm
  have hcont' : ∀ x, Continuous fun t => v t x := fun x =>
    hcont.comp (Continuous.prodMk_left x)
  refine ⟨fun u => LipschitzFlow.flowHomeomorph hlip hcont' hbd 0 u,
    LipschitzFlow.continuous_flow hlip hcont' hbd 0,
    LipschitzFlow.continuous_flow_symm hlip hcont' hbd 0,
    fun x => LipschitzFlow.flow_self hlip hcont' hbd 0 x, ?_⟩
  intro u hu i t
  have key := LipschitzFlow.eq_flow_of_Icc hlip hcont' hbd (γ := fun u' => F u' i t) (a := 0)
    (b := 1) (fun u' _ => (hasDerivAt_velU hF u' i t).continuousAt.continuousWithinAt)
    (fun u' hu' => by
      have h1 := hasDerivAt_velU hF u' i t
      rw [← hv u' ⟨hu'.1, hu'.2.le⟩ i t] at h1
      exact h1.hasDerivWithinAt) hu
  exact key.symm

end IsotopyExtension
