/-
The perturbation on a neck in the direction of the gauge group.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.GaugeDirection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.NeckTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceDerivative

/-!
# Perturbations in gauge directions

Tame perturbations are invariant under gauge transformations.  So the derivative of the perturbation
on a neck in the direction of a gauge transformation turns its spinor.

## Main results

* `FurtherProofs.MonopoleKnot.fieldDerivative_orbitDirection`: the perturbation on a slice.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.hasDerivAt_term_gaugeDirection`: the perturbation
  on a neck.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer WithLp
open SeibergWitten (contMDiff_direction direction spinorSMul)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **The derivative of a tame perturbation along a gauge orbit.** -/
theorem fieldDerivative_orbitDirection {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame he u q) (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    fieldDerivative q ![orbitDirection he u x f] x =
      (0, fun y => f y • spinorSMul (direction he u y) Complex.I ((q x).2 y)) := by
  have hdir := contMDiff_direction he u hu h0
  have key := IsSmoothMap.hasDerivAt_comp hq.smooth (isSmoothFamily_orbitPath hf hdir hx) 0
  have h1 : orbitPath he u x f 0 = x := by simp [orbitPath]
  have h2 : ∀ s, q (orbitPath he u x f s) = ((q x).1, fun y => Real.cos (s * f y) • (q x).2 y +
      Real.sin (s * f y) • spinorSMul (direction he u y) Complex.I ((q x).2 y)) := fun s => by
    rw [← gaugeField_exp hf, apply_gaugeField_of_isTame hq h0 hdir (exp_mem_gaugeGroup hf s) hx]
    exact Prod.ext rfl (funext fun y => spinorSMul_exp _ _ _)
  simp only [timeDeriv_orbitPath, h1, h2] at key
  refine Prod.ext (funext fun y => (key y).1.unique (hasDerivAt_const _ _)) (funext fun y => ?_)
  have h3 : HasDerivAt (fun s : ℝ => s * f y) (f y) 0 := hasDerivAt_mul_const (f y)
  refine (key y).2.unique (((h3.cos.smul_const _).add (h3.sin.smul_const _)).congr_deriv ?_)
  simp

/-- Infinitesimal phases of the spinors on a slice. -/
private theorem smul_phase_toSpinor {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0) (f : Y → ℝ)
    (ψ : Y → ℍ[ℝ]) (y : Y) : f y • phase Complex.I (toSpinor he hu h0 ψ y) =
      toSpinor he hu h0 (fun y => f y • spinorSMul (direction he u y) Complex.I (ψ y)) y := by
  obtain ⟨r, -, hr⟩ := exists_toSpinor_eq he hu h0 y
  rw [phase_toSpinor, hr, hr, smul_mul_assoc]

namespace SpincBundle.Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (N : S.Neck)
  {ξ : M → ℝ} {u : M → PairSpace} {t : ℝ}

/-- The slices of a gauge direction are gauge directions. -/
theorem slice_gaugeDirection (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) (ht : t ∈ N.times) :
    N.slice (gaugeDirection T ξ u) t = orbitDirection N.datum.isLocalFrameOn N.datum.field
      (N.slice u t) fun y => ξ (N.map (t, y)) := by
  set he := N.datum.isLocalFrameOn
  set hu := N.datum.contMDiff_field
  set h0 := N.datum.field_ne_zero
  have h1 (y : N.datum.Slice) : toPath he hu h0 (N.time (gaugeDirection T ξ u))
      (N.slice (gaugeDirection T ξ u)) (t, y) =
        toLp 2 (-(MetricBundle.trivial T ℝ).gradient ξ (N.map (t, y)), ξ (N.map (t, y)) •
          phase Complex.I (toPath he hu h0 (N.time u) (N.slice u) (t, y)).snd) := by
    rw [N.toPath_time_slice, N.toPath_time_slice]
    rfl
  refine Prod.ext (funext fun y => funext fun k => ?_)
    ((bijective_toSpinor he hu h0).injective (funext fun y => ?_))
  · have hy : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, trivial⟩
    have hd := hξ.mdifferentiableAt (x := N.map (t, y)) (by simp)
    have h2 := N.isIdentification_plus.toIsIdentification.frameDeriv_comp hy k.succ hd
    have h3 := frameDeriv_cylinderFrame_succ (e := N.datum.frame) (hd.comp (t, y)
      ((N.isIdentification_plus.toIsIdentification.contMDiffAt hy).mdifferentiableAt (by simp))) k
    have h4 : (N.slice (gaugeDirection T ξ u) t).1 y k / 2 =
        -(MetricBundle.trivial T ℝ).gradient ξ (N.map (t, y)) k.succ :=
      congrArg (fun q : PairSpace => q.fst k.succ) (h1 y)
    rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial, ← h2] at h4
    have h5 : (N.slice (gaugeDirection T ξ u) t).1 y k / 2 =
      -frameDeriv N.datum.frame k (fun y => ξ (N.map (t, y))) y := h4.trans (congrArg Neg.neg h3)
    simp only [orbitDirection]
    linarith
  · exact (congrArg WithLp.snd (h1 y)).trans
      (smul_phase_toSpinor he hu h0 (fun y => ξ (N.map (t, y))) (N.slice u t).2 y)

/-- **The derivative of the perturbation on a neck** in a gauge direction. -/
theorem hasDerivAt_term_gaugeDirection (β : ℝ → ℝ) (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ)
    (hu : S.pairs.IsSmooth u) (x : M) :
    HasDerivAt (fun s : ℝ => N.term β (u + s • gaugeDirection T ξ u) x)
      (toLp 2 (0, ξ x • phase Complex.I (N.term β u x).snd)) 0 := by
  by_cases hx : x ∈ N.map.target
  · obtain ⟨⟨t, y⟩, hp, rfl⟩ : ∃ p ∈ N.map.source, N.map p = x :=
      ⟨N.map.symm x, N.map.map_target hx, N.map.right_inv hx⟩
    have ht : t ∈ N.times := (N.source_map ▸ hp : (t, y) ∈ N.times ×ˢ univ).1
    have hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => ξ (N.map (t, y)) := fun z =>
      (hξ _).comp z ((N.isIdentification_plus.toIsIdentification.contMDiffAt
        (N.source_map ▸ ⟨ht, trivial⟩ : (t, z) ∈ N.map.source)).comp z
          (contMDiffAt_const.prodMk contMDiffAt_id))
    refine (N.hasDerivAt_term β hu (isSmooth_gaugeDirection hξ hu) ht y).congr_deriv ?_
    have h1 := fieldDerivative_orbitDirection N.datum.isTame N.datum.contMDiff_field
      N.datum.field_ne_zero hf (isSmoothField_slice hu ht)
    rw [← N.slice_gaugeDirection hξ ht] at h1
    have h2 : N.datum.pathEquiv (0, fun t => fieldDerivative N.datum.perturbation
        ![N.slice (gaugeDirection T ξ u) t] (N.slice u t)) (t, y) =
          toLp 2 (0, ξ (N.map (t, y)) • phase Complex.I (N.datum.pathEquiv
            (0, fun t => N.datum.perturbation (N.slice u t)) (t, y)).snd) := by
      refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
      · refine Fin.cases rfl (fun k => ?_) i
        exact (congrArg (fun h : MonopoleFloer.Field _ => h.1 y k / 2) h1).trans (zero_div 2)
      · exact (congrArg (fun h : MonopoleFloer.Field _ => toSpinor N.datum.isLocalFrameOn
          N.datum.contMDiff_field N.datum.field_ne_zero h.2 y) h1).trans
            (smul_phase_toSpinor _ _ _ (fun y => ξ (N.map (t, y))) _ y).symm
    rw [term, if_pos hx, N.map.left_inv hp, h2]
    refine ofLp_injective 2 (Prod.ext (smul_zero _) ?_)
    show β t • ξ (N.map (t, y)) • phase Complex.I _ = ξ (N.map (t, y)) • phase Complex.I (β t • _)
    rw [map_smul]
    exact smul_comm _ _ _
  · simp only [term, if_neg hx, WithLp.zero_snd, map_zero, smul_zero]
    exact hasDerivAt_const _ _

end SpincBundle.Neck

end FurtherProofs.MonopoleKnot
