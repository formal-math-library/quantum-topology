/-
Angles between maps to a principal circle bundle with a connection form.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.PullForm
import Canon.Lemmas.Supplements.PrequantumIntegrality.CircleConnection
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SubmersionChart
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Angles in a circle bundle with a connection

## Main results

* `FurtherTheory.Faithful.IsCircleConnection.form_smul`: the connection form on a rotated map.
* `FurtherTheory.Faithful.IsCircleConnection.exists_angle`: two smooth maps to the bundle over one
  map to the base differ by a smooth rotation.
-/

open Set Filter Module QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {E F P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle P]

namespace IsCircleConnection

variable {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
  (h : IsCircleConnection (E := E) (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ)
  {V H N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {J : ModelWithCorners ℝ V H} [TopologicalSpace N] [ChartedSpace H N]
include h

/-- Two points are in one fibre exactly when one is the other rotated. -/
theorem proj_eq_iff_smul (p q : P) : π p = π q ↔ ∃ c : Circle, c • p = q :=
  (h.proj_eq_iff p q).trans (Circle.exp_surjective.exists (p := fun c => c • p = q)).symm

/-- The circle acts freely. -/
theorem eq_one_of_smul_eq (c : Circle) (p : P) (hc : c • p = p) : c = 1 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  rw [← Circle.exp_zero]
  exact h.exp_eq_of_rotation_eq t 0 p (by simpa using hc)

/-- **The connection form on a rotated map**: the rotation by the angle `a` adds the differential of
`a`. -/
theorem form_smul {a : N → ℝ} {σ : N → P} {x : N} (ha : MDifferentiableAt J 𝓘(ℝ) a x)
    (hσ : MDifferentiableAt J 𝓘(ℝ, F) σ x) (v : TangentSpace J x) :
    θ (Circle.exp (a x) • σ x) (mfderiv J 𝓘(ℝ, F) (fun y => Circle.exp (a y) • σ y) x v) =
      (id (mfderiv J 𝓘(ℝ) a x v) : ℝ) + θ (σ x) (mfderiv J 𝓘(ℝ, F) σ x v) := by
  have hF := h.contMDiff_rotation.mdifferentiableAt (by simp) (x := (a x, σ x))
  have hc := hF.hasMFDerivAt.comp (f := fun y => (a y, σ y)) x
    (ha.hasMFDerivAt.prodMk hσ.hasMFDerivAt)
  rw [show (fun y => Circle.exp (a y) • σ y) = (fun q : ℝ × P => Circle.exp q.1 • q.2) ∘
    fun y => (a y, σ y) from rfl, hc.mfderiv]
  refine (congrArg (θ (Circle.exp (a x) • σ x)) (mfderiv_prod_eq_add_apply hF)).trans ?_
  refine ((θ (Circle.exp (a x) • σ x)).map_add _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · set r : ℝ := id (mfderiv J 𝓘(ℝ) a x v) with hr
    refine Eq.trans (congrArg (θ (Circle.exp (a x) • σ x)) ?_) (Eq.trans
      ((θ (Circle.exp (a x) • σ x)).map_smul r _)
      (Eq.trans (congrArg (r • ·) (h.form_rotation (a x) (σ x))) (mul_one r)))
    exact Eq.trans (congrArg _ (mul_one r).symm)
      ((mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun τ : ℝ => Circle.exp τ • σ x) (a x)).map_smul r (1 : ℝ))
  · exact h.form_invariant (a x) (σ x) _

/-- The projection does not see the rotations. -/
theorem proj_smul (c : Circle) (p : P) : π (c • p) = π p :=
  ((h.proj_eq_iff_smul p _).2 ⟨c, rfl⟩).symm

/-- The rotation by an element of the circle is smooth. -/
theorem contMDiff_smul (c : Circle) : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ fun p : P => c • p := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  exact h.contMDiff_rotation.comp (contMDiff_const.prodMk contMDiff_id)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Near a point the bundle has a smooth angle relative to a section. -/
theorem exists_localAngle (hd : finrank ℝ F = finrank ℝ E + 1) (p₀ : P) : ∃ (s : M → P) (α : P → ℝ),
    (∀ᶠ p in 𝓝 p₀, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ α p) ∧
      ∀ᶠ p in 𝓝 p₀, Circle.exp (α p) • s (π p) = p := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨s, hs, hss, hπs⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    h.contMDiff_proj (h.surjective_proj p₀)
  let G : ℝ × M → P := fun q => Circle.exp q.1 • s q.2
  have hG0 : G (0, π p₀) = p₀ := by simp [G, hs]
  have hsnd : Tendsto (Prod.snd : ℝ × M → M) (𝓝 (0, π p₀)) (𝓝 (π p₀)) := continuous_snd.tendsto _
  have hG : ∀ᶠ q in 𝓝 ((0 : ℝ), π p₀), ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ G q := by
    filter_upwards [hsnd.eventually hss] with q hq
    exact h.contMDiff_rotation.contMDiffAt.comp q
      (contMDiffAt_fst.prodMk (hq.comp q contMDiffAt_snd))
  have hGd := hG.self_of_nhds.mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) (fun q : ℝ × M => s q.2) (0, π p₀) :=
    (hss.self_of_nhds.mdifferentiableAt (by simp)).comp (0, π p₀) mdifferentiableAt_snd
  have hinj : Function.Injective (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) G (0, π p₀)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h1 : π ∘ G =ᶠ[𝓝 (0, π p₀)] Prod.snd := by
      filter_upwards [hsnd.eventually hπs] with q hq
      exact (h.proj_smul _ _).trans hq
    have h2 : w.2 = 0 := by
      have h3 := h1.mfderiv_eq (I := 𝓘(ℝ).prod 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      rw [mfderiv_snd, ((h.contMDiff_proj.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0, π p₀)
        hGd.hasMFDerivAt).mfderiv] at h3
      have h4 := DFunLike.congr_fun h3 w
      rw [ContinuousLinearMap.comp_apply, hw, map_zero] at h4
      exact h4.symm
    have h3 : mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) (fun q : ℝ × M => s q.2) (0, π p₀) w = 0 := by
      have h4 := (HasMFDerivAt.comp (f := fun q : ℝ × M => q.2) ((0 : ℝ), π p₀)
        (hss.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
        (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, E)) ((0 : ℝ), π p₀))).mfderiv
      exact (DFunLike.congr_fun h4 w).trans
        ((congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) s (π p₀)) h2).trans (map_zero _))
    have h4 := h.form_smul (a := Prod.fst) (σ := fun q : ℝ × M => s q.2) (x := (0, π p₀))
      mdifferentiableAt_fst hsd w
    have h5 := ((congrArg (θ (G (0, π p₀))) hw).trans (map_zero _)).symm.trans
      (h4.trans (congrArg₂ (· + ·) rfl ((congrArg (θ _) h3).trans (map_zero _))))
    rw [mfderiv_fst] at h5
    exact Prod.ext (h5.trans (add_zero _)).symm h2
  have hloc : IsLocalDiffeomorphAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ G (0, π p₀) := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hG ⟨hinj, ?_⟩
    let D : ℝ × E →L[ℝ] F := mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) G (0, π p₀)
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (D : ℝ × E →ₗ[ℝ] F)) (by
        rw [hd, finrank_prod, finrank_self, add_comm])).1 hinj
  have hN : 𝓝 p₀ = 𝓝 (G (0, π p₀)) := by rw [hG0]
  refine ⟨s, fun p => (hloc.localInverse p).1, ?_, ?_⟩
  · rw [hN]
    filter_upwards [hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source] with p hp
    exact contMDiffAt_fst.comp p (hloc.localInverse_contMDiffOn.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hp))
  · have h5 := hloc.localInverse_eventuallyEq_right
    have h6 := hloc.localInverse_contMDiffAt.continuousAt
    have h7 : hloc.localInverse (G (0, π p₀)) = (0, π p₀) :=
      hloc.localInverse_left_inv hloc.localInverse_mem_target
    rw [ContinuousAt, h7] at h6
    rw [hN]
    filter_upwards [h5, h6.eventually (hsnd.eventually hπs)] with p hp hq
    have h8 : G (hloc.localInverse p) = p := hp
    have h9 : π p = (hloc.localInverse p).2 := by
      rw [← h8, h.proj_smul, h8]
      exact hq
    rw [h9]
    exact h8

/-- Two maps to the bundle over one map to the base differ near a point of continuity by an angle
that is as smooth as they are. -/
theorem exists_angle_of_continuousAt (hd : finrank ℝ F = finrank ℝ E + 1) {σ σ' : N → P} {x₀ : N}
    (hσ : ContinuousAt σ x₀) (hσ' : ContinuousAt σ' x₀) (he : ∀ᶠ x in 𝓝 x₀, π (σ x) = π (σ' x)) :
    ∃ a : N → ℝ, ∀ᶠ x in 𝓝 x₀, Circle.exp (a x) • σ x = σ' x ∧
      (ContMDiffAt J 𝓘(ℝ, F) ∞ σ x → ContMDiffAt J 𝓘(ℝ, F) ∞ σ' x → ContMDiffAt J 𝓘(ℝ) ∞ a x) ∧
      (MDifferentiableAt J 𝓘(ℝ, F) σ x → MDifferentiableAt J 𝓘(ℝ, F) σ' x →
        MDifferentiableAt J 𝓘(ℝ) a x) := by
  obtain ⟨t, hc⟩ := (h.proj_eq_iff _ _).1 he.self_of_nhds
  obtain ⟨s, α, hα, hs⟩ := h.exists_localAngle hd (σ' x₀)
  have h2 := h.contMDiff_smul (Circle.exp t)
  have h3 : Tendsto (fun x => Circle.exp t • σ x) (𝓝 x₀) (𝓝 (σ' x₀)) := by
    rw [← hc]
    exact h2.continuous.continuousAt.comp hσ
  refine ⟨fun x => α (σ' x) - α (Circle.exp t • σ x) + t, ?_⟩
  filter_upwards [he, hσ'.eventually hα, h3.eventually hα, hσ'.eventually hs, h3.eventually hs]
    with x hx hx1 hx3 hx4 hx5
  refine ⟨?_, fun h4 h5 => ((hx1.comp x h5).sub
      (hx3.comp x (h2.contMDiffAt.comp x h4))).add contMDiffAt_const,
    fun h4 h5 => (((hx1.mdifferentiableAt (by simp)).comp x h5).sub
      ((hx3.mdifferentiableAt (by simp)).comp x
        ((h2.mdifferentiableAt (by simp)).comp x h4))).add mdifferentiableAt_const⟩
  rw [h.proj_smul, hx] at hx5
  rw [Circle.exp_add, mul_smul, Circle.exp_sub, div_eq_mul_inv, mul_smul,
    inv_smul_eq_iff.2 hx5.symm, hx4]

/-- **Two smooth maps to the bundle over one map to the base differ by a smooth angle.** -/
theorem exists_angle (hd : finrank ℝ F = finrank ℝ E + 1) {σ σ' : N → P} {x₀ : N}
    (hσ : ∀ᶠ x in 𝓝 x₀, ContMDiffAt J 𝓘(ℝ, F) ∞ σ x)
    (hσ' : ∀ᶠ x in 𝓝 x₀, ContMDiffAt J 𝓘(ℝ, F) ∞ σ' x) (he : ∀ᶠ x in 𝓝 x₀, π (σ x) = π (σ' x)) :
    ∃ a : N → ℝ, (∀ᶠ x in 𝓝 x₀, ContMDiffAt J 𝓘(ℝ) ∞ a x) ∧
      ∀ᶠ x in 𝓝 x₀, Circle.exp (a x) • σ x = σ' x := by
  obtain ⟨a, ha⟩ := h.exists_angle_of_continuousAt (J := J) hd hσ.self_of_nhds.continuousAt
    hσ'.self_of_nhds.continuousAt he
  exact ⟨a, by filter_upwards [ha, hσ, hσ'] with x hx h1 h2 using hx.2.1 h1 h2,
    ha.mono fun x hx => hx.1⟩

end IsCircleConnection

end FurtherTheory.Faithful
