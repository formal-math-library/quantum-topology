/-
Coordinates of a three-manifold about the points of a link.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.LinkNecks

/-!
# Feet of handles on a link

About each point of a link in an oriented three-manifold there are positive coordinates in which the
link is the first axis.

## Main definitions

* `FurtherNotions.KnotFloer.IsFoot`: such coordinates.

## Main results

* `FurtherNotions.KnotFloer.exists_isFoot`: they exist about each point.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M] {l : ℕ}

/-- Near the origin `b` is a system of positive coordinates of the oriented three-manifold `M`, in
which the link `L` is the first axis, in its direction. -/
structure IsFoot (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M l) (b : V3 → M) :
    Prop where
  isLocalDiffeomorphAt : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b 0
  preservesAt : (Manifold.Orientation.euclidean 3).PreservesAt o b 0
  mem_carrier_iff : ∀ᶠ y in 𝓝 (0 : V3), b y ∈ L.carrier ↔ y 1 = 0 ∧ y 2 = 0
  runsAlong : L.RunsAlong (fun s => b (axis true s)) 0

/-- A point of space on the first axis. -/
theorem eq_axis_iff {y : V3} : y = axis true (y 0) ↔ y 1 = 0 ∧ y 2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]
    simp [axis]
  · ext i
    fin_cases i <;> simp [axis, h.1, h.2]

/-- Coordinates about a point of a link in which the link is the first axis, of either sign. -/
private theorem exists_coordinates (L : Knot.Link (𝓡 3) M l) (c : Fin l) (s : ℝ) :
    ∃ b : V3 → M, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b 0 ∧
      (∀ᶠ y in 𝓝 (0 : V3), b y ∈ L.carrier ↔ y 1 = 0 ∧ y 2 = 0) ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), b (axis true t) = L c (s + t) := by
  have hc := L.contMDiff c
  let χ := chartAt V3 (L c s)
  have hχs : L c s ∈ χ.source := mem_chart_source V3 (L c s)
  let γ : ℝ → V3 := fun t => χ (L c t)
  have hev : ∀ᶠ t in 𝓝 s, L c t ∈ χ.source :=
    hc.continuous.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hχs)
  have hγ : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ γ t := by
    filter_upwards [hev] with t ht
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ χ (L c t) :=
      (contMDiffOn_chart (x := L c s)).contMDiffAt (χ.open_source.mem_nhds ht)
    exact (h1.comp t (hc t)).contDiffAt
  have hsymm : ∀ y ∈ χ.target, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ.symm y := fun y hy =>
    Manifold.isLocalDiffeomorphAt_chart_symm (IsManifold.chart_mem_maximalAtlas (L c s)) hy
  have hγd : HasDerivAt γ (deriv γ s) s :=
    (hγ.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have hw : deriv γ s ≠ 0 := by
    intro h0
    refine L.mfderiv_ne_zero c s ?_
    have h1 : L c =ᶠ[𝓝 s] χ.symm ∘ γ := by
      filter_upwards [hev] with t ht
      exact (χ.left_inv ht).symm
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ s (0 : ℝ →L[ℝ] V3) := by
      have := hγd.hasFDerivAt
      rw [h0] at this
      simpa using this.hasMFDerivAt
    rw [h1.mfderiv_eq]
    have h3 := ((hsymm (γ s) (χ.map_source hχs)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s h2
    rw [h3.mfderiv]
    exact ContinuousLinearMap.comp_zero _
  have he : axis true 1 ≠ 0 := fun h => by simpa [axis] using congrArg (fun y : V3 => y 0) h
  obtain ⟨T, hT⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) he hw
  let g : V3 → V3 := fun y => γ (s + y 0) + T (y - y 0 • axis true 1)
  have h0 : Tendsto (fun y : V3 => s + y 0) (𝓝 0) (𝓝 s) :=
    (show Continuous fun y : V3 => s + y 0 by fun_prop).tendsto' _ _ (by simp)
  have hg : ∀ᶠ y in 𝓝 (0 : V3), ContDiffAt ℝ ∞ g y := by
    filter_upwards [h0.eventually hγ] with y hy
    have h1 : ContDiffAt ℝ ∞ (fun y : V3 => s + y 0) y := by fun_prop
    have h2 : ContDiff ℝ ∞ fun y : V3 => y - y 0 • axis true 1 := by fun_prop
    exact (hy.comp y h1).add (T.contDiff.comp h2).contDiffAt
  have hgd : HasFDerivAt g (T : V3 →L[ℝ] V3) 0 := by
    let p : V3 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have h1 : HasFDerivAt (fun y : V3 => s + y 0) p 0 := p.hasFDerivAt.const_add s
    have h2 : HasDerivAt γ (deriv γ s) (s + (0 : V3) 0) := by simpa using hγd
    have h3 := (h2.hasFDerivAt.comp 0 h1).add
      ((T : V3 →L[ℝ] V3) ∘L (.id ℝ V3 - p.smulRight (axis true 1))).hasFDerivAt
    refine h3.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
    simp [hT, p]
  have hg' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g 0 :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (hg.mono fun y hy => hy.contMDiffAt)
      (by rw [mfderiv_eq_fderiv, hgd.fderiv]; exact T.bijective)
  have hg0 : g 0 = χ (L c s) := by simp [g, γ]
  have hb : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (χ.symm ∘ g) 0 :=
    hg'.comp _ _ (hsymm _ (hg0 ▸ χ.map_source hχs))
  have hax : ∀ t, axis true t = t • axis true 1 := fun t => PiLp.ext fun m => by simp [axis]
  have hbL : ∀ᶠ t in 𝓝 (0 : ℝ), (χ.symm ∘ g) (axis true t) = L c (s + t) := by
    have h1 : Tendsto (fun t => s + t) (𝓝 0) (𝓝 s) := by
      simpa using (continuous_const_add s).tendsto 0
    filter_upwards [h1.eventually hev] with t ht
    have h2 : g (axis true t) = γ (s + t) := by
      have : axis true t 0 = t := by simp [axis]
      simp only [g, this, ← hax, sub_self, map_zero, add_zero]
    rw [comp_apply, h2]
    exact χ.left_inv ht
  refine ⟨_, hb, ?_, hbL⟩
  generalize χ.symm ∘ g = b at hb hbL
  obtain ⟨Φ, h0Φ, hΦ⟩ := id hb
  have hΦ0 := Φ.open_source.mem_nhds h0Φ
  obtain ⟨h, hh, hhL, hLh⟩ := L.exists_smoothParameter c s
  have hb0 : b 0 = L c s := by simpa [axis_zero] using hbL.self_of_nhds
  have h1 : Tendsto (fun y => h (b y) - s) (𝓝 0) (𝓝 0) := by
    have h2 : ContinuousAt (h ∘ b) 0 :=
      ContinuousAt.comp (hb0 ▸ hh.continuousAt) hb.contMDiffAt.continuousAt
    have h3 := h2.tendsto.sub_const s
    rwa [comp_apply, hb0, hhL.self_of_nhds, sub_self] at h3
  have h2 : Tendsto (axis true) (𝓝 0) (𝓝 0) :=
    (contMDiff_axis true).continuous.tendsto' _ _ (axis_zero true)
  have h3 : Tendsto (fun y : V3 => y 0) (𝓝 0) (𝓝 0) :=
    (show Continuous fun y : V3 => y 0 by fun_prop).tendsto' _ _ rfl
  filter_upwards [hb.contMDiffAt.continuousAt.eventually (hb0 ▸ hLh), h1.eventually hbL, hΦ0,
    (h2.comp h1).eventually hΦ0, h3.eventually hbL] with y h₁ h₂ h₃ h₄ h₅
  rw [← eq_axis_iff]
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have h₆ : b y = b (axis true (h (b y) - s)) := by rw [h₂, add_sub_cancel, h₁ hy]
    have h₇ : y = axis true (h (b y) - s) :=
      Φ.injOn h₃ h₄ ((hΦ h₃).symm.trans (h₆.trans (hΦ h₄)))
    have h₈ : y 0 = h (b y) - s := (congrArg (fun y : V3 => y 0) h₇).trans (by simp [axis])
    rwa [h₈]
  · rw [hy, h₅]
    exact mem_iUnion.2 ⟨c, _, rfl⟩

/-- The reflection of space in a coordinate. -/
def flip (j : Fin 3) : V3 ≃ₗᵢ[ℝ] V3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

@[simp]
theorem flip_apply (j i : Fin 3) (y : V3) : flip j y i = if i = j then -y i else y i := by
  by_cases h : i = j <;> simp [flip, h]

theorem isLocalDiffeomorph_flip (j : Fin 3) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (flip j) :=
  (flip j).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph

/-- A reflection of space reverses the orientation. -/
theorem preservesAt_neg_flip (j : Fin 3) (y : V3) :
    (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.Orientation.euclidean 3)
      (flip j) y := by
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
    (D := (flip j).toContinuousLinearEquiv) (by
      rw [mfderiv_eq_fderiv]
      exact (flip j).toContinuousLinearEquiv.fderiv) ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  fin_cases j <;> simp [LinearMap.toMatrix_apply]

/-- **Feet exist** about each point of a link. -/
theorem exists_isFoot (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M l) (c : Fin l)
    (s : ℝ) : ∃ b, IsFoot o L b ∧ b 0 = L c s := by
  obtain ⟨b, hb, hL, hax⟩ := exists_coordinates L c s
  have hb0 : b 0 = L c s := by simpa [axis_zero] using hax.self_of_nhds
  have hrun : L.RunsAlong (fun t => b (axis true t)) 0 := ⟨c, fun t => s + t, by simp, hax⟩
  have hbd := hb.mdifferentiableAt (by simp)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o
    (hb.mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · exact ⟨b, ⟨hb, h, hL, hrun⟩, hb0⟩
  have h0 : flip 2 0 = 0 := map_zero _
  refine ⟨b ∘ flip 2, ⟨?_, ?_, ?_, hrun.congr (.of_forall fun t => ?_)⟩,
    by rw [comp_apply, h0, hb0]⟩
  · exact (isLocalDiffeomorph_flip 2 0).comp _ _ (h0.symm ▸ hb)
  · exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_left_iff.2 (h0.symm ▸ h)) (preservesAt_neg_flip 2 0)
      (h0.symm ▸ hbd) ((isLocalDiffeomorph_flip 2 0).mdifferentiableAt (by simp))
  · filter_upwards [((flip 2).continuous.tendsto' _ _ h0).eventually hL] with y hy
    simpa using hy
  · exact congrArg b (PiLp.ext fun i => by fin_cases i <;> simp [axis])

end FurtherNotions.KnotFloer

end
