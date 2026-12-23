/-
The points of the two Lagrangians in a family of charts depend holomorphically on the parameter.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ChartPart
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The points of the two Lagrangians in a family of charts
-/

open Bundle Topology Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ} {L : LagrangianPair n}

namespace LZeroChartFamily

variable {d : ℕ} (F : LZeroChartFamily L d)

/-- The differentials of the functions are holomorphic in the parameter and the point. -/
theorem analyticOnNhd_differential : AnalyticOnNhd ℂ
    (fun z : Coord d × Coord n => differential (F.chart z.1).potential z.2) F.base := by
  refine AnalyticOnNhd.pi fun i => ?_
  refine AnalyticOnNhd.congr F.base.isOpen ?_ fun z hz => (F.differential_potential hz i).symm
  exact fun z hz => (((ContinuousLinearMap.apply ℂ ℂ ((0 : Coord d), Pi.single i (1 : ℂ))
    ).analyticAt _).comp (F.analyticOn_potential z hz).fderiv :)

open Classical in
/-- A map on the base of a family, extended by a constant. -/
def extend {Y : Type} (g : F.base → Y) (z₀ : F.base) (z : Coord d × Coord n) : Y :=
  if h : z ∈ F.base then g ⟨z, h⟩ else g z₀

theorem extend_apply {Y : Type} (g : F.base → Y) (z₀ z : F.base) : F.extend g z₀ z = g z := by
  simp [extend]

/-- A continuous map into a Lagrangian which is holomorphic into the manifold is holomorphic. -/
theorem contMDiffAt_extend {Λ : SpinLagrangian L.isSymplectic} (g : C(F.base, Λ.carrier))
    {G : Coord d × Coord n → L.ambient} (hG : ∀ z : F.base, G z = g z)
    (hG' : ∀ z ∈ F.base, ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n × Coord n) ω G z)
    (z₀ : F.base) {z : Coord d × Coord n} (hz : z ∈ F.base) :
    ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n) ω (F.extend g z₀) z := by
  have hL := Λ.isSmoothEmbedding.isImmersion.isImmersionAt (F.extend g z₀ z)
  refine (ContMDiffAt.iff_comp_isImmersionAt hL).2 ⟨?_, ?_⟩
  · have h : ContinuousAt (F.extend g z₀ ∘ ((↑) : F.base → Coord d × Coord n)) ⟨z, hz⟩ := by
      rw [show F.extend g z₀ ∘ ((↑) : F.base → Coord d × Coord n) = g from
        funext fun w => F.extend_apply g z₀ w]
      exact g.continuous.continuousAt
    exact (F.base.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, hz⟩)).1 h
  · refine (hG' z hz).congr_of_eventuallyEq ?_
    filter_upwards [F.base.isOpen.mem_nhds hz] with w hw
    rw [Function.comp_apply, F.extend_apply g z₀ ⟨w, hw⟩, hG ⟨w, hw⟩]

theorem contMDiffAt_zeroPoint (z₀ : F.base) {z : Coord d × Coord n} (hz : z ∈ F.base) :
    ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n) ω (F.extend F.zeroPoint z₀) z := by
  refine F.contMDiffAt_extend F.zeroPoint (G := fun z => (F.chart z.1).toChart.symm (z.2, 0))
    (fun _ => rfl) (fun w hw => ?_) z₀ hz
  have h := (F.contMDiffOn_symm (w.1, w.2, 0) hw).contMDiffAt (F.isOpen_target.mem_nhds hw)
  refine h.comp w (f := fun z : Coord d × Coord n => (z.1, z.2, (0 : Coord n))) ?_
  exact ContDiffAt.contMDiffAt (by fun_prop)

theorem contMDiffAt_graphPoint (z₀ : F.base) {z : Coord d × Coord n} (hz : z ∈ F.base) :
    ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n) ω (F.extend F.graphPoint z₀) z := by
  refine F.contMDiffAt_extend F.graphPoint
    (G := fun z => (F.chart z.1).toChart.symm (z.2, differential (F.chart z.1).potential z.2))
    (fun _ => rfl) (fun w hw => ?_) z₀ hz
  have hw' := (F.chart w.1).graph_mem _ hw
  have h := (F.contMDiffOn_symm (w.1, w.2, _) hw').contMDiffAt (F.isOpen_target.mem_nhds hw')
  refine h.comp w (f := fun z : Coord d × Coord n =>
    (z.1, z.2, differential (F.chart z.1).potential z.2)) ?_
  refine ContDiffAt.contMDiffAt (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk ?_))
  exact (F.analyticOnNhd_differential w hw).contDiffAt

/-- The derivative in the coordinate directions of a map into a Lagrangian. -/
def pointDeriv {Λ : SpinLagrangian L.isSymplectic} (g : F.base → Λ.carrier) (z : F.base) :
    Coord n →L[ℂ] TangentSpace 𝓘(ℂ, Coord n) (g z) :=
  (mfderiv 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n) (F.extend g z) z.1 :
    Coord d × Coord n →L[ℂ] Coord n).comp (ContinuousLinearMap.inr ℂ (Coord d) (Coord n))

/-- The polarisation inverts the derivative of a map which it carries to the identity. -/
theorem projectionDeriv_pointDeriv {Λ : SpinLagrangian L.isSymplectic} (g : F.base → Λ.carrier)
    (z : F.base)
    (hg : ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n) ω (F.extend g z) z)
    (hs : (g z).1 ∈ (F.chart z.1.1).toChart.source)
    (he : ∀ w : F.base, w.1.1 = z.1.1 → ((F.chart z.1.1).toChart (g w)).1 = w.1.2) (u : Coord n) :
    (F.chart z.1.1).projectionDeriv (g z) (F.pointDeriv g z u) = u := by
  let c := F.chart z.1.1
  let γ : Coord n → Λ.carrier := fun q => F.extend g z (z.1.1, q)
  have hz : γ z.1.2 = g z := F.extend_apply g z z
  have hp : HasMFDerivAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord d × Coord n)
      (fun q : Coord n => (z.1.1, q)) z.1.2 (ContinuousLinearMap.inr ℂ (Coord d) (Coord n)) :=
    (hasFDerivAt_prodMk_right z.1.1 z.1.2).hasMFDerivAt
  have hγ : HasMFDerivAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) γ z.1.2 (F.pointDeriv g z) :=
    (hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp (f := fun q : Coord n => (z.1.1, q)) z.1.2 hp
  have hπ : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
      (fun y : Λ.carrier => (c.toChart y).1) (g z) := by
    have h := (contMDiffOn_of_mem_maximalAtlas c.mem_maximalAtlas).contMDiffAt
      (c.toChart.open_source.mem_nhds hs)
    have h' := h.comp (g z) (Λ.isSmoothEmbedding.contMDiff (g z))
    exact (((ContinuousLinearMap.fst ℂ (Coord n) (Coord n)).contMDiff.contMDiffAt.comp (g z) h' :
      ContMDiffAt _ _ ω _ _)).mdifferentiableAt (by simp)
  have hc := (hz ▸ hπ : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
      (fun y : Λ.carrier => (c.toChart y).1) (γ z.1.2)).hasMFDerivAt.comp z.1.2 hγ
  have hid : HasMFDerivAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
      ((fun y : Λ.carrier => (c.toChart y).1) ∘ γ) z.1.2 (ContinuousLinearMap.id ℂ (Coord n)) := by
    refine (hasMFDerivAt_id z.1.2).congr_of_eventuallyEq ?_
    have ho : {q : Coord n | (z.1.1, q) ∈ F.base} ∈ 𝓝 z.1.2 :=
      (F.base.isOpen.preimage (by fun_prop)).mem_nhds z.2
    filter_upwards [ho] with q hq
    show (c.toChart (F.extend g z (z.1.1, q) : Λ.carrier)).1 = q
    rw [F.extend_apply g z ⟨(z.1.1, q), hq⟩]
    exact he ⟨(z.1.1, q), hq⟩ rfl
  have hu := congrArg (fun f : Coord n →L[ℂ] Coord n => f u) (hasMFDerivAt_unique hc hid)
  rw [hz] at hu
  exact hu

theorem projectionDeriv_zeroPoint (z : F.base) (u : Coord n) :
    (F.chart z.1.1).projectionDeriv (F.zeroPoint z) (F.pointDeriv F.zeroPoint z u) = u :=
  F.projectionDeriv_pointDeriv F.zeroPoint z (F.contMDiffAt_zeroPoint z z.2)
    ((F.chart z.1.1).toChart.map_target z.2) (fun w hw => by
      have h : (w.1.2, (0 : Coord n)) ∈ (F.chart z.1.1).toChart.target := hw ▸ w.2
      show ((F.chart z.1.1).toChart ((F.chart w.1.1).toChart.symm (w.1.2, 0))).1 = _
      rw [hw, (F.chart z.1.1).toChart.right_inv h]) u

theorem projectionDeriv_graphPoint (z : F.base) (u : Coord n) :
    (F.chart z.1.1).projectionDeriv (F.graphPoint z) (F.pointDeriv F.graphPoint z u) = u :=
  F.projectionDeriv_pointDeriv F.graphPoint z (F.contMDiffAt_graphPoint z z.2)
    ((F.chart z.1.1).toChart.map_target ((F.chart z.1.1).graph_mem _ z.2)) (fun w hw => by
      have h : (w.1.2, differential (F.chart z.1.1).potential w.1.2) ∈
        (F.chart z.1.1).toChart.target := hw ▸ (F.chart w.1.1).graph_mem _ w.2
      show ((F.chart z.1.1).toChart ((F.chart w.1.1).toChart.symm
        (w.1.2, differential (F.chart w.1.1).potential w.1.2))).1 = _
      rw [hw, (F.chart z.1.1).toChart.right_inv h]) u

/-- The standard frame of the tangent space of a Lagrangian in a family of charts. -/
def frame {Λ : SpinLagrangian L.isSymplectic} (g : F.base → Λ.carrier) (z : F.base) :
    Fin n → TangentSpace 𝓘(ℂ, Coord n) (g z) :=
  fun i => F.pointDeriv g z (Pi.single i 1)

end LZeroChartFamily

/-- Two forms of top degree which agree on a basis are equal. -/
theorem eq_of_apply_single {α β : (Coord n) [⋀^Fin n]→ₗ[ℂ] ℂ}
    (h : α (fun i => Pi.single i 1) = β fun i => Pi.single i 1) : α = β := by
  have e : ⇑(Pi.basisFun ℂ (Fin n)) = fun i => Pi.single i 1 := by
    funext i; exact Pi.basisFun_apply ℂ (Fin n) i
  rw [α.eq_smul_basis_det (Pi.basisFun ℂ (Fin n)), β.eq_smul_basis_det (Pi.basisFun ℂ (Fin n)), e,
    h]

namespace LZeroChartFamily

variable {d : ℕ} (F : LZeroChartFamily L d)

/-- A map which the polarisation inverts has an invertible derivative. -/
theorem pointDeriv_projectionDeriv {Λ : SpinLagrangian L.isSymplectic} {g : F.base → Λ.carrier}
    {z : F.base}
    (h : ∀ u, (F.chart z.1.1).projectionDeriv (g z) (F.pointDeriv g z u) = u)
    (v : TangentSpace 𝓘(ℂ, Coord n) (g z)) :
    F.pointDeriv g z ((F.chart z.1.1).projectionDeriv (g z) v) = v := by
  have hi : Function.Injective (F.pointDeriv g z : Coord n →L[ℂ] Coord n) :=
    Function.LeftInverse.injective h
  obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective
    (f := (F.pointDeriv g z : Coord n →L[ℂ] Coord n).toLinearMap)).1 hi v
  exact congrArg (F.pointDeriv g z) (h u)

/-- The condition on a root of the isomorphism of canonical bundles, on the standard frames. -/
theorem isRoot_iff (z : F.base) (ψ : spinHom L (F.zeroPoint z, F.graphPoint z)) :
    (F.chart z.1.1).IsRoot ⟨_, ψ⟩ ↔ ∀ s : L.fst.spin.fibre (F.zeroPoint z),
      L.snd.spin.square (F.graphPoint z) (ψ s) (F.frame F.graphPoint z) =
        L.fst.spin.square (F.zeroPoint z) s (F.frame F.zeroPoint z) := by
  refine ⟨fun h s => h s _ _ fun i =>
    (F.projectionDeriv_graphPoint z _).trans (F.projectionDeriv_zeroPoint z _).symm,
    fun h s v w hvw => ?_⟩
  have hα : (L.snd.spin.square (F.graphPoint z) (ψ s)).toAlternatingMap.compLinearMap
      (F.pointDeriv F.graphPoint z).toLinearMap =
      (L.fst.spin.square (F.zeroPoint z) s).toAlternatingMap.compLinearMap
        (F.pointDeriv F.zeroPoint z).toLinearMap := eq_of_apply_single (h s)
  have h' := congrArg (fun α : (Coord n) [⋀^Fin n]→ₗ[ℂ] ℂ =>
    α fun i => (F.chart z.1.1).projectionDeriv (F.zeroPoint z) (v i)) hα
  have hv : ∀ i, F.pointDeriv F.zeroPoint z
      ((F.chart z.1.1).projectionDeriv (F.zeroPoint z) (v i)) = v i := fun i =>
    F.pointDeriv_projectionDeriv (F.projectionDeriv_zeroPoint z) (v i)
  have hw : ∀ i, F.pointDeriv F.graphPoint z
      ((F.chart z.1.1).projectionDeriv (F.zeroPoint z) (v i)) = w i := fun i => by
    rw [← hvw i]
    exact F.pointDeriv_projectionDeriv (F.projectionDeriv_graphPoint z) (w i)
  have e₁ : (fun i => F.pointDeriv F.graphPoint z
      ((F.chart z.1.1).projectionDeriv (F.zeroPoint z) (v i))) = w := funext hw
  have e₀ : (fun i => F.pointDeriv F.zeroPoint z
      ((F.chart z.1.1).projectionDeriv (F.zeroPoint z) (v i))) = v := funext hv
  simp only [AlternatingMap.compLinearMap_apply] at h'
  exact (congrArg _ e₁.symm).trans (h'.trans (congrArg _ e₀))

/-- A nonzero element of a line has a square which does not vanish on the standard frame. -/
theorem square_frame_ne_zero {Λ : SpinLagrangian L.isSymplectic} {g : F.base → Λ.carrier}
    {z : F.base}
    (h : ∀ u, (F.chart z.1.1).projectionDeriv (g z) (F.pointDeriv g z u) = u)
    {s : Λ.spin.fibre (g z)} (hs : s ≠ 0) : Λ.spin.square (g z) s (F.frame g z) ≠ 0 := fun h0 => by
  have hα : (Λ.spin.square (g z) s).toAlternatingMap.compLinearMap
      (F.pointDeriv g z).toLinearMap = 0 := eq_of_apply_single h0
  refine Λ.spin.square_ne_zero _ s hs (ContinuousAlternatingMap.ext fun v => ?_)
  have h' := congrArg (fun α : (Coord n) [⋀^Fin n]→ₗ[ℂ] ℂ =>
    α fun i => (F.chart z.1.1).projectionDeriv (g z) (v i)) hα
  have e : (fun i => F.pointDeriv g z ((F.chart z.1.1).projectionDeriv (g z) (v i))) = v :=
    funext fun i => F.pointDeriv_projectionDeriv h (v i)
  simp only [AlternatingMap.compLinearMap_apply] at h'
  exact (congrArg _ e.symm).trans h'

/-- Equality of tangent vectors. -/
theorem mk_congr {Λ : Type} [TopologicalSpace Λ] [ChartedSpace (Coord n) Λ] {x y : Λ} (h : x = y)
    {u v : Coord n} (e : u = v) : (⟨x, u⟩ : TangentBundle 𝓘(ℂ, Coord n) Λ) = ⟨y, v⟩ := by
  subst h e; rfl

/-- The standard frame depends continuously on the point. -/
theorem continuous_frame {Λ : SpinLagrangian L.isSymplectic} (g : C(F.base, Λ.carrier))
    (hg : ∀ z₀ : F.base, ∀ z ∈ F.base,
      ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n) ω (F.extend g z₀) z) (i : Fin n) :
    Continuous fun z : F.base =>
      (⟨g z, F.frame g z i⟩ : TangentBundle 𝓘(ℂ, Coord n) Λ.carrier) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  have h := ContMDiffOn.continuousOn_tangentMapWithin (n := ω)
    (fun z hz => (hg z₀ z hz).contMDiffWithinAt) (by simp) F.base.isOpen.uniqueMDiffOn
  have hs : Continuous fun z : F.base =>
      (⟨z, (0, Pi.single i 1)⟩ : TangentBundle 𝓘(ℂ, Coord d × Coord n) (Coord d × Coord n)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℂ, Coord d × Coord n)).symm.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
  have hc := h.comp_continuous hs fun z => z.2
  refine (hc.congr fun z => ?_).continuousAt
  have e : F.extend g z₀ =ᶠ[𝓝 z.1] F.extend g z :=
    eventually_of_mem (F.base.isOpen.mem_nhds z.2) fun w hw =>
      (F.extend_apply g z₀ ⟨w, hw⟩).trans (F.extend_apply g z ⟨w, hw⟩).symm
  refine mk_congr (F.extend_apply g z₀ z) ?_
  rw [mfderivWithin_of_isOpen F.base.isOpen z.2, e.mfderiv_eq]
  rfl

end LZeroChartFamily

end FurtherTheory.LagrangianFloer

end
