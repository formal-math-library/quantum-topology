/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Surface
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.TileIsotopy

/-!
# Isotopies of marked surfaces

An isotopy of a marked surface that fixes the base points and the marked points, with their tangent
directions, carries every track to itself.

## Main definitions

* `FurtherTheory.GraphHQFT.MarkedSurface.KeepsMarks`: the isotopies.

## Main results

* `FurtherTheory.GraphHQFT.MarkedSurface.KeepsMarks.homotopic_arrival`: paths and their images.
-/

open Set Filter Topology Clasper
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

open FurtherTheorems.GraphHQFT.Thickening (KeepsRay)

section Family

variable {E F P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A differentiable family of maps carries points that approach `y` from the direction `v` to
points that approach their values from the direction of its derivative along `v`. -/
theorem tendsto_normalize_family {f : P × E → F} {D : P × E →L[ℝ] F} {s : P} {y : E}
    (hf : HasStrictFDerivAt f D (s, y)) {l : Filter ι} {τ : ι → P} {u : ι → E}
    (hτ : Tendsto τ l (𝓝 s)) (hu : Tendsto u l (𝓝 y)) {v : E}
    (h : Tendsto (fun i => NormedSpace.normalize (u i - y)) l (𝓝 (NormedSpace.normalize v)))
    (hv : D (0, v) ≠ 0) :
    Tendsto (fun i => NormedSpace.normalize (f (τ i, u i) - f (τ i, y))) l
      (𝓝 (NormedSpace.normalize (D (0, v)))) := by
  let A : E →L[ℝ] F := D.comp (.inr ℝ P E)
  have hv₀ : v ≠ 0 := fun h₀ => hv (by rw [h₀, ← Prod.zero_eq_mk, map_zero])
  have h₁ : A (NormedSpace.normalize v) = ‖v‖⁻¹ • A v := map_smul A _ _
  have h₂ : A (NormedSpace.normalize v) ≠ 0 :=
    h₁ ▸ smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hv₀)) hv
  have h₃ : Tendsto (fun i => ‖u i - y‖⁻¹ • (f (τ i, u i) - f (τ i, y))) l
      (𝓝 (A (NormedSpace.normalize v))) := by
    have ho := hf.isLittleO.comp_tendsto ((hτ.prodMk_nhds hu).prodMk_nhds
      (hτ.prodMk_nhds (tendsto_const_nhds (x := y))))
    have ho : (fun i => f (τ i, u i) - f (τ i, y) - A (u i - y)) =o[l] fun i => u i - y := by
      refine (ho.congr_left fun i => ?_).trans_isBigO (.of_bound 1 (.of_forall fun i => ?_))
      · show _ - D ((τ i, u i) - (τ i, y)) = _ - D (0, u i - y)
        rw [Prod.mk_sub_mk, sub_self]
      · simp
    have := ho.norm_right.tendsto_inv_smul_nhds_zero.add ((A.continuous.tendsto _).comp h)
    rw [zero_add] at this
    refine this.congr fun i => ?_
    change _ + A (‖u i - y‖⁻¹ • (u i - y)) = _
    rw [map_smul, ← smul_add, sub_add_cancel]
  have h₄ : Tendsto NormedSpace.normalize (𝓝 (A (NormedSpace.normalize v)))
      (𝓝 (NormedSpace.normalize (A v))) := by
    rw [← NormedSpace.normalize_smul_of_pos (inv_pos.2 (norm_pos_iff.2 hv₀)) (A v), ← h₁]
    exact (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 h₂)).smul continuousAt_id
  refine (h₄.comp h₃).congr' ?_
  filter_upwards [h.eventually_ne (by simpa using hv₀ : NormedSpace.normalize v ≠ 0)] with i hi
  exact NormedSpace.normalize_smul_of_pos (inv_pos.2 (norm_pos_iff.2 fun h₀ => hi (by simp [h₀]))) _

end Family

section Approach

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- An isotopy that keeps a tangent direction `v` at the point `a` carries points that approach `a`
from this direction to such points, uniformly in the time. -/
theorem tendsto_approach_isotopy (ψ : SupportedIsotopy (𝓡 2) M) {a : M}
    {v : Module.Ray ℝ (TangentSpace (𝓡 2) a)}
    (h : ∀ t, KeepsRay (𝓡 2) (ψ.toFun t) a v.someVector) (s : ℝ) :
    Tendsto (fun p : ℝ × M => ψ.toFun p.1 p.2) (𝓝 s ×ˢ approach a v) (approach a v) := by
  let c := extChartAt (𝓡 2) a
  let F : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    c (ψ.toFun p.1 (c.symm p.2))
  let v' : EuclideanSpace ℝ (Fin 2) := v.someVector
  have hca : c.symm (c a) = a := c.left_inv (mem_extChartAt_source a)
  have hFa : ∀ t, F (t, c a) = c a := fun t => by
    show c (ψ.toFun t (c.symm (c a))) = c a
    rw [hca, (h t).1]
  have hs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ c.symm (c a) :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt (extChartAt_target_mem_nhds a)
  have hψ : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ.toFun p.1 (c.symm p.2)) (s, c a) :=
    (ψ.contMDiff_toFun (s, c.symm (c a))).comp (s, c a) (contDiffAt_fst.contMDiffAt.prodMk
      (ContMDiffAt.comp (s, c a) hs contDiffAt_snd.contMDiffAt))
  have hψa : ψ.toFun s (c.symm (c a)) = a := by rw [hca, (h s).1]
  have hF : ContDiffAt ℝ ∞ F (s, c a) := contMDiffAt_iff_contDiffAt.1 <|
    ContMDiffAt.comp (s, c a) (by rw [hψa]; exact contMDiffAt_extChartAt) hψ
  have hFD := hF.hasStrictFDerivAt (by simp)
  obtain ⟨-, D', hD', r, hr, hv⟩ := h s
  have hD : HasFDerivWithinAt (writtenInExtChartAt (𝓡 2) (𝓡 2) a (ψ.toFun s)) D' (range (𝓡 2))
    (c a) := hD'.2
  have hw : writtenInExtChartAt (𝓡 2) (𝓡 2) a (ψ.toFun s) = fun y => F (s, y) := by
    funext y
    show extChartAt (𝓡 2) (ψ.toFun s a) _ = _
    rw [(h s).1]
    rfl
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ, hw] at hD
  have hFv : fderiv ℝ F (s, c a) (0, v') = r • v' := (DFunLike.congr_fun
    ((hFD.hasFDerivAt.comp (c a) (hasFDerivAt_prodMk_right s (c a))).unique hD) v').trans hv
  have h₁ : Tendsto (fun p : ℝ × M => p.2) (𝓝 s ×ˢ approach a v) (𝓝 a) :=
    tendsto_snd.mono_right inf_le_left
  have h₂ : Tendsto (fun m => NormedSpace.normalize (c m - c a)) (approach a v)
      (𝓝 (NormedSpace.normalize v')) := tendsto_comap.mono_left inf_le_right
  refine tendsto_inf.2 ⟨?_, tendsto_comap_iff.2 ?_⟩
  · have h₂ := (ψ.contMDiff_toFun.continuous.tendsto (s, a)).comp (tendsto_fst.prodMk_nhds h₁)
    rwa [(h s).1] at h₂
  have ht := tendsto_normalize_family hFD (l := 𝓝 s ×ˢ approach a v) (τ := Prod.fst)
    (u := fun p => c p.2) (v := v') tendsto_fst ((continuousAt_extChartAt a).tendsto.comp h₁)
    (h₂.comp tendsto_snd)
    (by rw [hFv]; exact smul_ne_zero hr.ne' v.someVector_ne_zero)
  rw [hFv, NormedSpace.normalize_smul_of_pos hr] at ht
  refine ht.congr' ?_
  filter_upwards [h₁.eventually (show c.source ∈ 𝓝 a from extChartAt_source_mem_nhds a)] with p hp
  show NormedSpace.normalize (c (ψ.toFun p.1 (c.symm (c p.2))) - F (p.1, c a)) = _
  rw [hFa, c.left_inv hp]
  rfl

end Approach

namespace MarkedSurface

variable {X : Type*} [TopologicalSpace X] {x : X} {M : MarkedSurface X x}

variable (M) in
/-- The isotopy `ψ` of a marked surface **keeps the marks**: it fixes the base points and the marked
points, with the tangent directions there. -/
structure KeepsMarks (ψ : SupportedIsotopy (𝓡 2) M.M) : Prop where
  basepoint : ∀ t, ∀ p ∈ M.basepoints, ψ.toFun t p = p
  mark : ∀ t (a : M.marks), KeepsRay (𝓡 2) (ψ.toFun t) (a : M.M) (M.direction a).someVector

namespace KeepsMarks

variable {ψ : SupportedIsotopy (𝓡 2) M.M} (h : M.KeepsMarks ψ) {p : M.Point} {a : M.marks}

include h

theorem apply_mark (t : ℝ) (a : M.marks) : ψ.toFun t a = a :=
  (h.mark t a).1

theorem mem_marks (t : ℝ) (m : M.M) : ψ.toFun t m ∈ M.marks ↔ m ∈ M.marks := by
  refine ⟨fun hm => ?_, fun hm => by rwa [h.apply_mark t ⟨m, hm⟩]⟩
  rwa [← (ψ.diffeo t).injective (h.apply_mark t ⟨_, hm⟩)]

theorem tendsto_arrival (γ : M.Arrival p a) (s : ℝ) :
    Tendsto (fun z : ℝ × I => ψ.toFun z.1 (γ.1 z.2)) (𝓝 s ×ˢ 𝓝[<] 1)
      (approach (a : M.M) (M.direction a)) :=
  (tendsto_approach_isotopy ψ (fun t => h.mark t a) s).comp (tendsto_id.prodMap γ.2.2)

/-- The image of a path that arrives in a marked point. -/
def arrival (γ : M.Arrival p a) : M.Arrival p a :=
  ⟨(γ.1.map (ψ.contMDiff 1).continuous).cast (h.basepoint 1 _ p.2).symm (h.apply_mark 1 a).symm,
    fun t ht hm => γ.2.1 t ht ((h.mem_marks 1 _).1 hm),
    (h.tendsto_arrival γ 1).comp (tendsto_const_nhds.prodMk tendsto_id)⟩

/-- **A path that arrives in a marked point is homotopic to its image.** -/
theorem homotopic_arrival (γ : M.Arrival p a) : γ.Homotopic (h.arrival γ) := by
  refine ⟨⟨⟨⟨fun z => ψ.toFun z.1 (γ.1 z.2), ψ.contMDiff_toFun.continuous.comp
    (f := fun z : I × I => ((z.1 : ℝ), γ.1 z.2)) (by fun_prop)⟩, fun t => ψ.map_zero _,
      fun t => rfl⟩, fun s t ht => ?_⟩, fun s t ht hm => γ.2.1 t ht ((h.mem_marks s _).1 hm),
    fun s => (h.tendsto_arrival γ s).comp ((continuous_subtype_val.tendsto s).prodMap tendsto_id)⟩
  rcases ht with rfl | rfl
  · exact (congrArg (ψ.toFun s) γ.1.source).trans ((h.basepoint s _ p.2).trans γ.1.source.symm)
  · exact (congrArg (ψ.toFun s) γ.1.target).trans ((h.apply_mark s a).trans γ.1.target.symm)

end KeepsMarks

end MarkedSurface

end FurtherTheory.GraphHQFT

end
