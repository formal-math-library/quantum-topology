/-
Functions that increase along the lines of a flow atlas are coordinates.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Structure.Height
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Heights as coordinates

A continuous function that increases along the lines of a flow atlas is, together with the leaf
coordinates, a system of coordinates.

## Main results

* `FurtherProofs.TautFoliation.exists_chart`: the chart of these coordinates.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace FurtherProofs.TautFoliation

/-- A function that increases along the lines is the last coordinate of a local homeomorphism. -/
theorem nhds_le_map_of_lt {X : Type*} [TopologicalSpace X] {w : X × ℝ → ℝ} {z : X × ℝ}
    (hc : ∀ᶠ p in 𝓝 z, ContinuousAt w p) {U : Set (X × ℝ)} (hU : U ∈ 𝓝 z)
    (hw : ∀ p ∈ U, ∀ p' ∈ U, p.1 = p'.1 → p.2 < p'.2 → w p < w p') :
    𝓝 (z.1, w z) ≤ map (fun p => (p.1, w p)) (𝓝 z) := by
  intro V hV
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (inter_mem (inter_mem hU hc) hV)
  obtain ⟨δ, hδ, hBδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hB
  rw [Real.closedBall_eq_Icc] at hBδ
  have hz : z.1 ∈ A := mem_of_mem_nhds hA
  have hm : z.2 ∈ Icc (z.2 - δ) (z.2 + δ) := by constructor <;> linarith
  have hl : z.2 - δ ∈ Icc (z.2 - δ) (z.2 + δ) := by constructor <;> linarith
  have hr : z.2 + δ ∈ Icc (z.2 - δ) (z.2 + δ) := by constructor <;> linarith
  have hin : ∀ {a b}, a ∈ A → b ∈ Icc (z.2 - δ) (z.2 + δ) → (a, b) ∈ U ∧ ContinuousAt w (a, b) :=
    fun ha hb => (hAB ⟨ha, hBδ hb⟩).1
  have h1 : w (z.1, z.2 - δ) < w z := hw _ (hin hz hl).1 _ (hin hz hm).1 rfl (by simpa)
  have h2 : w z < w (z.1, z.2 + δ) := hw _ (hin hz hm).1 _ (hin hz hr).1 rfl (by simpa)
  have hev : ∀ᶠ p : X × ℝ in 𝓝 (z.1, w z), p.1 ∈ A ∧ w (p.1, z.2 - δ) < p.2 ∧
      p.2 < w (p.1, z.2 + δ) := by
    have hfst : Tendsto Prod.fst (𝓝 (z.1, w z)) (𝓝 z.1) := continuousAt_fst
    refine (hfst.eventually_mem hA).and (.and ?_ ?_)
    · exact Tendsto.eventually_lt ((hin hz hl).2.tendsto.comp (hfst.prodMk_nhds tendsto_const_nhds))
        continuousAt_snd h1
    · exact Tendsto.eventually_lt continuousAt_snd
        ((hin hz hr).2.tendsto.comp (hfst.prodMk_nhds tendsto_const_nhds)) h2
  filter_upwards [hev] with p ⟨hp, hp1, hp2⟩
  have hcont : ContinuousOn (fun t => w (p.1, t)) (Icc (z.2 - δ) (z.2 + δ)) := fun t ht =>
    ((hin hp ht).2.comp (f := fun t => (p.1, t)) (by fun_prop)).continuousWithinAt
  obtain ⟨t, ht, hpt⟩ := intermediate_value_Icc (by linarith) hcont ⟨hp1.le, hp2.le⟩
  have := (hAB (⟨hp, hBδ ht⟩ : (p.1, t) ∈ A ×ˢ B)).2
  rwa [mem_preimage, show w (p.1, t) = p.2 from hpt] at this

variable {M : Type*} [TopologicalSpace M]

/-- The coordinate of the transverse line. -/
def lineEquiv : Line ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- The leaf coordinates of a chart and a function that increases along its lines are a chart. -/
theorem exists_chart {φ : OpenPartialHomeomorph M (Plane × Line)} {y : M} (hy : y ∈ φ.source)
    {f : M → ℝ} (hc : ∀ᶠ x in 𝓝 y, ContinuousAt f x) {U : Set M} (hU : U ∈ 𝓝 y)
    (hf : ∀ x ∈ U, ∀ x' ∈ U, (φ x).1 = (φ x').1 → (φ x).2 0 < (φ x').2 0 → f x < f x') :
    ∃ ψ : OpenPartialHomeomorph M (Plane × ℝ), y ∈ ψ.source ∧ ψ.source ⊆ U ∩ φ.source ∧
      ∀ x, ψ x = ((φ x).1, f x) := by
  let χ : OpenPartialHomeomorph M (Plane × ℝ) := φ.transHomeomorph
    ((Homeomorph.refl Plane).prodCongr lineEquiv.toHomeomorph)
  have hχ : ∀ x, χ x = ((φ x).1, (φ x).2 0) := fun x => rfl
  set V : Set M := interior (U ∩ {x | ContinuousAt f x}) ∩ φ.source with hV
  have hVo : IsOpen V := isOpen_interior.inter φ.open_source
  have hyV : y ∈ V := ⟨mem_interior_iff_mem_nhds.2 (inter_mem hU hc), hy⟩
  have hVU : ∀ x ∈ V, x ∈ U ∩ {x | ContinuousAt f x} := fun x hx => interior_subset hx.1
  have hinj : InjOn (fun x => ((φ x).1, f x)) V := fun x hx x' hx' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine χ.injOn hx.2 hx'.2 (Prod.ext h1 ?_)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hf x (hVU x hx).1 x' (hVU x' hx').1 h1 hlt).ne h2
    · exact (hf x' (hVU x' hx').1 x (hVU x hx).1 h1.symm hlt).ne' h2
  have : Nonempty M := ⟨y⟩
  refine ⟨.ofContinuousOpenRestrict (hinj.toPartialEquiv _ V) (fun x hx => ?_)
    (isOpenMap_iff_nhds_le.2 fun x => ?_) hVo, hyV, fun x hx => ⟨(hVU x hx).1, hx.2⟩, fun _ => rfl⟩
  · exact ((φ.continuousAt hx.2).fst.prodMk (hVU x hx).2).continuousWithinAt
  · have hx : (x : M) ∈ V := x.2
    have hW : χ.target ∩ χ.symm ⁻¹' V ∈ 𝓝 (χ x) := (χ.isOpen_inter_preimage_symm hVo).mem_nhds
      ⟨χ.map_source hx.2, by rwa [mem_preimage, χ.left_inv hx.2]⟩
    have hp : ∀ p ∈ χ.target, (φ (χ.symm p)).1 = p.1 ∧ (φ (χ.symm p)).2 0 = p.2 := fun p hp =>
      Prod.ext_iff.1 ((hχ _).symm.trans (χ.right_inv hp))
    have h1 := nhds_le_map_of_lt (w := f ∘ χ.symm) (z := χ x)
      (mem_of_superset hW fun p hp => (hVU _ hp.2).2.comp (χ.continuousAt_symm hp.1)) hW
      fun p h p' h' he hlt => hf _ (hVU _ h.2).1 _ (hVU _ h'.2).1
        (by rw [(hp p h.1).1, (hp p' h'.1).1, he]) (by rwa [(hp p h.1).2, (hp p' h'.1).2])
    calc 𝓝 ((φ x).1, f x) = 𝓝 ((χ x).1, (f ∘ χ.symm) (χ x)) := by
          rw [Function.comp_apply, χ.left_inv hx.2, hχ]
      _ ≤ map (fun x => ((φ x).1, f x)) (𝓝 (x : M)) := by
          rw [← χ.symm_map_nhds_eq hx.2, map_map]
          refine h1.trans (map_congr ?_).le
          filter_upwards [hW] with p h
          exact Prod.ext (hp p h.1).1.symm rfl
      _ = map (fun x => ((φ x).1, f x)) (map Subtype.val (𝓝 (⟨x, hx⟩ : V))) := by
          rw [map_nhds_subtype_val, hVo.nhdsWithin_eq hx]
      _ = _ := map_map

end FurtherProofs.TautFoliation
