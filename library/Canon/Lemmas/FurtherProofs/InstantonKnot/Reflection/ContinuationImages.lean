/-
Images of equations with unique continuation under a symmetry.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.ContinuationClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.OffData

/-!
# Unique continuation and symmetries

A class of equations on a four-manifold with ends is closed under paths and late terms.  Then so is
the class of its equations whose terms vanish on a compact set `K` before the ends and do not depend
on the connection there.  A symmetry which only moves points of `K` maps equations with unique
continuation and terms off `K` to such equations.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsContinuationClass.sep_isTermOff`: terms off
  a set.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.image_mem_continuationData`: images.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {K C : Set M}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Linear combinations of terms off a set. -/
theorem QuaternionBundle.IsTermOff.add {τ τ' τ'' : (M → FormSpace) → M → FormSpace}
    (h : F.IsTermOff K τ) (h' : F.IsTermOff K τ') {a b : ℝ}
    (hτ : ∀ A x, τ'' A x = a • τ A x + b • τ' A x) : F.IsTermOff K τ'' where
  eq_zero A x hx := by rw [hτ, h.eq_zero A hx, h'.eq_zero A hx, smul_zero, smul_zero, add_zero]
  congr hA hB hAB := funext fun x => by rw [hτ, hτ, h.congr hA hB hAB, h'.congr hA hB hAB]

/-- **Paths** of equations with terms off a set. -/
theorem Perturbation.IsPathClosed.sep_isTermOff {Q : Perturbation F} (h : Q.IsPathClosed 𝒟)
    (hQ : F.IsTermOff K Q.toFun) : Q.IsPathClosed {z ∈ 𝒟 | F.IsTermOff K z.2} where
  switch_mem {_ _ _ c} hz hc hτ := ⟨h.switch_mem hz.1 hc hτ,
    hz.2.add hQ (a := c) (b := 1 - c) fun A x => (hτ A x).trans (by module)⟩
  mean_mem hz hz' hc hG := ⟨h.mean_mem hz.1 hz'.1 hc hG, hQ⟩

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {R : ℝ}

/-- **Equations with terms off a set** before the time `R`. -/
theorem IsContinuationClass.sep_isTermOff (h : W.IsContinuationClass 𝒟 R) (hR : 0 < R)
    (hK : ∀ x ∈ K, W.time x < R) : W.IsContinuationClass {z ∈ 𝒟 | F.IsTermOff K z.2} R where
  subset := (sep_subset _ _).trans h.subset
  add_mem {_ _ q} hz hq hq' := ⟨h.add_mem hz.1 hq hq', hz.2.add (a := 1) (b := 1)
    (isTermOff_of_mem_lateData (z := (1, q.toFun)) ⟨fun _ _ => rfl, fun _ x hx =>
      q.eq_zero fun h => (hq x h).not_gt hx, hq'⟩ hR hK) fun A x => by simp⟩

/-- **Images of equations with unique continuation** under a symmetry before the time `R`. -/
theorem image_mem_continuationData [T2Space M]
    {z : T.Stretch × ((M → FormSpace) → M → FormSpace)} (h : z ∈ W.continuationData R)
    {i : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hi : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) C) (hC : IsCompact C)
    (hCR : ∀ x ∈ C, W.time x < R) : hi.image z ∈ W.continuationData R := by
  obtain ⟨r, h0, hrR, h1, hC'⟩ : ∃ r, 0 ≤ r ∧ r < R ∧ (∀ x, r < W.time x → z.1.toFun x = 1) ∧
      ∀ x ∈ C, W.time x ≤ r := by
    obtain ⟨⟨r, h0, h1, h2⟩, -⟩ := h
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨r, h0, h1, h2, fun _ h => h.elim⟩
    obtain ⟨x, hx, hmax⟩ := hC.exists_isMaxOn hne W.isEndSystem.contMDiff.continuous.continuousOn
    exact ⟨max r (W.time x), h0.trans (le_max_left _ _), max_lt h1 (hCR x hx), fun y hy =>
      h2 y ((le_max_left _ _).trans_lt hy), fun y hy => (hmax hy).trans (le_max_right _ _)⟩
  refine mem_continuationData_of_eq_one (G := z.1) h h0 hrR fun x hx => ?_
  refine (MetricFrame.Stretch.comap_eq ?_ z.1 (hi.contMDiff_apply 0) (hi.det_derivMatrix_pos 0)
    (h1 x hx ▸ Matrix.PosDef.one)).trans (h1 x hx)
  filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => (hC' x h).not_gt hx] with y hy
  exact hi.apply_eq 0 hy

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
