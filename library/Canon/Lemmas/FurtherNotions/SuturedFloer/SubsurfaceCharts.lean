/-
Charts of a closed subsurface, and half strips in it.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.HalfSpaceInvariance
import Canon.Lemmas.TopManifold.Corner
import Canon.Sutured.Floer.DecomposedDiagram
import Mathlib.Analysis.Calculus.Implicit

/-!
# Charts of a closed subsurface

A closed subsurface with smooth boundary is a surface with boundary.  So a half strip in it, with
one side in each of two kinds of edges that make up the boundary, is open in it, apart from its end.

## Main results

* `FurtherNotions.IsSubsurface.exists_halfSpaceChart`: the charts.
* `FurtherNotions.IsSubsurface.isOpen_strip`: half strips are open.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Topology TopManifold

noncomputable section

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A smooth function without a critical point at `q` is a coordinate near `q`. -/
theorem exists_chart_apply_zero {φ : S → ℝ} {q : S} (h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ q)
    (h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ q ≠ 0) :
    ∃ Θ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), q ∈ Θ.source ∧
      ∀ z ∈ Θ.source, Θ z 0 = φ z := by
  let e := chartAt ℂ q
  let f : ℂ → ℝ := φ ∘ e.symm
  have hs : HasStrictFDerivAt f (fderiv ℝ f (e q)) (e q) := by
    have hc := (contMDiffAt_iff.1 h).2
    exact ContDiffAt.hasStrictFDerivAt (n := ∞)
      (by simpa [e, f, chartAt_self_eq, contDiffWithinAt_univ] using hc) (by simp)
  have hd : fderiv ℝ f (e q) ≠ 0 := fun hd => by
    have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ q = fderiv ℝ f (e q) := by
      rw [(h.mdifferentiableAt (by simp)).mfderiv]
      simp [writtenInExtChartAt, e, f, chartAt_self_eq]
      rfl
    exact h0 (hm.trans hd)
  have hr : (fderiv ℝ f (e q)).range = ⊤ :=
    LinearMap.range_eq_top.2 <| LinearMap.surjective fun h =>
      hd (ContinuousLinearMap.coe_injective h)
  have hk : Module.finrank ℝ (fderiv ℝ f (e q)).ker =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    have := (fderiv ℝ f (e q) : ℂ →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
    rw [hr, finrank_top, Module.finrank_self, Complex.finrank_real_complex] at this
    rw [finrank_euclideanSpace_fin]
    omega
  let k := (ContinuousLinearEquiv.ofFinrankEq hk).toHomeomorph
  let Φ := hs.implicitToOpenPartialHomeomorph f _ hr
  refine ⟨(e.trans Φ).transHomeomorph
    ((Homeomorph.prodComm _ _).trans ((k.prodCongr (.refl ℝ)).trans (consCoord 1))), ?_, ?_⟩
  · exact ⟨mem_chart_source ℂ q, hs.mem_implicitToOpenPartialHomeomorph_source hr⟩
  · intro z hz
    refine (consCoord_apply_zero 1 _).trans ?_
    exact (hs.implicitToOpenPartialHomeomorph_fst hr (e z)).trans (congrArg φ (e.left_inv hz.1))

namespace IsSubsurface

variable {P A B : Set S} (hP : IsSubsurface P)
include hP

/-- A closed subsurface is a surface with boundary, and its boundary is its frontier. -/
theorem exists_halfSpaceChart (x : P) : ∃ Φ : OpenPartialHomeomorph P (EuclideanHalfSpace 2),
    x ∈ Φ.source ∧ ((Φ x).1 0 = 0 ↔ (x : S) ∈ frontier P) := by
  obtain ⟨Θ, hΘ, hev, h0⟩ : ∃ Θ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
      (x : S) ∈ Θ.source ∧ (∀ᶠ z in 𝓝 (x : S), z ∈ P ↔ 0 ≤ Θ z 0) ∧
        (Θ x 0 = 0 ↔ (x : S) ∈ frontier P) := by
    by_cases hx : (x : S) ∈ frontier P
    · obtain ⟨φ, hφ, h0, hφP⟩ := hP.2 x hx
      obtain ⟨Θ, hΘ, hΘφ⟩ := exists_chart_apply_zero hφ h0
      refine ⟨Θ, hΘ, ?_, iff_of_true ((hΘφ x hΘ).trans (le_antisymm (not_lt.1 fun hlt =>
        hx.2 (mem_interior_iff_mem_nhds.2 ?_)) (hφP.self_of_nhds.1 x.2))) hx⟩
      · filter_upwards [hφP, Θ.open_source.mem_nhds hΘ] with z hz hz'
        rw [hΘφ z hz', hz]
      · filter_upwards [hφP, hφ.continuousAt.eventually (lt_mem_nhds hlt)] with z hz hz'
        exact hz.2 hz'.le
    · let e := chartAt ℂ (x : S)
      let g : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := (Homeomorph.addRight (1 - e x)).trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph
      have hg (z : ℂ) : g z 0 = (z + (1 - e x)).re := by
        simp [g]
      have hgx : g (e x) 0 = 1 := by
        rw [hg, add_sub_cancel, Complex.one_re]
      have hx' : (x : S) ∈ e.source := mem_chart_source ℂ _
      have hc : ContinuousAt (fun z => g (e z) 0) (x : S) :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.comp
          (g.continuous.continuousAt.comp (e.continuousAt hx'))
      refine ⟨e.transHomeomorph g, hx', ?_,
        iff_of_false (fun h => one_ne_zero (hgx.symm.trans h)) hx⟩
      have hi : P ∈ 𝓝 (x : S) := by
        rw [← mem_interior_iff_mem_nhds]
        exact not_not.1 fun h => hx ⟨subset_closure x.2, h⟩
      filter_upwards [hi, hc.eventually (lt_mem_nhds (hgx.symm ▸ one_pos))] with z hz hz'
      exact iff_of_true hz hz'.le
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 hev
  obtain ⟨Φ, hΦ, h⟩ := exists_halfSpace_chart_of_ambient (Θ.restrOpen U hUo) P
    (fun z hz => hU hz.2) x ⟨hΘ, hxU⟩
  exact ⟨Φ, hΦ, (Eq.congr_left h).trans h0⟩

/-- The boundary of a closed subsurface is its frontier. -/
theorem mem_boundary_iff {x : P} : x ∈ boundary 2 P ↔ (x : S) ∈ frontier P := by
  obtain ⟨Φ, hΦ, h⟩ := hP.exists_halfSpaceChart x
  exact (mem_boundary_iff_of_mem_source Φ hΦ).trans h

/-- A half strip in the subsurface is open in it, apart from its end, if its sides are the part on
the edges. -/
theorem isOpen_strip (hf : frontier P = A ∪ B) {v : unitInterval × ℝ≥0 → S} (hv : Continuous v)
    (hi : Function.Injective v) (hvP : range v ⊆ P) (hA : v ⁻¹' A = {p | p.1 = 0})
    (hB : v ⁻¹' B = {p | p.1 = 1}) : IsOpen (Subtype.val ⁻¹' (v '' {p | 0 < p.2}) : Set P) := by
  let f : ℝ × unitInterval → P := fun q =>
    ⟨v (q.2, (Real.exp q.1).toNNReal), hvP (mem_range_self _)⟩
  have hR (t : ℝ) : ∃ φ : OpenPartialHomeomorph ℝ (EuclideanSpace ℝ (Fin 1)), t ∈ φ.source :=
    ⟨((ContinuousLinearEquiv.ofFinrankEq (by simp) : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1))
      |>.toHomeomorph).toOpenPartialHomeomorph, mem_univ t⟩
  have hopen : IsOpenMap f := by
    refine isOpenMap_of_injective_of_boundary (n := 2)
      (fun q => exists_halfSpaceChart_prod' (k := 1) (hR q.1)
        (exists_halfSpaceChart_unitInterval q.2)) (fun y => ?_) ?_ ?_ fun q => ?_
    · exact (hP.exists_halfSpaceChart y).imp fun _ h => h.1
    · exact (hv.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp
        (Real.continuous_exp.comp continuous_fst)))).subtype_mk _
    · rintro ⟨t, s⟩ ⟨t', s'⟩ h
      have h' := Prod.ext_iff.1 (hi (congrArg Subtype.val h))
      exact Prod.ext (Real.exp_injective ((Real.toNNReal_eq_toNNReal_iff (Real.exp_pos t).le
        (Real.exp_pos t').le).1 h'.2)) h'.1
    · rw [hP.mem_boundary_iff, hf]
      refine (or_congr (Set.ext_iff.1 hA _) (Set.ext_iff.1 hB _)).trans ?_
      rw [← Prod.mk.eta (p := q), mem_boundary_prod_iff' (k := 1) (hR q.1)
        (exists_halfSpaceChart_unitInterval q.2), boundary_unitInterval]
      rfl
  convert hopen.isOpen_range using 1
  ext x
  constructor
  · rintro ⟨⟨s, t⟩, ht, hx⟩
    refine ⟨(Real.log t, s), Subtype.ext (Eq.trans ?_ hx)⟩
    have ht' : (0 : ℝ) < t := ht
    simp [f, Real.exp_log ht']
  · rintro ⟨q, rfl⟩
    exact ⟨_, Real.toNNReal_pos.2 (Real.exp_pos q.1), rfl⟩

end IsSubsurface

end FurtherNotions
