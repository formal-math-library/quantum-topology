import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.Family
import Canon.Published2.ComplexStructure.Family

/-!
# Families of complex structures given by charts with a parameter

The proofs on continuation maps give a smooth family of complex structures on a surface by charts
`φ t` on open sets `U`, for `t` in an open set `T` of real numbers.  Such a chart is a chart
`(t, p) ↦ (t, φ t p)` of `T × S`, and these charts are an official smooth family of complex
structures over the manifold `T`, `Published2.ComplexStructure.IsSmoothFamily`.

## Main definitions

* `Published2.Links.ComplexStructure.chartOver T h`: the chart of `T × S`.

## Main results

* `Published2.Links.ComplexStructure.isComplexFamily_iff`: the families of the proofs are the smooth
  families that such charts form.
* `Published2.Links.ComplexStructure.isAdapted_iff`: the adapted charts are the compatible charts.
-/

open Set Function TopologicalSpace FloerAnalysis.SymFamily Published2.ComplexStructure
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.ComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {I : Set ℝ} {U : Set S} {φ : ℝ → S → ℂ} (T : Opens ℝ)

/-- A chart `φ t` with a real parameter, as a chart `(t, p) ↦ (t, φ t p)` over the open set `T` of
parameters. -/
def chartOver (h : IsFamilyChart I U φ) : OpenPartialHomeomorph (T × S) (T × ℂ) where
  toFun q := (q.1, φ q.1 q.2)
  invFun y := (y.1, h.inv y.1 y.2)
  source := {q | (q.1 : ℝ) ∈ I ∧ q.2 ∈ U}
  target := {y | ((y.1 : ℝ), y.2) ∈ h.toFibred.target}
  map_source' _ hq := h.mem_toFibred_target hq.1 hq.2
  map_target' _ hy := ⟨h.mem_times hy, h.inv_mem hy⟩
  left_inv' _ hq := Prod.ext rfl (h.inv_apply hq.1 hq.2)
  right_inv' _ hy := Prod.ext rfl (h.apply_inv hy)
  open_source := (h.isOpen_times.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (h.isOpen_domain.preimage continuous_snd)
  open_target := h.toFibred.open_target.preimage (by fun_prop)
  continuousOn_toFun := continuous_fst.continuousOn.prodMk
    (h.contMDiffOn.continuousOn.comp (f := fun q : T × S => ((q.1 : ℝ), q.2)) (by fun_prop)
      fun _ hq => hq)
  continuousOn_invFun := continuous_fst.continuousOn.prodMk
    (h.contMDiffOn_inv.continuousOn.comp (f := fun y : T × ℂ => ((y.1 : ℝ), y.2)) (by fun_prop)
      fun _ hy => hy)

/-- The coordinates depend smoothly on the point and the parameter. -/
theorem contMDiffOn_chartOver (h : IsFamilyChart I U φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ (chartOver T h)
      (chartOver T h).source :=
  contMDiffOn_fst.prodMk (h.contMDiffOn.comp
    ((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ hq => hq)

/-- The point depends smoothly on its coordinates and the parameter. -/
theorem contMDiffOn_chartOver_symm (h : IsFamilyChart I U φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ (chartOver T h).symm
      (chartOver T h).target :=
  contMDiffOn_fst.prodMk (h.contMDiffOn_inv.comp
    ((contMDiff_subtype_val.comp contMDiff_fst).prodMk_space contMDiff_snd).contMDiffOn
      fun _ hy => hy)

variable {I' : Set ℝ} {U' : Set S} {ψ : ℝ → S → ℂ}

/-- The change of two charts with a parameter is holomorphic at every parameter exactly when this
holds for the charts over the set `T`, which contains all parameters. -/
theorem isHolomorphicTransition_iff (h : IsFamilyChart I U φ) (h' : IsFamilyChart I' U' ψ)
    (hI : I ⊆ T) : h.IsHolomorphicTransition I' U' ψ ↔ ∀ b : T,
      DifferentiableOn ℂ (fun z => (chartOver T h' ((chartOver T h).symm (b, z))).2)
        {z | (b, z) ∈ (chartOver T h).target ∧
          (chartOver T h).symm (b, z) ∈ (chartOver T h').source} := by
  have hset : ∀ b : T, {z | ((b : ℝ), z) ∈ h.transitionDomain I' U'} =
      {z | (b, z) ∈ (chartOver T h).target ∧
        (chartOver T h).symm (b, z) ∈ (chartOver T h').source} := fun b => by
    ext z
    refine and_congr_right fun hz => ?_
    rw [mem_preimage, h.symm_toFibred hz]
    exact Iff.rfl
  refine ⟨fun ht b => (hset b) ▸ ht b, fun hb t z hz => ?_⟩
  have ht : t ∈ T := hI (h.mem_times hz.1)
  have := hb ⟨t, ht⟩
  rw [← hset] at this
  exact this z hz

variable {κ : Type*} {U : κ → Set S} {φ : κ → ℝ → S → ℂ}

/-- Charts with a parameter in the nonempty open set `T` are a family of complex structures in the
sense of the proofs exactly when they are an official smooth family over the manifold `T`. -/
theorem isComplexFamily_iff [Nonempty T] (h : ∀ i, IsFamilyChart T (U i) (φ i)) :
    IsComplexFamily T U φ ↔
      IsSmoothFamily 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (range fun i => chartOver T (h i)) := by
  refine ⟨fun hA => ⟨?_, ?_, ?_, fun p => ?_, ?_⟩, fun hA => ⟨h, fun p => ?_, fun i j => ?_⟩⟩
  · exact forall_mem_range.2 fun i _ _ => rfl
  · exact forall_mem_range.2 fun i => contMDiffOn_chartOver T (h i)
  · exact forall_mem_range.2 fun i => contMDiffOn_chartOver_symm T (h i)
  · obtain ⟨i, hi⟩ := hA.cover p.2
    exact ⟨_, mem_range_self i, p.1.2, hi⟩
  · exact forall_mem_range.2 fun i => forall_mem_range.2 fun j =>
      (isHolomorphicTransition_iff T (h i) (h j) Subset.rfl).1 (hA.holomorphic i j)
  · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hA.exists_mem_source (Classical.arbitrary T, p)
    exact ⟨i, hi.2⟩
  · exact (isHolomorphicTransition_iff T (h i) (h j) Subset.rfl).2
      (hA.differentiableOn _ (mem_range_self i) _ (mem_range_self j))

/-- A further chart with parameters in a part of `T` is adapted to a family of complex structures
exactly when it is an official compatible chart of the family. -/
theorem isAdapted_iff [Nonempty T] (hA : IsComplexFamily T U φ) (h : IsFamilyChart I' U' ψ)
    (hI : I' ⊆ T) : hA.IsAdapted I' U' ψ ↔ IsCompatibleChart 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (range fun i => chartOver T (hA.chart i)) (chartOver T h) := by
  have hF := (isComplexFamily_iff T hA.chart).1 hA
  refine ⟨fun hψ => ⟨?_, ?_, ?_, fun p => ?_, ?_⟩, fun hψ => ⟨h, hI, fun i => ?_, fun i => ?_⟩⟩
  · exact forall_mem_insert.2 ⟨fun _ _ => rfl, hF.fst_apply⟩
  · exact forall_mem_insert.2 ⟨contMDiffOn_chartOver T h, hF.contMDiffOn⟩
  · exact forall_mem_insert.2 ⟨contMDiffOn_chartOver_symm T h, hF.contMDiffOn_symm⟩
  · obtain ⟨φ, hφ, hp⟩ := hF.exists_mem_source p
    exact ⟨φ, mem_insert_of_mem _ hφ, hp⟩
  · refine forall_mem_insert.2 ⟨forall_mem_insert.2 ⟨?_, forall_mem_range.2 fun i => ?_⟩,
      forall_mem_range.2 fun i => forall_mem_insert.2 ⟨?_, forall_mem_range.2 fun j => ?_⟩⟩
    · exact (isHolomorphicTransition_iff T h h hI).1 fun t =>
        differentiableOn_id.congr fun z hz => h.apply_inv hz.1
    · exact (isHolomorphicTransition_iff T h (hA.chart i) hI).1 (hψ.to_member i)
    · exact (isHolomorphicTransition_iff T (hA.chart i) h Subset.rfl).1 (hψ.of_member i)
    · exact (isHolomorphicTransition_iff T (hA.chart i) (hA.chart j) Subset.rfl).1
        (hA.holomorphic i j)
  · exact (isHolomorphicTransition_iff T h (hA.chart i) hI).2 (hψ.differentiableOn _
      (mem_insert _ _) _ (mem_insert_of_mem _ (mem_range_self i)))
  · exact (isHolomorphicTransition_iff T (hA.chart i) h Subset.rfl).2 (hψ.differentiableOn _
      (mem_insert_of_mem _ (mem_range_self i)) _ (mem_insert _ _))

end Published2.Links.ComplexStructure
