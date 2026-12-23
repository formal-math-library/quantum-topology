/-
Model connections over a cobordism in coordinates across the surface or the sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SegmentCurvature
import Canon.Lemmas.FurtherProofs.SingularCobordism.LocalFrames
import Canon.Lemmas.FurtherProofs.SingularCobordism.ModelCurvature

/-!
# Model connections in coordinates

Coordinates near a point of the surface or the sheet of a cobordism make a model connection a
connection on an open dense part of a vector space.  Its curvature is there the product of a smooth
two-form and a field of unit quaternions.

## Main results

* `FurtherProofs.InstantonKnot.exists_curvature_comp`: the curvature.
* `FurtherProofs.InstantonKnot.IsDiscChart.centred`: charts with discs, centred at the point.
-/

open Set Metric Filter Topology Module Manifold SingularInstanton
open FurtherProofs.PropertyP.Local (formCurvature)
open FurtherProofs.PropertyP (IsConnectionOn)
open scoped ContDiff Quaternion Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An open dense subset in a chart is part of an open dense subset of the vector space. -/
theorem exists_dense_extension {N X : Type*} [TopologicalSpace N] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (e : OpenPartialHomeomorph N (X × ℂ)) {D : Set N} (hDo : IsOpen D)
    (hD : Dense D) : ∃ D' : Set (X × ℂ), IsOpen D' ∧ Dense D' ∧
      (∀ z ∈ e.target, z ∈ D' ↔ e.symm z ∈ D) ∧ ∀ z ∈ D', z ∉ e.target → z.2 ≠ 0 := by
  refine ⟨e.target ∩ e.symm ⁻¹' D ∪ (closure e.target)ᶜ ∩ {z | z.2 ≠ 0},
    (e.isOpen_inter_preimage_symm hDo).union (isClosed_closure.isOpen_compl.inter
      (isOpen_ne.preimage continuous_snd)), ?_, fun z hz => ?_, ?_⟩
  · refine dense_iff_inter_open.2 fun O hO ⟨z, hz⟩ => ?_
    by_cases h : (O ∩ e.target).Nonempty
    · obtain ⟨w, hw, hwt⟩ := h
      obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty _ (e.isOpen_inter_preimage hO)
        ⟨e.symm w, e.map_target hwt, by rwa [mem_preimage, e.right_inv hwt]⟩
      exact ⟨e x, hx.2, .inl ⟨e.map_source hx.1, by rwa [mem_preimage, e.left_inv hx.1]⟩⟩
    · have h1 : Dense {z : X × ℂ | z.2 ≠ 0} :=
        (dense_compl_singleton (0 : ℂ)).preimage isOpenMap_snd
      obtain ⟨w, hw, hw0⟩ := h1.inter_open_nonempty O hO ⟨z, hz⟩
      refine ⟨w, hw, .inr ⟨fun h2 => h ?_, hw0⟩⟩
      exact mem_closure_iff.1 h2 O hO hw
  · refine ⟨fun h => h.elim (fun h => h.2) fun h => (h.1 (subset_closure hz)).elim,
      fun h => .inl ⟨hz, h⟩⟩
  · rintro z (h | h) hz
    exacts [(hz h.1).elim, h.2]


set_option maxSynthPendingDepth 3 in
/-- **The curvature of a model connection in coordinates** near a point of the surface or sheet. -/
theorem exists_curvature_comp {S P : Set (ℝ × ℍ[ℝ])} {A : PairPath}
    (hA : IsSingularModelAlong S P A)
    (hW : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S P q.1}) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → ℝ × ℍ[ℝ]} {z₀ : V}
    (hF : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ F z ∧ ‖(F z).2‖ = 1) (h₀ : F z₀ ∈ S ∪ P) :
    ∃ (Ω : V → V →L[ℝ] V →L[ℝ] ℝ) (n : V → ℍ[ℝ]), ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ Ω z ∧
      (F z ∉ S ∪ P → ContDiffAt ℝ ∞ (fun z => (cylinderForm A (F z)).comp (fderiv ℝ F z)) z ∧
        (∀ v, (cylinderForm A (F z) v).re = 0) ∧ ContDiffAt ℝ ∞ n z ∧ ‖n z‖ = 1 ∧
        (∀ v w, formCurvature (fun z => (cylinderForm A (F z)).comp (fderiv ℝ F z)) z v w =
          Ω z v w • n z) ∧
        (Ω z ≠ 0 → ∀ v, fderiv ℝ n z v + ⁅cylinderForm A (F z) (fderiv ℝ F z v), n z⁆ = 0)) := by
  obtain ⟨O, Ω, n, hO, hO₀, hΩ, h⟩ := exists_curvature_cylinderForm hA hW h₀ hF.self_of_nhds.2
  refine ⟨fun z => (((Ω (F z)).comp (fderiv ℝ F z)).flip.comp (fderiv ℝ F z)).flip, n ∘ F, ?_⟩
  filter_upwards [hF.eventually_nhds, hF.self_of_nhds.1.continuousAt.preimage_mem_nhds
    (hO.mem_nhds hO₀)] with z hz hzO
  have h1 := hz.self_of_nhds.1
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ F) z := h1.fderiv_right (by simp)
  refine ⟨?_, fun hzS => ?_⟩
  · have h3 := ((hΩ.contDiffAt (hO.mem_nhds hzO)).comp z h1).clm_comp h2
    have h4 := ((ContinuousLinearMap.flipₗᵢ ℝ V (ℝ × ℍ[ℝ])
      ℝ).contDiff.contDiffAt.comp z h3).clm_comp h2
    exact (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).contDiff.contDiffAt.comp z h4
  have hzW : ‖(F z).2‖⁻¹ • (F z).2 ∈ sliceComplement S P (F z).1 := by
    rw [hz.self_of_nhds.2, inv_one, one_smul]
    exact ⟨hz.self_of_nhds.2, fun h => hzS (.inl h), fun h => hzS (.inr h)⟩
  set O' : Set (ℝ × ℍ[ℝ]) := O ∩ {q | ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S P q.1}
  have hO' : IsOpen O' := hO.inter hW
  have hA' := isConnectionOn_cylinderForm (Orbifold.isSmoothOver_component hA.1) hO'
    (fun q hq => ⟨(h q hq.1).1, hq.2⟩) fun μ t x hx => Orbifold.re_component hA.1 μ hx
  have h3 := hA'.contDiffOn.contDiffAt (hO'.mem_nhds ⟨hzO, hzW⟩)
  obtain ⟨h4, h5, h6, h7⟩ := (h _ hzO).2 hzW
  refine ⟨(h3.comp z h1).clm_comp h2, fun v => hA'.re _ v ⟨hzO, hzW⟩, h4.comp z h1, h5,
    fun v w => ?_, fun h0 v => ?_⟩
  · rw [PropertyP.formCurvature_comp (h3.differentiableAt (by simp))
      (h1.of_le (WithTop.coe_le_coe.2 le_top)) (.of_forall fun _ => rfl), h6]
    rfl
  · have h8 := h7 (fun h9 => h0 (by
      ext v w
      simp [h9])) (fderiv ℝ F z v)
    rw [fderiv_comp z (h4.differentiableAt (by simp)) (h1.differentiableAt (by simp))]
    exact h8

variable {X : Type*} [NormedAddCommGroup X] {N : Type*} [TopologicalSpace N]
  {A : PairPath} {p : N → ℝ × ℍ[ℝ]} {D : Set N}
  {y : N} {e : OpenPartialHomeomorph N (X × ℂ)} {f : X → ℂ → ℝ × ℍ[ℝ]} {m : ℕ} {l : Filter ℍ[ℝ]}

/-- Discs in a smaller chart. -/
theorem IsDiscChart.restrOpen (h : IsDiscChart A p D m l e f y) {O : Set N} (hO : IsOpen O)
    (hy : y ∈ O) : IsDiscChart A p D m l (e.restrOpen O hO) f y where
  ne_zero := h.ne_zero
  mem_source := ⟨h.mem_source, hy⟩
  apply_snd := h.apply_snd
  apply_symm hq := h.apply_symm hq.1
  exists_disc := h.exists_disc

/-- **Centred discs.** -/
theorem IsDiscChart.centred (h : IsDiscChart A p D m l e f y) :
    IsDiscChart A p D m l (e.trans (Homeomorph.subRight (e y)).toOpenPartialHomeomorph)
      (fun t => f (t + (e y).1)) y where
  ne_zero := h.ne_zero
  mem_source := by simpa using h.mem_source
  apply_snd := by simp
  apply_symm {q} hq := by
    have h1 : q + e y ∈ e.target := by simpa using hq
    refine (h.apply_symm h1).trans ?_
    rw [Prod.snd_add, h.apply_snd, add_zero]
    rfl
  exists_disc {ε} hε := by
    obtain ⟨t, ht, h1, h2, h3⟩ := h.exists_disc hε
    refine ⟨t - (e y).1, by simpa using ht, ?_, by simpa using h2, by simpa using h3⟩
    refine h1.mono fun z hz => ?_
    have h4 : ((t - (e y).1, z) + e y : X × ℂ) = (t, z) :=
      Prod.ext (sub_add_cancel _ _) ((congrArg (z + ·) h.apply_snd).trans (add_zero z))
    exact (congrArg (fun q => e.symm q ∈ D) h4).mpr hz

end FurtherProofs.InstantonKnot
