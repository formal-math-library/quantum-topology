/-
Maps and forms on the base of a smooth principal bundle.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Maps and forms on the base of a smooth principal bundle

The projection of a smooth principal bundle has smooth local sections through every point, so a
map on the base is smooth when its composite with the projection is, and a form on the base is
zero when its pullback to the total space is.

## Main results

* `PrincipalBundle.IsSmooth.exists_section`: smooth local sections through every point.
* `PrincipalBundle.IsSmooth.contMDiff_of_comp_proj`: smoothness of a map on the base.
* `PrincipalBundle.IsSmooth.pullback_eq_zero`: vanishing of a pullback to the base.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Topology

universe u

noncomputable section

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- Through every point of a smooth principal bundle passes a smooth local section. -/
theorem IsSmooth.exists_section (hP : P.IsSmooth IM I I') (p : P.E) :
    ∃ (U : Set M) (s : M → P.E), IsOpen U ∧ P.proj p ∈ U ∧ ContMDiffOn IM I' ∞ s U ∧
      s (P.proj p) = p ∧ ∀ b ∈ U, P.proj (s b) = b := by
  obtain ⟨e, hb, -, -, hsymm⟩ := hP.exists_trivialization (P.proj p)
  refine ⟨e.baseSet, fun b => e.toOpenPartialHomeomorph.symm (b, (e p).2), e.open_baseSet, hb,
    hsymm.comp (contMDiffOn_id.prodMk contMDiffOn_const) fun b hb => e.mem_target.mpr hb, ?_,
    fun b hb => e.proj_symm_apply' hb⟩
  exact e.symm_apply_mk_proj (e.mem_source.mpr hb)

/-- A map on the base is smooth when its composite with the projection is. -/
theorem IsSmooth.contMDiff_of_comp_proj (hP : P.IsSmooth IM I I') {f : M → N}
    (hf : ContMDiff I' IN ∞ (f ∘ P.proj)) : ContMDiff IM IN ∞ f := by
  intro b
  obtain ⟨p, rfl⟩ := P.surjective_proj b
  obtain ⟨U, s, hU, hb, hs, -, hsU⟩ := hP.exists_section p
  refine ((hf.comp_contMDiffOn hs).contMDiffAt (hU.mem_nhds hb)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hb] with b' hb'
  exact congrArg f (hsU b' hb').symm

/-- The differential of the projection of a smooth principal bundle is surjective. -/
theorem IsSmooth.surjective_mfderiv_proj (hP : P.IsSmooth IM I I') (p : P.E) :
    Function.Surjective (mfderiv I' IM P.proj p) := by
  obtain ⟨U, s, hU, hb, hs, hsp, hsU⟩ := hP.exists_section p
  intro v
  refine ⟨mfderiv IM I' s (P.proj p) v, ?_⟩
  have h1 := mfderiv_comp_apply_of_eq (g := P.proj) (f := s) (P.proj p)
    (hP.contMDiff_proj.mdifferentiableAt (by simp))
    ((hs.contMDiffAt (hU.mem_nhds hb)).mdifferentiableAt (by simp)) hsp v
  have h2 : (P.proj ∘ s) =ᶠ[𝓝 (P.proj p)] id :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hb) hsU
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  exact h1.symm

/-- The pullback of a form to the base by `f` vanishes when its pullback to the total space by
`f ∘ π` does. -/
theorem IsSmooth.pullback_eq_zero (hP : P.IsSmooth IM I I') {f : M → N}
    (hf : ContMDiff IM IN ∞ f) {k : ℕ} {Ω : (y : N) → TangentSpace IN y [⋀^Fin k]→L[ℝ] ℝ}
    (h : Manifold.pullback I' IN (f ∘ P.proj) Ω = 0) : Manifold.pullback IM IN f Ω = 0 := by
  refine Manifold.eq_zero_of_pullback_eq_zero (I := I') P.surjective_proj
    hP.surjective_mfderiv_proj ?_
  rw [← h]
  funext p
  ext v
  simp only [Manifold.pullback_apply]
  rw [mfderiv_comp p (hf.mdifferentiableAt (by simp)) (hP.contMDiff_proj.mdifferentiableAt (by simp))]
  rfl

end PrincipalBundle
