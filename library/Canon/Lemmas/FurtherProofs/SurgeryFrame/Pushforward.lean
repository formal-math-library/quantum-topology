/-
Fields of linear maps on tangent spaces, carried by local diffeomorphisms.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Coframes carried by local diffeomorphisms

A continuous field of linear maps on the tangent spaces of a manifold goes forward along a map which
is a local diffeomorphism on an open set, as soon as it does not distinguish vectors with the same
image.

## Main results

* `FurtherProofs.SurgeryFrame.exists_pushforward`: the field on the target.
* `FurtherProofs.SurgeryFrame.continuousOn_comp_mfderiv`: the composites with the derivatives of a
  map of a vector space.
-/

open Set Filter Function
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherProofs.SurgeryFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  {Z : Type*} [TopologicalSpace Z]

/-- A function on the tangent bundle is continuous at the vectors at `f p`, where `f` is a local
diffeomorphism at `p`, if its composite with the tangent map of `f` is continuous at the vectors
at `p`. -/
theorem continuousAt_of_comp_tangentMap {f : M → N} {p : M} {n : WithTop ℕ∞}
    (hf : IsLocalDiffeomorphAt I I' n f p) (hn : 1 ≤ n) {g : TangentBundle I' N → Z}
    (hg : ∀ u : TangentBundle I M, u.proj = p → ContinuousAt (fun u => g (tangentMap I I' f u)) u)
    {v : TangentBundle I' N} (hv : v.proj = f p) : ContinuousAt g v := by
  obtain ⟨Φ, hp, hΦ⟩ := hf
  have hvt : v.proj ∈ Φ.target := by
    rw [hv, hΦ hp]
    exact Φ.map_source hp
  have hop : IsOpen {u : TangentBundle I' N | u.proj ∈ Φ.target} :=
    Φ.open_target.preimage (FiberBundle.continuous_proj E' (TangentSpace I'))
  have hd : ∀ y ∈ Φ.target, MDifferentiableAt I' I Φ.invFun y := fun y hy =>
    ((Φ.contMDiffOn_invFun.of_le hn).contMDiffAt (Φ.open_target.mem_nhds hy)).mdifferentiableAt
      one_ne_zero
  have hc : ContinuousOn (tangentMap I' I Φ.invFun)
      {u : TangentBundle I' N | u.proj ∈ Φ.target} := by
    refine ((Φ.contMDiffOn_invFun.of_le hn).continuousOn_tangentMapWithin le_rfl
      Φ.open_target.uniqueMDiffOn).congr fun u hu => ?_
    exact (tangentMapWithin_eq_tangentMap (Φ.open_target.uniqueMDiffOn _ hu) (hd _ hu)).symm
  have key : ∀ u : TangentBundle I' N, u.proj ∈ Φ.target →
      tangentMap I I' f (tangentMap I' I Φ.invFun u) = u := by
    intro u hu
    have hloc : IsLocalDiffeomorphAt I I' n f (Φ.invFun u.proj) := ⟨Φ, Φ.map_target hu, hΦ⟩
    have he : f ∘ Φ.invFun =ᶠ[𝓝 u.proj] id := by
      filter_upwards [Φ.open_target.mem_nhds hu] with y hy
      exact (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
    rw [← tangentMap_comp_at u ((hloc.contMDiffAt.of_le hn).mdifferentiableAt one_ne_zero)
      (hd _ hu)]
    refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
    change mfderiv I' I' (f ∘ Φ.invFun) u.proj u.2 = u.2
    rw [he.mfderiv_eq, mfderiv_id]
    rfl
  have hpt : (tangentMap I' I Φ.invFun v).proj = p := by
    change Φ.invFun v.proj = p
    rw [hv, hΦ hp]
    exact Φ.left_inv hp
  have h2 : ContinuousAt ((fun u => g (tangentMap I I' f u)) ∘ tangentMap I' I Φ.invFun) v :=
    ContinuousAt.comp (hg _ hpt) (hc.continuousAt (hop.mem_nhds hvt))
  refine h2.congr ?_
  filter_upwards [hop.mem_nhds hvt] with u hu
  rw [comp_apply, key u hu]

/-- **Pushing a coframe forward.**  A field of linear maps on the source of a map that is a local
diffeomorphism on the set `O` and does not distinguish vectors with the same image comes from a
field on the target, continuous over the image of `O`. -/
theorem exists_pushforward {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : M → N} {n : WithTop ℕ∞} {O : Set M}
    (hf : ∀ p ∈ O, IsLocalDiffeomorphAt I I' n f p) (hn : 1 ≤ n) {B : M → E →L[ℝ] F}
    (hO : IsOpen O)
    (hB : ∀ u : TangentBundle I M, u.proj ∈ O →
      ContinuousAt (fun u : TangentBundle I M => B u.proj u.2) u)
    (hcomp : ∀ p ∈ O, ∀ q ∈ O, f p = f q → ∀ (v w : E),
      (mfderiv I I' f p v : E') = mfderiv I I' f q w → B p v = B q w) :
    ∃ A : N → E' →L[ℝ] F, (∀ p ∈ O, ∀ v : E, A (f p) (mfderiv I I' f p v) = B p v) ∧
      ∀ u : TangentBundle I' N, u.proj ∈ f '' O →
        ContinuousAt (fun u : TangentBundle I' N => A u.proj u.2) u := by
  have hne : n ≠ 0 := fun h => by simp [h] at hn
  have key : ∀ y : N, ∃ L : E' →L[ℝ] F, ∀ p ∈ O, f p = y → ∀ v : E,
      L (mfderiv I I' f p v) = B p v := by
    intro y
    by_cases hy : ∃ p ∈ O, f p = y
    · obtain ⟨p, hp, rfl⟩ := hy
      let e : E ≃L[ℝ] E' := (hf p hp).mfderivToContinuousLinearEquiv hne
      refine ⟨(B p).comp (e.symm : E' →L[ℝ] E), fun q hq hqp v => ?_⟩
      refine hcomp p hp q hq hqp.symm _ _ ?_
      exact e.apply_symm_apply _
    · exact ⟨0, fun p hp h => absurd ⟨p, hp, h⟩ hy⟩
  choose A hA using key
  refine ⟨A, fun p hp v => hA _ p hp rfl v, ?_⟩
  rintro u ⟨p, hp, hu⟩
  refine continuousAt_of_comp_tangentMap (hf p hp) hn (fun v hv => ?_) hu.symm
  refine (hB v (hv ▸ hp)).congr ?_
  filter_upwards [(hO.preimage (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds
    (show v.proj ∈ O from hv ▸ hp)] with w hw
  exact (hA _ w.proj hw rfl w.2).symm

/-- The composites of a continuous field of linear maps with the derivatives of a map of a vector
space are continuous. -/
theorem continuousOn_comp_mfderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → N}
    {O : Set V} (hO : IsOpen O) (hf : ContMDiffOn 𝓘(ℝ, V) I' 1 f O) {A : N → E' →L[ℝ] F}
    (hA : ∀ u : TangentBundle I' N, u.proj ∈ f '' O →
      ContinuousAt (fun u : TangentBundle I' N => A u.proj u.2) u) :
    ContinuousOn (fun x => (A (f x)).comp (show V →L[ℝ] E' from mfderiv 𝓘(ℝ, V) I' f x)) O := by
  refine continuousOn_clm_apply.2 fun w x hx => ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (tangentMap 𝓘(ℝ, V) I' f) ⟨x, w⟩ := by
    have h2 : ContinuousOn (tangentMap 𝓘(ℝ, V) I' f) (Bundle.TotalSpace.proj ⁻¹' O) :=
      (hf.continuousOn_tangentMapWithin le_rfl hO.uniqueMDiffOn).congr fun u hu =>
        (tangentMapWithin_eq_tangentMap (hO.uniqueMDiffOn _ hu)
          ((hf.contMDiffAt (hO.mem_nhds hu)).mdifferentiableAt one_ne_zero)).symm
    exact h2.continuousAt ((hO.preimage (FiberBundle.continuous_proj V _)).mem_nhds hx)
  have h2 : Continuous fun y : V => (⟨y, w⟩ : TangentBundle 𝓘(ℝ, V) V) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact ContinuousAt.comp (f := fun y : V => tangentMap 𝓘(ℝ, V) I' f ⟨y, w⟩)
    (hA _ ⟨x, hx, rfl⟩) (ContinuousAt.comp (f := fun y : V => (⟨y, w⟩ : TangentBundle 𝓘(ℝ, V) V))
      h1 h2.continuousAt)

end FurtherProofs.SurgeryFrame
