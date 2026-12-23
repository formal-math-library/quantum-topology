import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# A framed four-manifold is spin

A framing of an oriented manifold `W` is given here by linear maps `A x` from the tangent spaces to
a fixed oriented vector space, with bijective positive values, that together are continuous on the
tangent bundle. Positive frames of `W` then go to positive frames of the vector space and rotation
loops to rotation loops, so a framed connected four-manifold has a spin structure. Immersions in
`ℝ⁴` (`FurtherProofs.DInvariant.Manifold.nonempty_spinStructure_of_preserves_euclidean`) are the
special case in which `A` is a differential.

## Main definitions and results

* `Manifold.MapsOrientation o w x L`: the linear map `L` of the tangent space at `x` is bijective
  and carries `o` to `w`.
* `Manifold.IsPositiveFraming o w A`: `A` is a continuous positive framing.
* `FurtherProofs.DInvariant.Manifold.IsLocalDiffeomorphAt.continuousAt_of_comp_tangentMap`:
  continuity on the tangent bundle can be tested after a local diffeomorphism. -/

open Module Function Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

open FurtherProofs.DInvariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The linear map `L` of the tangent space at `x` is bijective and carries the orientation `o`
to the orientation `w`. -/
def MapsOrientation (o : Manifold.Orientation I M) (w : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
    (x : M) (L : E →L[ℝ] V) : Prop :=
  ∃ T : E ≃ₗ[ℝ] V, (∀ v, T v = L v) ∧
    _root_.Orientation.reindex ℝ V (finCongr T.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) T (o.toFun x)) = w

/-- The field `A` of linear maps of the tangent spaces to `V` is a framing: positive at every
point, and continuous on the tangent bundle. -/
def IsPositiveFraming (o : Manifold.Orientation I M) (w : _root_.Orientation ℝ V
    (Fin (finrank ℝ V)))
    (A : M → E →L[ℝ] V) : Prop :=
  (∀ x, MapsOrientation o w x (A x)) ∧ Continuous fun v : TangentBundle I M => A v.proj v.2

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {o : Manifold.Orientation I M} {w : _root_.Orientation ℝ V (Fin (finrank ℝ V))}

/-- A positive map after the differential of an orientation preserving map is positive. -/
theorem MapsOrientation.comp_mfderiv {o' : Manifold.Orientation I' N} {f : M → N} {x : M}
    {L : E' →L[ℝ] V} (hf : o.PreservesAt o' f x) (hL : MapsOrientation o' w (f x) L) :
    MapsOrientation o w x (L.comp (show E →L[ℝ] E' from mfderiv I I' f x)) := by
  obtain ⟨A, hA, hAo⟩ := hf
  obtain ⟨T, hT, hTo⟩ := hL
  refine ⟨(show E ≃ₗ[ℝ] E' from A).trans T, fun v => ?_, ?_⟩
  · exact (hT _).trans (congrArg (fun z : E' => L z) (hA v))
  · refine (Orientation.PreservesAt.reindex_map_trans (show E ≃ₗ[ℝ] E' from A) T
      (show E ≃ₗ[ℝ] E' from A).finrank_eq T.finrank_eq
      ((show E ≃ₗ[ℝ] E' from A).trans T).finrank_eq (o.toFun x)).trans ?_
    refine Eq.trans ?_ hTo
    exact congrArg (fun t => _root_.Orientation.reindex ℝ V (finCongr T.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E')) T t)) hAo

/-- A positive map before the inverse of the differential of an orientation preserving map is
positive. -/
theorem MapsOrientation.comp_symm {o' : Manifold.Orientation I' N} {f : M → N} {x : M} {L : E →L[ℝ]
    V}
    (hf : o.PreservesAt o' f x) (hL : MapsOrientation o w x L) {D : E' →L[ℝ] E}
    (hD : ∀ v : E, D (show E' from mfderiv I I' f x v) = v) :
    MapsOrientation o' w (f x) (L.comp D) := by
  obtain ⟨A, hA, hAo⟩ := hf
  obtain ⟨T, hT, hTo⟩ := hL
  refine ⟨(show E ≃ₗ[ℝ] E' from A).symm.trans T, fun v => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := (show E ≃ₗ[ℝ] E' from A).surjective v
    have h1 : D ((show E ≃ₗ[ℝ] E' from A) u) = u := (congrArg D (hA u)).trans (hD u)
    change T ((show E ≃ₗ[ℝ] E' from A).symm ((show E ≃ₗ[ℝ] E' from A) u)) =
      L (D ((show E ≃ₗ[ℝ] E' from A) u))
    rw [LinearEquiv.symm_apply_apply, h1, hT]
  · have h := Orientation.PreservesAt.reindex_map_trans (show E ≃ₗ[ℝ] E' from A)
      ((show E ≃ₗ[ℝ] E' from A).symm.trans T) (show E ≃ₗ[ℝ] E' from A).finrank_eq
      ((show E ≃ₗ[ℝ] E' from A).symm.trans T).finrank_eq T.finrank_eq (o.toFun x)
    have hAT : (show E ≃ₗ[ℝ] E' from A).trans ((show E ≃ₗ[ℝ] E' from A).symm.trans T) = T :=
      LinearEquiv.ext fun v => congrArg T ((show E ≃ₗ[ℝ] E' from A).symm_apply_apply v)
    rw [hAT] at h
    refine Eq.trans ?_ (h.symm.trans hTo)
    exact congrArg (fun t => _root_.Orientation.reindex ℝ V
      (finCongr ((show E ≃ₗ[ℝ] E' from A).symm.trans T).finrank_eq)
      (_root_.Orientation.map _ ((show E ≃ₗ[ℝ] E' from A).symm.trans T) t)) hAo.symm

/-- A positive endomorphism of an oriented vector space has positive determinant. -/
theorem MapsOrientation.det_pos [FiniteDimensional ℝ V] {x : V} {L : V →L[ℝ] V}
    (hL : MapsOrientation (Orientation.ofModel 𝓘(ℝ, V) w) w x L) : 0 < L.det := by
  obtain ⟨T, hT, hTo⟩ := hL
  have hm : _root_.Orientation.map (Fin (finrank ℝ V)) T w = w :=
    (Orientation.reindex_finCongr_self _ _).symm.trans hTo
  have h := (_root_.Orientation.map_eq_iff_det_pos w T (Fintype.card_fin _)).1 hm
  rw [show L.det = LinearMap.det (T : V →ₗ[ℝ] V) from
    congrArg LinearMap.det (LinearMap.ext fun v => (hT v).symm)]
  exact h

/-- Postcomposition with a positive isomorphism preserves positivity. -/
theorem MapsOrientation.postcomp {w' : _root_.Orientation ℝ V' (Fin (finrank ℝ V'))} {x : M}
    {L : E →L[ℝ] V} (hL : MapsOrientation o w x L) {g : V →L[ℝ] V'} (e : V ≃ₗ[ℝ] V')
    (he : ∀ v, e v = g v)
    (heo : _root_.Orientation.reindex ℝ V' (finCongr e.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ V)) e w) = w') :
    MapsOrientation o w' x (g.comp L) := by
  obtain ⟨T, hT, hTo⟩ := hL
  refine ⟨T.trans e, fun v => by simp [hT, he], ?_⟩
  refine (Orientation.PreservesAt.reindex_map_trans T e T.finrank_eq e.finrank_eq
    (T.trans e).finrank_eq (o.toFun x)).trans ?_
  refine Eq.trans ?_ heo
  exact congrArg (fun t => _root_.Orientation.reindex ℝ V' (finCongr e.finrank_eq)
    (_root_.Orientation.map (Fin (finrank ℝ V)) e t)) hTo

/-- Postcomposition with an endomorphism of positive determinant preserves positivity. -/
theorem MapsOrientation.postcomp_of_det_pos [FiniteDimensional ℝ V] {x : M} {L : E →L[ℝ] V}
    (hL : MapsOrientation o w x L) {g : V →L[ℝ] V} (hg : 0 < g.det) :
    MapsOrientation o w x (g.comp L) := by
  have hu : IsUnit (LinearMap.det (g : V →ₗ[ℝ] V)) := hg.ne'.isUnit
  refine hL.postcomp (LinearMap.equivOfDetNeZero (g : V →ₗ[ℝ] V) hu.ne_zero)
    (fun v => rfl) ?_
  refine (Orientation.reindex_finCongr_self _ _).trans ?_
  exact (_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 hg

section Continuity

variable {n : WithTop ℕ∞} {Z : Type*} [TopologicalSpace Z]

/-- If `ι` is a local diffeomorphism at `p`, a function on the tangent bundle of the target is
continuous at a vector at `ι p` as soon as its composite with the tangent map of `ι` is
continuous at every vector at `p`. -/
theorem IsLocalDiffeomorphAt.continuousAt_of_comp_tangentMap {ι : M → N} {p : M}
    (hι : IsLocalDiffeomorphAt I I' n ι p) (hn : 1 ≤ n) {f : TangentBundle I' N → Z}
    (hf : ∀ u : TangentBundle I M, u.proj = p → ContinuousAt (fun u => f (tangentMap I I' ι u)) u)
    {v : TangentBundle I' N} (hv : v.proj = ι p) : ContinuousAt f v := by
  obtain ⟨Φ, hp, hΦ⟩ := hι
  have hvt : v.proj ∈ Φ.target := by
    rw [hv, hΦ hp]
    exact Φ.map_source hp
  have hop : IsOpen {u : TangentBundle I' N | u.proj ∈ Φ.target} :=
    Φ.open_target.preimage (FiberBundle.continuous_proj E' (TangentSpace I'))
  have hc : ContinuousOn (tangentMap I' I Φ.invFun) {u : TangentBundle I' N | u.proj ∈ Φ.target} := by
    refine ((Φ.contMDiffOn_invFun.of_le hn).continuousOn_tangentMapWithin le_rfl
      Φ.open_target.uniqueMDiffOn).congr fun u hu => ?_
    exact (tangentMapWithin_eq_tangentMap (Φ.open_target.uniqueMDiffOn _ hu)
      (((Φ.contMDiffOn_invFun.of_le hn).contMDiffAt (Φ.open_target.mem_nhds hu)).mdifferentiableAt
        one_ne_zero)).symm
  have key : ∀ u : TangentBundle I' N, u.proj ∈ Φ.target →
      tangentMap I I' ι (tangentMap I' I Φ.invFun u) = u := by
    intro u hu
    have hs : Φ.invFun u.proj ∈ Φ.source := Φ.map_target hu
    have hd1 : MDifferentiableAt I' I Φ.invFun u.proj :=
      ((Φ.contMDiffOn_invFun.of_le hn).contMDiffAt (Φ.open_target.mem_nhds hu)).mdifferentiableAt
        one_ne_zero
    have hloc : IsLocalDiffeomorphAt I I' n ι (Φ.invFun u.proj) := ⟨Φ, hs, hΦ⟩
    have hd2 : MDifferentiableAt I I' ι (Φ.invFun u.proj) :=
      (hloc.contMDiffAt.of_le hn).mdifferentiableAt one_ne_zero
    have he : ι ∘ Φ.invFun =ᶠ[𝓝 u.proj] id := by
      filter_upwards [Φ.open_target.mem_nhds hu] with y hy
      exact (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
    rw [← tangentMap_comp_at u hd2 hd1]
    refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
    change mfderiv I' I' (ι ∘ Φ.invFun) u.proj u.2 = u.2
    rw [he.mfderiv_eq, mfderiv_id]
    rfl
  have hpt : (tangentMap I' I Φ.invFun v).proj = p := by
    change Φ.invFun v.proj = p
    rw [hv, hΦ hp]
    exact Φ.left_inv hp
  have h2 : ContinuousAt ((fun u => f (tangentMap I I' ι u)) ∘ tangentMap I' I Φ.invFun) v :=
    ContinuousAt.comp (hf _ hpt) (hc.continuousAt (hop.mem_nhds hvt))
  refine h2.congr ?_
  filter_upwards [hop.mem_nhds hvt] with u hu
  rw [comp_apply, key u hu]

end Continuity

end FurtherProofs.DInvariant.Manifold
