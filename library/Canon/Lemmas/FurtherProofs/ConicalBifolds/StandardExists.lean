/-
Bifolds at the tetrahedral points of a set.
-/
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Restrict
import Canon.Lemmas.FurtherProofs.ConicalBifolds.TetrahedralFunctor
import Canon.Lemmas.FurtherProofs.ConicalBifolds.TetrahedralPoint
import Canon.Lemmas.WebFoams.Tetrahedral.ConeAtlas
import Canon.Lemmas.WebFoams.Tetrahedral.Existence

/-!
# Bifolds at tetrahedral points

Near a tetrahedral point a set of space-time is the singular set of a bifold in normal coordinates.
There the bifold is the quotient of four-space by the even sign changes of its axes, in continuous
coordinates; these are smooth if the set is the cone on the edges of a regular tetrahedron.

## Main definition

* `FoamBifolds.IsCone`: the quotient of four-space by the even sign changes.

## Main result

* `FoamBifolds.exists_isCone`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb GaugeAnalysis

noncomputable section

namespace FoamBifolds

/-- Through the coordinates `ψ` the bifold is the quotient of four-space by the even sign changes of
its axes near the point `ψ 0`. -/
def IsCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
    (A : BifoldAtlas 4 I M S) (ψ : OpenPartialHomeomorph SpaceTime M) : Prop :=
  0 ∈ ψ.source ∧ TetrahedralCone.atlas.IsIsoAt A ψ 0

/-- Space is squeezed into a neighbourhood of a point, and nothing moves near the point. -/
private theorem exists_squeeze {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {O : Set V} {p : V} (hO : O ∈ 𝓝 p) :
    ∃ σ : V → V, IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ σ ∧ Function.Injective σ ∧
      (∀ q, σ q ∈ O) ∧ ∀ᶠ q in 𝓝 p, σ q = q := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
  have h1 : Tendsto (fun w => p + e.symm w) (𝓝 0) (𝓝 p) := by
    have h2 : Continuous fun w => p + e.symm w := by fun_prop
    simpa using h2.tendsto 0
  obtain ⟨b, hb, hbO⟩ := Metric.mem_nhds_iff.1 (h1 hO)
  obtain ⟨ψ, τ, hψ, hτ, hψb, hτψ, hψτ, hψc, -⟩ := Manifold.exists_radialSqueeze
    (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) (half_pos hb).le (half_lt_self hb)
  let Φ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V V ∞ :=
  { toFun := fun q => p + e.symm (ψ (e (q - p)))
    invFun := fun q => p + e.symm (τ (e (q - p)))
    source := univ
    target := {q | ‖e (q - p)‖ < b}
    map_source' := fun q _ => by simpa using hψb _
    map_target' := fun q _ => trivial
    left_inv' := fun q _ => by simp [hτψ]
    right_inv' := fun q hq => by
      rw [add_sub_cancel_left, e.apply_symm_apply, hψτ _ hq, e.symm_apply_apply, add_sub_cancel]
    open_source := isOpen_univ
    open_target := isOpen_lt (by fun_prop) continuous_const
    contMDiffOn_toFun := (contDiff_const.add (e.symm.contDiff.comp (hψ.comp
      (e.contDiff.comp (contDiff_id.sub contDiff_const))))).contMDiff.contMDiffOn
    contMDiffOn_invFun := (contDiffOn_const.add (e.symm.contDiff.comp_contDiffOn (hτ.comp
      (e.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn fun q hq =>
        mem_ball_zero_iff.2 hq))).contMDiffOn }
  refine ⟨Φ, fun q => ⟨Φ, trivial, fun _ _ => rfl⟩, fun q q' h => Φ.injOn trivial trivial h,
    fun q => hbO (by simpa using hψb _), ?_⟩
  have h2 : Continuous fun q => ‖e (q - p)‖ := by fun_prop
  have h3 : ‖e (p - p)‖ < b / 2 := by simpa using hb
  filter_upwards [h2.continuousAt.eventually (eventually_lt_nhds h3)] with q hq
  change p + e.symm (ψ (e (q - p))) = q
  rw [hψc _ hq.le]
  simp

variable {S O X : Set SpaceTime} {p : SpaceTime}

/-- A bifold along a local model of a set gives one along the set. -/
private theorem exists_isCone_of_atlas {A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime X}
    (hA : ∀ q ∈ X, A.IsConicalAt q) {e : SpaceTime ≃ₜ SpaceTime} (he0 : e 0 = 0)
    (he : TetrahedralCone.atlas.IsIsoAt A e 0) (h : HasLocalModel S p X) (hO : O ∈ 𝓝 p) :
    ∃ (S' C : Set SpaceTime) (B : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S')
      (ψ : OpenPartialHomeomorph SpaceTime SpaceTime), IsClosed C ∧ C ∈ 𝓝 p ∧ C ⊆ O ∧
        (∀ q ∈ C, ∀ᶠ r in 𝓝 q, r ∈ S' ↔ r ∈ S) ∧ (∀ q ∈ S', B.IsConicalAt q) ∧ ψ 0 = p ∧
          IsCone B ψ ∧ (IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ e 0 →
            IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ ψ 0) := by
  obtain ⟨κ, h0, ⟨Φ, hp, e'⟩, hs⟩ := exists_isLocalDiffeomorphAt_of_hasLocalModel h
  obtain ⟨σ, hσ, hi, hσΦ, hσp⟩ := exists_squeeze (Φ.open_source.mem_nhds hp)
  have h1 : IsLocalDiffeomorph 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ (Φ ∘ σ) := fun q =>
    (hσ q).comp (g := Φ) _ _ ⟨Φ, hσΦ q, fun _ _ => rfl⟩
  have hi' : Function.Injective (Φ ∘ σ) := fun q q' hq => hi (Φ.injOn (hσΦ q) (hσΦ q') hq)
  obtain ⟨B, hB⟩ := exists_restrict A h1 hi'
  have h2 : ∀ᶠ q in 𝓝 p, q ∈ Φ ∘ σ ⁻¹' X ↔ q ∈ S := by
    filter_upwards [hσp, hs, Φ.open_source.mem_nhds hp] with q h3 h4 h5
    rw [mem_preimage, Function.comp_apply, h3, h4, e' h5]
  have h3 : (Φ ∘ σ) p = 0 := by
    rw [Function.comp_apply, hσp.self_of_nhds, ← h0, e' hp]
  obtain ⟨C, hC, hCc, hCO⟩ := exists_mem_nhds_isClosed_subset (inter_mem hO h2.eventually_nhds)
  let θ : OpenPartialHomeomorph SpaceTime SpaceTime :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap h1.contMDiff.continuous hi'
      h1.isOpenMap).toOpenPartialHomeomorph (Φ ∘ σ)
  have h4 : θ.symm 0 = p := by
    rw [← h3]
    exact θ.left_inv trivial
  have h5 : (0 : SpaceTime) ∈ θ.target := h3 ▸ θ.map_source trivial
  have h6 : e.transOpenPartialHomeomorph θ.symm 0 = p := (congrArg θ.symm he0).trans h4
  refine ⟨_, C, B, e.transOpenPartialHomeomorph θ.symm, hCc, hC, fun q hq => (hCO hq).1,
    fun q hq => (hCO hq).2, fun q hq => (hB q).2 (hA _ hq), h6, ⟨?_, ?_⟩, fun he => ?_⟩
  · exact (he0.symm ▸ h5 : e 0 ∈ θ.target)
  · refine he.trans (g := θ.symm) ?_
    rw [he0, ← h3]
    exact (hB p).1.symm (.of_forall fun q => θ.left_inv trivial)
  · refine he.comp (g := θ.symm) _ _ ?_
    rw [he0, ← h3]
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (h1 p).localInverse_isLocalDiffeomorphAt ?_
    filter_upwards [(h1 p).localInverse_eventuallyEq_right] with q hq
    exact (θ.left_inv trivial).symm.trans (congrArg θ.symm hq)

/-- **Bifolds at tetrahedral points** of a set. -/
theorem exists_isCone (h : HasTetrahedralModel S p) (hO : O ∈ 𝓝 p) :
    ∃ (S' C : Set SpaceTime) (B : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S')
      (ψ : OpenPartialHomeomorph SpaceTime SpaceTime), IsClosed C ∧ C ∈ 𝓝 p ∧ C ⊆ O ∧
        (∀ q ∈ C, ∀ᶠ r in 𝓝 q, r ∈ S' ↔ r ∈ S) ∧ (∀ q ∈ S', B.IsConicalAt q) ∧ ψ 0 = p ∧
          IsCone B ψ ∧ (HasLocalModel S p tetrahedralCone →
            IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ ψ 0) := by
  have hid := (Diffeomorph.refl 𝓘(ℝ, SpaceTime) SpaceTime ∞).isLocalDiffeomorph 0
  by_cases hr : HasLocalModel S p tetrahedralCone
  · obtain ⟨S', C, B, ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_isCone_of_atlas
      (fun q => TetrahedralCone.isConicalAt_atlas) (e := .refl _) rfl (.refl _ 0) hr hO
    exact ⟨S', C, B, ψ, h1, h2, h3, h4, h5, h6, h7, fun _ => h8 hid⟩
  · obtain ⟨v, mid, hv, hm⟩ := h
    obtain ⟨q, hq⟩ := WebFoams.exists_isConeChart hv
    obtain ⟨A, e, hA, he0, he⟩ := hq.exists_bifoldAtlas hv
    obtain ⟨S', C, B, ψ, h1, h2, h3, h4, h5, h6, h7, -⟩ := exists_isCone_of_atlas hA he0 he hm hO
    exact ⟨S', C, B, ψ, h1, h2, h3, h4, h5, h6, h7, fun h => (hr h).elim⟩

end FoamBifolds
