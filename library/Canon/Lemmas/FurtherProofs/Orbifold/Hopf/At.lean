/-
Bundles of two complex functions near a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic

/-!
# Bundles of two complex functions near a point

The fibres of a bundle over an orbifold are identified with the quaternions on different parts by
different formulas.  It is the bundle of two functions if this holds near each point.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfAt F ψ U x`: near `x` the bundle `F` is that of
  the functions `ψ`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfAt.of_isCoveredAt`: isomorphisms near a point.
* `FurtherProofs.Orbifold.QuaternionBundle.isHopfAt_onPart_iff`: open parts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T} {ψ : X → ℂ × ℂ}
  {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : X}

/-- Near the point `x` the bundle `F` is that of the functions `ψ` in terms of the maps `U`, which
identify its fibres with the quaternions. -/
def IsHopfAt (F : QuaternionBundle T) (ψ : X → ℂ × ℂ) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (x : X) : Prop :=
  ∃ W r, ∃ V : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], lift x ∈ W ∧ IsRoot I ψ W r ∧
    (∀ p, ∀ y ∈ W, F.cover.IsSmoothAt (fun z => V z p) y) ∧
      ∀ y ∈ W, y ∈ insert (lift x) regular →
        V y = (signTurn (rootSign (r y).1) (rootSign (r y).2)).trans (U (proj y))

theorem IsHopfBy.isHopfAt (h : F.IsHopfBy ψ U) (x : X) : F.IsHopfAt ψ U x := h.exists_frame x

/-- **Isomorphisms near a point** carry the bundle of two functions to that of the composites. -/
theorem IsHopfAt.of_isCoveredAt {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n}
    {F' : QuaternionBundle T'} {f : X' → X} {R : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : X'}
    (h : F.IsHopfAt ψ U (f x)) (hF : F'.IsCoveredAt F.toMetricBundle f R x) {ψ' : X' → ℂ × ℂ}
    (hψ : ∀ᶠ y in 𝓝 x, ψ' y = ψ (f y)) {U' : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ᶠ y in 𝓝 x, U' y = (U (f y)).trans (R y).symm) : F'.IsHopfAt ψ' U' x := by
  obtain ⟨j, hx, h1, -, h2⟩ := hF
  obtain ⟨e, S, he⟩ := h2 x hx
  obtain ⟨W, r, V, hW, hr, hV, hVU⟩ := h
  obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 (h1.and (hψ.and hU))
  have h3 : IsOpen (e.source ∩ e ⁻¹' W ∩ proj ⁻¹' N) :=
    (e.isOpen_inter_preimage hr.isOpen).inter (hNo.preimage continuous_proj)
  rw [← h1.eq_of_nhds] at hW hVU
  refine ⟨e.source ∩ e ⁻¹' W ∩ proj ⁻¹' N, r ∘ e, fun z => (V (e z)).trans (S z).symm,
    ⟨⟨he.lift_mem_source, by rwa [mem_preimage, he.apply_lift]⟩, by rwa [mem_preimage, proj_lift]⟩,
    ⟨h3, hr.contMDiffOn.comp (he.contMDiffOn.mono fun z hz => hz.1.1) fun z hz => hz.1.2,
      fun {z} hz => (hr.sq_eq hz.1.2).trans ?_⟩, fun p y hy => ?_, fun y hy hy' => ?_⟩
  · rw [he.proj_apply hz.1.1, (hN hz.2).1, (hN hz.2).2.1]
  · refine ((he.isCovered.symm he.contMDiffOn_symm).isSmoothAt (f := fun z => V z p) (y := y)
      he.contMDiffOn hy.1.1 (hV p (e y) hy.1.2)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hy.1.1] with z hz
    exact congrArg (fun u => (S u).symm (V (e z) p)) (e.left_inv hz).symm
  · have h4 : e y ∈ insert (lift (j x)) regular :=
      hy'.imp (fun h5 : y = lift x => by rw [h5, he.apply_lift]) (he.mem_regular_iff hy.1.1).2
    refine LinearIsometryEquiv.ext fun p => ?_
    show (S y).symm (V (e y) p) = _
    rw [hVU (e y) hy.1.2 h4, he.apply_eq hy.1.1 hy', he.proj_apply hy.1.1, (hN hy.2).1,
      (hN hy.2).2.2]
    rfl

/-- Near a point of an open part the bundle is that of two functions if it is so on this part. -/
theorem isHopfAt_onPart_iff [I.Boundaryless] {O : TopologicalSpace.Opens X} {x : O} :
    (F.onPart O).IsHopfAt (fun y => ψ y) (fun y => U y) x ↔ F.IsHopfAt ψ U x := by
  let i := O.openPartialHomeomorphSubtypeCoe ⟨x⟩
  have h := F.isIdentification_onPart (j := i) fun _ _ => rfl
  have hi : (F.onPart O).AgreesAlong F.toMetricBundle i :=
    ⟨h.toIsIdentification.isPositive, h.isCovered⟩
  have hx : i.symm x = x := i.left_inv (mem_univ x)
  constructor
  · intro h1
    have h2 : ∀ᶠ y in 𝓝 (x : X), (i.symm y : X) = y :=
      (i.open_target.eventually_mem (i.map_source (mem_univ x))).mono fun y => i.right_inv
    refine IsHopfAt.of_isCoveredAt (f := i.symm) (hx.symm ▸ h1)
      (hi.symm.agreesAt (i.map_source (mem_univ x))).isCoveredAt ?_ ?_
    · exact h2.mono fun y hy => (congrArg ψ hy).symm
    · exact h2.mono fun y hy => (congrArg U hy).symm
  · exact fun h1 => h1.of_isCoveredAt (hi.agreesAt (mem_univ x)).isCoveredAt
      (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)

end FurtherProofs.Orbifold.QuaternionBundle
