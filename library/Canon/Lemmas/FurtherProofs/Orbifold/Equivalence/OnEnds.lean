/-
Isomorphisms of bundles over orbifolds with ends which are the identity on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.OpenPart
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Orientation

/-!
# Equivalences of orbifolds with ends

An isomorphism of bundles over a homeomorphism of connected orbifolds with cylindrical ends is an
equivalence if it carries the ends to each other and is the identity there.  It is enough to know
this at the regular points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isCovered`: isomorphisms of open parts.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isEquivalence`: equivalences.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I₁ M₁] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {T₁ : MetricFrame I₁ M₁ 4} {F₁ : QuaternionBundle T₁} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} (W₁ : F₁.Ends N ε) (W : F.Ends N ε)
  {j : OpenPartialHomeomorph M₁ M} (hs : j.source = univ) (ht : j.target = univ)
  {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : F₁.toMetricBundle.IsCovered F.toMetricBundle j U)
  (hm : ∀ x p q, U x (p * q) = U x p * U x q)
  (hj : ∀ k t y, 0 < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y))
  (hr : ∀ k t y, 0 < ε k * t → lift ((W₁.endAt k).map (t, y)) ∈ (regular : Set (Cover I₁ M₁)) →
    U ((W₁.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ])

private theorem isOpen_ends : IsOpen {x | 0 < W₁.time x} :=
  isOpen_lt continuous_const W₁.isEndSystem.contMDiff.continuous

include hj in
/-- The ends are identified. -/
private theorem isIdentification_ends :
    F₁.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen _ (isOpen_ends W₁)) := by
  refine .of_forall_exists fun x hx => ?_
  obtain ⟨k, p, hp, rfl⟩ := W₁.isEndSystem.exists_map_eq hx.2
  refine ⟨(W₁.endAt k).map.symm.trans (W.endAt k).map,
    (W₁.endAt k).isIdentification.symm.trans (W.endAt k).isIdentification, ?_, ?_⟩
  · refine ⟨(W₁.endAt k).map.map_source hp, ?_⟩
    show (W₁.endAt k).map.symm ((W₁.endAt k).map p) ∈ (W.endAt k).map.source
    rw [(W₁.endAt k).map.left_inv hp]
    exact ((W.endAt k).mem_source_map p).2 (((W₁.endAt k).mem_source_map p).1 hp)
  · filter_upwards [(W₁.endAt k).map.open_target.mem_nhds ((W₁.endAt k).map.map_source hp)]
      with y hy
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (W₁.endAt k).map.source, (W₁.endAt k).map q = y :=
      ⟨_, (W₁.endAt k).map.map_target hy, (W₁.endAt k).map.right_inv hy⟩
    exact (hj k q.1 q.2 (((W₁.endAt k).mem_source_map q).1 hq)).trans
      (congrArg (W.endAt k).map ((W₁.endAt k).map.left_inv hq).symm)

include hU hm hj hr

/-- **Isomorphisms which are the identity at the regular points of the ends** preserve the
orientation, and they may be taken to be the identity on the ends. -/
theorem exists_isCovered [I₁.Boundaryless] (hjc : IsPreconnected j.source) (hW : ∃ x, 0 < W₁.time x)
    (hjs : ∀ x, 0 < W₁.time x → x ∈ j.source) :
    T₁.IsPositive T j ∧ ∃ V, F₁.toMetricBundle.IsCovered F.toMetricBundle j V ∧
      (∀ x p q, V x (p * q) = V x p * V x q) ∧ ∀ x, 0 < W₁.time x → V x = .refl ℝ ℍ[ℝ] := by
  have h1 := isIdentification_ends W₁ W hj
  refine ⟨MetricFrame.isPositive_of_isPreconnected (fun x hx => ?_) hjc (isOpen_ends W₁)
    (hW.imp fun x hx => ⟨hjs x hx, hx⟩) h1.toIsIdentification.isPositive,
    exists_isCovered_of_regular hU hm (isOpen_ends W₁) h1 fun x hx hr' => ?_⟩
  · obtain ⟨e, V, he⟩ := hU x hx
    exact he.toIsLift.isLocalDiffeomorphAt
  · obtain ⟨k, p, hp, rfl⟩ := W₁.isEndSystem.exists_map_eq hx
    exact hr k p.1 p.2 (((W₁.endAt k).mem_source_map p).1 hp) hr'

include hs ht in
/-- **Isomorphisms which are the identity on the ends** are equivalences. -/
theorem exists_isEquivalence [I₁.Boundaryless] [PreconnectedSpace M₁] (hW : ∃ x, 0 < W₁.time x) :
    ∃ V, F₁.IsEquivalence F j V {x | W₁.time x ≤ 0} := by
  obtain ⟨h1, V, h2, h3, h4⟩ := exists_isCovered W₁ W hU hm hj hr (hs ▸ isPreconnected_univ) hW
    fun x _ => hs ▸ mem_univ x
  refine ⟨V, hs, ht, h1, h2, h3, W₁.isEndSystem.isCompact_le 0,
    (isIdentification_ends W₁ W hj).of_eqOnSource ⟨?_, fun _ _ => rfl⟩,
    fun {x} hx => h4 x (not_le.1 hx)⟩
  rw [OpenPartialHomeomorph.restr_source, show {x | W₁.time x ≤ 0}ᶜ = {x | 0 < W₁.time x} by
    ext; simp, (isOpen_ends W₁).interior_eq]
  rfl

end FurtherProofs.Orbifold.QuaternionBundle.Ends
