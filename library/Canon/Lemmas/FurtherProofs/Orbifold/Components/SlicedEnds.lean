/-
Sliced families over four-orbifolds with ends in parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SlicedFamily

/-!
# Sliced families and ends in parts

The slices at the ends of a four-orbifold are disjoint unions of connected parts, which are also the
slices of more ends.  A family is sliced for these ends if it is sliced for the components of the
slices.

## Main result

* `FurtherProofs.Orbifold.Family.IsSlicedAfter.of_components`
-/

open scoped Manifold
open Set Manifold

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ κ' : Type*} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {f : κ' → κ}
  {j : ∀ e, OpenPartialHomeomorph (N' e).Slice (N (f e)).Slice}
  (hj : ∀ e, (N (f e)).bundle.toMetricBundle.IsClopenPart (N' e).bundle.toMetricBundle (j e))
  [∀ e, ConnectedSpace (N' e).Slice] {ε : κ → ℝ} {ε' : κ' → ℝ} (hε : ∀ e, ε' e = ε (f e))
  {W : F.Ends N ε} {W' : F.Ends N' ε'}
  (hW : ∀ e p, (W'.endAt e).map p = (W.endAt (f e)).map (p.1, j e p.2))

omit [J.Boundaryless] in
include hj in
/-- A connected part is one of the components. -/
private theorem exists_component (e : κ') : ∃ k : ConnectedComponents (N (f e)).Slice,
    ∀ x : (N (f e)).Slice, (x : ConnectedComponents (N (f e)).Slice) = k ↔ ∃ y, j e y = x := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (N' e).Slice)
  have hs (y) : y ∈ (j e).source := (hj e).source_eq ▸ mem_univ y
  refine ⟨j e z, fun x => ⟨fun h => ?_, ?_⟩⟩
  · have h1 : x ∈ (j e).target := (isPreconnected_connectedComponent.subset_isClopen
      ⟨(hj e).isClosed_target, (j e).open_target⟩
      ⟨j e z, mem_connectedComponent, (j e).map_source (hs z)⟩)
      (ConnectedComponents.coe_eq_coe'.1 h)
    exact ⟨_, (j e).right_inv h1⟩
  · rintro ⟨y, rfl⟩
    have h1 : Continuous (j e) := continuousOn_univ.1 ((hj e).source_eq ▸ (j e).continuousOn)
    exact ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range h1).subset_connectedComponent (mem_range_self z) (mem_range_self y))

include hj hε hW

/-- The products for the components are those for the parts. -/
private theorem isProductSystem_of_components [I.Boundaryless] {G : T.Stretch} {R R' : ℝ}
    {η : Type*} {Ω : Set M} {t : η → M → ℝ} {P : η → Set M} {J' : η → Set ℝ}
    (h : W.components.IsProductSystem G R R' Ω t P J') (hR : 0 ≤ R) :
    W'.IsProductSystem G R R' Ω t P J' := by
  have ht {x : M} (hx : 0 < W'.time x) : W.time x = W'.time x := by
    obtain ⟨e, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq hx
    have hp' : 0 < ε (f e) * p.1 := hε e ▸ ((W'.endAt e).mem_source_map p).1 hp
    exact ((congrArg W.time (hW e p)).trans (W.isEndSystem.apply_map (f e) (p.1, j e p.2)
      (((W.endAt (f e)).mem_source_map _).2 hp'))).trans
        ((congrArg (· * p.1) (hε e)).symm.trans (W'.isEndSystem.apply_map e p hp).symm)
  refine ⟨h.toIsProductSystem, fun hx => h.eq_one ?_, fun hx hx' => h.mem ?_ ?_, fun e => ?_⟩
  · exact hx.trans_eq (ht (hR.trans_lt hx)).symm
  · exact hx.trans_eq (ht (hR.trans_lt hx)).symm
  · exact (ht (hR.trans_lt hx)).trans_lt hx'
  obtain ⟨k, hk⟩ := exists_component hj e
  obtain ⟨i, c, h1, h2⟩ := h.exists_eq ⟨f e, k⟩
  set V := W.components.endAt ⟨f e, k⟩
  have h3 {x : M} (hx : x ∈ (W'.endAt e).map.target) :
      x ∈ V.map.target ∧ (V.map.symm x).1 = ((W'.endAt e).map.symm x).1 := by
    obtain ⟨⟨s, y⟩, hp, rfl⟩ := (W'.endAt e).map.image_source_eq_target.superset hx
    have hp' : 0 < ε (f e) * s := hε e ▸ ((W'.endAt e).mem_source_map _).1 hp
    have h4 : (s, (⟨j e y, (hk _).2 ⟨y, rfl⟩⟩ : ((N (f e)).component k).Slice)) ∈ V.map.source :=
      (V.mem_source_map _).2 hp'
    have h5 := (W.components_map ⟨f e, k⟩ (s, ⟨j e y, (hk _).2 ⟨y, rfl⟩⟩)).trans (hW e (s, y)).symm
    rw [← h5]
    exact ⟨V.map.map_source h4, (congrArg Prod.fst (V.map.left_inv h4)).trans
      (congrArg Prod.fst ((congrArg _ h5).trans ((W'.endAt e).map.left_inv hp))).symm⟩
  have h4 {x : M} (hx : x ∈ V.map.target) : x ∈ (W'.endAt e).map.target := by
    obtain ⟨⟨s, y, hy⟩, hp, rfl⟩ := V.map.image_source_eq_target.superset hx
    obtain ⟨z, rfl⟩ := (hk y).1 hy
    have hp' : 0 < ε' e * s := hε e ▸ (V.mem_source_map _).1 hp
    exact (hW e (s, z)) ▸ (W'.endAt e).map.map_source (((W'.endAt e).mem_source_map (s, z)).2 hp')
  refine ⟨i, c, ?_, fun x hx => ?_⟩
  · rw [h1]
    ext x
    have h5 (hx : x ∈ (W'.endAt e).map.target) : W.components.time x = W'.time x :=
      ht (W'.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨e, hx⟩))
    exact ⟨fun hx => ⟨h4 hx.1, hx.2.trans_eq (h5 (h4 hx.1))⟩,
      fun hx => ⟨(h3 hx.1).1, hx.2.trans_eq (h5 hx.1).symm⟩⟩
  · rw [h2 x hx, (h3 (h4 (h1 ▸ hx).1)).2]

/-- **Sliced families** for the components of the slices are sliced for all connected parts. -/
theorem Family.IsSlicedAfter.of_components [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} {R R' : ℝ} (hP : P.IsSlicedAfter W.components R R') (hR : 0 ≤ R) :
    P.IsSlicedAfter W' R R' := fun l => by
  obtain ⟨η, Ω, t, N₀, J₀, h1, h2⟩ := hP l
  exact ⟨η, Ω, t, N₀, J₀, isProductSystem_of_components hj hε hW h1 hR, h2⟩

end FurtherProofs.Orbifold
