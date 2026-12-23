/-
Flat connections of products with the circle which come from a two-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatProductMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Ring

/-!
# Flat connections which come from a two-orbifold

Let slices be the product of a closed two-orbifold `S` and the circle, with a flat bundle which
comes from `S`.  Then they have a flat connection which comes from `S`.

## Main definition

* `FurtherProofs.Orbifold.Join.ComesFrom G F s n a`: the connection `a` comes from `G`.

## Main result

* `FurtherProofs.Orbifold.Join.IsRing.exists_isFlat`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

open OrbifoldSpace SliceType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [OrbifoldSpace J S] {T : MetricFrame J S 2}

/-- The connection `a` on the bundle `F` comes from the flat bundle `G` over `S`, by the map `s` to
`S` and the isomorphisms `n` of the fibres.  All maps from the cylinder to the product of the plane
and `S` which are given by `s` and `n` carry the connection of `G` to it. -/
def ComesFrom {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {Y : Type*}
    [TopologicalSpace Y] [OrbifoldSpace I Y] {T' : MetricFrame I Y 3} (G : QuaternionBundle T)
    (F : QuaternionBundle T') (s : Y → S) (n : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (a : Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop :=
  ∀ ⦃e : OpenPartialHomeomorph (ℝ × Y) (ℝ × ℝ × S)⦄ ⦃U B b⦄,
    F.cylinder.IsBundleMap G.cylinder.cylinder e U B b → ∀ p ∈ e.source,
      (∀ᶠ q in 𝓝 p, (e q).2.2 = s q.2 ∧
        (lift q ∈ (regular : Set (Cover (𝓘(ℝ, ℝ).prod I) (ℝ × Y))) → U q = n q.2)) →
      b p = liftForm (a p.2)

variable [J.Boundaryless] {𝒮 : Type*} [SliceType 𝒮] {η : Type} {K : η → 𝒮} {G : QuaternionBundle T}
  {k : ∀ j, (datum (K j)).Slice → S × Circle} {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The flat connection which comes from `S`.** -/
theorem IsRing.exists_isFlat (h : IsRing K G k n) (hG : ∀ i j x, G.curvature 0 i j x = 0) (j : η) :
    ∃ a, (datum (K j)).bundle.IsFlat a ∧
      ComesFrom G (datum (K j)).bundle (fun y => (k j y).1) (n j) a := by
  rcases isEmpty_or_nonempty (datum (K j)).Slice with h1 | h1
  · exact ⟨0, ⟨QuaternionBundle.isConnection_zero, fun _ _ x => isEmptyElim x⟩,
      fun _ _ _ _ _ p => isEmptyElim p.2⟩
  obtain ⟨r, hr, hr', hrT, hrF⟩ := MetricBundle.exists_isCovered_of_isCoveredAt (S := univ)
    isOpen_univ (f := ring (k j)) (U := fun p => n j p.2)
    (fun p _ q _ h2 => eq_of_heq (Sigma.mk.inj_iff.1 (h.injective_ring (a₁ := ⟨j, p⟩)
      (a₂ := ⟨j, q⟩) h2)).2) fun p _ => h.isCoveredAt_ring j p
  obtain ⟨B₀, b₀, hb₀, -⟩ := QuaternionBundle.exists_isBundleMap hrT (fun p => h.map_mul j p.2) hrF
  refine ⟨fun y => WithLp.toLp 2 fun i => b₀ (0, y) i.succ, hb₀.isFlat_slice
    (QuaternionBundle.curvature_cylinder_eq_zero (QuaternionBundle.curvature_cylinder_eq_zero hG))
    fun x => hr ▸ mem_univ _, fun e U B b hb p hp hj => ?_⟩
  obtain ⟨θ, -, i, hi, hi', hiT, hiF⟩ := h.isCoveredAt j p.2
  obtain ⟨B', b', hb', -⟩ := QuaternionBundle.exists_isBundleMap hiT (h.map_mul j) hiF
  have h2 := hb'.cylinder
  have h3 (t : ℝ) : ∀ᶠ q : ℝ × (datum (K j)).Slice in 𝓝 (t, p.2), (k j q.2).1 = (i q.2).2 :=
    (continuous_snd.tendsto (t, p.2)).eventually (hi'.mono fun y hy => (congrArg Prod.snd hy).symm)
  have h4 : b p = InstantonKnot.headForm 3 ℍ[ℝ] (b' p.2) := by
    refine hb.shift_eq_of_flat hG h2 hp ⟨mem_univ _, hi⟩ ?_
    filter_upwards [hj, h3 p.1] with q hq hq' using ⟨hq.1.trans hq', hq.2⟩
  have h5 : b₀ (0, p.2) = InstantonKnot.headForm 3 ℍ[ℝ] (b' p.2) := by
    refine hb₀.shift_eq_of_flat hG h2 (hr ▸ mem_univ _) ⟨mem_univ _, hi⟩ ?_
    filter_upwards [h3 0] with q hq
    exact ⟨(congrArg (fun q => q.2.2) (hr' q)).trans hq, fun _ => rfl⟩
  rw [h4]
  exact PiLp.ext (Fin.cases rfl fun l =>
    (congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => a l.succ) h5).symm)

end FurtherProofs.Orbifold.Join
