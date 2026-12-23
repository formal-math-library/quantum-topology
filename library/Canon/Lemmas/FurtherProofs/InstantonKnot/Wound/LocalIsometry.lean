/-
Maps of manifolds with bundles which are isometries near a point.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry

/-!
# Local isometries with isomorphisms of bundles

A covering of Riemannian manifolds is an isometry near each point.  Bundles are compared along it by
isomorphisms of the fibres.  Connections are not compared.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsIsometricAt F' F f U x`: near `x` the map `f` is an
  isometry, and the isomorphisms `U` are smooth.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIsometricAt.comp`: composites.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIsometricAt.of_comp`: maps out of a quotient.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isEquivalence`: bijective maps.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' ∞ M''] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' M' n}
  {T'' : MetricFrame I'' M'' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace MetricBundle

/-- Near the point `x` the map `f` is an isometry, and the isomorphisms `U` of the fibres are
smooth. -/
def IsIsometricAt (F' : MetricBundle T' V) (F : MetricBundle T V) (f : M' → M)
    (U : M' → V ≃ₗᵢ[ℝ] V) (x : M') : Prop :=
  ∃ i : OpenPartialHomeomorph M' M, x ∈ i.source ∧ EqOn f i i.source ∧ T'.IsIsometry T i ∧
    F'.IsCovered F i U

theorem IsIdentification.isIsometricAt {F' : MetricBundle T' V} {F : MetricBundle T V}
    {j : OpenPartialHomeomorph M' M} (h : F'.IsIdentification F j) {x : M'} (hx : x ∈ j.source) :
    F'.IsIsometricAt F j (fun _ => .refl ℝ V) x :=
  ⟨j, hx, fun _ _ => rfl, h.toIsIdentification.isIsometry, h.isCovered⟩

namespace IsIsometricAt

variable {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V} {f f' : M' → M}
  {g : M'' → M'} {U U' : M' → V ≃ₗᵢ[ℝ] V} {R Q : M'' → V ≃ₗᵢ[ℝ] V} {x : M'} {z : M''}

theorem congr (h : F'.IsIsometricAt F f U x) (hf : f' =ᶠ[𝓝 x] f) (hU : U' =ᶠ[𝓝 x] U) :
    F'.IsIsometricAt F f' U' x := by
  obtain ⟨i, hx, hi, h1, h2⟩ := h
  obtain ⟨s, hs, hso, hxs⟩ := mem_nhds_iff.1 (hf.and hU)
  refine ⟨i.restrOpen s hso, ⟨hx, hxs⟩, fun y hy => (hs hy.2).1.trans (hi hy.1),
    h1.restrOpen hso, ?_⟩
  have h3 : F'.IsCovered F (i.restrOpen s hso) U := fun k l y hy => h2 k l y hy.1
  exact h3.congr fun y hy => (hs hy.2).2

theorem comp (h' : F'.IsIsometricAt F f U (g z)) (h : F''.IsIsometricAt F' g R z) :
    F''.IsIsometricAt F (f ∘ g) (fun z => (R z).trans (U (g z))) z := by
  obtain ⟨i, hz, hi, h1, h2⟩ := h
  obtain ⟨j, hx, hj, h3, h4⟩ := h'
  refine ⟨i.trans j, ⟨hz, show i z ∈ j.source from hi hz ▸ hx⟩, fun y hy => ?_, h1.trans h3,
    (h2.trans h4 h1.contMDiffOn).congr fun y hy => ?_⟩
  · exact (congrArg f (hi hy.1)).trans (hj hy.2)
  · rw [hi hy.1]

/-- A map is an isometry if its composite with another isometry is one. -/
theorem of_comp [FiniteDimensional ℝ V] (h : F''.IsIsometricAt F' g R z)
    (h' : F''.IsIsometricAt F (f ∘ g) Q z) (hQ : ∀ᶠ y in 𝓝 z, Q y = (R y).trans (U (g y))) :
    F'.IsIsometricAt F f U (g z) := by
  obtain ⟨i, hz, hi, h1, h2⟩ := h
  obtain ⟨j, hz', hj, h3, h4⟩ := h'
  obtain ⟨s, hs, hso, hzs⟩ := mem_nhds_iff.1 hQ
  have hgz : g z = i z := hi hz
  have h5 := (h1.restrOpen hso).symm
  have h6 : F''.IsCovered F' (i.restrOpen s hso) R := fun k l y hy => h2 k l y hy.1
  refine ⟨(i.restrOpen s hso).symm.trans j, ⟨?_, ?_⟩, fun y hy => ?_, h5.trans h3,
    ((h6.symm h5.contMDiffOn).trans h4 h5.contMDiffOn).congr fun y hy => ?_⟩
  · rw [hgz]
    exact (i.restrOpen s hso).map_source ⟨hz, hzs⟩
  · show i.symm (g z) ∈ j.source
    rwa [hgz, i.left_inv hz]
  · have h7 : i.symm y ∈ i.source := i.map_target hy.1.1
    refine Eq.trans ?_ (hj hy.2)
    exact congrArg f ((hi h7).trans (i.right_inv hy.1.1)).symm
  · have h7 : i.symm y ∈ i.source := i.map_target hy.1.1
    have h8 : Q (i.symm y) = (R (i.symm y)).trans (U y) := by
      rw [hs hy.1.2, hi h7, i.right_inv hy.1.1]
    show U y = (R (i.symm y)).symm.trans (Q (i.symm y))
    rw [h8]
    ext p
    simp

theorem isLocalDiffeomorphAt (h : F'.IsIsometricAt F f U x) : IsLocalDiffeomorphAt I' I ∞ f x := by
  obtain ⟨i, hx, hi, h1, -⟩ := h
  exact ⟨{ toPartialEquiv := i.toPartialEquiv
           open_source := i.open_source
           open_target := i.open_target
           contMDiffOn_toFun := h1.contMDiffOn
           contMDiffOn_invFun := h1.contMDiffOn_symm }, hx, hi⟩

end IsIsometricAt

end MetricBundle

/-- **Bijective local isometries** with isomorphisms of the bundles over closed manifolds. -/
theorem QuaternionBundle.exists_isEquivalence [CompactSpace M'] [Nonempty M']
    {F' : QuaternionBundle T'} {F : QuaternionBundle T} {f : M' → M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hf : Bijective f) (h : ∀ x, F'.IsIsometricAt F.toMetricBundle f U x)
    (hU : ∀ x p q, U x (p * q) = U x p * U x q) :
    ∃ j : OpenPartialHomeomorph M' M, ⇑j = f ∧ T'.IsIsometry T j ∧
      F'.IsEquivalence F j U univ := by
  obtain ⟨j, hs, ht, hj, hj1, hj2⟩ := exists_openPartialHomeomorph_of_injOn isOpen_univ
    hf.injective.injOn fun x _ => (h x).isLocalDiffeomorphAt
  have h1 : T'.IsIsometry T j := by
    refine ⟨hj1, hj2, fun x _ => ?_⟩
    obtain ⟨i, hx, hi, h2, -⟩ := h x
    obtain ⟨R, hR, h3⟩ := h2.exists_turn x hx
    refine ⟨R, hR, fun l => ?_⟩
    have h4 : f =ᶠ[𝓝 x] i := Filter.mem_of_superset (i.open_source.mem_nhds hx) hi
    rw [hj, h4.mfderiv_eq, h4.eq_of_nhds]
    exact h3 l
  have h2 : (j.restr univᶜ).source = ∅ := by simp
  have h3 : F'.IsCovered F.toMetricBundle j U := .of_forall fun x _ => by
    obtain ⟨i, hx, hi, -, h4⟩ := h x
    exact ⟨U, .rfl, i, hx, Filter.mem_of_superset (i.open_source.mem_nhds hx) fun y hy =>
      (hi hy).symm.trans (congrFun hj.symm y), h4⟩
  refine ⟨j, hj, h1, ⟨⟨hs, ht ▸ image_univ_of_surjective hf.surjective, h1.isPositive, h3,
    isCompact_univ, ⟨⟨?_, ?_, fun _ x hx => ?_⟩, fun hx => ?_, fun _ _ hx => ?_⟩,
      fun hx => (hx (mem_univ _)).elim⟩, hU⟩⟩
  · rw [h2]
    exact contMDiffOn_empty
  · rw [← (j.restr univᶜ).image_source_eq_target, h2, image_empty]
    exact contMDiffOn_empty
  all_goals exact (h2 ▸ hx : _ ∈ (∅ : Set M')).elim

end FurtherProofs.InstantonKnot
