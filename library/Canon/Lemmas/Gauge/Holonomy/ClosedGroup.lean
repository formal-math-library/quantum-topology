/-
The holonomy representation of a flat connection of a closed group of matrices.
-/
import Canon.Lemmas.Covering.TransportPatch
import Canon.Lemmas.FurtherTheory.BoundaryValues.Transport
import Canon.Lemmas.Gauge.Holonomy.GaugeConjugation
import Canon.Lemmas.Gauge.MilnorTorsion.Transport

/-!
# The holonomy representation of a flat connection

A flat connection on the trivial bundle of a closed group of matrices has exactly one holonomy
representation at every point, on every manifold without boundary, compact or not: the holonomy
along a smooth loop depends on the homotopy class of the loop alone, and every class has smooth
loops.

## Main results

* `PathTransport.exists_forall_isPotentialOn_of_isOpen`: functions on the sets of an open cover,
  with locally constant quotients on the overlaps, are the potentials of a path transport.
* `Gauge.Connection.IsFlat.exists_isUnitPrimitiveOn`: a flat connection has local primitives.
* `Gauge.Connection.IsFlat.existsUnique_hasHolonomy`: it has one holonomy representation.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

set_option maxSynthPendingDepth 3

noncomputable section

universe u v

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- Functions on the sets of an open cover with locally constant quotients on the overlaps are the
potentials of a path transport: a path or a homotopy meets finitely many sets only. -/
theorem exists_forall_isPotentialOn_of_isOpen {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (u : ι → X → G)
    (hc : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, u j y * (u i y)⁻¹ = u j x * (u i x)⁻¹) :
    ∃ τ : PathTransport X G, ∀ i, τ.IsPotentialOn (U i) (u i) := by
  classical
  choose Ψ hΨ hΨi using fun S : Finset ι => VanKampen.exists_isCocycleOn_iUnion
    (fun i : S => hU i) (fun i : S => u i) fun i j x hx => hc i j x hx
  -- the cocycles of two finite families agree on the paths inside both unions
  have hsub : ∀ {S T : Finset ι}, S ⊆ T → ∀ {a b : X} (p : Path a b),
      (∀ t, p t ∈ ⋃ i : S, U i) → Ψ T _ _ p = Ψ S _ _ p := by
    intro S T hST a b p hp
    have hle : (⋃ i : S, U i) ⊆ ⋃ i : T, U i := iUnion_subset fun i =>
      subset_iUnion (fun j : T => U j) ⟨i, hST i.2⟩
    exact VanKampen.IsCocycleOn.eq_of_forall_mem (fun i : S => hU i) ((hΨ T).mono hle) (hΨ S)
      subset_rfl (fun i a b q _ hq => by rw [hΨi T ⟨i, hST i.2⟩ q hq, hΨi S i q hq]) p hp
  have hcomp : ∀ {K : Set X}, IsCompact K → ∃ S : Finset ι, K ⊆ ⋃ i : S, U i := by
    intro K hK
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU fun x _ => mem_iUnion.2 (hcov x)
    exact ⟨t, fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩⟩
  have hpath : ∀ {a b : X} (p : Path a b), ∃ S : Finset ι, ∀ t, p t ∈ ⋃ i : S, U i := by
    intro a b p
    obtain ⟨S, hS⟩ := hcomp (isCompact_range p.continuous)
    exact ⟨S, fun t => hS (mem_range_self t)⟩
  choose F hF using @hpath
  have hval : ∀ {a b : X} (p : Path a b) (S : Finset ι), (∀ t, p t ∈ ⋃ i : S, U i) →
      Ψ (F p) _ _ p = Ψ S _ _ p := fun p S hp => by
    rw [← hsub (Finset.subset_union_left (s₂ := S)) p (hF p),
      hsub Finset.subset_union_right p hp]
  refine ⟨{ toFun := fun p => Ψ (F p) _ _ p
            map_trans := fun {x y z} p q => ?_
            map_homotopic := fun {x y p q} h => ?_ }, fun i a b p hp => ?_⟩
  · have h1 : ∀ t, p t ∈ ⋃ i : (F p ∪ F q : Finset ι), U i := fun t => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hF p t)
      exact mem_iUnion.2 ⟨⟨i, Finset.mem_union_left _ i.2⟩, hi⟩
    have h2 : ∀ t, q t ∈ ⋃ i : (F p ∪ F q : Finset ι), U i := fun t => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hF q t)
      exact mem_iUnion.2 ⟨⟨i, Finset.mem_union_right _ i.2⟩, hi⟩
    have h3 : ∀ t, p.trans q t ∈ ⋃ i : (F p ∪ F q : Finset ι), U i := fun t => by
      have ht : p.trans q t ∈ range p ∪ range q := p.trans_range q ▸ mem_range_self t
      rcases (mem_union _ _ _).1 ht with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact hs ▸ h1 s
      · exact hs ▸ h2 s
    rw [hval _ _ h1, hval _ _ h2, hval _ _ h3]
    exact (hΨ _).1 p q h1 h2
  · obtain ⟨H⟩ := h
    obtain ⟨S, hS⟩ := hcomp (isCompact_range H.continuous)
    have hH : ∀ x, H x ∈ ⋃ i : S, U i := fun x => hS (mem_range_self x)
    have hp : ∀ t, p t ∈ ⋃ i : S, U i := fun t => H.apply_zero t ▸ hH (0, t)
    have hq : ∀ t, q t ∈ ⋃ i : S, U i := fun t => H.apply_one t ▸ hH (1, t)
    rw [hval p S hp, hval q S hq]
    exact (hΨ S).2 p q hp hq ⟨{ toFun := fun x => ⟨H x, hH x⟩
                                continuous_toFun := H.continuous.subtype_mk _
                                map_zero_left := fun t => Subtype.ext (H.apply_zero t)
                                map_one_left := fun t => Subtype.ext (H.apply_one t)
                                prop' := fun t x hx => Subtype.ext (H.prop' t x hx) }⟩
  · exact (hval p {i} fun t => mem_iUnion.2 ⟨⟨i, Finset.mem_singleton_self i⟩, hp t⟩).trans
      (hΨi {i} ⟨i, Finset.mem_singleton_self i⟩ p hp)

end PathTransport

namespace Gauge.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {𝔸 : Type v} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {A : Connection I M G}

/-- A flat connection has a primitive near every point. -/
theorem IsFlat.exists_isUnitPrimitiveOn (hA : A.IsFlat) (x₀ : M) :
    ∃ (U : Set M) (h : M → 𝔸ˣ), IsOpen U ∧ x₀ ∈ U ∧ IsUnitPrimitiveOn A U h := by
  classical
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  obtain ⟨a, hs, hz⟩ := exists_chartForm A hA x₀
  set φ := extChartAt I x₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1
    (Manifold.isOpen_extChartAt_target_of_boundaryless (I := I) x₀) _ (mem_extChartAt_target x₀)
  obtain ⟨g, hg, hg1, hgd⟩ := FlatPrimitive.exists_primitive (half_lt_self hR) (hs.mono hball)
    fun z h => (hz z (hball h)).2.2
  set c := φ x₀
  set W : Set E := ball c (R / 2) ∩ g ⁻¹' {y | IsUnit y}
  have hW : IsOpen W := isOpen_ball.inter (Units.isOpen.preimage hg.continuous)
  set U := φ.source ∩ φ ⁻¹' W
  have hUo : IsOpen U := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) hW
  have hcW : c ∈ W := ⟨mem_ball_self (half_pos hR), by
    show IsUnit (g c)
    rw [show g c = 1 from hg1]
    exact isUnit_one⟩
  refine ⟨U, fun x => if hx : x ∈ U then hx.2.2.unit else 1, hUo,
    ⟨mem_extChartAt_source x₀, hcW⟩, ?_⟩
  have hev : ∀ x ∈ U, (fun y => ((if hx : y ∈ U then hx.2.2.unit else 1 : 𝔸ˣ) : 𝔸)) =ᶠ[𝓝 x]
      fun y => g (φ y) := by
    intro x hx
    filter_upwards [hUo.mem_nhds hx] with y hy
    rw [dif_pos hy]
    rfl
  refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
  · have hxc : x ∈ (chartAt H x₀).source := by rw [← extChartAt_source (I := I)]; exact hx.1
    exact (hg.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (I := I) hxc)).congr_of_eventuallyEq (hev x hx)
  · have hxc : x ∈ (chartAt H x₀).source := by rw [← extChartAt_source (I := I)]; exact hx.1
    have hm : HasMFDerivAt I 𝓘(ℝ, E) φ x (mfderiv I 𝓘(ℝ, E) φ x) :=
      (mdifferentiableAt_extChartAt hxc).hasMFDerivAt
    have hmd := ((hgd (φ x) hx.2.1).hasMFDerivAt.comp x hm).mfderiv
    have hval : a (φ x) (tangentCoordChange I x x₀ x v) = A x ![v] := by
      rw [(hz _ (φ.map_source hx.1)).1, Manifold.formInChart_apply, φ.left_inv hx.1]
      congr 1
      funext k
      fin_cases k
      show tangentCoordChange I x₀ x x (tangentCoordChange I x x₀ x v) = v
      exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx.1⟩,
        mem_extChartAt_source x⟩).trans (tangentCoordChange_self (mem_extChartAt_source x))
    rw [(hev x hx).mfderiv_eq, dif_pos hx]
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L v) hmd).trans ?_
    rw [← hval, Manifold.mfderiv_extChartAt_eq_tangentCoordChange hxc]
    rfl

/-- A flat connection has a transport along paths. -/
theorem IsFlat.exists_isUnitTransport (hA : A.IsFlat) :
    ∃ τ : PathTransport M 𝔸ˣ, IsUnitTransport A τ := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  choose U h hUo hxU hh using hA.exists_isUnitPrimitiveOn
  obtain ⟨τ, hτ⟩ := PathTransport.exists_forall_isPotentialOn_of_isOpen U hUo
    (fun x => ⟨x, hxU x⟩) h fun i j x hx =>
      ((hh i).mono inter_subset_left).eventually_mul_inv_eq ((hUo i).inter (hUo j))
        ((hh j).mono inter_subset_right) hx
  exact ⟨τ, IsUnitTransport.of_forall_exists fun x => ⟨U x, h x, hUo x, hxU x, hh x, hτ x⟩⟩

/-- **The holonomy representation of a flat connection.**  Let `G` be a closed group of matrices,
or of elements of a finite-dimensional algebra.  A flat connection on the trivial `G`-bundle over a
manifold without boundary has exactly one holonomy representation at every point. -/
theorem IsFlat.existsUnique_hasHolonomy (hG : IsClosed (G : Set 𝔸)) (hA : A.IsFlat) (x₀ : M) :
    ∃! ρ : FundamentalGroup M x₀ →* G, A.HasHolonomy x₀ ρ := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  obtain ⟨τ, hτ⟩ := hA.exists_isUnitTransport
  have hmem : ∀ p : FundamentalGroup M x₀, ((τ.holonomyHom x₀ p : 𝔸ˣ) : 𝔸) ∈ G := by
    intro p
    obtain ⟨δ, hδ, hp⟩ := Manifold.exists_contMDiffOn_loop_homotopic (I := I) p⁻¹
    obtain ⟨-, k, hk0, hk, -, hk1⟩ := hτ.hasHolonomyAlong hA.exists_isUnitPrimitiveOn δ hδ
    rw [← inv_inv p, ← hp, map_inv, PathTransport.holonomyHom_mk, inv_inv, hk1]
    exact FurtherTheory.BoundaryValues.mem_of_hasDerivWithinAt_mul hG
      (FurtherTheory.BoundaryValues.continuousOn_apply_velocity A.smooth' hδ)
      (fun t _ => A.mem_lieAlgebra' _ _) hk0 hk
  let ρ : FundamentalGroup M x₀ →* G :=
    ((Units.coeHom 𝔸).comp (τ.holonomyHom x₀)).codRestrict G hmem
  have hρ : A.HasHolonomy x₀ ρ := hτ.hasHolonomy hA.exists_isUnitPrimitiveOn fun _ => rfl
  exact ⟨ρ, hρ, fun ρ' hρ' => hρ'.eq_of_hasHolonomy hρ⟩

end Gauge.Connection
