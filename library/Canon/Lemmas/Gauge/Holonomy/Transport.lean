/-
The parallel transport of a flat `SU(2)`-connection as a path transport.
-/
import Canon.Lemmas.Gauge.Holonomy.Primitive
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.FiniteGauge.HolonomyCount

/-!
# The parallel transport of a flat connection

The transport of a flat `SU(2)`-connection `A` is the path transport `τ` for which every
primitive `h` of `A` on an open set is a potential there: a path from `a` to `b` inside the set
has the transport `(h a)⁻¹ h b`.  Its holonomy `PathTransport.holonomyHom τ x₀` sends the class
of a loop to the inverse of the transport, the parallel transport of `ds = -A s` along it.

## Main definitions and results

* `Gauge.IsTransport A τ`: the path transport `τ` is the transport of `A`.
* `Gauge.exists_isTransport`: on a compact manifold a flat connection has a transport.
* `Gauge.IsTransport.unique`: it is unique.
* `Gauge.IsTransport.gauge`: gauge transforms.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A A' : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ τ' : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}

/-- The path transport `τ` is the transport of the connection `A`: every primitive of `A` on an
open set is a potential of `τ` there. -/
def IsTransport (A : Connection I M (specialUnitaryGroup (Fin 2) ℂ))
    (τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)) : Prop :=
  ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃h : M → specialUnitaryGroup (Fin 2) ℂ⦄,
    IsPrimitiveOn A U h → τ.IsPotentialOn U h

/-- Two primitives on an open set have the same increments along every path inside the set. -/
theorem IsPrimitiveOn.inv_mul_eq_of_path {U : Set M} {h h' : M → specialUnitaryGroup (Fin 2) ℂ}
    (hU : IsOpen U) (hh : IsPrimitiveOn A U h) (hh' : IsPrimitiveOn A U h') {a b : M}
    (γ : Path a b) (hγ : ∀ t, γ t ∈ U) : (h' a)⁻¹ * h' b = (h a)⁻¹ * h b := by
  have hc : IsLocallyConstant fun t => h' (γ t) * (h (γ t))⁻¹ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      γ.continuous.continuousAt.eventually (hh.eventually_mul_inv_eq hU hh' (hγ t))
  have h1 := hc.apply_eq_of_preconnectedSpace 1 0
  simp only [γ.source, γ.target] at h1
  rw [mul_inv_eq_iff_eq_mul] at h1
  rw [h1]
  group

/-- A path transport is the transport of `A` as soon as near every point some primitive of `A` is
a potential of it. -/
theorem IsTransport.of_forall_exists
    (hτ : ∀ x : M, ∃ (U : Set M) (h : M → specialUnitaryGroup (Fin 2) ℂ),
      IsOpen U ∧ x ∈ U ∧ IsPrimitiveOn A U h ∧ τ.IsPotentialOn U h) : IsTransport A τ := by
  intro V hV f hf
  choose U h hUo hxU hh hp using hτ
  have hcov : V = ⋃ x, V ∩ U x := by
    rw [← inter_iUnion, eq_comm, inter_eq_left]
    exact fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  rw [hcov]
  refine PathTransport.IsPotentialOn.iUnion (fun x => hV.inter (hUo x)) fun x a b γ hγ => ?_
  rw [hp x γ fun t => (hγ t).2]
  exact (hf.mono inter_subset_left).inv_mul_eq_of_path (hV.inter (hUo x))
    ((hh x).mono inter_subset_right) γ hγ

section Existence

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- A flat connection has at most one transport. -/
theorem IsTransport.unique (hA : A.IsFlat) (hτ : IsTransport A τ) (hτ' : IsTransport A τ') :
    τ = τ' := by
  refine PathTransport.ext' fun γ => PathTransport.eq_of_forall_nhds τ τ' (fun x => ?_) γ
  obtain ⟨U, h, hU, -, hxU, hh⟩ := exists_isPrimitiveOn A hA x
  exact ⟨U, hU.mem_nhds hxU, fun a b δ hδ => (hτ hU hh δ hδ).trans (hτ' hU hh δ hδ).symm⟩

/-- **The transport of a flat connection.**  A flat connection on a compact manifold without
boundary has a transport. -/
theorem exists_isTransport [CompactSpace M] (A : Connection I M (specialUnitaryGroup (Fin 2) ℂ))
    (hA : A.IsFlat) :
    ∃ τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ), IsTransport A τ := by
  choose U h hUo hUp hxU hh using exists_isPrimitiveOn A hA
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  obtain ⟨Ψ, hΨ, hΨi⟩ := VanKampen.exists_isCocycleOn_iUnion (fun i : t => hUo i)
    (fun i : t => h i) fun i j x hx => (((hh i).mono inter_subset_left).eventually_mul_inv_eq
      ((hUo i).inter (hUo j)) ((hh j).mono inter_subset_right) hx)
  have hall : ∀ x, x ∈ ⋃ i : t, U i := fun x => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  let ι : C(M, (⋃ i : t, U i : Set M)) := ⟨fun x => ⟨x, hall x⟩, continuous_id.subtype_mk _⟩
  let τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ) :=
    { toFun := fun γ => Ψ _ _ γ
      map_trans := fun γ γ' => hΨ.1 γ γ' (fun t => hall _) fun t => hall _
      map_homotopic := fun {x y γ γ'} hγ => hΨ.2 γ γ' (fun t => hall _) (fun t => hall _)
        (Path.Homotopic.of_forall_eq (p' := γ.map ι.continuous) (q' := γ'.map ι.continuous)
          (fun t => rfl) (fun t => rfl) (hγ.map ι)) }
  refine ⟨τ, IsTransport.of_forall_exists fun x => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hall x)
  exact ⟨U i, h i, hUo i, hi, hh i, fun a b γ hγ => hΨi i γ hγ⟩

/-- If the gauge transformation `g` carries `A` to `A'`, the transport of `A'` is the gauge
transform by `g` of the transport of `A`. -/
theorem IsTransport.gauge (hA : A.IsFlat) (hτ : IsTransport A τ)
    (g : GaugeTransformation I M (specialUnitaryGroup (Fin 2) ℂ)) (hg : g.Carries A A') :
    IsTransport A' (τ.gauge fun x => ⟨g x, g.mem' x⟩) := by
  refine IsTransport.of_forall_exists fun x => ?_
  obtain ⟨U, h, hU, -, hxU, hh⟩ := exists_isPrimitiveOn A hA x
  refine ⟨U, fun y => h y * ⟨g y, g.mem' y⟩, hU, hxU, hh.mul_gauge g hg, fun a b γ hγ => ?_⟩
  rw [PathTransport.gauge_toFun, hτ hU hh γ hγ]
  group

end Existence

end

end Gauge
