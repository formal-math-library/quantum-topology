import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.TopManifold.Orientation

/-!
# Cohomology of a compact manifold and of its interior

The inclusion of the interior of a compact manifold with boundary is injective on cohomology, as the
manifold can be pushed into its interior along a collar.
-/

open AlgebraicTopology

universe u v w

namespace TopManifold

variable {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- A cocycle of a compact manifold whose restriction to the interior is a coboundary is itself a
coboundary. -/
theorem mem_singularCoboundaries_of_interior {W : Type u} [TopologicalSpace W] [CompactSpace W]
    {n : ℕ} [NeZero n] (hW : IsTopologicalManifold n W) {k : ℕ} {y : singularCochain W A k}
    (hy : y ∈ singularCocyclesB R W A k)
    (h : singularCochainMap R A k
      ⟨((↑) : ↥(manifoldInterior n W) → W), continuous_subtype_val⟩ y ∈
        singularCoboundariesB R ↥(manifoldInterior n W) A k) :
    y ∈ singularCoboundariesB R W A k := by
  obtain ⟨G, hG₀, hG₁, -⟩ := exists_push_off_boundary hW
  let i : C(↥(manifoldInterior n W), W) := ⟨(↑), continuous_subtype_val⟩
  let r : C(W, ↥(manifoldInterior n W)) :=
    ⟨fun x => ⟨G (x, 1), fun {_} => hG₁ x⟩, by fun_prop⟩
  let H : (ContinuousMap.id W).Homotopy (i.comp r) :=
    { toFun := fun p => G (p.2, p.1)
      continuous_toFun := by fun_prop
      map_zero_left := hG₀
      map_one_left := fun _ => rfl }
  have hi (c : singularCohomologyB R W A k) (hc : singularCohomologyB.map R A k i c = 0) :
      c = 0 := by
    have e := congrArg (fun f => f c) (singularCohomologyB.map_eq_of_homotopy R A k H)
    rwa [singularCohomologyB.map_id, singularCohomologyB.map_comp, LinearMap.comp_apply, hc,
      map_zero] at e
  exact singularCohomologyB.mk_eq_zero_iff.1 (hi (Submodule.Quotient.mk ⟨y, hy⟩)
    ((singularCohomologyB.mk_eq_zero_iff (φ := singularCocycleMap R A k i ⟨y, hy⟩)).2 h))

end TopManifold
