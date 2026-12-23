/-
The disjoint union of morphisms of marked surfaces respects composition.
-/
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealSpan
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite

/-!
# The disjoint union of morphisms of marked surfaces respects composition

The integer of a composite of two morphisms of marked surfaces is the sum of the two integers,
corrected by Wall's triple index of three Lagrangian subgroups.  For disjoint unions of morphisms
these subgroups are direct sums, and the index of direct sums is the sum of the two indices.  So the
category of marked surfaces, integers included, has the disjoint union as an operation.

## Main result

* `FurtherNotions.MarkedUnion.comp_sum_comp`: the disjoint union of two composites is the composite of
  the disjoint unions.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.MarkedUnion

variable {S₁ S₂ S₃ T₁ T₂ T₃ : MarkedSurface}

/-- Inverse images of direct sums of subspaces under pull-back along two maps side by side. -/
theorem comap_sumLagrangian {M M' N N' : ClosedOrientedManifold 2} (f : C(M.carrier, N.carrier))
    (g : C(M'.carrier, N'.carrier)) (A : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (A' : Submodule ℝ (singularCohomologyB ℝ M'.carrier ℝ 1)) :
    (sumLagrangian A A').comap (singularCohomologyB.map ℝ ℝ 1
        (⟨Sum.map f g, f.continuous.sumMap g.continuous⟩ :
          C((M.sum M').carrier, (N.sum N').carrier))) =
      sumLagrangian (A.comap (singularCohomologyB.map ℝ ℝ 1 f))
        (A'.comap (singularCohomologyB.map ℝ ℝ 1 g)) := by
  simp only [sumLagrangian, Submodule.comap_inf, ← Submodule.comap_comp,
    ← singularCohomologyB.map_comp]
  rfl

/-- Images of direct sums of subspaces under pull-back along two maps side by side. -/
theorem map_sumLagrangian {M M' N N' : ClosedOrientedManifold 2} (f : C(M.carrier, N.carrier))
    (g : C(M'.carrier, N'.carrier)) (A : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1))
    (A' : Submodule ℝ (singularCohomologyB ℝ N'.carrier ℝ 1)) :
    (sumLagrangian A A').map (singularCohomologyB.map ℝ ℝ 1
        (⟨Sum.map f g, f.continuous.sumMap g.continuous⟩ :
          C((M.sum M').carrier, (N.sum N').carrier))) =
      sumLagrangian (A.map (singularCohomologyB.map ℝ ℝ 1 f))
        (A'.map (singularCohomologyB.map ℝ ℝ 1 g)) := by
  have hl : ∀ x, singularCohomologyB.map ℝ ℝ 1
      (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum M').carrier))
      (singularCohomologyB.map ℝ ℝ 1 (⟨Sum.map f g, f.continuous.sumMap g.continuous⟩ :
        C((M.sum M').carrier, (N.sum N').carrier)) x) =
      singularCohomologyB.map ℝ ℝ 1 f (singularCohomologyB.map ℝ ℝ 1
        (⟨Sum.inl, continuous_inl⟩ : C(N.carrier, (N.sum N').carrier)) x) := fun x => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      ← singularCohomologyB.map_comp]
    rfl
  have hr : ∀ x, singularCohomologyB.map ℝ ℝ 1
      (⟨Sum.inr, continuous_inr⟩ : C(M'.carrier, (M.sum M').carrier))
      (singularCohomologyB.map ℝ ℝ 1 (⟨Sum.map f g, f.continuous.sumMap g.continuous⟩ :
        C((M.sum M').carrier, (N.sum N').carrier)) x) =
      singularCohomologyB.map ℝ ℝ 1 g (singularCohomologyB.map ℝ ℝ 1
        (⟨Sum.inr, continuous_inr⟩ : C(N'.carrier, (N.sum N').carrier)) x) := fun x => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      ← singularCohomologyB.map_comp]
    rfl
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨_, hx.1, (hl x).symm⟩, ⟨_, hx.2, (hr x).symm⟩⟩
  · rintro y ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩
    obtain ⟨x, hxa, hxb⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
      (X := N.carrier) (Y := N'.carrier) ℝ ℝ 1 a b
    exact ⟨x, ⟨Submodule.mem_comap.2 (Set.mem_of_eq_of_mem hxa ha),
      Submodule.mem_comap.2 (Set.mem_of_eq_of_mem hxb hb)⟩, sub_eq_zero.1
      (singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero
        (X := M.carrier) (Y := M'.carrier) ℝ ℝ 1 _
        ((map_sub _ _ _).trans (sub_eq_zero.2 ((hl x).trans ((congrArg _ hxa).trans ea))))
        ((map_sub _ _ _).trans (sub_eq_zero.2 ((hr x).trans ((congrArg _ hxb).trans eb)))))⟩

/-- **The disjoint union of morphisms of marked surfaces respects composition**: the correction
terms of the two composites add up to the correction term of the disjoint unions. -/
theorem comp_sum_comp (g₁ : Morphism S₂ S₃) (f₁ : Morphism S₁ S₂) (g₂ : Morphism T₂ T₃)
    (f₂ : Morphism T₁ T₂) :
    (g₁.comp f₁).sum (g₂.comp f₂) = (g₁.sum g₂).comp (f₁.sum f₂) := by
  obtain ⟨c₁, s₁⟩ := f₁
  obtain ⟨c₂, s₂⟩ := f₂
  obtain ⟨d₁, t₁⟩ := g₁
  obtain ⟨d₂, t₂⟩ := g₂
  induction c₁ using Quot.ind with | mk φ₁ => ?_
  induction c₂ using Quot.ind with | mk φ₂ => ?_
  induction d₁ using Quot.ind with | mk ψ₁ => ?_
  induction d₂ using Quot.ind with | mk ψ₂ => ?_
  refine Morphism.ext (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun x => ?_))) ?_
  · rcases x with x | x <;> rfl
  obtain ⟨β, hβ, -⟩ := isLagrangianB_span_intClassMap S₂
  obtain ⟨β', hβ', -⟩ := isLagrangianB_span_intClassMap T₂
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S₂.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) S₂.surface.carrier
  have : FiniteDimensional ℝ (singularCohomologyB ℝ T₂.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) T₂.surface.carrier
  refine (congrArg₂ (· + ·) (comp_weight_eq_add_maslovIndexB φ₁ ψ₁ s₁ t₁ hβ)
    (comp_weight_eq_add_maslovIndexB φ₂ ψ₂ s₂ t₂ hβ')).trans ?_
  refine Eq.trans ?_ (comp_weight_eq_add_maslovIndexB (φ₁.sum φ₂) (ψ₁.sum ψ₂) (s₁ + s₂) (t₁ + t₂)
    (hβ.sum hβ')).symm
  rw [span_intClassMap_union, span_intClassMap_union, span_intClassMap_union]
  refine Eq.trans ?_ (congrArg₂ (fun A C => t₁ + t₂ + (s₁ + s₂) +
    (singularCohomologyB.sumForm β β').maslovIndexB A _ C)
    (comap_sumLagrangian ⟨φ₁.1, φ₁.1.continuous⟩ ⟨φ₂.1, φ₂.1.continuous⟩ _ _).symm
    (map_sumLagrangian ⟨ψ₁.1, ψ₁.1.continuous⟩ ⟨ψ₂.1, ψ₂.1.continuous⟩ _ _).symm)
  rw [maslovIndex_sumForm_sumLagrangian]
  ring

end FurtherNotions.MarkedUnion
