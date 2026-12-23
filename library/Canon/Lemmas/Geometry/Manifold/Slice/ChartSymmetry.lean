/-
The group of the orbifold chart of a section, inside the acting group.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.OrbifoldChart

/-!
# The symmetries of the chart of a section

The group of the orbifold chart of a section embeds in the acting group, and an element of the
acting group carries one point of the section to another just when it comes from an element of the
group of the chart that does so in the parameters.

## Main results

* `AdditionalLemmas.exists_chart_hom`: the embedding.
-/

open scoped Manifold ContDiff

namespace AdditionalLemmas

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] {n : ℕ} {K : Subgroup G} {S : Set M} {Q : Type*} [TopologicalSpace Q]
  {q : S → Q}

/-- The group of the chart of a section embeds in the acting group `K`; an element of `K` carries
one point of the section to another just when it comes from an element of the group that carries
the parameter of the one to that of the other. -/
theorem exists_chart_hom (hq : IsOrbitMap J K S q)
    (c : OrbifoldSection I J (EuclideanSpace ℝ (Fin n)) K S) :
    ∃ ρ : (c.chart hq).Γ →* K, Function.Injective ρ ∧
      ∀ (w w' : (c.chart hq).cover) (g : K), g • c.param w = c.param w' ↔
        ∃ γ, ρ γ = g ∧ γ • w = w' := by
  refine ⟨(Subgroup.inclusion c.group_le).comp c.groupEquiv.toMonoidHom,
    (Subgroup.inclusion_injective c.group_le).comp c.groupEquiv.injective,
    fun w w' g => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨k, hk, hw⟩ := c.eq_of_smul w w.2 w' w'.2 g g.2 h
    refine ⟨c.groupEquiv.symm k, Subtype.ext ?_, Subtype.ext ?_⟩
    · show ((c.groupEquiv (c.groupEquiv.symm k) : c.group) : G) = g
      rw [MulEquiv.apply_symm_apply, hk]
    · show c.rep (c.groupEquiv (c.groupEquiv.symm k)) w = w'
      rwa [MulEquiv.apply_symm_apply]
  · rintro ⟨γ, rfl, rfl⟩
    exact (c.rep_mem (c.groupEquiv γ) w w.2).2

end AdditionalLemmas
