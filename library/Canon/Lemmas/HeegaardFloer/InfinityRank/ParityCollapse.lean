/-
Towers in exact triangles with two even maps and one odd map.
-/
import Canon.Lemmas.NegativeDefiniteFilling.TriangleRank

/-!
# Parity collapse in the surgery triangle

Split each vertex of an exact triangle `A → B → C → A`, whose first two maps are even and whose
third is odd, by parity: this gives a hexagon.  If `A` and `C` have no odd towers then neither has
`B`, and the even towers of `B` are as many as those of `A` and `C` together.  For surgery slopes
this carries “the towers are `|H₁|` even ones” from two manifolds to the one between them.

## Main results

* `FloerAnalysis.ParityCollapse.finiteDimensional_odd`: no odd tower in the middle.
* `FloerAnalysis.ParityCollapse.index_even`: the even towers add.
* `FloerAnalysis.ParityCollapse.finiteDimensional_odd_first`: the descending step, after which
  `index_even` gives the towers of the first vertex by subtraction.
-/

open Function Module

noncomputable section

namespace FloerAnalysis.ParityCollapse

open IndexAdditivity TriangleRank

variable {K : Type*} [Field K] {A₀ A₁ B₀ B₁ C₀ C₁ : Type*}
  [AddCommGroup A₀] [Module K A₀] [AddCommGroup A₁] [Module K A₁]
  [AddCommGroup B₀] [Module K B₀] [AddCommGroup B₁] [Module K B₁]
  [AddCommGroup C₀] [Module K C₀] [AddCommGroup C₁] [Module K C₁]

/-- The middle of the triangle has no odd tower when the outer two have none. -/
theorem finiteDimensional_odd [FiniteDimensional K A₁] [FiniteDimensional K C₁]
    {f : A₁ →ₗ[K] B₁} {g : B₁ →ₗ[K] C₁} (hfg : Exact f g) : FiniteDimensional K B₁ := by
  have hker : (LinearMap.ker g).FG := by
    rw [hfg.linearMap_ker_eq]
    exact (Submodule.fg_iff_finiteDimensional _).2 inferInstance
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g ?_ (by simpa using hker)⟩
  rw [Submodule.map_top]
  exact (Submodule.fg_iff_finiteDimensional _).2 inferInstance

/-- On the range of an intertwining map into or out of a finite-dimensional space there is no
tower. -/
theorem index_rangeEnd_eq_zero {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y]
    [Module K Y] {u : Module.End K X} {v : Module.End K Y} (f : X →ₗ[K] Y)
    (hf : f ∘ₗ u = v ∘ₗ f) (h : FiniteDimensional K X ∨ FiniteDimensional K Y) :
    (rangeEnd f hf).index = 0 := by
  rcases h with h | h <;> exact index_eq_zero _

/-- **The even towers add**: in the hexagon of a triangle with two even maps and an odd one, with
outer odd parts finite dimensional, the index of the middle even part is the sum of the outer
two. -/
theorem index_even [FiniteDimensional K A₁] [FiniteDimensional K C₁] {a₀ : Module.End K A₀}
    {a₁ : Module.End K A₁} {b₀ : Module.End K B₀} {c₀ : Module.End K C₀} {c₁ : Module.End K C₁}
    (ha : HasFiniteIndex a₀) (hb : HasFiniteIndex b₀) (hc : HasFiniteIndex c₀)
    {f₀ : A₀ →ₗ[K] B₀} {g₀ : B₀ →ₗ[K] C₀} {h₀ : C₀ →ₗ[K] A₁} {h₁ : C₁ →ₗ[K] A₀}
    (hf : f₀ ∘ₗ a₀ = b₀ ∘ₗ f₀) (hg : g₀ ∘ₗ b₀ = c₀ ∘ₗ g₀) (hh₀ : h₀ ∘ₗ c₀ = a₁ ∘ₗ h₀)
    (hh₁ : h₁ ∘ₗ c₁ = a₀ ∘ₗ h₁) (hhf : Exact h₁ f₀) (hfg : Exact f₀ g₀) (hgh : Exact g₀ h₀) :
    b₀.index = a₀.index + c₀.index := by
  have hA₁ : HasFiniteIndex a₁ := ⟨inferInstance, inferInstance⟩
  have hC₁ : HasFiniteIndex c₁ := ⟨inferInstance, inferInstance⟩
  have e₁ := index_vertex ha hb hc f₀ g₀ hf hg hfg
  have e₂ := index_vertex hC₁ ha hb h₁ f₀ hh₁ hf hhf
  have e₃ := index_vertex hb hc hA₁ g₀ h₀ hg hh₀ hgh
  have z₁ := index_rangeEnd_eq_zero h₁ hh₁ (Or.inl inferInstance)
  have z₀ := index_rangeEnd_eq_zero h₀ hh₀ (Or.inr inferInstance)
  omega

/-- **The descending step**: when the middle and the last vertex have no odd tower and the second
map reaches all towers of the last one, the first vertex has no odd tower. -/
theorem finiteDimensional_odd_first [FiniteDimensional K B₁] {g₀ : B₀ →ₗ[K] C₀}
    {h₀ : C₀ →ₗ[K] A₁} {f₁ : A₁ →ₗ[K] B₁} (hgh : Exact g₀ h₀) (hhf : Exact h₀ f₁)
    [FiniteDimensional K (C₀ ⧸ LinearMap.range g₀)] : FiniteDimensional K A₁ := by
  have hr : FiniteDimensional K (LinearMap.range h₀) := by
    refine Module.Finite.of_surjective
      ((LinearMap.range g₀).liftQ h₀.rangeRestrict fun x hx => ?_) fun y => ?_
    · obtain ⟨b, rfl⟩ := hx
      exact Subtype.ext (hgh.apply_apply_eq_zero b)
    · obtain ⟨⟨_, c, rfl⟩, rfl⟩ : ∃ z, z = y := ⟨y, rfl⟩
      exact ⟨Submodule.Quotient.mk c, rfl⟩
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker f₁ ?_ ?_⟩
  · exact (Submodule.fg_iff_finiteDimensional _).2 inferInstance
  · rw [top_inf_eq, hhf.linearMap_ker_eq]
    exact (Submodule.fg_iff_finiteDimensional _).2 hr

end FloerAnalysis.ParityCollapse

end
