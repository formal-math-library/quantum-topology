/-
The iterated homology of two endomorphisms splits along two complementary projections.
-/
import Canon.Lemmas.Homology.Iterated
import Mathlib.LinearAlgebra.Prod

/-!
# Iterated homology and two complementary projections

Let `D` and `E` be endomorphisms of a module and let `π₀`, `π₁` be complementary projections
such that `D` exchanges their images and `E` preserves them.  If the pieces `P₀` and `P` are
stable under the projections, the iterated homology `iterHomology D E P₀ P` is the product of
the iterated homologies of the parts of the pieces in the two images
(`nonempty_iterHomology_linearEquiv_prod`): a cycle `z` goes to the pair `(π₀ z, π₁ z)`.

The quotient of a module that is the direct sum of two modules by a submodule that is the sum
of its two parts is the product of the two quotients
(`Submodule.nonempty_quotient_linearEquiv_prod`).
-/

universe u v

variable {K : Type u} [Ring K] {V : Type v} [AddCommGroup V] [Module K V]

/-- The quotient of a direct sum by the sum of two submodules of the summands: if the maps
`f₀`, `f₁` and `g₀`, `g₁` present `M` as the direct sum of `M₀` and `M₁` and carry the
submodules `S` of `M` and `S₀`, `S₁` of the summands into one another, then `M ⧸ S` is the
product of `M₀ ⧸ S₀` and `M₁ ⧸ S₁`. -/
theorem Submodule.nonempty_quotient_linearEquiv_prod {M M₀ M₁ : Type*} [AddCommGroup M]
    [Module K M] [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁]
    (S : Submodule K M) (S₀ : Submodule K M₀) (S₁ : Submodule K M₁)
    (f₀ : M →ₗ[K] M₀) (f₁ : M →ₗ[K] M₁) (g₀ : M₀ →ₗ[K] M) (g₁ : M₁ →ₗ[K] M)
    (hf₀ : ∀ x ∈ S, f₀ x ∈ S₀) (hf₁ : ∀ x ∈ S, f₁ x ∈ S₁)
    (hg₀ : ∀ x ∈ S₀, g₀ x ∈ S) (hg₁ : ∀ x ∈ S₁, g₁ x ∈ S)
    (hgf : ∀ x, g₀ (f₀ x) + g₁ (f₁ x) = x) (h₀₀ : ∀ x, f₀ (g₀ x) = x)
    (h₁₁ : ∀ x, f₁ (g₁ x) = x) (h₀₁ : ∀ x, f₀ (g₁ x) = 0) (h₁₀ : ∀ x, f₁ (g₀ x) = 0) :
    Nonempty ((M ⧸ S) ≃ₗ[K] (M₀ ⧸ S₀) × (M₁ ⧸ S₁)) := by
  refine ⟨LinearEquiv.ofLinearMap
    (S.liftQ ((S₀.mkQ ∘ₗ f₀).prod (S₁.mkQ ∘ₗ f₁)) ?_)
    ((S₀.mapQ S g₀ hg₀).coprod (S₁.mapQ S g₁ hg₁)) ?_ ?_⟩
  · intro x hx
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero]
    exact ⟨(Submodule.Quotient.mk_eq_zero _).2 (hf₀ x hx),
      (Submodule.Quotient.mk_eq_zero _).2 (hf₁ x hx)⟩
  · refine LinearMap.ext fun x => ?_
    obtain ⟨a, b⟩ := x
    induction a using Submodule.Quotient.induction_on with | _ a => ?_
    induction b using Submodule.Quotient.induction_on with | _ b => ?_
    rw [LinearMap.comp_apply, LinearMap.coprod_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
      ← Submodule.Quotient.mk_add, Submodule.liftQ_apply, LinearMap.prod_apply,
      Function.prod_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_add f₀, map_add f₁,
      h₀₀, h₀₁, h₁₀, h₁₁, add_zero, zero_add]
    rfl
  · refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with | _ x => ?_
    rw [LinearMap.comp_apply, Submodule.liftQ_apply, LinearMap.prod_apply,
      Function.prod_apply, LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
      ← Submodule.Quotient.mk_add, hgf]
    rfl

/-- The cycles of the iterated homology grow with the piece. -/
theorem iterCycles_le_of_le (D E : V →ₗ[K] V) {P P' : Submodule K V} (h : P ≤ P') :
    iterCycles D E P ≤ iterCycles D E P' := fun _ hz =>
  mem_iterCycles.2 ⟨h (mem_iterCycles.1 hz).1, (mem_iterCycles.1 hz).2⟩

/-- The boundaries of the iterated homology grow with the two pieces. -/
theorem iterBoundaries_le_of_le (D E : V →ₗ[K] V) {P₀ P₀' P P' : Submodule K V}
    (h₀ : P₀ ≤ P₀') (h : P ≤ P') : iterBoundaries D E P₀ P ≤ iterBoundaries D E P₀' P' := by
  intro z hz
  obtain ⟨u, v, hu, hv, hDv, rfl⟩ := mem_iterBoundaries.1 hz
  exact mem_iterBoundaries.2 ⟨u, v, h hu, h₀ hv, hDv, rfl⟩

/-- A projection `π` that `E` commutes with and `D` exchanges with a second map `π'` carries
the cycles of the iterated homology of a piece stable under it to the cycles of the part of the
piece in its image. -/
theorem apply_mem_iterCycles_inf_range {D E π π' : V →ₗ[K] V} {P : Submodule K V}
    (hD : ∀ v, D (π v) = π' (D v)) (hD' : ∀ v, D (π' v) = π (D v))
    (hE : ∀ v, E (π v) = π (E v)) (hP : ∀ v ∈ P, π v ∈ P) {z : V}
    (hz : z ∈ iterCycles D E P) : π z ∈ iterCycles D E (P ⊓ LinearMap.range π) := by
  obtain ⟨hzP, hDz, y, hy⟩ := mem_iterCycles.1 hz
  refine mem_iterCycles.2 ⟨⟨hP z hzP, z, rfl⟩, ?_, π' y, ?_⟩
  · rw [hD, hDz, map_zero]
  · rw [hD', hy, hE]

/-- A projection `π` that `E` commutes with and `D` exchanges with a second map `π'` carries
the boundaries of the iterated homology of two pieces stable under it to the boundaries of the
parts of the pieces in its image. -/
theorem apply_mem_iterBoundaries_inf_range {D E π π' : V →ₗ[K] V} {P₀ P : Submodule K V}
    (hD : ∀ v, D (π v) = π' (D v)) (hD' : ∀ v, D (π' v) = π (D v))
    (hE : ∀ v, E (π v) = π (E v)) (hP₀ : ∀ v ∈ P₀, π v ∈ P₀) (hP : ∀ v ∈ P, π v ∈ P) {z : V}
    (hz : z ∈ iterBoundaries D E P₀ P) :
    π z ∈ iterBoundaries D E (P₀ ⊓ LinearMap.range π) (P ⊓ LinearMap.range π) := by
  obtain ⟨u, v, hu, hv, hDv, rfl⟩ := mem_iterBoundaries.1 hz
  refine mem_iterBoundaries.2 ⟨π' u, π v, ?_, ⟨hP₀ v hv, v, rfl⟩, ?_, ?_⟩
  · rw [hD']
    exact ⟨hP _ hu, D u, rfl⟩
  · rw [hD, hDv, map_zero]
  · rw [map_add, hD', hE]

/-- Let `π₀`, `π₁` be complementary projections such that `D` exchanges their images and `E`
preserves them, and let the pieces be stable under them.  Then the iterated homology is the
product of the iterated homologies of the two parts of the pieces. -/
theorem nonempty_iterHomology_linearEquiv_prod (D E : V →ₗ[K] V) (P₀ P : Submodule K V)
    (π₀ π₁ : V →ₗ[K] V) (h₀₁ : π₀ + π₁ = LinearMap.id) (h₀ : π₀ ∘ₗ π₀ = π₀) (h₁ : π₁ ∘ₗ π₁ = π₁)
    (hD₀ : D ∘ₗ π₀ = π₁ ∘ₗ D) (hD₁ : D ∘ₗ π₁ = π₀ ∘ₗ D) (hE₀ : E ∘ₗ π₀ = π₀ ∘ₗ E)
    (hP₀ : ∀ v ∈ P₀, π₀ v ∈ P₀) (hP : ∀ v ∈ P, π₀ v ∈ P) :
    Nonempty (iterHomology D E P₀ P ≃ₗ[K]
      (iterHomology D E (P₀ ⊓ LinearMap.range π₀) (P ⊓ LinearMap.range π₀) ×
        iterHomology D E (P₀ ⊓ LinearMap.range π₁) (P ⊓ LinearMap.range π₁))) := by
  have hsum : ∀ v, π₀ v + π₁ v = v := fun v => LinearMap.congr_fun h₀₁ v
  have h00 : ∀ v, π₀ (π₀ v) = π₀ v := fun v => LinearMap.congr_fun h₀ v
  have h11 : ∀ v, π₁ (π₁ v) = π₁ v := fun v => LinearMap.congr_fun h₁ v
  have h1 : ∀ v, π₁ v = v - π₀ v := fun v => eq_sub_of_add_eq' (hsum v)
  have h01 : ∀ v, π₀ (π₁ v) = 0 := fun v => by rw [h1, map_sub, h00, sub_self]
  have h10 : ∀ v, π₁ (π₀ v) = 0 := fun v => by rw [h1 (π₀ v), h00, sub_self]
  have hD0 : ∀ v, D (π₀ v) = π₁ (D v) := fun v => LinearMap.congr_fun hD₀ v
  have hD1 : ∀ v, D (π₁ v) = π₀ (D v) := fun v => LinearMap.congr_fun hD₁ v
  have hE0 : ∀ v, E (π₀ v) = π₀ (E v) := fun v => LinearMap.congr_fun hE₀ v
  have hE1 : ∀ v, E (π₁ v) = π₁ (E v) := fun v => by rw [h1, map_sub, hE0, ← h1]
  have hP1 : ∀ v ∈ P, π₁ v ∈ P := fun v hv => by
    rw [h1]
    exact P.sub_mem hv (hP v hv)
  have hP₀1 : ∀ v ∈ P₀, π₁ v ∈ P₀ := fun v hv => by
    rw [h1]
    exact P₀.sub_mem hv (hP₀ v hv)
  refine Submodule.nonempty_quotient_linearEquiv_prod _ _ _
    (π₀.restrict fun z hz => apply_mem_iterCycles_inf_range hD0 hD1 hE0 hP hz)
    (π₁.restrict fun z hz => apply_mem_iterCycles_inf_range hD1 hD0 hE1 hP1 hz)
    (Submodule.inclusion (iterCycles_le_of_le D E inf_le_left))
    (Submodule.inclusion (iterCycles_le_of_le D E inf_le_left)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x hx => apply_mem_iterBoundaries_inf_range hD0 hD1 hE0 hP₀ hP hx
  · exact fun x hx => apply_mem_iterBoundaries_inf_range hD1 hD0 hE1 hP₀1 hP1 hx
  · exact fun x hx => iterBoundaries_le_of_le D E inf_le_left inf_le_left hx
  · exact fun x hx => iterBoundaries_le_of_le D E inf_le_left inf_le_left hx
  · exact fun x => Subtype.ext (hsum x)
  · intro x
    obtain ⟨y, hy⟩ := (mem_iterCycles.1 x.2).1.2
    exact Subtype.ext (by
      change π₀ (x : V) = x
      rw [← hy, h00])
  · intro x
    obtain ⟨y, hy⟩ := (mem_iterCycles.1 x.2).1.2
    exact Subtype.ext (by
      change π₁ (x : V) = x
      rw [← hy, h11])
  · intro x
    obtain ⟨y, hy⟩ := (mem_iterCycles.1 x.2).1.2
    exact Subtype.ext (by
      change π₀ (x : V) = 0
      rw [← hy, h01])
  · intro x
    obtain ⟨y, hy⟩ := (mem_iterCycles.1 x.2).1.2
    exact Subtype.ext (by
      change π₁ (x : V) = 0
      rw [← hy, h10])
