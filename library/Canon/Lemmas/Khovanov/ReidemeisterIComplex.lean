import Canon.Lemmas.Khovanov.ReidemeisterI
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The first Reidemeister move for cube complexes: degree by degree

`Canon/Lemmas/Khovanov/ReidemeisterI.lean` treats the type I move on one module `C'` with an
endomorphism `d'`.  Here the result is carried to the graded setting: `P' i` is the part of
degree `i` of `C'`, and the maps of the type I move respect the degrees
(`ReidemeisterI.IsGraded`).  For a cube complex, `C'` is the module of all chains and `P' i` is
the module of the chains of height `i` and of a fixed internal degree.

## Main results

* `ReidemeisterI.IsGraded.le_sup`, `ReidemeisterI.IsGraded.acyclic_X₂`,
  `ReidemeisterI.IsGraded.exists_mem_X₁`: the splitting into `ReidemeisterI.X₁` and
  `ReidemeisterI.X₂`, the acyclicity of `X₂` and the surjectivity of `πₓ` on `X₁`, degree by
  degree.
* `ReidemeisterI.exists_homologyEquiv`: `πₓ` induces an isomorphism of the homology groups
  written as subquotients `(ker d ⊓ P i) / d (P (i - 1))`.
-/

namespace ReidemeisterI

variable {R : Type*} [Ring R] {C C' : Type*} [AddCommGroup C] [Module R C] [AddCommGroup C']
  [Module R C']

/-- The hypotheses on degrees for the type I move: `P' i` is the part of degree `i` of `C'`, and
`P₁ i`, `Pₓ i` are the parts of degree `i` of `C` in the two internal degrees that occur. -/
structure IsGraded (P' : ℤ → Submodule R C') (P₁ Pₓ : ℤ → Submodule R C)
    (κ₁ κₓ : C →ₗ[R] C') (πₓ πₛ : C' →ₗ[R] C) (τ ξ : C →ₗ[R] C) : Prop where
  /-- `κ₁` keeps the degree -/
  κ₁_mem : ∀ i, ∀ y ∈ P₁ i, κ₁ y ∈ P' i
  /-- `κₓ` keeps the degree -/
  κₓ_mem : ∀ i, ∀ z ∈ Pₓ i, κₓ z ∈ P' i
  /-- `πₓ` keeps the degree -/
  πₓ_mem : ∀ i, ∀ x ∈ P' i, πₓ x ∈ Pₓ i
  /-- `πₛ` lowers the degree by one -/
  πₛ_mem : ∀ i, ∀ x ∈ P' (i + 1), πₛ x ∈ P₁ i
  /-- `τ` keeps the degree -/
  τ_mem : ∀ i, ∀ y ∈ P₁ i, τ y ∈ P₁ i
  /-- `ξ` keeps the degree -/
  ξ_mem : ∀ i, ∀ z ∈ Pₓ i, ξ z ∈ P₁ i

variable {d dₛ : C →ₗ[R] C} {d' : C' →ₗ[R] C'} {κ₁ κₓ κₛ : C →ₗ[R] C'}
  {π₁ πₓ πₛ : C' →ₗ[R] C} {σ τ ξ : C →ₗ[R] C}
  {P' : ℤ → Submodule R C'} {P₁ Pₓ : ℤ → Submodule R C}

/-- The projection onto `X₁` keeps the degree. -/
theorem IsGraded.proj₁_mem (hg : IsGraded P' P₁ Pₓ κ₁ κₓ πₓ πₛ τ ξ) (i : ℤ) {x : C'}
    (hx : x ∈ P' i) : proj₁ κ₁ κₓ πₓ ξ x ∈ P' i := by
  rw [proj₁_apply]
  exact Submodule.sub_mem _ (hg.κₓ_mem i _ (hg.πₓ_mem i _ hx))
    (hg.κ₁_mem i _ (hg.ξ_mem i _ (hg.πₓ_mem i _ hx)))

/-- The homotopy lowers the degree by one. -/
theorem IsGraded.htpy_mem (hg : IsGraded P' P₁ Pₓ κ₁ κₓ πₓ πₛ τ ξ) (i : ℤ) {x : C'}
    (hx : x ∈ P' (i + 1)) : htpy κ₁ πₛ τ x ∈ P' i := by
  rw [htpy_apply]
  exact hg.κ₁_mem i _ (hg.τ_mem i _ (hg.πₛ_mem i _ hx))

/-- The splitting respects the degrees: an element of degree `i` is the sum of an element of
`X₁` and an element of `X₂`, both of degree `i`. -/
theorem IsGraded.le_sup (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ)
    (hg : IsGraded P' P₁ Pₓ κ₁ κₓ πₓ πₛ τ ξ) (i : ℤ) :
    P' i ≤ X₁ κ₁ κₓ ξ ⊓ P' i ⊔ X₂ κ₁ κₛ ⊓ P' i := by
  intro x hx
  have h : x = proj₁ κ₁ κₓ πₓ ξ x + (x - proj₁ κ₁ κₓ πₓ ξ x) := by abel
  rw [h]
  exact Submodule.add_mem_sup ⟨ReidemeisterI.proj₁_mem x, hg.proj₁_mem i hx⟩
    ⟨sub_proj₁_mem hp x, Submodule.sub_mem _ hx (hg.proj₁_mem i hx)⟩

/-- `X₂` is acyclic degree by degree: a cycle of `X₂` of degree `i` is the differential of an
element of `X₂` of degree `i - 1`. -/
theorem IsGraded.acyclic_X₂ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ)
    (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ) (hg : IsGraded P' P₁ Pₓ κ₁ κₓ πₓ πₛ τ ξ)
    (i : ℤ) {x : C'} (hx : x ∈ X₂ κ₁ κₛ ⊓ P' i) (hdx : d' x = 0) :
    ∃ y ∈ X₂ κ₁ κₛ ⊓ P' (i - 1), d' y = x :=
  ⟨htpy κ₁ πₛ τ x,
    ⟨ReidemeisterI.htpy_mem x, hg.htpy_mem (i - 1) (by rw [sub_add_cancel]; exact hx.2)⟩,
    d'_htpy_of_mem_X₂ hp hd hx.1 hdx⟩

/-- The coefficient `πₓ` maps the part of degree `i` of `X₁` onto the part of degree `i` of
`C`. -/
theorem IsGraded.exists_mem_X₁ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ)
    (hg : IsGraded P' P₁ Pₓ κ₁ κₓ πₓ πₛ τ ξ) (i : ℤ) {w : C} (hw : w ∈ Pₓ i) :
    ∃ x ∈ X₁ κ₁ κₓ ξ ⊓ P' i, πₓ x = w :=
  ⟨κₓ w - κ₁ (ξ w), ⟨mem_X₁.2 ⟨w, rfl⟩,
    Submodule.sub_mem _ (hg.κₓ_mem i _ hw) (hg.κ₁_mem i _ (hg.ξ_mem i _ hw))⟩, πₓ_κₓ_sub hp w⟩

/-- **The type I move on homology groups written as subquotients.**  The coefficient `πₓ`
induces an isomorphism from the homology `(ker d' ⊓ P' i) / d' (P' (i - 1))` of the complex with
the kink onto the homology `(ker d ⊓ Pₓ i) / d (Pₓ (i - 1))` of the complex without it. -/
theorem exists_homologyEquiv (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ)
    (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ) (hg : IsGraded P' P₁ Pₓ κ₁ κₓ πₓ πₛ τ ξ)
    (i : ℤ) :
    ∃ e : (↥(LinearMap.ker d' ⊓ P' i) ⧸
          (Submodule.map d' (P' (i - 1))).comap (LinearMap.ker d' ⊓ P' i).subtype) ≃ₗ[R]
        (↥(LinearMap.ker d ⊓ Pₓ i) ⧸
          (Submodule.map d (Pₓ (i - 1))).comap (LinearMap.ker d ⊓ Pₓ i).subtype),
      ∀ (z : ↥(LinearMap.ker d' ⊓ P' i)) (hz : πₓ z.1 ∈ LinearMap.ker d ⊓ Pₓ i),
        e (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨πₓ z.1, hz⟩ := by
  have hcyc : ∀ z ∈ LinearMap.ker d' ⊓ P' i, πₓ z ∈ LinearMap.ker d ⊓ Pₓ i := by
    intro z hz
    refine ⟨?_, hg.πₓ_mem i _ hz.2⟩
    have h1 : d' z = 0 := hz.1
    change d (πₓ z) = 0
    rw [← πₓ_d' hp hd, h1, map_zero]
  have hbd : (Submodule.map d' (P' (i - 1))).comap (LinearMap.ker d' ⊓ P' i).subtype ≤
      ((Submodule.map d (Pₓ (i - 1))).comap (LinearMap.ker d ⊓ Pₓ i).subtype).comap
        (πₓ.restrict hcyc) := by
    rintro ⟨z, hz⟩ ⟨w, hw, hwz⟩
    have h1 : d' w = z := hwz
    refine ⟨πₓ w, hg.πₓ_mem _ _ hw, ?_⟩
    change d (πₓ w) = πₓ z
    rw [← πₓ_d' hp hd, h1]
  have hbij : Function.Bijective (Submodule.mapQ _ _ (πₓ.restrict hcyc) hbd) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ z =>
        rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
        obtain ⟨c, hc, hcz⟩ := hq
        have hcz' : d c = πₓ z.1 := hcz
        have hz1 : d' z.1 = 0 := z.2.1
        obtain ⟨-, -, h3⟩ := exists_cycle_sub_boundary (κ₁ := κ₁) (κₓ := κₓ) (πₓ := πₓ) (πₛ := πₛ)
          (τ := τ) (ξ := ξ) hp hd hz1
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨κₓ c - κ₁ (ξ c) + htpy κ₁ πₛ τ z.1, Submodule.add_mem _
          (Submodule.sub_mem _ (hg.κₓ_mem _ _ hc) (hg.κ₁_mem _ _ (hg.ξ_mem _ _ hc)))
          (hg.htpy_mem (i - 1) (by rw [sub_add_cancel]; exact z.2.2)), ?_⟩
        change d' (κₓ c - κ₁ (ξ c) + htpy κ₁ πₛ τ z.1) = z.1
        rw [map_add, d'_κₓ_sub hp hd, h3, proj₁_apply, hcz']
        abel
    · intro q
      induction q using Submodule.Quotient.induction_on with
      | _ c =>
        have hc1 : d c.1 = 0 := c.2.1
        have hx : κₓ c.1 - κ₁ (ξ c.1) ∈ LinearMap.ker d' ⊓ P' i := by
          refine ⟨?_, Submodule.sub_mem _ (hg.κₓ_mem i _ c.2.2)
            (hg.κ₁_mem i _ (hg.ξ_mem i _ c.2.2))⟩
          change d' (κₓ c.1 - κ₁ (ξ c.1)) = 0
          rw [d'_κₓ_sub hp hd, hc1, map_zero, map_zero, map_zero, sub_zero]
        refine ⟨Submodule.Quotient.mk ⟨_, hx⟩, ?_⟩
        rw [Submodule.mapQ_apply]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (πₓ_κₓ_sub hp c.1))
  exact ⟨LinearEquiv.ofBijective _ hbij, fun z hz => rfl⟩

end ReidemeisterI
