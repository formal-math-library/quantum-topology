/-
Surfaces between two links in a slab and their three-dimensional levels.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Duality.Oriented.EndLagrangian
import Canon.Surface.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Surfaces and levels between two links in a slab

The signature inequality for two links joined by a surface in `ℝ³ × [0, 1]` is proved in three
steps, which exchange the data of this file.

* `Knot.SlabSurface`: the surface, continued by products outside the slab, as the zero set of a
  section with simple zeros of a trivial bundle, constant far away.
* `Knot.SlabLevel`: an open three-dimensional level of a circle map of the complement of the
  surface, a product over two spanning surfaces outside the slab, with its end, an orientation,
  and a field that pushes it off itself.
-/

open Filter Set Topology AlgebraicTopology
open scoped Manifold ContDiff EuclideanSpace

noncomputable section

namespace Knot

variable {n₀ n₁ : ℕ}

/-- A surface of genus `g` between the links `L₀` and `L₁`: the zero set of a section with simple
zeros, which does not change with the height outside the slab `ℝ³ × [0, 1]` and is a unit vector
far away.  Either link may be empty. -/
structure SlabSurface (L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀)
    (L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁) (g : ℕ) where
  /-- The section. -/
  sect : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℂ (Fin 5)
  /-- The section is smooth. -/
  contDiff_sect : ContDiff ℝ ∞ sect
  /-- Below the slab the section does not change with the height. -/
  sect_of_nonpos : ∀ x t, t ≤ 0 → sect (x, t) = sect (x, 0)
  /-- Above the slab the section does not change with the height. -/
  sect_of_one_le : ∀ x t, 1 ≤ t → sect (x, t) = sect (x, 1)
  /-- Far away the section is a constant unit vector. -/
  exists_sect_eq : ∃ (e : EuclideanSpace ℂ (Fin 5)) (R : ℝ), ‖e‖ = 1 ∧
    ∀ x t, R ≤ ‖x‖ → sect (x, t) = e
  /-- Near a zero the section is a field without zeros times a regular complex function. -/
  exists_local : ∀ p, sect p = 0 → ∃ (V : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (a : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℂ (Fin 5)), IsOpen V ∧ p ∈ V ∧
      ContDiffOn ℝ ∞ a V ∧ ContDiffOn ℝ ∞ v V ∧ (∀ x ∈ V, v x ≠ 0) ∧
      (∀ x ∈ V, sect x = a x • v x) ∧ Function.Surjective (fderiv ℝ a p)
  /-- The zeros at height `0` are the points of `L₀`. -/
  sect_zero_eq_zero_iff : ∀ x, sect (x, 0) = 0 ↔ x ∈ L₀.carrier
  /-- The zeros at height `1` are the points of `L₁`. -/
  sect_one_eq_zero_iff : ∀ x, sect (x, 1) = 0 ↔ x ∈ L₁.carrier
  /-- The surface in the slab has genus `g` and the two links as its boundary. -/
  isOfType : Surface.IsOfType {p | sect p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} g (n₀ + n₁) 0

/-- A level between the sets `F₀` and `F₁` with the fields `ν₀` and `ν₁`, whose end has first
cohomology of dimension at most `N`. -/
structure SlabLevel (L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀)
    (L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁)
    (F₀ F₁ : Set (EuclideanSpace ℝ (Fin 3)))
    (ν₀ ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (N : ℕ) where
  /-- The level. -/
  level : Set (EuclideanSpace ℝ (Fin 3) × ℝ)
  /-- Below the slab the level is the product over `F₀` off the link. -/
  mem_level_of_nonpos : ∀ x t, t ≤ 0 → ((x, t) ∈ level ↔ x ∈ F₀ \ L₀.carrier)
  /-- Above the slab the level is the product over `F₁` off the link. -/
  mem_level_of_one_le : ∀ x t, 1 ≤ t → ((x, t) ∈ level ↔ x ∈ F₁ \ L₁.carrier)
  /-- The field along which the level is pushed. -/
  push : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ
  /-- The field is continuous on the level. -/
  continuousOn_push : ContinuousOn push level
  /-- Below the slab the field is horizontal and equal to `ν₀`. -/
  push_of_nonpos : ∀ x t, t ≤ 0 → (x, t) ∈ level → push (x, t) = (ν₀ x, 0)
  /-- Above the slab the field is horizontal and equal to `ν₁`. -/
  push_of_one_le : ∀ x t, 1 ≤ t → (x, t) ∈ level → push (x, t) = (ν₁ x, 0)
  /-- Small pushes carry compact parts of the level off the level. -/
  eventually_push_notMem : ∀ K, IsCompact K → K ⊆ level →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ K, p + ε • push p ∉ level
  /-- The end of the level. -/
  EndSpace : Type
  [endTopology : TopologicalSpace EndSpace]
  [endT2Space : T2Space EndSpace]
  [endCompactSpace : CompactSpace EndSpace]
  [endPreconnectedSpace : PreconnectedSpace EndSpace]
  /-- The collar of the end. -/
  collar : C(ℝ × EndSpace, level)
  /-- The collar is an open embedding. -/
  isOpenEmbedding_collar : IsOpenEmbedding collar
  /-- The collar is closed towards the end. -/
  isClosed_collar : ∀ a : ℝ, IsClosed (collar '' (Iic a ×ˢ univ))
  /-- The level is compact outside the collar. -/
  isCompact_compl_band : IsCompact (End.band collar)ᶜ
  /-- The orientation of the end. -/
  endOrientation : singularChain EndSpace 2 → EndSpace → Prop
  /-- It is an orientation. -/
  isOrientation_endOrientation : IsOrientation endOrientation
  /-- The orientation of the level. -/
  orientation : singularChain level 3 → level → Prop
  /-- It is an orientation. -/
  isOrientation_orientation : IsOrientation orientation
  /-- The bound on the first cohomology of the end. -/
  finrank_le : Module.finrank ℚ (singularCohomologyB ℚ EndSpace ℚ 1) ≤ N
  /-- Loops in the two boundary levels move to the end. -/
  exists_homotopic : ∀ c : C(Circle, level),
    ((∀ z, (c z).1.2 = 0) ∨ ∀ z, (c z).1.2 = 1) →
      ∃ d : C(Circle, EndSpace), c.Homotopic ((End.slice collar (-1)).comp d)

variable {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
  {F₀ F₁ : Set (EuclideanSpace ℝ (Fin 3))}
  {ν₀ ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {N : ℕ}
  (Λ : SlabLevel L₀ L₁ F₀ F₁ ν₀ ν₁ N)

/-- The topology of the end. -/
instance : TopologicalSpace Λ.EndSpace := Λ.endTopology

/-- The end is Hausdorff. -/
instance : T2Space Λ.EndSpace := Λ.endT2Space

/-- The end is compact. -/
instance : CompactSpace Λ.EndSpace := Λ.endCompactSpace

/-- The end is preconnected. -/
instance : PreconnectedSpace Λ.EndSpace := Λ.endPreconnectedSpace

end Knot

end
