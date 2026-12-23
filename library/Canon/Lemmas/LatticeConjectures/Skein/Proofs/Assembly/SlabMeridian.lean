/-
Weighted meridians of a cell system.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.MeridianNormal
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.SlabLoop

/-!
# Weighted meridians of a cell system

An invariant of the thin part off the axes, for which every loop round a slab beside a graph of
the core counts with the dimension of its colour, sees the weighted meridians of the axes as a
scalar.

## Main results

* `LatticeConjectures.Skein.IsCellSystem.isMeridianScalar_slabLoops`.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB TensorCat
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {X : Type*} [AddCommGroup X] [Module k X]
  {D : Type*} [Finite D] [DecidableEq D] {V' E' F' P ι : Type*}
  {Γ : CombinatorialMapB D V' E' F'} {G : ThickGraph Γ}
  {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {chart : ℝ × ℝ × ℝ → M}
  {slab : P → ℝ × ℝ × ℝ → M} {ball : ι → ℝ × ℝ × ℝ → M} {g : InManifold C o → X}

/-- **The weighted meridians of a cell system act as a scalar.** -/
theorem IsCellSystem.isMeridianScalar_slabLoops [Fintype (SimpleClass C)]
    (hs : IsCellSystem o G tube Ω chart slab ball)
    (hg : IsRegionInvariant k θ (thinPart chart Ω slab \ slabAxes slab) g)
    (hreach : ∀ T : InManifold C o, T.support ⊆ thinPart chart Ω slab \ slabAxes slab →
      ∃ T₀, T₀.support ⊆ chart '' G.core ∧
        IsLooseIsotopic (thinPart chart Ω slab \ slabAxes slab) T T₀)
    (hloop : ∀ T₀ : InManifold C o, T₀.support ⊆ chart '' G.core → ∀ p i,
      ∀ L ∈ slabLoops o slab p i,
        g (unionGraph T₀ L) = ribbonScalarDim k θ i.out • g T₀) :
    IsMeridianScalar k θ (thinPart chart Ω slab) (slabAxes slab) g := by
  refine hs.isMeridianScalar hg hreach (slabLoops o slab) hloop fun p β hβ hmid haxis => ?_
  obtain ⟨ε₀, hε₀, h⟩ := exists_isLooseIsotopic_slabRing (C := C) hs.slab_family p hβ hmid
    haxis
  refine ⟨ε₀, hε₀, fun ε hε i K hK => ?_⟩
  obtain ⟨d, L, hL, hKL⟩ := h ε hε i.out K hK
  exact ⟨L, ⟨d, hL⟩, hKL⟩

end LatticeConjectures.Skein
