import Canon.Bridge.Proofs.CraneYetter.Existence
import Canon.Lemmas.Checks.Proofs.CraneYetterValue

/-!
# The invariant of Crane, Yetter and Kauffman: two versions that agree

Proofs in the library use the number `Canon.craneYetterInvariant` of an ordered oriented
combinatorial 4-manifold. The official version `CraneYetter.IsInvariantValue` is the relation
between a triangulation of an oriented manifold and the value of the sum over its states. For a
triangulation with ordered vertices the values in the official sense are the numbers of the proofs.

## Main results

In the namespace `Published3.Links.CraneYetterInvariant`:

* `isInvariantValue_iff_exists`: over any field, for any combinatorial triangulation.
* `isInvariantValue_iff_eq`: for a triangulation of class `C¹` of a closed oriented smooth
  4-manifold, over an algebraically closed field of characteristic zero, there is one value.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat CraneYetter CraneYetter.Bridge
open scoped Manifold ContDiff

namespace Published3.Links.CraneYetterInvariant

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.IsFusionCategory k C] [Finite (Canon.SimpleClass C)]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] {θ : 𝟭 C ≅ 𝟭 C}
  (hP : IsPremodular k θ)

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M] {o : Manifold.Orientation I M}
  {T : TriangulationB M} (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)

/-- The values of a triangulation in the official sense are the numbers `craneYetterInvariant` of
its combinatorial manifold, for the signs on the 4-simplices that give a fundamental cycle. -/
theorem isInvariantValue_iff_exists (z : k) :
    letI := toOtherRibbonCategory θ hP.2
    ∀ [NeZero (Canon.sphericalDim k C)], IsInvariantValue k θ M o T z ↔
      ∃ oT : T.Orientation 4, Manifold.IsFundamentalCycle o oT.singularChain ∧
        z = Canon.craneYetterInvariant k C (combinatorialFourManifold T hT oT) := by
  let _ := toOtherRibbonCategory θ hP.2
  intro _
  rw [SharedLemmasB.isInvariantValue_iff_isStateSum]
  exact ⟨fun h => exists_eq_craneYetterInvariant hP.2 hT h,
    fun ⟨oT, hoT, h⟩ => h ▸ isStateSum_craneYetterInvariant hT hP oT hoT⟩

end General

/-- **The Crane–Yetter invariant.** For a triangulation of class `C¹` of a closed oriented smooth
4-manifold and a pre-modular category over an algebraically closed field of characteristic zero, the
number `craneYetterInvariant` is the only value in the official sense. -/
theorem isInvariantValue_iff_eq [IsAlgClosed k] [CharZero k] {W : Type} [TopologicalSpace W]
    [T2Space W] [SecondCountableTopology W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    [IsManifold (𝓡 4) ∞ W] [CompactSpace W] {o : Manifold.Orientation (𝓡 4) W}
    {T : TriangulationB W} (hT : T.IsOfClass (𝓡 4) 1) {oT : T.Orientation 4}
    (hoT : Manifold.IsFundamentalCycle o oT.singularChain) (z : k) :
    letI := toOtherRibbonCategory θ hP.2
    haveI : NeZero (Canon.sphericalDim k C) := ⟨Canon.sphericalDim_ne_zero⟩
    IsInvariantValue k θ W o T z ↔
      z = Canon.craneYetterInvariant k C (combinatorialFourManifold T
        (hT.isCombinatorialFourManifold finrank_euclideanSpace_fin) oT) := by
  let _ := toOtherRibbonCategory θ hP.2
  have : NeZero (Canon.sphericalDim k C) := ⟨Canon.sphericalDim_ne_zero⟩
  obtain ⟨z₀, hz₀⟩ := Checks.CraneYetterValue.exists_forall_isInvariantValue_iff hP W o
  rw [hz₀ T hT, ← (hz₀ T hT _).1 ((isInvariantValue_iff_exists hP _ _).2 ⟨oT, hoT, rfl⟩)]

end Published3.Links.CraneYetterInvariant
