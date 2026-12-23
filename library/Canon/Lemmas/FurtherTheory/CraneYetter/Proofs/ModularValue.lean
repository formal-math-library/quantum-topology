/-
The Crane–Yetter invariant of a modular category.
-/
import Canon.HandleCalculus.CraneYetterInvariant
import Canon.Lemmas.FurtherTheory.CraneYetter.Proofs.StateSums

/-!
# The Crane–Yetter invariant of a modular category

For a modular category of dimension `N` with Gauss sum `a₊` the Crane–Yetter invariant of a closed
oriented smooth 4-manifold, in the normalisation of Bärenz and Barrett, is
`x ^ (2 - χ) * y ^ σ`, where `x` is a square root of `N` and `y = a₊ / x`: it depends on the Euler
characteristic and the signature alone.

## Main results

* `FurtherTheory.CraneYetter.isCraneYetterInvariant_iff_of_isSignature`
-/

open CategoryTheory TensorCat HandleCalculus AlgebraicTopology
open scoped Manifold ContDiff

universe w v u

namespace FurtherTheory.CraneYetter

/-- The Crane–Yetter invariant for a modular category of dimension `x ^ 2` with Gauss sum `x * y`,
on a closed oriented 4-manifold with Euler characteristic `χ` and signature `s`, is
`x ^ (2 - χ) * y ^ s` and nothing else. -/
theorem isCraneYetterInvariant_iff_of_isSignature {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsModular k θ) {x y : k}
    (hx : x ^ 2 = premodularDim k θ) (hy : x * y = gaussSum k θ 1)
    (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    [IsManifold (𝓡 4) ∞ W] [CompactSpace W] {o : Manifold.Orientation (𝓡 4) W} {s : ℤ}
    (hs : Manifold.IsSignature 1 o s) (z : k) :
    IsCraneYetterInvariant k θ W o z ↔ z = x ^ (2 - eulerCharacteristic W) * y ^ s := by
  have hx0 : x ≠ 0 := fun h => HandleCalculus.premodularDim_ne_zero k hC.1 (by rw [← hx, h]; simp)
  have key : x ^ eulerCharacteristic W * y ^ s * premodularDim k θ ^ (1 - eulerCharacteristic W) =
      x ^ (2 - eulerCharacteristic W) * y ^ s := by
    rw [← hx, ← zpow_natCast, ← zpow_mul, mul_right_comm, ← zpow_add₀ hx0]
    congr 2
    push_cast
    ring
  constructor
  · rintro ⟨T, t, hT, ht, rfl⟩
    rw [(isStateSum_iff_of_isSignature hC hx hy hs hT t).1 ht, key]
  · rintro rfl
    obtain ⟨T, hT⟩ : ∃ T : TriangulationB W, T.IsOfClass (𝓡 4) 1 :=
      TriangulationB.exists_isOfClass_one
    exact ⟨T, _, hT, (isStateSum_iff_of_isSignature hC hx hy hs hT _).2 rfl, key.symm⟩

end FurtherTheory.CraneYetter
