import Canon.Lemmas.KhovanovRozansky.InsideEquivalence

/-!
# Morphisms inside a disc without cohomological shift

A morphism of marked complexes of cohomological degree `0` commutes with the differentials of the
complexes up to a homotopy, without a sign, and the map that it induces keeps the cohomological
degree of link homology.

## Main results

* `KhovanovRozansky.DiscMatching.isInsideMap_zero_iff`: the morphisms of cohomological degree `0`.
* `KhovanovRozansky.DiscMatching.induces_zero_iff`: the maps they induce.
-/

noncomputable section

open MatrixFactorization
open scoped DirectSum

namespace KhovanovRozansky

namespace DiscMatching

variable {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y} {n : ℕ} {p : ZMod 2}
  {q : ℤ}

/-- A morphism inside the disc in terms of the map and of its homotopy. -/
theorem isInsideMap_iff {h : ℤ} {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} :
    L.IsInsideMap n p h q f ↔
      L.IsOutsideLinear n p h f ∧ L.IsHomogeneous n p h q f ∧
      (∀ v, L.marking'.factorDifferential n (f v) =
        paritySign p • f (L.marking.factorDifferential n v)) ∧
      ∃ K, L.IsOutsideLinear n (p + 1) (h + 1) K ∧
        L.IsHomogeneous n (p + 1) (h + 1) (q - (n + 1)) K ∧
        ∀ v, L.marking'.edgeDifferential n (f v) -
            (h.negOnePow : ℤ) • f (L.marking.edgeDifferential n v) =
          L.marking'.factorDifferential n (K v) +
            paritySign p • K (L.marking.factorDifferential n v) :=
  ⟨fun ⟨hf, K, hK, hf', hK', hd, he⟩ => ⟨hf, hf', hd, K, hK, hK', he⟩,
    fun ⟨hf, hf', hd, K, hK, hK', he⟩ => ⟨hf, K, hK, hf', hK', hd, he⟩⟩

/-- A morphism of cohomological degree `0` commutes with the differentials of the complexes up to a
homotopy of degree `1`. -/
theorem isInsideMap_zero_iff {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} :
    L.IsInsideMap n p 0 q f ↔
      L.IsOutsideLinear n p 0 f ∧ L.IsHomogeneous n p 0 q f ∧
      (∀ v, L.marking'.factorDifferential n (f v) =
        paritySign p • f (L.marking.factorDifferential n v)) ∧
      ∃ K, L.IsOutsideLinear n (p + 1) 1 K ∧ L.IsHomogeneous n (p + 1) 1 (q - (n + 1)) K ∧
        ∀ v, L.marking'.edgeDifferential n (f v) - f (L.marking.edgeDifferential n v) =
          L.marking'.factorDifferential n (K v) +
            paritySign p • K (L.marking.factorDifferential n v) := by
  simp only [isInsideMap_iff, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]

/-- A map of the form `1 ⊗ F` for a morphism `F` inside is a morphism of the complexes. -/
theorem IsInsideMap.isChainMap {h : ℤ} {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (hf : L.IsInsideMap n p h q f) : L.marking.IsChainMap n L.marking' p h q f :=
  let ⟨_, K, _, hK⟩ := hf
  ⟨K, hK⟩

/-- The map induced by a morphism of cohomological degree `0` keeps that degree. -/
theorem induces_zero_iff {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)} :
    L.Induces n p 0 q g φ ↔
      L.marking.IsChainMap n L.marking' p 0 q g ∧
      ∀ ε i j v z, L.IsCycleOver n ε i j v z →
        ∃ z' : linkHomology n Y.1 Y.2 i (j + q),
          φ (DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2))
              (i, j) z) =
            DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2))
              (i, j + q) z' ∧
          Represents n Y (ε + p) i (j + q) (L.marking'.forget n (g v)) z' := by
  refine and_congr_right fun _ =>
    forall_congr' fun ε => forall_congr' fun i => forall_congr' fun j => forall_congr' fun v =>
      forall_congr' fun z => imp_congr_right fun _ => ?_
  rw [add_zero i]

end DiscMatching

/-- A morphism of cohomological degree `0` in terms of the map and of its homotopy. -/
theorem LinkMarking.isChainMap_zero_iff {X Y : Σ P : Diagram.PD, P.Orientation}
    {m : LinkMarking X} {m' : LinkMarking Y} {n : ℕ} {p : ZMod 2} {q : ℤ}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} :
    m.IsChainMap n m' p 0 q f ↔
      (∀ ε i j v, m.HasTridegree n ε i j v → m'.HasTridegree n (ε + p) i (j + q) (f v)) ∧
      (∀ v, m'.factorDifferential n (f v) = paritySign p • f (m.factorDifferential n v)) ∧
      ∃ K : m.Chain n →ₗ[ℚ] m'.Chain n,
        (∀ ε i j v, m.HasTridegree n ε i j v →
          m'.HasTridegree n (ε + (p + 1)) (i + 1) (j + (q - (n + 1))) (K v)) ∧
        ∀ v, m'.edgeDifferential n (f v) - f (m.edgeDifferential n v) =
          m'.factorDifferential n (K v) + paritySign p • K (m.factorDifferential n v) := by
  simp only [IsChainMap, IsChainMapWith, add_zero, zero_add, Int.negOnePow_zero, Units.val_one,
    one_smul]
  exact ⟨fun ⟨K, h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₃, K, h₂, h₄⟩,
    fun ⟨h₁, h₃, K, h₂, h₄⟩ => ⟨K, h₁, h₂, h₃, h₄⟩⟩

end KhovanovRozansky
