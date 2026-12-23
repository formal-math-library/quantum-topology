/-
The minus chains as a subcomplex and the plus chains as the quotient, at every vertex.
-/
import Canon.Lemmas.FloerTheory.VertexSequences

/-!
# The chains of the flavours at a vertex

## Main result

* `FloerTheory.VertexSequences.exists_chains_exact`: at every vertex `CF⁻` is the subspace of
  `CF^∞` spanned by the negative levels and `CF⁺` is the quotient.
-/

open scoped Manifold ContDiff

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels HeegaardFloer.PolynomialHomology

namespace FloerTheory.VertexSequences

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **`CF⁻` is the subspace of `CF^∞` spanned by the `[x, i]` with `i < 0`, and `CF⁺` the
quotient**, at every vertex. Where the differential has finite sums both maps are maps of
complexes over `F₂[U]`. -/
theorem exists_chains_exact (n : FloerVertex X Flavour.infinity s) :
    ∃ (hM : n.diagram.IsAdmissibleFor Flavour.minus s)
      (hP : n.diagram.IsAdmissibleFor Flavour.plus s)
      (j : (withFlavour n Flavour.minus hM).Chains →ₗ[ZMod 2] n.Chains)
      (q : n.Chains →ₗ[ZMod 2] (withFlavour n Flavour.plus hP).Chains),
      LinearMap.range j = Submodule.span (ZMod 2) {v : n.Chains |
        ∃ (x : n.diagram.spinGenerators s) (i : Flavour.infinity.levels), (i : ℤ) < 0 ∧
          v = Finsupp.single (x, i) 1} ∧
      Function.Injective j ∧ LinearMap.range j = LinearMap.ker q ∧ Function.Surjective q ∧
      ((∀ x y, {k | coefficient n x y k ≠ 0}.Finite) →
        IsEquivariantChainMap (withFlavour n Flavour.minus hM).chainU
          (withFlavour n Flavour.minus hM).chainDifferential n.chainU n.chainDifferential j ∧
        IsEquivariantChainMap n.chainU n.chainDifferential
          (withFlavour n Flavour.plus hP).chainU
          (withFlavour n Flavour.plus hP).chainDifferential q) := by
  have hM : n.diagram.IsAdmissibleFor Flavour.minus s := (isAdmissibleFor_iff n).2.2 n.isAdmissible
  have hP := isAdmissibleFor_plus_of_minus n hM
  have mM : ∀ i : ℤ, i ∈ Flavour.minus.levels ↔ i < 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have mI : ∀ i : ℤ, i ∈ Flavour.infinity.levels := fun _ => trivial
  refine ⟨hM, hP, levelShift (ZMod 2) (n.diagram.spinGenerators s) 0 Flavour.minus.levels
    Flavour.infinity.levels, levelShift (ZMod 2) (n.diagram.spinGenerators s) 0
    Flavour.infinity.levels Flavour.plus.levels, ?_, levelShift_zero_injective fun i _ => mI i,
    range_levelShift_zero fun i _ => by simp only [mM, mP]; omega,
    levelShift_surjective fun k _ => mI _, fun hc => (exact_minus_infinity_plus n hc hM hP).2.2.2⟩
  refine (Finsupp.range_linearCombination _).trans (congrArg _ ?_)
  ext v
  constructor
  · rintro ⟨⟨x, i⟩, rfl⟩
    exact ⟨x, ⟨i, mI _⟩, i.2, by simp [mI]; rfl⟩
  · rintro ⟨x, i, hi, rfl⟩
    exact ⟨(x, ⟨i, hi⟩), by simp [mI]; rfl⟩

end FloerTheory.VertexSequences
