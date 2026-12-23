import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Primitive.PairWinding
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.Comparison
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The first Chern class by sections

For a cocycle `ψ` of the first Chern class of an almost complex pair there is a cochain `η` of its
pairs of tangent vectors which every section by independent pairs pulls back to a primitive of
the pull-back of `ψ`; the values of `η` along two such loops over one loop of the manifold differ
by minus the winding number of the determinant of the one pair in the other.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_chernPrimitive`.
-/

open scoped Manifold ContDiff Bundle Real

open CategoryTheory Simplicial Opposite AlgebraicTopology Set TopologicalSpace FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} (S : AlmostComplexPair oX)

/-- The point of a pair of tangent vectors. -/
def pairPoint : C(S.Pairs, X) :=
  ⟨fun p => p.1.proj, (FiberBundle.continuous_proj _ _).comp continuous_subtype_val⟩

variable [T2Space X] [CompactSpace X]

/-- **The first Chern class by sections.** -/
theorem exists_chernPrimitive {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2}
    (hc : S.IsChernClass c) (ψ : relativeCocycles ℤ X ℤ (∅ : Set X) 2)
    (hψ : Submodule.Quotient.mk ψ = c) :
    ∃ η : singularCochain S.Pairs ℤ 1,
      (∀ {A : Type} [TopologicalSpace A] (s : C(A, S.Pairs)), (∀ a, s a ∈ S.independentPairs) →
        singularCoboundary ℤ A ℤ 1 (singularCochainMap ℤ ℤ 1 s η) =
          singularCochainMap ℤ ℤ 2 ((pairPoint S).comp s) ψ.1) ∧
      ∀ {p q : S.Pairs} (γ : Path p p) (γ' : Path q q), (∀ t, γ t ∈ S.independentPairs) →
        ∀ z : unitInterval → (ℂ × ℂ) × (ℂ × ℂ),
          (∀ t, (γ' t).1 = ⟨(γ t).1.proj,
            (S.complexComb (γ t).1.2.1 (γ t).1.2.2 (z t).1,
              S.complexComb (γ t).1.2.1 (γ t).1.2.2 (z t).2)⟩) →
          ∀ L : C(unitInterval, ℂ), (∀ t, coordDet (z t) = Complex.exp (L t)) →
          ∀ k : ℤ, L 1 = L 0 + k * (2 * π * Complex.I) →
            η (SingularSimplex.ofPath γ') - η (SingularSimplex.ofPath γ) = -k := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X
  obtain ⟨n, ι, hι, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 4) (M := X)
  rw [S.isChernClass_iff hι hinj, ← hψ] at hc
  let T := S.planeFamily ι hι hinj
  obtain ⟨τ, hτ⟩ := T.exists_isDeterminantClass (R := ℤ)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ τ
  rw [← PlaneFamily.chernClass_eq _ hτ] at hc
  let val : C(↥(S.punctures : Set X)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨ξ, hξ⟩ := (Submodule.Quotient.eq _).1 hc
  replace hξ : singularCoboundary ℤ _ ℤ 1 ξ =
      singularCochainMap ℤ ℤ 2 val ψ.1 - singularCochainMap ℤ ℤ 2 T.zeroPairs φ.1 := hξ
  let P : C(S.Pairs, T.Pairs) := S.pairsToPlanes hι hinj
  let η₀ : singularCochain T.Pairs ℤ 1 :=
    pairPrimitive T φ.1 + singularCochainMap ℤ ℤ 1 (pairBase T) ξ
  refine ⟨singularCochainMap ℤ ℤ 1 P η₀, fun {A} _ s hs => ?_, fun {p q} γ γ' hγ z hz L hL k hk => ?_⟩
  · have hs' : ∀ a, P (s a) ∈ T.independent := fun a => S.mapsTo_pairsToPlanes hι hinj (hs a)
    have e : val.comp ((pairBase T).comp (P.comp s)) = (pairPoint S).comp s :=
      ContinuousMap.ext fun _ => rfl
    rw [← LinearMap.comp_apply (singularCochainMap ℤ ℤ 1 s), ← singularCochainMap_comp,
      map_add, map_add, singularCoboundary_pairPrimitive_section T φ (P.comp s) hs',
      ← LinearMap.comp_apply (singularCochainMap ℤ ℤ 1 (P.comp s)), ← singularCochainMap_comp,
      ← singularCochainMap_singularCoboundary, hξ, map_sub, add_sub_cancel,
      ← LinearMap.comp_apply, ← singularCochainMap_comp, e]
  · have hb : ∀ t, (P (γ' t)).1.1 = (P (γ t)).1.1 := fun t =>
      Subtype.ext (congrArg Bundle.TotalSpace.proj (hz t) :)
    have hpl : ∀ t, plucker (P (γ' t)).1.2.1 (P (γ' t)).1.2.2 =
        Complex.exp (L t) • plucker (P (γ t)).1.2.1 (P (γ t)).1.2.2 := fun t => by
      have hx := (γ t).2
      show plucker (S.complexDiff ι (γ' t).1.proj (γ' t).1.2.1)
          (S.complexDiff ι (γ' t).1.proj (γ' t).1.2.2) =
        Complex.exp (L t) • plucker (S.complexDiff ι (γ t).1.proj (γ t).1.2.1)
          (S.complexDiff ι (γ t).1.proj (γ t).1.2.2)
      rw [hz t, S.complexDiff_complexComb hx, S.complexDiff_complexComb hx, plucker_comb, ← hL t]
      rfl
    have hθ := pairPrimitive_sub_eq_neg_winding φ hτ (γ.map P.continuous) (γ'.map P.continuous)
      (fun t => S.mapsTo_pairsToPlanes hι hinj (hγ t)) hb L hpl k hk
    have hbase : singularSimplexMap 1 (pairBase T) (SingularSimplex.ofPath (γ'.map P.continuous)) =
        singularSimplexMap 1 (pairBase T) (SingularSimplex.ofPath (γ.map P.continuous)) := by
      refine SingularSimplex.ext_toMap fun w => ?_
      simp only [singularSimplexMap_eq_ofMap, SingularSimplex.toMap_ofMap, ContinuousMap.comp_apply,
        SingularSimplex.toMap_ofPath]
      exact hb _
    rw [singularCochainMap_apply, singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath,
      SingularSimplex.toSSet_map_ofPath]
    change pairPrimitive T φ.1 _ + ξ (singularSimplexMap 1 (pairBase T) _) -
      (pairPrimitive T φ.1 _ + ξ (singularSimplexMap 1 (pairBase T) _)) = -k
    rw [hbase, ← hθ]
    ring

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
