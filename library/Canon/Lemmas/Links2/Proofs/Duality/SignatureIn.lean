/-
The signature of an open part of a closed oriented manifold.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.BordismPresentation.Signature.SignatureIn
import Canon.Lemmas.Links2.Proofs.Duality.MiddlePairing
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Published2.CohomologyWithSupports.Signature

/-!
# The signature of an open part of a closed manifold

The proofs define the signature of an open subset of a closed oriented manifold by the intersection
form of the closed manifold.  It is the official signature of the subset, an oriented manifold that
need not be compact.

## Main results

* `Published2.Links.SignatureIn.signatureIn_eq_signature`: the two signatures agree.
* `Published2.Links.SignatureIn.exists_orientation`: the subset has the orientation of the manifold.
-/

noncomputable section

namespace Published2.Links.SignatureIn

open AlgebraicTopology BordismPresentation.SignatureLayer CohomologyWithSupports MiddlePairing
open Published3 Published3.CompactSupport Set TopManifold Topology

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {k : ℕ}
  {O : singularChain M (k + k) → M → Prop}

/-- The cohomology of a closed oriented manifold in the middle degree has finite dimension. -/
theorem finiteDimensional_middle (hO : IsOrientation O) :
    FiniteDimensional ℚ (singularCohomologyB ℚ M ℚ k) := by
  rcases k with - | k
  · have hM : IsNManifold 0 M := isNManifold hO
    have := FundamentalChain.discreteTopology hM
    have : Finite M := finite_of_compact_of_discrete
    have : FiniteDimensional ℚ (singularCochain M ℚ 0) := Module.Finite.of_injective _
      (LinearMap.funLeft_injective_of_surjective ℚ ℚ (fun x : M => SingularSimplex.const x 0)
        fun σ => (SingularSimplex.exists_eq_const σ).imp fun _ h => h.symm)
    exact Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  · exact Oriented.finiteDimensional_middle hO (by omega) rfl

variable {U : Set M} {μ : ROrientation ℤ (k + k) U}

/-- The inclusion of a subset. -/
abbrev inclusion (U : Set M) : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩

omit [T2Space M] [CompactSpace M] in
/-- If the inclusion of `U` carries the generators of the orientation `μ` of `U` to those of the
orientation `ν` of `M`, then it carries fundamental chains to fundamental chains. -/
theorem isFundamentalChain_push {ν : ROrientation ℤ (k + k) M}
    (hμ : ∀ x, (homologyAlong.map ℤ (inclusion U) (inclusion U).continuous Subtype.val_injective x
      (k + k)).hom (μ.toFun x).val = (ν.toFun x.1).val) {K : Set M} (hK : K ⊆ U)
    {z : singularChain U (k + k)} (hz : IsFundamentalChain μ (inclusion U ⁻¹' K) z) :
    IsFundamentalChain ν K (singularChainPush (k + k) (inclusion U) z) := by
  constructor
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ (fun _ h => h) hz.1
  · intro x hx
    obtain ⟨y, rfl⟩ : ∃ y : U, y.1 = x := ⟨⟨x, hK hx⟩, rfl⟩
    have hy : ({y} : Set U) ⊆ inclusion U ⁻¹' K := singleton_subset_iff.2 hx
    have hm : MapsTo (inclusion U) ({y}ᶜ : Set U) {y.1}ᶜ := fun w hw h => hw (Subtype.ext h)
    have h := map_relChainClass (inclusion U) hm
      (singularChainsIn_mono (compl_subset_compl.2 hy) _ hz.1)
    rw [hz.2 y hx] at h
    exact h.symm.trans (hμ y)

/-- The intersection form of `M` on the class of a cocycle with compact support in the open subset
`U` is that of `U`. -/
theorem intersectionForm_eq_selfPairing (hO : IsOrientation O) (hU : IsOpen U)
    (hN : IsNManifold (k + k) U)
    (hμ : ∀ x, (homologyAlong.map ℤ (inclusion U) (inclusion U).continuous Subtype.val_injective x
      (k + k)).hom (μ.toFun x).val = ((orientation hO).toFun x.1).val)
    {φ : singularCochain M ℚ k} (hφ : φ ∈ compactSupportCocycles U k)
    (x : LinearMap.range (CompactSupport.toCohomology (X := U) ℚ ℚ k))
    (hx : singularCohomologyB.map ℚ ℚ k (inclusion U) (cocycleClass hφ.2) = x) :
    intersectionForm hN μ x x =
      Oriented.selfPairing hO rfl (cocycleClass hφ.2) (cocycleClass hφ.2) := by
  obtain ⟨K, hK, hKU, hφK⟩ := hφ.1
  have hK' : IsCompact (inclusion U ⁻¹' K) :=
    hU.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hK (Subtype.range_val ▸ hKU)
  obtain ⟨z, hz⟩ := FundamentalChain.exists_chain hN μ hK'
  rw [Oriented.selfPairing_mk_eq hO rfl hφ.2 hφ.2 hK hφK
    ((isFundamentalChain_iff hO).1 (isFundamentalChain_push hμ hKU hz)),
    ← linearCombination_singularCochainMap_eq (R := ℚ), singularCochainMap_cochainCupAux]
  exact (exists_isIntersectionNumber hN μ x x).choose_spec.eq_linearCombination hN
    (φ := singularCocycleMap ℚ ℚ k (inclusion U) ⟨φ, hφ.2⟩)
    (ψ := singularCocycleMap ℚ ℚ k (inclusion U) ⟨φ, hφ.2⟩) hx hx hK'
    (Or.inr (mem_relativeCochains_iff_isVanishingOn.2
      (IsVanishingOn.singularCochainMap ℚ (inclusion U) hφK))) hz

/-- **The signature of an open part is the official one.**  Let `U` be an open subset of a closed
manifold `M` of dimension `2k`, with the orientation `μ` of `M`: at every point the inclusion
carries the generator of the local homology of `U` to that of `M`.  The signature of the part `U` of
`M` that the proofs use is the signature of the oriented manifold `U`. -/
theorem signatureIn_eq_signature (hO : IsOrientation O) (hU : IsOpen U)
    (hN : IsNManifold (k + k) U)
    (hμ : ∀ x, (homologyAlong.map ℤ (inclusion U) (inclusion U).continuous Subtype.val_injective x
      (k + k)).hom (μ.toFun x).val = ((orientation hO).toFun x.1).val) :
    signatureIn hO rfl U = signature ℚ hN μ := by
  have hι : IsOpenEmbedding (inclusion U) := hU.isOpenEmbedding_subtypeVal
  have hUι : U = range (inclusion U) := Subtype.range_val.symm
  have := finiteDimensional_middle hO
  let r : classesIn U k →ₗ[ℚ] LinearMap.range (CompactSupport.toCohomology (X := U) ℚ ℚ k) :=
    ((singularCohomologyB.map ℚ ℚ k (inclusion U)).comp (classesIn U k).subtype).codRestrict _
      fun x => by
        obtain ⟨φ, hφ, hx⟩ := exists_mk_eq_of_mem_classesIn x.2
        rw [LinearMap.comp_apply, Submodule.subtype_apply, hx]
        exact mem_range_iff.2 (mk_mem_classesIn
          (singularCochainMap_mem_compactSupportCocycles_of_subset hι (hUι ▸ hφ)))
  have hr : Function.Surjective r := fun y => by
    obtain ⟨φ', hφ', hy⟩ := exists_mk_eq_of_mem_classesIn (mem_range_iff.1 y.2)
    obtain ⟨φ, hφ, hsub⟩ := exists_mem_compactSupportCocycles_range_sub_mem hι hφ'
    rw [← hUι] at hφ
    refine ⟨⟨_, mk_mem_classesIn hφ⟩, Subtype.ext (Eq.trans ?_ hy.symm)⟩
    exact (Submodule.Quotient.eq _).2 hsub
  have := Module.Finite.of_surjective r hr
  refine sigPos_sub_sigNeg_eq_of_surjective hr fun x => ?_
  obtain ⟨φ, hφ, hx⟩ := exists_mk_eq_of_mem_classesIn x.2
  obtain rfl : x = ⟨_, mk_mem_classesIn hφ⟩ := Subtype.ext hx
  exact intersectionForm_eq_selfPairing hO hU hN hμ hφ _ rfl

/-- An open subset of a closed oriented manifold has the orientation of the manifold. -/
theorem exists_orientation (hO : IsOrientation O) (hU : IsOpen U) :
    ∃ μ : ROrientation ℤ (k + k) U, ∀ x, (homologyAlong.map ℤ (inclusion U)
      (inclusion U).continuous Subtype.val_injective x (k + k)).hom (μ.toFun x).val =
        ((orientation hO).toFun x.1).val :=
  ROrientation.exists_map_eq _ hU.isOpenEmbedding_subtypeVal _

end Published2.Links.SignatureIn
