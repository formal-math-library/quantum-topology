import Canon.AlgebraicTopology.ComplexGenerator
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.OpenCochains.SectionClass

/-!
# The class of the origin and the complex orientation

The generator `ω` of `H^2(ℂ, ℂ ∖ 0)` that the complex orientation determines is the class
`complexClass` of the origin, and the generator of `H^2(ℂ^1, ℂ^1 ∖ 0)` is its pull-back by the only
coordinate.

## Main results

* `FurtherProofs.DInvariant.OpenCochains.complexLineGenerator_eq`,
  `FurtherProofs.DInvariant.OpenCochains.map_complexGenerator_one`. -/

open AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology Set

namespace FurtherProofs.DInvariant.OpenCochains

open _root_.OpenCochains

/-- The class `ω` of the complex orientation of `ℂ` is the class of the origin: both are the cross
product, without sign, of the classes `e` of the real and of the imaginary part. -/
theorem complexLineGenerator_eq :
    relativeCohomology.complexLineGenerator = complexClass ℤ := by
  have hO : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
  let p : C((Fin 1 → ℝ) × ℝ, ℝ × ℝ) :=
    ContinuousMap.prodMap ⟨fun x : Fin 1 → ℝ => x 0, continuous_apply 0⟩ (ContinuousMap.id ℝ)
  have h := relativeCohomology.map_crossProduct ℤ (isOpen_preimage_fst_of_isOpen hO _)
    (isOpen_preimage_snd_of_isOpen _ hO)
    (isOpen_preimage_fst_of_isOpen (isOpen_compl_singleton (x := (0 : Fin 1 → ℝ))) _)
    (isOpen_preimage_snd_of_isOpen _ hO)
    (⟨fun x : Fin 1 → ℝ => x 0, continuous_apply 0⟩ : C(Fin 1 → ℝ, ℝ)) (ContinuousMap.id ℝ)
    mapsTo_apply_zero_compl (Set.mapsTo_id _) (relativeCohomology.lineGenerator ℤ)
    (relativeCohomology.lineGenerator ℤ)
  rw [relativeCohomology.map_id ℤ ℤ _ 1 (Set.mapsTo_id _), LinearMap.id_apply] at h
  have hs : MapsTo ((euclideanSplitLast 1).comp complexCoords) ({0}ᶜ : Set ℂ)
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 1 → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :=
    (mapsTo_euclideanSplitLast 1).comp mapsTo_complexCoords
  have hp : MapsTo (p.comp ((euclideanSplitLast 1).comp complexCoords)) ({0}ᶜ : Set ℂ)
      (Prod.fst ⁻¹' ({0}ᶜ : Set ℝ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) := mapsTo_complexReImMap
  rw [complexClass_eq_neg_euclideanGenerator, relativeCohomology.euclideanGenerator_succ, pow_one,
    neg_one_smul, neg_neg, relativeCohomology.euclideanGenerator_one, ← h,
    relativeCohomology.map_map ℤ ℤ 2 _ _ _ _ _ hs]
  exact (relativeCohomology.map_map ℤ ℤ 2 p _ _ hs _ hp).symm

/-- The unit class is a left unit for the product with a class of degree `2`. -/
theorem triadCupProduct_unitClass_two {X : Type} [TopologicalSpace X] {S T : Set X} (hS0 : S = ∅)
    (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) (b : relativeCohomology ℤ X ℤ T 2) :
    triadCupProduct (LinearMap.mul ℤ ℤ) hS hT (relativeCohomology.unitClass ℤ hS0) b =
      relativeCohomology.map ℤ ℤ 2 (ContinuousMap.id X)
        (mapsTo_id_union_of_eq_empty_left hS0 T) b := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hcup : cochainCup (LinearMap.mul ℤ ℤ) 0 2 (functionCochain ℤ fun _ : X => (1 : ℤ)) ψ.1 =
      ψ.1 :=
    funext fun s => (cochainCup_const_left (LinearMap.mul ℤ ℤ) 2 1 ψ.1 s).trans (one_mul _)
  have hmem : cochainCup (LinearMap.mul ℤ ℤ) 0 2 (functionCochain ℤ fun _ : X => (1 : ℤ)) ψ.1 ∈
      relativeCochains ℤ X ℤ (S ∪ T) (0 + 2) := by
    rw [hcup, hS0, Set.empty_union]
    exact ψ.2.1
  rw [relativeCohomology.unitClass, triadCupProduct_mk_of_mem _ hS hT _ ψ hmem,
    relativeCohomology.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (hcup.trans ?_))
  exact (LinearMap.congr_fun (singularCochainMap_id ℤ ℤ 2) ψ.1).symm

/-- **The pull-back of the generator of the complex orientation of `ℂ^1`** is the pull-back of the
class of the origin by the only coordinate. -/
theorem map_complexGenerator_one {X : Type} [TopologicalSpace X] {A : Set X} (f : C(X, Fin 1 → ℂ))
    (hf : MapsTo f A ({0}ᶜ : Set (Fin 1 → ℂ))) (g : C(X, ℂ)) (hg : MapsTo g A ({0}ᶜ : Set ℂ))
    (h : ∀ x, f x 0 = g x) :
    relativeCohomology.map ℤ ℤ 2 f hf (relativeCohomology.complexGenerator 1) =
      relativeCohomology.map ℤ ℤ 2 g hg (complexClass ℤ) := by
  have he : (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 0 → ℂ)) : Set ((Fin 0 → ℂ) × ℂ)) = ∅ :=
    eq_empty_of_forall_notMem fun p hp => hp (Subsingleton.elim p.1 0)
  have hm : MapsTo (⟨Prod.snd, continuous_snd⟩ : C((Fin 0 → ℂ) × ℂ, ℂ))
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 0 → ℂ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) ({0}ᶜ : Set ℂ) :=
    fun p hp => hp.elim (fun h => absurd (Subsingleton.elim p.1 0) h) id
  have hc : relativeCohomology.complexGenerator 1 =
      relativeCohomology.map ℤ ℤ 2 (complexSplitLast 0) (mapsTo_complexSplitLast 0)
        (relativeCohomology.map ℤ ℤ 2 (⟨Prod.snd, continuous_snd⟩ : C((Fin 0 → ℂ) × ℂ, ℂ)) hm
          (complexClass ℤ)) := by
    refine congrArg (relativeCohomology.map ℤ ℤ 2 (complexSplitLast 0)
      (mapsTo_complexSplitLast 0)) ?_
    rw [← complexLineGenerator_eq]
    refine (relativeCohomology.crossProduct_apply ℤ _ _ _ _).trans ?_
    rw [relativeCohomology.complexGenerator, relativeCohomology.map_unitClass ℤ _
      (mapsTo_preimage Prod.fst _) he complexCompl_zero_eq_empty, triadCupProduct_unitClass_two he]
    exact relativeCohomology.map_map ℤ ℤ 2 _ _ _ _ _ hm
  have h1 : MapsTo ((complexSplitLast 0).comp f) A
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 0 → ℂ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) :=
    (mapsTo_complexSplitLast 0).comp hf
  rw [hc, relativeCohomology.map_map ℤ ℤ 2 _ f _ hf _ h1]
  refine (relativeCohomology.map_map ℤ ℤ 2 _ _ hm h1 _ (hm.comp h1)).trans ?_
  exact LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 2 _ hg (ContinuousMap.ext h)) _

end FurtherProofs.DInvariant.OpenCochains
