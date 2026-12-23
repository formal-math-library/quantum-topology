/-
The surviving weights of a quantum group, through its traces and as the weights of the alcove.
-/
import Canon.Lemmas.Links.Proofs.Tilting.Spherical
import Canon.Lemmas.Tilting.General.HighestWeightDominant
import Canon.Lemmas.Tilting.General.QuotientSemisimple
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Published3.Hopf.NegligibleRep

/-!
# The surviving weights

`Tilting.survivingWeights C ζ` consists of the highest weights of the indecomposable tilting modules
whose identity does not belong to the ideal of negligible morphisms of the pivotal category of
tilting modules. It needs a Cartan datum of finite type and the closure of the tilting modules under
tensor products and duals, which then holds. These are the weights of the indecomposable tilting
modules that are not negligible, for every such datum, every field of characteristic zero and every
unit `ζ`. For a simple Lie algebra at a complex root of unity they are the weights `Λ^l` of the Weyl
alcove, as in Sawin's Theorem 5.

* `Published.Links.Tilting.mem_survivingWeights_iff`: the modules that are not negligible.
* `Published.Links.Tilting.survivingWeights_eq_alcove`: the weights of the alcove.
-/

universe u

namespace Published.Links.Tilting

open QuantumGroup CategoryTheory MonoidalCategory _root_.Tilting

section General

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- **The surviving weights.** An indecomposable tilting module is not negligible exactly when its
identity is not a negligible morphism. -/
theorem mem_survivingWeights_iff [Fact C.IsFiniteType]
    [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal] {x : I → ℤ} :
    x ∈ _root_.Tilting.survivingWeights C ζ ↔
      ∃ T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
        IsIndecomposableTilting C ζ x T ∧ ¬ Published3.IsNegligibleRep T.ρ
          (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) := by
  constructor
  · rintro ⟨T, hT, hneg⟩
    rw [mem_negligible_iff, not_forall] at hneg
    obtain ⟨g, hg⟩ := hneg
    rw [Category.id_comp] at hg
    exact ⟨T.obj, hT, fun h => hg (h _ g.hom.2)⟩
  · rintro ⟨T, hT, hneg⟩
    refine ⟨⟨T, hT.1⟩, hT, fun h => hneg fun f hf => ?_⟩
    have h1 := (mem_negligible_iff C ζ _).1 h (ObjectProperty.homMk ⟨f, hf⟩)
    rwa [Category.id_comp] at h1

end General

variable {I : Type*} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ)

/-- **The surviving weights of a simple Lie algebra** at a root of unity for which the Weyl alcove
contains the weight zero are the weights of the alcove. -/
theorem survivingWeights_eq_alcove (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2))) [Fact C.IsFiniteType]
    [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal] :
    _root_.Tilting.survivingWeights C ζ = C.alcove (orderOf (ζ ^ 2)) := by
  have hne := RestrictedUq.id_tensorUnit_fullSubcategory_ne_zero C ζ (isTilting C ζ)
  ext x
  rw [mem_survivingWeights_iff]
  constructor
  · rintro ⟨T, hT, hneg⟩
    by_contra hx
    refine hneg fun f hf => ?_
    have h := ((dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove C hC ζ h0
      (isDominant_of_isIndecomposableTilting_of_isFiniteType C ζ hC.1 hT) ⟨T, hT.1⟩ hT).2 hx).2
        (ObjectProperty.homMk ⟨f, hf⟩)
    have h2 := h.2
    rw [RestrictedUq.rightTrace_eq_smul] at h2
    exact TensorCat.smul_id_injective ℂ hne (h2.trans (zero_smul ℂ _).symm)
  · intro hx
    have hdom := C.isDominant_of_mem_alcove hx
    obtain ⟨T, hT⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C ζ hC.1 hdom
    have hS := isSpherical_isTilting C ζ
    refine ⟨T, hT, fun h => ((dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove C hC ζ h0 hdom
      ⟨T, hT.1⟩ hT).1.2 hx) ?_⟩
    change PivotalCategoryB.leftTrace (𝟙 _) = 0
    rw [IsSpherical.leftTrace_eq_rightTrace, RestrictedUq.rightTrace_eq_smul]
    change Hopf.quantumTraceB T.ρ _ (𝟙 T : T ⟶ T).1 • _ = _
    rw [h _ (𝟙 T : T ⟶ T).2, zero_smul]

end Published.Links.Tilting
