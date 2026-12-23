/-
A dual basis of the moduli algebra over the functions on the framed character variety.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.DualBasis
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.FramedRing
import Canon.Lemmas.ShortProofs.CharacterVariety.Equivariance
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Injective

/-!
# The moduli algebra over the functions on `G ^ (2 g)`

At a root of unity the moduli algebra is a finite projective module over `O(G ^ (2 g))`, with an
explicit dual basis.

* `FurtherTheorems.PuncturedSurface.exists_frobenius_dualBasis`: the dual basis.
-/

open CategoryTheory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- The image of the Frobenius consists of entries on transparent objects. -/
theorem range_le_transparentSubalgebra (hFr : IsFrobeniusMap D g Fr) :
    Fr.range ≤ transparentSubalgebra D g := by
  obtain ⟨hq, hFr⟩ := hFr
  have h : (transparentSubalgebra D g).comap Fr = ⊤ := framedRing_eq_top fun i f => by
    have hS : (Subalgebra.toSubmodule ((transparentSubalgebra D g).comap
        (Fr.comp (universalPoint (ClassicalFunctions G) g i).hom))) = ⊤ :=
      ShortProofs.CharacterVariety.eq_top_of_coeff_mem fun V hV v φ => by
        let W : FreeLusztigRep G ℂ q :=
          ⟨((ReductiveDatum.frobeniusPullback hq).obj V).obj, hV, Module.Free.of_divisionRing ℂ V.V⟩
        have hW : W.obj.smallInvariants = ⊤ :=
          eq_top_iff.2 fun v _ => ReductiveDatum.mem_smallInvariants_pullback hq V v
        have h : ∀ l, entriesOf (loopMatrix D g l W) (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) ∈
            transparentSubalgebra D g := fun l =>
          entrySpan_le_transparentSubalgebra l W hW ⟨_, rfl⟩
        cases i with
        | inl n => exact (congrArg (· ∈ transparentSubalgebra D g) (hFr V hV n v φ).1).mpr (h _)
        | inr n => exact (congrArg (· ∈ transparentSubalgebra D g) (hFr V hV n v φ).2).mpr (h _)
    exact hS.ge (Submodule.mem_top (x := f))
  rintro _ ⟨z, rfl⟩
  exact h.ge (Algebra.mem_top (x := z))

/-- **The moduli algebra is a finite projective module over `O(G ^ (2 g))`**: it has a dual
basis. -/
theorem exists_frobenius_dualBasis (hD : D.qRoot ^ orderOf q = 1) (hFr : IsFrobeniusMap D g Fr) :
    ∃ (κ : Type) (_ : Fintype κ)
      (ψ : κ → moduliAlgebra D g →ₗ[ℂ] FramedRing (ClassicalFunctions G) g)
      (c : κ → moduliAlgebra D g), (∀ i z a, ψ i (Fr z * a) = z * ψ i a) ∧
        ∀ a, ∑ i, Fr (ψ i a) * c i = a := by
  have hinj := ShortProofs.CharacterVariety.Model.injective_of_isFrobeniusMap hFr
  obtain ⟨hq, -⟩ := id hFr
  obtain ⟨κ, _, ψ, c, h1, h2, h3⟩ := exists_transparent_dualBasis (D := D) (g := g) hq hD
  choose ψ' hψ' using fun i a =>
    transparentSubalgebra_le_range hq (RibbonDatum.bicharacter_nsmul_left hD) hFr (h1 i a)
  replace hψ' : ∀ i a, Fr (ψ' i a) = ψ i a := hψ'
  refine ⟨κ, inferInstance, fun i =>
    { toFun := ψ' i
      map_add' := fun a b => hinj (by simp only [map_add, hψ'])
      map_smul' := fun r a => hinj (by simp only [map_smul, hψ', RingHom.id_apply]) }, c,
    fun i z a => hinj ?_, fun a => ?_⟩
  · change Fr (ψ' i _) = Fr (z * ψ' i a)
    rw [map_mul, hψ', hψ']
    exact h3 i _ (range_le_transparentSubalgebra hFr ⟨z, rfl⟩) a
  · exact (Finset.sum_congr rfl fun i _ => congrArg (· * c i) (hψ' i a)).trans (h2 a)

end FurtherTheorems.PuncturedSurface

end
