import Canon.FactorizationHomology.CollarGluing.Sanity
import Canon.Lemmas.FactorizationHomology.ComponentsGluing
import Canon.Lemmas.FurtherTheory.GluedHomology.Excisive

/-!
# The preimages of the disc-like sets of a collar-gluing

For a collar-gluing `f` of a manifold `M` whose two pieces and collar belong to a class of
manifolds, the preimages of all disc-like sets belong to it.

## Main results

* `FurtherTheory.GluedHomology.ManifoldClass.preimage_collarInterval`
* `FurtherTheory.GluedHomology.ManifoldClass.preimage_discLike`
-/

universe u

open Set FactorizationHomology FactorizationHomology.IsExcisive

namespace FurtherTheory.GluedHomology

namespace ManifoldClass

variable {n : ℕ} (P : ManifoldClass.{u} n) {M : Type u} [TopologicalSpace M] {f : C(M, ℝ)}
  (hf : IsCollarGluing n f) (h₁ : P.Mem (f ⁻¹' Ico (-1 : ℝ) 1))
  (h₂ : P.Mem (f ⁻¹' Ioc (-1 : ℝ) 1)) (h₀ : P.Mem ((f ⁻¹' {(0 : ℝ)}) × ℝ))

include hf h₁ h₂ h₀

/-- With pieces and collar in the class the preimage of an interval of ⊗-excision is in the class:
it is a copy of one of the two pieces or of the collar. -/
theorem preimage_collarInterval {I : Set ℝ} (hI : IsCollarInterval I) : P.Mem (f ⁻¹' I) := by
  have flip : ∀ r : ℝ, (-f) ⁻¹' Ico (-1 : ℝ) (-r) = f ⁻¹' Ioc r 1 := fun r ↦ Set.ext fun x ↦ by
    simp only [Set.mem_preimage, mem_Ioc, mem_Ico, ContinuousMap.coe_neg, Pi.neg_apply,
      neg_le_neg_iff, neg_lt_neg_iff, and_comm]
  rcases hI with ⟨a, ha, ha', rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ | ⟨b, hb, hb', rfl⟩
  · exact P.of_homeomorph h₁ (hf.nonempty_homeomorph_preimage_Ico ha ha').some
  · exact P.of_homeomorph h₀ (hf.nonempty_homeomorph_prod_real.some.symm.trans
      (hf.nonempty_homeomorph_preimage_Ioo ha hab hb).some)
  · have e := (hf.neg.nonempty_homeomorph_preimage_Ico (a := -b) (by linarith) (by linarith)).some
    have e₁ : f ⁻¹' Ioc (-1 : ℝ) 1 = (-f) ⁻¹' Ico (-1 : ℝ) 1 := by rw [← flip, neg_neg]
    exact P.of_homeomorph h₂
      ((Homeomorph.setCongr e₁).trans (e.trans (Homeomorph.setCongr (flip b))))

/-- With pieces and collar in the class the preimage of every disc-like set is in the class: its
basic intervals have disjoint open preimages that cover it. -/
theorem preimage_discLike {U : Set ℝ} (hU : IsDiscLike U) : P.Mem (f ⁻¹' U) := by
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  refine P.of_disjoint_cover (fun i ↦ (Subtype.val ⁻¹' (f ⁻¹' I i) : Set (f ⁻¹' ⋃ j, I j)))
    (fun i ↦ (isOpen_preimage_of_isCollarInterval hf.2.1 (hI i)).preimage continuous_subtype_val)
    (fun _ _ hij ↦ ((hd hij).preimage f).preimage _) (eq_univ_of_forall fun x ↦ ?_) fun i ↦ ?_
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (show f x.1 ∈ ⋃ j, I j from x.2)
    exact mem_iUnion.2 ⟨j, hj⟩
  exact P.of_homeomorph (P.preimage_collarInterval hf h₁ h₂ h₀ (hI i))
    (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (s := f ⁻¹' I i)
      (fun x hx ↦ ⟨⟨x, mem_iUnion.2 ⟨i, hx⟩⟩, rfl⟩)).symm

end ManifoldClass

end FurtherTheory.GluedHomology
