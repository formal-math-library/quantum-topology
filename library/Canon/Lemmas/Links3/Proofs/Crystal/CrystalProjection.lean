import Canon.Lemmas.Links3.Proofs.Crystal.HighestWeightCrystal
import Canon.Lemmas.Links3.Proofs.Crystal.InfinityCrystal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.CrystalProjection
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Induction
import Canon.Published3.QuantumCrystal.Projection

/-!
# The projection from `B(∞)` to `B(λ)`

The proofs about crystal bases send the class of `f̃_{i₁} ⋯ f̃_{iₖ} 1` in `B(∞)` to the class of
`f̃_{i₁} ⋯ f̃_{iₖ} v_λ`, which lies in `B(λ)` or is zero.  This is the map that `P ↦ P v_λ` induces
modulo `q`.  The elements `u_∞` and `u_λ` of the two crystals agree too.

## Main results

* `Published3.Links.CrystalProjection.infinityEquiv_infinityStart`: the element `u_∞`.
* `Published3.Links.CrystalProjection.moduleEquiv_highestWeightStart`: the element `u_λ`.
* `Published3.Links.CrystalProjection.projection_infinityEquiv`: the projection.
-/

noncomputable section

open QuantumGroup Canon.CrystalLattice Canon.CrystalLattice.HasOrthonormalWords
open scoped Pointwise

namespace Published3.Links.CrystalProjection

variable {I : Type*} (C : CartanDatum I)

/-- **The element `u_∞`** of `B(∞)`, the class of `1`. -/
theorem infinityEquiv_infinityStart (h : ∀ η, Canon.QuantumGroup.IsCrystalDegree C.toOther η) :
    InfinityCrystal.infinityEquiv C (Canon.QuantumGroup.infinityStart h) =
      QuantumCrystal.infinityElement C :=
  Subtype.ext (congrArg Submodule.Quotient.mk (Subtype.ext (map_one (LusztigAlgebraB.ofOther C))))

variable {C} {P : Type*} [AddCommGroup P] (W : WeightLattice C P) (lam : P)
  (hlam : W.IsDominant lam)

/-- The bijection of the two forms of the crystal `B(λ)`, induced by the isomorphism of the
modules. -/
def moduleEquiv : Canon.QuantumGroup.highestWeightCrystalSet C.toOther
    (IntegrableModule.labels W lam) ≃ IntegrableModule.crystal W lam hlam :=
  ((HighestWeightCrystal.reductionEquiv W lam hlam).toEquiv.image _).trans
    (Equiv.setCongr (HighestWeightCrystal.image_highestWeightCrystalSet W lam hlam))

/-- **The element `u_λ`** of `B(λ)`, the class of the highest weight vector. -/
theorem moduleEquiv_highestWeightStart
    (h : ∀ η, Canon.QuantumGroup.IsCrystalDegree C.toOther η) :
    moduleEquiv W lam hlam (Canon.QuantumGroup.highestWeightStart h _) =
      QuantumCrystal.highestWeightElement W lam hlam :=
  Subtype.ext (congrArg Submodule.Quotient.mk
    (Subtype.ext (HighestWeightLattice.ofOther_vector W lam hlam)))

/-- The map induced by `P ↦ P v_λ` sends the class of a word in `B(∞)` to the class of the word in
`L(λ) / q L(λ)`. -/
theorem residueMap_wordClass (w : List I) :
    QuantumCrystal.residueMap W lam hlam (NegativeCrystal.reductionEquiv C
        (wordClass (Canon.NegativeHalf.kashiwaraF C.toOther) 1 w)) =
      HighestWeightCrystal.reductionEquiv W lam hlam
        (wordClass (Canon.QuantumGroup.highestWeightModule_isIntegrable C.toOther
          (IntegrableModule.labels W lam)).kashiwaraF
          (Canon.QuantumGroup.highestWeightVector C.toOther _) w) := by
  have h := Canon.QuantumGroup.isCrystalDegree C.toOther
  have hx := Canon.QuantumGroup.proj_mem_crystalLattice h (IntegrableModule.labels W lam)
    (foldr_mem_wordLattice (Canon.NegativeHalf.kashiwaraF C.toOther) 1 w)
  have e : (reduce ⟨_, hx⟩ : Reduction (Canon.QuantumGroup.highestWeightCrystalLattice C.toOther
      (IntegrableModule.labels W lam))) = wordClass _ _ w :=
    reduce_eq_reduce_iff.2 (Canon.QuantumGroup.proj_wordVector_sub h _ w)
  rw [← e]
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (IntegrableModule.RootForm.ofOther_proj C (IntegrableModule.labels W lam) _).symm)

/-- **The projection from `B(∞)` to `B(λ)`**, with the value `none` for zero, is the map that
`P ↦ P v_λ` induces modulo `q`. -/
theorem projection_infinityEquiv (b : Canon.NegativeHalf.crystalSet C.toOther) :
    QuantumCrystal.projection W lam hlam (InfinityCrystal.infinityEquiv C b) =
      (Canon.QuantumGroup.highestWeightProjection _ b).map (moduleEquiv W lam hlam) := by
  let b' : wordClasses (Canon.NegativeHalf.kashiwaraF C.toOther) 1 := b
  let c := wordClass (Canon.QuantumGroup.highestWeightModule_isIntegrable C.toOther
    (IntegrableModule.labels W lam)).kashiwaraF
    (Canon.QuantumGroup.highestWeightVector C.toOther _) (classWord b')
  have hb : QuantumCrystal.residueMap W lam hlam (InfinityCrystal.infinityEquiv C b) =
      HighestWeightCrystal.reductionEquiv W lam hlam c :=
    (congrArg (fun c => QuantumCrystal.residueMap W lam hlam (NegativeCrystal.reductionEquiv C c))
      (wordClass_classWord b').symm).trans (residueMap_wordClass W lam hlam (classWord b'))
  have hc : QuantumCrystal.residueMap W lam hlam (InfinityCrystal.infinityEquiv C b) ∈
      IntegrableModule.crystal W lam hlam ↔ c ≠ 0 := by
    rw [hb, ← HighestWeightCrystal.image_highestWeightCrystalSet]
    exact (HighestWeightCrystal.reductionEquiv W lam hlam).injective.mem_set_image.trans
      ⟨fun h => h.1, wordClass_mem⟩
  unfold QuantumCrystal.projection Canon.QuantumGroup.highestWeightProjection
  by_cases h : c = 0
  · rw [dif_neg (mt hc.1 (not_not.2 h)), dif_neg (not_not.2 h)]
    rfl
  · rw [dif_pos (hc.2 h), dif_pos h]
    exact congrArg some (Subtype.ext hb)

end Published3.Links.CrystalProjection
