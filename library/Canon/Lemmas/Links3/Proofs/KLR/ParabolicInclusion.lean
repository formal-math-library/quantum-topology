import Canon.Lemmas.Links3.Proofs.KLR.OperatorJuxtaposition

/-!
# Juxtapositions of operators and the parabolic inclusion

The proof that the structure constants are positive uses the span of the juxtapositions of operators
between two pairs of words.  For a quiver whose arrows are counted by the Cartan datum, the faithful
representation of the Khovanov–Lauda–Rouquier algebras on polynomials identifies it with the image
of the official parabolic inclusion `R(μ) ⊗ R(ν) → R(μ + ν)` between the idempotents of the two
concatenations.

## Main results

* `Published3.Links.ParabolicInclusion.map_range_parabolicInclusion`
* `Published3.Links.ParabolicInclusion.juxtOperatorsEquiv`
-/

open KLRAlgebra QuantumGroup PositivityRoute MvPolynomial
open scoped TensorProduct

namespace Published3.Links.ParabolicInclusion

universe w

variable {I : Type} (Γ : Quiver.{w} I) {μ ν : Multiset I} (i j : Seq μ) (i' j' : Seq ν)

/-- The value of a diagram between two idempotents. -/
theorem quiverRep_idem_mul_mul_idem (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) μ)
    (F : Seq μ → MvPolynomial (Fin (Multiset.card μ)) ℝ) [DecidableEq (Seq μ)] :
    quiverRep Γ (idem _ j * a * idem _ i) F =
      Pi.single j (quiverRep Γ a (Pi.single i (F i)) j) := by
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, quiverRep]
  convert factorRep_idem_apply _ j _
  convert (factorRep_idem_apply _ i F).symm

variable [Fintype I] [LinearOrder I]

variable {Γ} in
/-- The entry from `i` to `j` is **injective** on `1_j R(μ) 1_i`. -/
theorem idem_mul_mul_idem_eq_zero_iff {a : KLRAlgebra (orientedDatum (k := ℝ) Γ) μ} :
    idem _ j * a * idem _ i = 0 ↔ operatorEntry Γ j i a = 0 := by
  classical
  constructor
  · intro h
    refine LinearMap.ext fun f => ?_
    have h1 := quiverRep_idem_mul_mul_idem Γ i j a (Pi.single i (rename (seqPlace i) f))
    rw [h, map_zero, LinearMap.zero_apply, Pi.single_eq_same, eq_comm, Pi.single_eq_zero_iff] at h1
    rw [operatorEntry_apply, LinearMap.zero_apply]
    convert map_zero (rename (seqPlace j).symm)
  · intro h
    refine quiverRep_injective Γ (LinearMap.ext fun F => ?_)
    rw [quiverRep_idem_mul_mul_idem, map_zero, LinearMap.zero_apply, Pi.single_eq_zero_iff]
    have h1 := DFunLike.congr_fun h (rename (seqPlace i).symm (F i))
    rw [operatorEntry_apply, rename_rename, Equiv.self_comp_symm, rename_id_apply,
      LinearMap.zero_apply, map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))] at h1
    convert h1

/-- The entry of the representation of `R(μ + ν)` from the concatenation `i i'` to the concatenation
`j j'`, in the variables of the low and the high levels. -/
noncomputable def splitEntry :
    KLRAlgebra (orientedDatum (k := ℝ) Γ) (μ + ν) →ₗ[ℝ]
      Module.End ℝ (Pol (seqWeight μ + seqWeight ν)) :=
  (OperatorJuxtaposition.sumPol μ ν).toLinearEquiv.conj.toLinearMap ∘ₗ
    operatorEntry Γ (j.append j') (i.append i')

variable {Γ}

/-- The entry in the variables of the low and the high levels is injective between the idempotents
of the concatenations. -/
theorem splitEntry_eq_zero_iff {a : KLRAlgebra (orientedDatum (k := ℝ) Γ) (μ + ν)} :
    splitEntry Γ i j i' j' a = 0 ↔
      idem _ (j.append j') * a * idem _ (i.append i') = 0 := by
  rw [idem_mul_mul_idem_eq_zero_iff]
  exact (OperatorJuxtaposition.sumPol μ ν).toLinearEquiv.conj.map_eq_zero_iff

/-- The entry only depends on the part between the idempotents of the concatenations. -/
theorem splitEntry_idem_mul_mul_idem (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) (μ + ν)) :
    splitEntry Γ i j i' j' (idem _ (j.append j') * a * idem _ (i.append i')) =
      splitEntry Γ i j i' j' a := by
  rw [← sub_eq_zero, ← map_sub, splitEntry_eq_zero_iff, mul_sub, sub_mul, sub_eq_zero, ← mul_assoc,
    ← mul_assoc, idem_mul_idem, mul_assoc, idem_mul_idem]

variable (C : CartanDatum I) (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  (hC : ∀ x, C.pairing x x = 2)

include hΓ hC in
/-- The entries from `i` to `j` of the representation of `R(μ)` are the operators from the word
of `i` to the word of `j`. -/
theorem range_operatorEntry : LinearMap.range (operatorEntry Γ j i) =
    operators C (seqWeight μ) (seqWord i) (seqWord j) := by
  classical
  have := Fact.mk (isHomogeneous_orientedDatum_pairing Γ C.pairing C hΓ hC fun _ _ => rfl)
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    rw [← DirectSum.sum_support_decompose (grading C.pairing (orientedDatum Γ) μ) a, map_sum]
    exact Submodule.sum_mem _ fun N _ => (operatorEntry_mem_gradedOperators Γ C hΓ hC C.pairing
      (fun _ _ => rfl) (DirectSum.decompose _ a N).2 j i).1
  · refine (operators_le_iSup_gradedOperators C hC _ _).trans (iSup_le fun N => ?_)
    rw [← KLRAlgebra.range_operatorEntry Γ C.pairing C hΓ hC (fun _ _ => rfl),
      LinearMap.range_domRestrict]
    exact LinearMap.map_le_range

include hΓ hC in
/-- **The juxtapositions of operators** between two pairs of words are the values of the
representation at the image of the parabolic inclusion. -/
theorem map_range_parabolicInclusion :
    (NonUnitalAlgHom.range (parabolicInclusion (orientedDatum (k := ℝ) Γ) μ ν)).toSubmodule.map
        (splitEntry Γ i j i' j') =
      juxtOperators C (seqWeight μ) (seqWeight ν) (seqWord i, seqWord i')
        (seqWord j, seqWord j') := by
  have key := OperatorJuxtaposition.operatorEntry_parabolicInclusion Γ j i j' i'
  apply le_antisymm
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      exact Submodule.subset_span ⟨_, (range_operatorEntry i j C hΓ hC).le ⟨a, rfl⟩, _,
        (range_operatorEntry i' j' C hΓ hC).le ⟨b, rfl⟩, (key a b).symm⟩
    | add s t hs ht =>
      rw [map_add, map_add]
      exact add_mem hs ht
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨a, rfl⟩ := (range_operatorEntry i j C hΓ hC).ge hf
    obtain ⟨b, rfl⟩ := (range_operatorEntry i' j' C hΓ hC).ge hg
    exact ⟨_, ⟨a ⊗ₜ b, rfl⟩, key a b⟩

/-- **The juxtapositions of operators** between two pairs of words are the image of the parabolic
inclusion between the idempotents of the two concatenations. -/
noncomputable def juxtOperatorsEquiv :
    (NonUnitalAlgHom.range (parabolicInclusion (orientedDatum (k := ℝ) Γ) μ ν)).toSubmodule.map
        (LinearMap.mulLeftRight ℝ (idem _ (j.append j'), idem _ (i.append i'))) ≃ₗ[ℝ]
      juxtOperators C (seqWeight μ) (seqWeight ν) (seqWord i, seqWord i')
        (seqWord j, seqWord j') :=
  LinearEquiv.ofInjective ((splitEntry Γ i j i' j').domRestrict _) (by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, a, _, rfl⟩ h
    exact Subtype.ext ((splitEntry_eq_zero_iff i j i' j').1
      ((splitEntry_idem_mul_mul_idem i j i' j' a).symm.trans h))) ≪≫ₗ
  LinearEquiv.ofEq _ _ (by
    rw [LinearMap.range_domRestrict, ← Submodule.map_comp,
      ← map_range_parabolicInclusion i j i' j' C hΓ hC]
    congr 1
    exact LinearMap.ext (splitEntry_idem_mul_mul_idem i j i' j'))

/-- The identification is the representation. -/
theorem juxtOperatorsEquiv_apply (a) :
    (juxtOperatorsEquiv i j i' j' C hΓ hC a).1 = splitEntry Γ i j i' j' a.1 :=
  rfl

end Published3.Links.ParabolicInclusion
