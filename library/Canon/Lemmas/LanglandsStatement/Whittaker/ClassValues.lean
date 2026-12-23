import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacter

/-!
# The value of a functional at the class of a point

Let a functional of the sections of `L_α` over the overlap of two charts vanish on the Čech
differences only. If it has the value `s` at the class of a point of `Bun_{N,F}` and the value one
at a section `c`, the class is `s c`.

## Main results

* `LanglandsStatement.HasClassValue.hasClass`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open AlgebraicGeometry.Scheme.Modules (sectionRes)
open scoped TensorProduct

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup C} {α : X} {a : H ⧸ P.borel} {U₀ U₁ : C.left.Opens}
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {A : BunUnipotentPoint P C F}

/-- Numbers move from a section to its multiple. -/
theorem scaledFunction_algebraMap_smul (s : A.borel.algebra) {U : C.left.Opens} (b : k)
    (p : Γ(F.associatedBundle (FDComod.character k α), U)) :
    scaledFunction A s U ((show Γ(C.left, U) from algebraMap k (overSections C.hom U) b) • p) =
      scaledFunction A (b • s) U p := by
  unfold scaledFunction
  rw [lineFunction_smul, toTotal_algebraMap, map_mul, AlgHom.commutes, ← Algebra.smul_def,
    mul_smul_comm, map_smul, smul_mul_assoc]

/-- Multiples add. -/
theorem scaledFunction_sum {n : ℕ} (s : Fin n → A.borel.algebra) (U : C.left.Opens)
    (p : Γ(F.associatedBundle (FDComod.character k α), U)) :
    scaledFunction A (∑ j, s j) U p = ∑ j, scaledFunction A (s j) U p := by
  unfold scaledFunction
  rw [map_sum, Finset.sum_mul]

include hinj hr in
/-- Crossed functions moved by multiples of sections are crossed. -/
theorem isCrossed_add_sum {U : C.left.Opens} {f : borelFunctions A U}
    (hf : A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U) f)
    {n : ℕ} (s : Fin n → A.borel.algebra)
    (p : Fin n → Γ(F.associatedBundle (FDComod.character k α), U)) :
    A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U)
      (f + ∑ j, scaledFunction A (s j) U (p j)) := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using hf
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, add_left_comm, add_comm]
    refine ih.add_twisted ?_
    unfold scaledFunction
    rw [scalarFunctions_eq_toTotal]
    exact (isTwisted_pullFixed_lineFunction A hinj hr _).toTotal_mul _

include hinj hr in
/-- **The value of a functional at the class of a point is its multiple of a section**, if the
functional vanishes on the Čech differences only and is one at the section. -/
theorem HasClassValue.hasClass {l : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁) → k}
    {s : A.borel.algebra}
    (hs : HasClassValue (r (AddMonoidAlgebra.single α 1)) a U₀ U₁ l A s)
    {c : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)}
    (hl : ∀ x, ∃ p q, sectionRes _ inf_le_left p - sectionRes _ inf_le_right q =
      x - (show Γ(C.left, U₀ ⊓ U₁) from algebraMap k (overSections C.hom (U₀ ⊓ U₁)) (l x)) • c) :
    HasClass (r (AddMonoidAlgebra.single α 1)) a U₀ U₁ c A s := by
  obtain ⟨f₀, f₁, n, x, t, hf₀, hf₁, hf, rfl⟩ := hs
  choose p q hpq using fun j ↦ hl (x j)
  refine ⟨f₀ + ∑ j, scaledFunction A (t j) U₀ (-p j), f₁ + ∑ j, scaledFunction A (t j) U₁ (-q j),
    isCrossed_add_sum hinj hr hf₀ t _, isCrossed_add_sum hinj hr hf₁ t _, ?_⟩
  have hx (j : Fin n) : scaledFunction A (t j) (U₀ ⊓ U₁) (x j) =
      scaledFunction A (t j) _ (sectionRes _ inf_le_left (p j)) +
        scaledFunction A (t j) _ (-sectionRes _ inf_le_right (q j)) +
          scaledFunction A (l (x j) • t j) _ c := by
    rw [← scaledFunction_algebraMap_smul, ← scaledFunction_add, ← scaledFunction_add]
    exact congrArg _ ((sub_eq_iff_eq_add.1 (hpq j).symm).trans
      (congrArg (· + _) (sub_eq_add_neg _ _)))
  change _ = ∑ j, scaledFunction A (t j) (U₀ ⊓ U₁) (x j) at hf
  change _ = scaledFunction A (∑ j, l (x j) • t j) (U₀ ⊓ U₁) c
  have hneg {s : A.borel.algebra} {U : C.left.Opens}
      (p : Γ(F.associatedBundle (FDComod.character k α), U)) :
      scaledFunction A s U (-p) = -scaledFunction A s U p := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← scaledFunction_add, neg_add_cancel]
    unfold scaledFunction
    rw [lineFunction_zero, map_zero, mul_zero]
  have e₀ (j : Fin n) := totalRes_scaledFunction A (t j) (inf_le_left : U₀ ⊓ U₁ ≤ U₀) (p j)
  have e₁ (j : Fin n) := totalRes_scaledFunction A (t j) (inf_le_right : U₀ ⊓ U₁ ≤ U₁) (q j)
  rw [map_add, map_add, map_sum, map_sum, add_sub_add_comm, hf, scaledFunction_sum]
  simp only [hx, hneg, map_neg, e₀, e₁, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

end LanglandsStatement

end
