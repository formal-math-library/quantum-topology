import Canon.Lemmas.FurtherTheory.CharacterVariety.LoopSubalgebra

/-!
# A basis of the moduli algebra

The ordered products of entries of the loops contain a basis of the moduli algebra.  Its
coordinates are functionals with classical values: on the ordered products of entries they are the
products of the values of endomorphisms that commute with the morphisms.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_basis_entryProduct`.
-/

open CategoryTheory TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

variable (G q) in
/-- An entry of the matrices on an object of finite rank. -/
abbrev Entry : Type _ :=
  Σ V : FreeLusztigRep G ℂ q, Module.Dual ℂ (Module.End ℂ V.obj.V)

variable (D : RibbonDatum G ℂ q) (g : ℕ)

/-- The ordered product of one entry of each loop. -/
def entryProduct (y : Fin (2 * g) → Entry G q) : moduliAlgebra D g :=
  (List.ofFn fun p => entriesOf (loopMatrix D g (orderedLoop p) (y p).1) (y p).2).prod

/-- **The ordered products have a basis** whose coordinates have classical values. -/
theorem exists_basis_entryProduct : ∃ (κ : Type 1) (B : Module.Basis κ ℂ (moduliAlgebra D g)),
    (∀ i, ∃ y, B i = entryProduct D g y) ∧
    ∀ i, ∃ z : Fin (2 * g) → ∀ U : FreeLusztigRep G ℂ q, Module.End ℂ U.obj.V,
      (∀ p, ∀ ⦃U U' : FreeLusztigRep G ℂ q⦄ (f : U ⟶ U'), f.hom.1 ∘ₗ z p U = z p U' ∘ₗ f.hom.1) ∧
        ∀ y, B.coord i (entryProduct D g y) = ∏ p, (y p).2 (z p (y p).1) := by
  choose κ b V ξ hb using fun p : Fin (2 * g) => exists_basis_loopEntries (D := D) (orderedLoop p)
  let B := (Basis.piTensorProduct b).map
    (LinearEquiv.ofBijective _ (bijective_orderedProduct (D := D)))
  have hB : ∀ j, B j = entryProduct D g fun p => ⟨V p (j p), ξ p (j p)⟩ := fun j => by
    refine (congrArg (orderedProduct D g) (Basis.piTensorProduct_apply b j)).trans ?_
    rw [orderedProduct_tprod]
    simp only [hb, entryProduct]
  refine ⟨_, B, fun j => ⟨_, hB j⟩, fun j => ?_⟩
  choose c hc using fun p => LinearMap.exists_extend ((b p).coord (j p))
  choose z hz hξ using fun p => exists_endomorphisms_of_functional
    (fun f => intertwines_loopMatrix (D := D) (orderedLoop p) f) (c p)
  obtain ⟨χ, hχ⟩ := exists_functional_moduliAlgebra D z hz
  have e : χ = B.coord j := B.ext fun m => by
    have h1 : χ (B m) = ∏ p, (b p).coord (j p) (b p (m p)) := by
      rw [hB]
      refine (hχ _ _).trans (Finset.prod_congr rfl fun p _ => ?_)
      rw [hξ, ← hb]
      exact LinearMap.congr_fun (hc p) (b p (m p))
    have h2 : B.coord j (B m) = (Basis.piTensorProduct b).coord j (Basis.piTensorProduct b m) := by
      simp [B]
    rw [h1, h2, Basis.piTensorProduct_apply, Module.Basis.coord_apply,
      Basis.piTensorProduct_repr_tprod_apply]
    rfl
  exact ⟨z, hz, fun y => (LinearMap.congr_fun e _).symm.trans (hχ _ _)⟩

end FurtherNotions.ModuliAlgebra
