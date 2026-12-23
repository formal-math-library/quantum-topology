import Canon.Lemmas.Links3.Proofs.Alexander.FoxRepresentation
import Canon.Lemmas.TwistedAlexander.Detection.RelatorMap
import Canon.Lemmas.TwistedAlexander.Detection.SquierForm
import Canon.Published3.Alexander.FoxJacobian

/-!
# Fox derivatives at a representation and the Fox Jacobian matrix

Several proofs read the Fox derivatives of words at a representation of the free group: as blocks of
a matrix, as a derivation with given values on the generators, and as chains on the generators.  All
of them are the official Fox Jacobian matrix, with its entries read in a ring of endomorphisms.

## Main results

* `Published3.Links.FoxDetection.foxBlock_eq` and `Published3.Links.FoxDetection.autJacobian_eq`
* `Published3.Links.FoxDetection.wordDerivation_eq` and
  `Published3.Links.FoxDetection.relatorMap_eq`
* `Published3.Links.FoxDetection.relSubmodule_eq`
-/

universe u

open MonoidAlgebra TwistedAlexanderB.Detection

namespace Published3.Links.FoxDetection

section Matrix

variable {ι κ n R : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R]
  (ρ : FreeGroup ι →* Matrix n n R)

/-- **The blocks of the Fox derivatives** of words at a representation by matrices are the entries
of the Fox Jacobian matrix. -/
theorem foxBlock_eq (w : κ → FreeGroup ι) (k : κ) (i : ι) :
    foxBlock ρ (w k) i = foxJacobian ρ w k i :=
  FoxRepresentation.fox_eq ρ (w k) i

/-- **The Fox Jacobian of an endomorphism** of a free group, cut into blocks, is the Fox Jacobian
matrix of the images of the generators. -/
theorem autJacobian_eq (f : FreeGroup ι →* FreeGroup ι) :
    toBlocksEquiv (autJacobian ρ f) = foxJacobian ρ (f ∘ FreeGroup.of) :=
  Matrix.ext fun k i => foxBlock_eq ρ (f ∘ FreeGroup.of) k i

end Matrix

section Derivation

variable {π k V ι κ : Type*} [Group π] [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq ι]
  (ρ : Representation k π V) (q : FreeGroup ι →* π)

/-- A word has only finitely many derivatives that are not zero. -/
theorem finite_support {R : Type*} [Ring R] (φ : FreeGroup ι →* R) (w : FreeGroup ι) :
    (Function.support fun j => MonoidAlgebra.lift ℤ R (FreeGroup ι) φ
      (FreeGroup.foxDerivativeB j (of ℤ (FreeGroup ι) w))).Finite := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [FreeGroup.foxDerivative_one, -of_apply]
  | of i =>
    refine (Set.finite_singleton i).subset fun j hj => ?_
    by_contra h
    simp [FreeGroup.foxDerivative_of_of, Ne.symm h, -of_apply] at hj
  | inv_of i h =>
    refine h.subset fun j hj hj' => hj ?_
    simp only [FreeGroup.foxDerivative_of_inv, map_neg, map_mul, hj', mul_zero, neg_zero]
  | mul u v hu hv =>
    refine (hu.union hv).subset fun j hj => ?_
    by_contra h
    rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at h
    refine hj ?_
    beta_reduce
    rw [FreeGroup.foxDerivative_of_mul, map_add, map_mul, h.1, h.2, mul_zero, add_zero]

/-- **The derivation with the values `v` on the generators** sends a word to the sum of its Fox
derivatives applied to these values. -/
theorem wordDerivation_eq (v : ι → V) (r : κ → FreeGroup ι) (i : κ) :
    wordDerivation ρ q v (r i) =
      ∑ᶠ j, (foxJacobian (ρ.comp q) r i j : Module.End k V) (v j) := by
  let E (w : FreeGroup ι) (j : ι) : Module.End k V :=
    MonoidAlgebra.lift ℤ (Module.End k V) (FreeGroup ι) (ρ.comp q)
      (FreeGroup.foxDerivativeB j (of ℤ (FreeGroup ι) w))
  have hE (w : FreeGroup ι) : (Function.support fun j => E w j (v j)).Finite :=
    (finite_support (R := Module.End k V) (ρ.comp q) w).subset fun j hj hj' =>
      hj (LinearMap.congr_fun hj' (v j))
  suffices ∀ w, wordDerivation ρ q v w = ∑ᶠ j, E w j (v j) from this (r i)
  intro w
  induction w using FreeGroup.induction_on with
  | C1 => simp [E, wordDerivation_one, FreeGroup.foxDerivative_one, -of_apply]
  | of i =>
    rw [wordDerivation_of, finsum_eq_single _ i]
    · simp [E, FreeGroup.foxDerivative_of_of, -of_apply]
    · intro j hj
      simp [E, FreeGroup.foxDerivative_of_of, hj.symm, -of_apply]
  | inv_of i h =>
    rw [wordDerivation_inv, h, map_finsum _ (hE _), ← finsum_neg_distrib]
    refine finsum_congr fun j => ?_
    simp only [E, FreeGroup.foxDerivative_of_inv, map_neg, map_mul, lift_of]
    rfl
  | mul u w hu hw =>
    have hmul (j : ι) : E (u * w) j = E u j + ρ (q u) * E w j := by
      change MonoidAlgebra.lift ℤ _ _ _ _ = _
      rw [FreeGroup.foxDerivative_of_mul, map_add, map_mul, lift_of]
      rfl
    rw [wordDerivation_mul, hu, hw, map_finsum _ (hE _), ← finsum_add_distrib (hE u)
      ((hE w).subset fun j hj hj' => hj ((congrArg (ρ (q u)) hj').trans (map_zero _)))]
    exact finsum_congr fun j => (LinearMap.congr_fun (hmul j) (v j)).symm

/-- **The linear map of the relators** is the Fox Jacobian matrix. -/
theorem relatorMap_eq (v : ι → V) (r : κ → FreeGroup ι) (i : κ) :
    relatorMap ρ q r v i = ∑ᶠ j, (foxJacobian (ρ.comp q) r i j : Module.End k V) (v j) :=
  wordDerivation_eq ρ q v r i

end Derivation

/-- **The chains of the relators** are spanned by the rows of the Fox Jacobian matrix, in which a
group element acts by its inverse. -/
theorem relSubmodule_eq {k G : Type u} [CommRing k] [Group G] {ι : Type*} [DecidableEq ι]
    (A : Rep.{u} k G) (x : ι → G) (rels : Set (FreeGroup ι)) :
    FoxHomology.relSubmodule A x rels = Submodule.span k {c : ι →₀ A | ∃ (r : rels) (a : A), ∀ i,
      c i = (foxJacobian (FoxRepresentation.rightAction A.ρ x) Subtype.val r i).unop a} := by
  have h := FoxRepresentation.D_eq A.ρ x (LinearMap.id : (ι →₀ A) →ₗ[k] (ι →₀ A))
  refine congrArg (Submodule.span k) (Set.ext fun c => ⟨fun hc => ?_, ?_⟩)
  · obtain ⟨r, hr, a, rfl⟩ := Set.mem_iUnion₂.1 hc
    exact ⟨⟨r, hr⟩, a, (h r).2 a⟩
  · rintro ⟨r, a, hc⟩
    exact Set.mem_iUnion₂.2 ⟨r, r.2, a, Finsupp.ext fun i => ((h r).2 a i).trans (hc i).symm⟩

end Published3.Links.FoxDetection
