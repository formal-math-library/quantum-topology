import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Value
import Canon.OblomkovRozansky.Generators
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ExteriorMonomials

/-!
# The Koszul matrix of a value of the Knörrer functor

If a factorization on the reduced space has the differential of a Koszul matrix, then so has its
value under the Knörrer functor.  The matrix gets a row for each entry of `Ad_{g₁}⁻¹ X` below the
diagonal, with the entry of `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` at the transposed place as second column.

## Main definitions

* `FurtherNotions.KnorrerMatrix.joinRoots`: pairs of sets of roots as sets of roots of two copies.

## Main results

* `FurtherNotions.KnorrerMatrix.exists_joined_basis`: the basis of the value.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory FurtherTheory.ExteriorMonomial
open LinearAlgebraicGroup (regularFunctions)
open scoped TensorProduct symmDiff

namespace FurtherNotions.KnorrerMatrix

variable {n : ℕ}

/-! ### Sets of roots -/

/-- The roots of two copies. -/
def sumRoots : Root n 1 ⊕ Root n 1 ≃ Root n 2 where
  toFun := Sum.elim (fun a => a.moveTo 0) fun a => a.moveTo 1
  invFun b := if b.copy = 0 then .inl (b.moveTo 0) else .inr (b.moveTo 0)
  left_inv := by
    rintro (a | a)
    · exact congrArg Sum.inl (Root.ext' (Subsingleton.elim _ _) rfl rfl)
    · exact congrArg Sum.inr (Root.ext' (Subsingleton.elim _ _) rfl rfl)
  right_inv b := by
    rcases Fin.exists_fin_two.1 ⟨b.copy, rfl⟩ with h | h
    · simp only [h]
      exact Root.ext' h.symm rfl rfl
    · simp only [h]
      exact Root.ext' h.symm rfl rfl

/-- A sum over the roots of two copies is the sum over those of the first copy and those of the
second. -/
theorem sum_roots {M : Type*} [AddCommMonoid M] (f : Root n 2 → M) :
    ∑ k, f k = ∑ a : Root n 1, f (a.moveTo 0) + ∑ a : Root n 1, f (a.moveTo 1) :=
  (Fintype.sum_equiv sumRoots (fun x => f (sumRoots x)) f fun _ => rfl).symm.trans
    (Fintype.sum_sum_type _)

/-- A root moved to a copy and back to the only copy is the same root. -/
theorem moveTo_moveTo (a : Root n 1) (k : Fin 2) : (a.moveTo k).moveTo (0 : Fin 1) = a :=
  Root.ext' (Subsingleton.elim _ _) rfl rfl

/-- Two sets of roots as a set of roots of two copies. -/
def joinRoots : Finset (Root n 1) × Finset (Root n 1) ≃ Finset (Root n 2) where
  toFun A := A.1.image (fun a => a.moveTo 0) ∪ A.2.image fun a => a.moveTo 1
  invFun C :=
    (Finset.univ.filter fun a => a.moveTo 0 ∈ C, Finset.univ.filter fun a => a.moveTo 1 ∈ C)
  left_inv A := by
    refine Prod.ext (Finset.ext fun a => ?_) (Finset.ext fun a => ?_) <;>
      simp [moveTo_mem_image_iff, moveTo_moveTo, -Finset.mem_image]
  right_inv C := by
    ext b
    have e : ∀ k, b.copy = k → (b.moveTo (0 : Fin 1)).moveTo k = b := fun _ h => h ▸ rfl
    rcases Fin.exists_fin_two.1 ⟨b.copy, rfl⟩ with h | h <;>
      simp [moveTo_mem_image_iff, h, e _ h, -Finset.mem_image]

/-- The roots of the first copy in the joined set are those of `A`. -/
theorem moveTo_zero_mem_joinRoots {A B : Finset (Root n 1)} {a : Root n 1} :
    a.moveTo 0 ∈ joinRoots (A, B) ↔ a ∈ A := by
  simp [joinRoots, moveTo_mem_image_iff, moveTo_moveTo, -Finset.mem_image]

/-- The roots of the second copy in the joined set are those of `B`. -/
theorem moveTo_one_mem_joinRoots {A B : Finset (Root n 1)} {a : Root n 1} :
    a.moveTo 1 ∈ joinRoots (A, B) ↔ a ∈ B := by
  simp [joinRoots, moveTo_mem_image_iff, moveTo_moveTo, -Finset.mem_image]

/-- Sets of roots of two copies are equal if they have the same roots in either copy. -/
theorem joinRoots_ext {C D : Finset (Root n 2)}
    (h₀ : ∀ a : Root n 1, a.moveTo 0 ∈ C ↔ a.moveTo 0 ∈ D)
    (h₁ : ∀ a : Root n 1, a.moveTo 1 ∈ C ↔ a.moveTo 1 ∈ D) : C = D :=
  joinRoots.symm.injective (Prod.ext (Finset.ext fun a => by simpa [joinRoots] using h₀ a)
    (Finset.ext fun a => by simpa [joinRoots] using h₁ a))

/-- Two roots moved to the same copy are equal exactly if they were equal. -/
theorem moveTo_inj {a b : Root n 1} {k : Fin 2} : (a.moveTo k : Root n 2) = b.moveTo k ↔ a = b :=
  (Root.moveTo_strictMono k).injective.eq_iff

/-- Roots in different copies are different. -/
theorem moveTo_ne {a b : Root n 1} {k l : Fin 2} (h : k ≠ l) :
    (a.moveTo k : Root n 2) ≠ b.moveTo l :=
  fun e => h (congrArg Root.copy e)

/-- Adding or removing a root of the first copy changes the first set alone. -/
theorem joinRoots_symmDiff_zero (A B : Finset (Root n 1)) (a : Root n 1) :
    joinRoots (A, B) ∆ {a.moveTo 0} = joinRoots (A ∆ {a}, B) := by
  refine joinRoots_ext (fun b => ?_) fun b => ?_ <;>
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, moveTo_zero_mem_joinRoots,
      moveTo_one_mem_joinRoots, moveTo_inj, moveTo_ne one_ne_zero]
  tauto

/-- Adding or removing a root of the second copy changes the second set alone. -/
theorem joinRoots_symmDiff_one (A B : Finset (Root n 1)) (a : Root n 1) :
    joinRoots (A, B) ∆ {a.moveTo 1} = joinRoots (A, B ∆ {a}) := by
  refine joinRoots_ext (fun b => ?_) fun b => ?_ <;>
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, moveTo_zero_mem_joinRoots,
      moveTo_one_mem_joinRoots, moveTo_inj, moveTo_ne zero_ne_one]
  tauto

/-- The joined set is the union of the copies of the two sets. -/
theorem joinRoots_apply (A B : Finset (Root n 1)) :
    joinRoots (A, B) = A.image (fun a => a.moveTo 0) ∪ B.image fun a => a.moveTo 1 :=
  rfl

/-- The cardinality of the joined set is the sum of those of the two sets. -/
theorem card_joinRoots (A B : Finset (Root n 1)) : (joinRoots (A, B)).card = A.card + B.card := by
  rw [joinRoots_apply,
    Finset.card_union_of_disjoint (disjoint_images A B),
    Finset.card_image_of_injective _ (Root.moveTo_strictMono 0).injective,
    Finset.card_image_of_injective _ (Root.moveTo_strictMono 1).injective]

/-- A product over the joined set is the product over the first set times that over the second. -/
theorem prod_joinRoots {M : Type*} [CommMonoid M] (g : Root n 2 → M) (A B : Finset (Root n 1)) :
    ∏ k ∈ joinRoots (A, B), g k = (∏ a ∈ A, g (a.moveTo 0)) * ∏ a ∈ B, g (a.moveTo 1) := by
  rw [joinRoots_apply, Finset.prod_union (disjoint_images A B),
    Finset.prod_image (Root.moveTo_strictMono 0).injective.injOn,
    Finset.prod_image (Root.moveTo_strictMono 1).injective.injOn]

/-- The roots of the first copy come before those of the second, so that shuffling them has the sign
`1`. -/
theorem shuffle_images (A B : Finset (Root n 1)) :
    Forms.shuffle (A.image fun a => (a.moveTo 0 : Root n 2))
      (B.image fun a => (a.moveTo 1 : Root n 2)) = 1 :=
  Forms.shuffle_of_forall_lt (by
    simp only [Finset.forall_mem_image]
    exact fun x _ y _ => Root.moveTo_zero_lt_moveTo_one x y)

/-- Moving a root of the first copy into the joined set has the same sign as moving it into the
first set. -/
theorem shuffle_joinRoots_zero (A B : Finset (Root n 1)) (a : Root n 1) :
    Forms.shuffle {a.moveTo 0} (joinRoots (A, B)) = Forms.shuffle {a} A := by
  rw [joinRoots_apply, Forms.shuffle_union_right _ (disjoint_images A B),
    ← Finset.image_singleton (fun a : Root n 1 => (a.moveTo 0 : Root n 2)), shuffle_images, mul_one,
    Forms.shuffle_image (Root.moveTo_strictMono 0)]

/-- Moving a root of the second copy into the joined set has the sign of moving it into the second
set, times `-1` for each root of the first set. -/
theorem shuffle_joinRoots_one (A B : Finset (Root n 1)) (a : Root n 1) :
    Forms.shuffle {a.moveTo 1} (joinRoots (A, B)) = (-1) ^ A.card * Forms.shuffle {a} B := by
  rw [joinRoots_apply, Forms.shuffle_union_right _ (disjoint_images A B),
    ← Finset.image_singleton (fun a : Root n 1 => (a.moveTo 1 : Root n 2)),
    Forms.shuffle_image (Root.moveTo_strictMono 1), Forms.shuffle_comm (disjoint_images A {a}),
    shuffle_images, mul_one, Finset.card_image_of_injective _ (Root.moveTo_strictMono 0).injective,
    Finset.card_image_of_injective _ (Root.moveTo_strictMono 1).injective, Finset.card_singleton,
    mul_one]

/-! ### The value as a product -/

variable {E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
  {P : MixedFactorization (configurationSpace n 2) (potential n)}

/-- A basis on which `E` has the differential of a Koszul matrix gives such a basis of the value,
the product of an exterior algebra with `E`.  Its first rows are those of the entries of
`Ad_{g₁}⁻¹ X` below the diagonal. -/
theorem exists_joined_basis
    {gens : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier}
    (hdiff : ∀ z ω w, P.diff ∅ z (gens (ω ⊗ₜ w)) = gens (exteriorPair (knorrerColumns z) ω ⊗ₜ w +
      CliffordAlgebra.involute ω ⊗ₜ E.diff ∅ (reducedPart z) w))
    (hsign : ∀ ω w, P.sign (gens (ω ⊗ₜ w)) = gens (CliffordAlgebra.involute ω ⊗ₜ E.sign w))
    (hrep : ∀ h ω w, P.rep h (gens (ω ⊗ₜ w)) = gens (ExteriorAlgebra.map (LinearMap.mulLeft ℂ
      fun a => (((normalWeight a h)⁻¹ : ℂˣ) : ℂ)) ω ⊗ₜ E.rep ((), h.2) w))
    {e : Module.Basis (Finset (Root n 1)) ℂ E.carrier}
    {row col : Root n 1 → ReducedPoint n → ℂ} {w : Root n 1 → StrongGroup Unit n 2 → ℂˣ}
    {w₀ : StrongGroup Unit n 2 → ℂˣ} {p₀ : ℕ}
    (he : ∀ h A, E.rep h (e A) = ((w₀ (strongProj Unit n 2 h) *
      ∏ k ∈ A, w k (strongProj Unit n 2 h) : ℂˣ) : ℂ) • e A)
    (hs : ∀ A, E.sign (e A) = (-1 : ℂ) ^ (p₀ + A.card) • e A)
    (hd : ∀ z A A', e.repr (E.diff ∅ z (e A)) A' =
      koszulCoeff row z A A' + koszulCoeff col z A' A)
    {row' col' : Root n 2 → ConfigPoint n 2 → ℂ}
    {w' : Root n 2 → StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ}
    (hrow₀ : ∀ (a : Root n 1) z, row' (a.moveTo 0) z = slicedMatrix z a.col a.row)
    (hrow₁ : ∀ (a : Root n 1) z, row' (a.moveTo 1) z = row a (reducedPart z))
    (hcol₀ : ∀ (a : Root n 1) z, col' (a.moveTo 0) z = dualMatrix z a.row a.col)
    (hcol₁ : ∀ (a : Root n 1) z, col' (a.moveTo 1) z = col a (reducedPart z))
    (hw₀ : ∀ (a : Root n 1) h, w' (a.moveTo 0) (strongProj _ n 2 h) = (normalWeight a h)⁻¹)
    (hw₁ : ∀ (a : Root n 1) h, w' (a.moveTo 1) (strongProj _ n 2 h) =
      w a (strongProj Unit n 2 ((), h.2))) :
    ∃ b : Module.Basis (Finset (Root n 2)) ℂ P.carrier,
      (∀ h C, P.rep h (b C) = ((w₀ (strongProj Unit n 2 ((), h.2)) *
        ∏ k ∈ C, w' k (strongProj _ n 2 h) : ℂˣ) : ℂ) • b C) ∧
      (∀ C, P.sign (b C) = (-1 : ℂ) ^ (p₀ + C.card) • b C) ∧
      ∀ z C C', b.repr (P.diff ∅ z (b C)) C' =
        koszulCoeff (S := configurationSpace n 2) row' z C C' +
          koszulCoeff (S := configurationSpace n 2) col' z C' C := by
  let θ := (Pi.basisFun ℂ (Root n 1)).ExteriorAlgebra
  let b : Module.Basis (Finset (Root n 2)) ℂ P.carrier :=
    ((θ.tensorProduct e).map gens).reindex joinRoots
  have hb : ∀ A B, b (joinRoots (A, B)) = gens (θ A ⊗ₜ e B) := fun A B => by
    simp [b, Module.Basis.tensorProduct_apply]
  refine ⟨b, fun h C => ?_, fun C => ?_, fun z C C' => ?_⟩
  · obtain ⟨⟨A, B⟩, rfl⟩ := joinRoots.surjective C
    rw [hb, hrep, map_basis _ (c := fun a => (((normalWeight a h)⁻¹ : ℂˣ) : ℂ)) (fun k => ?_), he,
      TensorProduct.smul_tmul_smul, map_smul, prod_joinRoots]
    · simp only [hw₀, hw₁, Units.val_mul, Units.coe_prod]
      congr 1
      ring
    · funext j
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
  · obtain ⟨⟨A, B⟩, rfl⟩ := joinRoots.surjective C
    rw [hb, hsign, hs, card_joinRoots,
      show θ A = (Pi.basisFun ℂ (Root n 1)).ExteriorAlgebra A from rfl, involute_basis,
      TensorProduct.smul_tmul_smul, map_smul]
    congr 1
    ring
  · obtain ⟨⟨A, B⟩, rfl⟩ := joinRoots.surjective C
    have hE : E.diff ∅ (reducedPart z) (e B) = ∑ k, (Forms.shuffle {k} B *
        if k ∈ B then row k (reducedPart z) else col k (reducedPart z)) • e (B ∆ {k}) :=
      e.repr.injective (Finsupp.ext fun B' => (hd _ B B').trans
        (repr_koszul (S := reducedSpace n) e row col (reducedPart z) B B').symm)
    have hP : P.diff ∅ z (b (joinRoots (A, B))) = ∑ k, (Forms.shuffle {k} (joinRoots (A, B)) *
        if k ∈ joinRoots (A, B) then row' k z else col' k z) • b (joinRoots (A, B) ∆ {k}) := by
      rw [hb, hdiff, hE, exteriorPair_apply, koszul_monomial, involute_basis, sum_roots]
      simp only [joinRoots_symmDiff_zero, joinRoots_symmDiff_one, hb, shuffle_joinRoots_zero,
        shuffle_joinRoots_one, moveTo_zero_mem_joinRoots, moveTo_one_mem_joinRoots,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_add, map_sum,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, smul_smul]
      refine congrArg₂ _ (Finset.sum_congr rfl fun a _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)
      · exact congrArg (fun c => (_ * c) • _) (if_congr Iff.rfl (hrow₀ a z).symm (hcol₀ a z).symm)
      · rw [mul_comm, mul_assoc]
        exact congrArg (fun c => (_ * (_ * c)) • _)
          (if_congr Iff.rfl (hrow₁ a z).symm (hcol₁ a z).symm)
    exact (congrArg (fun v => b.repr v C') hP).trans
      (repr_koszul (S := configurationSpace n 2) b row' col' z _ C')

end FurtherNotions.KnorrerMatrix
