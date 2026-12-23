/-
Root vectors and PBW monomials of a word: the versions of the proofs are the official ones.
-/
import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Symmetries
import Canon.Other.Proofs.QuantumGroup.PBW
import Canon.QuantumGroup.PBW

/-!
# Root vectors and PBW monomials of a word

A proof of this library has its own quantum group `Canon.QuantumGroup R q`, for any root datum `R`
of a Cartan datum, with its own root vectors and PBW monomials of a word `w` in the simple
reflections. The official ones live in `QuantumGroup.Uq k q (RootDatum.rootLattice C)`, the quantum
group of the root lattice. They agree for every Cartan datum, every root datum, every word, every
field `k` and every non-zero `q`: the algebra map that matches the generators takes the official
elements to those of the proof. When `R` is the root lattice, this map is an isomorphism.

## Main definitions

* `Published2.Links.RootVector.toRootDatum C R q`: the map of quantum groups.

## Main statements

* `toOther_bijective`: the Cartan data of the proofs are the official ones.
* `rootVectorE_eq`, `rootVectorF_eq`: the root vectors `E_γ` and `F_γ`.
* `pbwE_eq`, `pbwF_eq`: the monomials in the powers of the root vectors.
* `pbwDividedE_eq`, `pbwDividedF_eq`: the monomials in their divided powers.
-/

noncomputable section

namespace Published2.Links.RootVector

open QuantumGroup

variable {I : Type*} {X : Type*} [AddCommGroup X] {k : Type*} [Field k]

/-- Every Cartan datum of the proofs is the reading of one official Cartan datum, so a statement
about `C.toOther` for all official `C` is about all Cartan data of the proofs. -/
theorem toOther_bijective :
    Function.Bijective (CartanDatum.toOther : CartanDatum I → Canon.CartanDatum I) :=
  ⟨fun ⟨a, d, _, _, _, _⟩ ⟨b, e, _, _, _, _⟩ h => by
    obtain rfl : a = b := congrArg Canon.CartanDatum.a h
    obtain rfl : d = e := congrArg Canon.CartanDatum.d h
    rfl,
    fun D => ⟨⟨D.a, D.d, D.a_self, fun _ _ h => D.a_nonpos h, D.d_pos, D.symmetrizable⟩, rfl⟩⟩

section Evaluation

variable {C : CartanDatum I} (R : Canon.RootDatum C.toOther X) {B : Type*} [Ring B] [Algebra k B]

/-- The value of the free algebra of the proofs at elements of an algebra. -/
private def evalProof (e f : I → B) (κ : X → B) : R.QuantumGroupFree k →ₐ[k] B :=
  FreeAlgebra.lift k (Sum.elim e (Sum.elim f κ))

/-- The value of the official free algebra at the same elements. -/
private def evalOfficial (e f : I → B) (κ : X → B) : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) →ₐ[k] B :=
  FreeAlgebra.lift k (Sum.elim e (Sum.elim f
    (Sum.elim (fun i => κ (R.root i)) fun i => κ (-R.root i))))

/-- The powers of the values of a multiplicative family. -/
private theorem pow_eq {κ : X → B} (h0 : κ 0 = 1) (hadd : ∀ x y, κ x * κ y = κ (x + y))
    (x : X) (n : ℕ) : κ x ^ n = κ (n • x) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, h0]
  | succ n ih => rw [pow_succ, ih, hadd, succ_nsmul]

/-- A multiple as the difference of its parts. -/
private theorem toNat_smul_add_neg (n : ℤ) (x : X) :
    (-n).toNat • x + -(n.toNat • x) = -(n • x) := by
  rcases le_total 0 n with h | h
  · lift n to ℕ using h
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    simp

/-- A multiple as the difference of its parts. -/
private theorem neg_toNat_smul_add (n : ℤ) (x : X) :
    -((-n).toNat • x) + n.toNat • x = n • x := by
  rw [← neg_inj, neg_add, neg_neg, toNat_smul_add_neg]

/-- The coefficients of the two formulas for the braid operators. -/
private theorem coeff_smul (v : kˣ) (c : k) (m n : ℕ) (b : B) :
    c • (QuantumGroup.qFactorial v m)⁻¹ • (QuantumGroup.qFactorial v n)⁻¹ • b =
      (c / (Canon.qFactorial v n * Canon.qFactorial v m)) • b := by
  rw [smul_smul, smul_smul, otherQFactorial_eq, otherQFactorial_eq, div_eq_mul_inv, mul_inv_rev,
    mul_assoc]

variable [DecidableEq I] (q : kˣ)

/-- A value after an official braid operator is the value at the images of the generators under
the braid operator of the proofs. -/
private theorem evalOfficial_braidSubst {κ : X → B} (h0 : κ 0 = 1)
    (hadd : ∀ x y, κ x * κ y = κ (x + y)) (e f : I → B) (i : I)
    (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    evalOfficial R e f κ (braidSubst k q C i x) =
      evalOfficial R
        (fun j => evalProof R e f κ (R.braidLift q i (FreeAlgebra.ι k (Sum.inl j))))
        (fun j => evalProof R e f κ (R.braidLift q i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
        (fun γ => κ (R.reflection i γ)) x := by
  refine AlgHom.congr_fun (φ₁ := (evalOfficial R e f κ).comp (braidSubst k q C i)) ?_ x
  refine FreeAlgebra.hom_ext (funext fun s => ?_)
  rcases s with j | j | j | j
  · by_cases h : j = i
    · subst h
      simp [evalOfficial, evalProof, braidSubst, Canon.RootDatum.braidLift]
    · simp [evalOfficial, evalProof, braidSubst, Canon.RootDatum.braidLift, h, dividedPowerB,
        Ring.inverse_eq_inv', coeff_smul]
  · by_cases h : j = i
    · subst h
      simp [evalOfficial, evalProof, braidSubst, Canon.RootDatum.braidLift]
    · simp [evalOfficial, evalProof, braidSubst, Canon.RootDatum.braidLift, h, dividedPowerB,
        Ring.inverse_eq_inv', coeff_smul]
  · simp [evalOfficial, braidSubst, pow_eq h0 hadd, hadd, R.reflection_apply, R.coroot_root,
      add_assoc, toNat_smul_add_neg, sub_eq_add_neg]
  · simp [evalOfficial, braidSubst, pow_eq h0 hadd, hadd, R.reflection_apply, R.coroot_root,
      add_assoc, neg_toNat_smul_add, sub_eq_add_neg]

/-- A value after a braid operator of the proofs is the value at the images of the generators. -/
private theorem evalProof_braidLift (e f : I → B) (κ : X → B) (i : I) (x : R.QuantumGroupFree k) :
    evalProof R e f κ (R.braidLift q i x) =
      evalProof R
        (fun j => evalProof R e f κ (R.braidLift q i (FreeAlgebra.ι k (Sum.inl j))))
        (fun j => evalProof R e f κ (R.braidLift q i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
        (fun γ => κ (R.reflection i γ)) x := by
  refine AlgHom.congr_fun (φ₁ := (evalProof R e f κ).comp (R.braidLift q i)) ?_ x
  refine FreeAlgebra.hom_ext (funext fun s => ?_)
  rcases s with j | j | γ
  · simp [evalProof]
  · simp [evalProof]
  · simp [evalProof, Canon.RootDatum.braidLift]

/-- The braid operators of a word have the same values in the two free algebras. -/
private theorem evalProof_braidWord (w : List I) (s : I ⊕ I) : ∀ (e f : I → B) {κ : X → B},
    κ 0 = 1 → (∀ x y, κ x * κ y = κ (x + y)) →
    evalProof R e f κ (R.braidWord q w
        (FreeAlgebra.ι k (Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)) s))) =
      evalOfficial R e f κ (w.foldr (fun i x => braidSubst k q C i x)
        (FreeAlgebra.ι k (Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)) s))) := by
  induction w with
  | nil =>
    intro e f κ _ _
    rcases s with j | j <;> simp [Canon.RootDatum.braidWord, evalProof, evalOfficial]
  | cons i w ih =>
    intro e f κ h0 hadd
    rw [List.foldr_cons, evalOfficial_braidSubst R q h0 hadd, ← ih _ _ (by rw [map_zero, h0])
      fun x y => by rw [hadd, map_add], ← evalProof_braidLift]
    rfl

end Evaluation

variable (C : CartanDatum I) (R : Canon.RootDatum C.toOther X) (q : kˣ)

/-- The official quantum group of the root lattice mapped to the quantum group of the proofs for
any root datum of the same Cartan datum: `E_i ↦ E_i`, `F_i ↦ F_i` and `K_μ ↦ K_μ`, the element `μ`
of the root lattice being read in the lattice of the root datum. -/
def toRootDatum : Uq k q (RootDatum.rootLattice C) →ₐ[k] Canon.QuantumGroup R q :=
  (Canon.QuantumGroup.fromRootLattice R q).comp (Uq.toOther C q)

/-- The image of `E_i`. -/
@[simp]
theorem toRootDatum_E (i : I) :
    toRootDatum C R q (Uq.E k q (RootDatum.rootLattice C) i) = Canon.QuantumGroup.E i := by
  simp [toRootDatum]

/-- The image of `F_i`. -/
@[simp]
theorem toRootDatum_F (i : I) :
    toRootDatum C R q (Uq.F k q (RootDatum.rootLattice C) i) = Canon.QuantumGroup.F i := by
  simp [toRootDatum]

/-- The image of `K_μ`. -/
@[simp]
theorem toRootDatum_K (μ : I →₀ ℤ) :
    toRootDatum C R q (Uq.K k q (RootDatum.rootLattice C) μ) =
      Canon.QuantumGroup.K (R.rootHom μ) := by
  simp [toRootDatum]

/-- For the root lattice itself the map is the isomorphism of the two quantum groups. -/
theorem toRootDatum_rootLattice (x : Uq k q (RootDatum.rootLattice C)) :
    toRootDatum C C.toOther.rootLattice q x = Uq.otherEquiv C q x := by
  refine AlgHom.congr_fun (φ₂ := (Uq.otherEquiv C q).toAlgHom) (Uq.hom_ext ?_ ?_ ?_) x
  · simp
  · simp
  · intro μ
    have h : C.toOther.rootLattice.rootHom μ = μ := by
      induction μ using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, ha, hb]
      | single i n => simp [Canon.CartanDatum.rootLattice]
    simp [h]

/-- The quotient map of the proofs is a value of the free algebra. -/
private theorem mk_eq (x : R.QuantumGroupFree k) :
    Canon.QuantumGroup.mk R q x =
      evalProof R Canon.QuantumGroup.E Canon.QuantumGroup.F Canon.QuantumGroup.K x := by
  refine AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun s => ?_)) x
  rcases s with i | i | γ <;> simp [evalProof] <;> rfl

/-- The map takes values at the official generators to values at those of the proofs. -/
private theorem toRootDatum_lift (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    toRootDatum C R q (FreeAlgebra.lift k (Sum.elim (Uq.E k q (RootDatum.rootLattice C))
        (Sum.elim (Uq.F k q (RootDatum.rootLattice C))
          (Sum.elim (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
            fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))))) x) =
      evalOfficial R Canon.QuantumGroup.E Canon.QuantumGroup.F Canon.QuantumGroup.K x := by
  refine AlgHom.congr_fun (φ₁ := (toRootDatum C R q).comp (FreeAlgebra.lift k _))
    (FreeAlgebra.hom_ext (funext fun s => ?_)) x
  rcases s with i | i | i | i <;> simp [evalOfficial]

variable [DecidableEq I] (w : List I)

/-- **Root vectors.** For every root datum of a Cartan datum and every word, the root vectors
`E_γ` of the proofs are the images of the official ones. -/
theorem rootVectorE_eq (r : Fin w.length) :
    Canon.QuantumGroup.rootVectorE R q w r = toRootDatum C R q (Uq.posRootVector k q C w r) := by
  rw [Canon.QuantumGroup.rootVectorE, mk_eq]
  exact (evalProof_braidWord R q _ (Sum.inl _) _ _ Canon.QuantumGroup.K_zero
    Canon.QuantumGroup.K_mul_K).trans (toRootDatum_lift C R q _).symm

/-- **Root vectors.** For every root datum of a Cartan datum and every word, the root vectors
`F_γ` of the proofs are the images of the official ones. -/
theorem rootVectorF_eq (r : Fin w.length) :
    Canon.QuantumGroup.rootVectorF R q w r = toRootDatum C R q (Uq.negRootVector k q C w r) := by
  rw [Canon.QuantumGroup.rootVectorF, mk_eq]
  exact (evalProof_braidWord R q _ (Sum.inr _) _ _ Canon.QuantumGroup.K_zero
    Canon.QuantumGroup.K_mul_K).trans (toRootDatum_lift C R q _).symm

/-- **PBW monomials.** For every root datum and every word, the ordered monomial
`E_1 ^ m_1 ⋯ E_t ^ m_t` in the root vectors of the proofs is the image of the official one. -/
theorem pbwE_eq (m : Fin w.length → ℕ) :
    Canon.QuantumGroup.pbwE R q w m = toRootDatum C R q (Uq.posPBWMonomial k q C w m) := by
  simp only [Canon.QuantumGroup.pbwE, Uq.posPBWMonomial, map_list_prod, List.map_ofFn,
    rootVectorE_eq, Function.comp_def, map_pow]

/-- **PBW monomials.** For every root datum and every word, the ordered monomial
`F_t ^ n_t ⋯ F_1 ^ n_1` in the root vectors of the proofs is the image of the official one. -/
theorem pbwF_eq (n : Fin w.length → ℕ) :
    Canon.QuantumGroup.pbwF R q w n = toRootDatum C R q (Uq.negPBWMonomial k q C w n) := by
  simp only [Canon.QuantumGroup.pbwF, Uq.negPBWMonomial, map_list_prod, List.map_reverse,
    List.map_ofFn, rootVectorF_eq, Function.comp_def, map_pow]

/-- **PBW monomials.** For every root datum and every word, the ordered monomial
`E_t^(n_t) ⋯ E_1^(n_1)` in the divided powers of the root vectors of the proofs is the image of the
official one. -/
theorem pbwDividedE_eq (n : Fin w.length → ℕ) :
    Canon.QuantumGroup.pbwDividedE R q w n =
      toRootDatum C R q (Uq.posDividedMonomial k q C w n) := by
  simp only [Canon.QuantumGroup.pbwDividedE, Uq.posDividedMonomial, map_list_prod,
    List.map_reverse, List.map_ofFn, rootVectorE_eq, Function.comp_def, dividedPowerB, map_smul,
    map_pow, Ring.inverse_eq_inv', otherQFactorial_eq, CartanDatum.toOther_d]

/-- **PBW monomials.** For every root datum and every word, the ordered monomial
`F_t^(n_t) ⋯ F_1^(n_1)` in the divided powers of the root vectors of the proofs is the image of the
official one. -/
theorem pbwDividedF_eq (n : Fin w.length → ℕ) :
    Canon.QuantumGroup.pbwDividedF R q w n =
      toRootDatum C R q (Uq.negDividedMonomial k q C w n) := by
  simp only [Canon.QuantumGroup.pbwDividedF, Uq.negDividedMonomial, map_list_prod,
    List.map_reverse, List.map_ofFn, rootVectorF_eq, Function.comp_def, dividedPowerB, map_smul,
    map_pow, Ring.inverse_eq_inv', otherQFactorial_eq, CartanDatum.toOther_d]

end Published2.Links.RootVector
