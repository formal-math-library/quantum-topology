import Canon.Lemmas.GeometricCanonicalBasis.ActionShift
import Canon.Lemmas.GeometricCanonicalBasis.ContractibleMorphism
import Canon.Lemmas.GeometricCanonicalBasis.LineClassExists
import Canon.Lemmas.GeometricCanonicalBasis.LineClassInvariant
import Canon.Lemmas.GeometricCanonicalBasis.SplitContractible
import Canon.Lemmas.GeometricCanonicalBasis.SplitDemazure
import Canon.Lemmas.GeometricCanonicalBasis.SplitFaithful
import Canon.Lemmas.GeometricCanonicalBasis.SplitSums
import Canon.Lemmas.GeometricCanonicalBasis.SplitSwap
import Canon.Lemmas.GeometricCanonicalBasis.WordSwap

/-!
# The algebra of a quiver acts on the complexes of complete flags

Consider the scheme of the representations with a subrepresentation of dimension vector `d`, and on
it the complexes of the complete flags of the subrepresentation. The polynomials in the classes of
the lines of these flags give morphisms from the constant sheaf to these complexes, on which the
algebra of the quiver acts. If the dimension vector of the representations is large, the polynomials
of small degree act faithfully.

## Main definitions

* `reverseQuiver`: the quiver, with all arrows reversed.

## Main results

* `exists_isQuiverAction_wordComplex`: the action.
-/

universe u

open CategoryTheory AlgebraicGeometry KLRAlgebra MvPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

variable {I Ω : Type u} {out inn : Ω → I}

/-- The quiver with the given arrows, all of them reversed. -/
abbrev reverseQuiver (out inn : Ω → I) : Quiver I := ⟨fun i j => {h // out h = j ∧ inn h = i}⟩

variable [Finite I] [Finite Ω] {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
  {d : I → ℕ}

/-- The algebra of a quiver acts on the complexes of complete flags. -/
theorem exists_isQuiverAction_wordComplex (hℓ : (ℓ : k) ≠ 0) (hloop : ∀ h, out h ≠ inn h)
    {c : I → I → ℤ} (hc : ∀ i, c i i = 2) (hc' : ∀ i j, i ≠ j → c i j =
      -((Nat.card {h // out h = j ∧ inn h = i} + Nat.card {h // out h = i ∧ inn h = j} : ℕ) : ℤ))
    {ν : Multiset I} (hν : ∀ i : Seq ν, ∑ r, flagType (fun r => (i.1 r, 1)) r = d) {N D : ℕ}
    (hN : 3 ≤ N) (hd : ∀ i, d i ≤ N) (hD : Multiset.card ν + D ≤ N)
    {q : ∀ i : Seq ν, flagScheme out inn k (fun _ => N) (wordType (fun i => N - d i) i.1) ⟶
      flagScheme out inn k (fun _ => N) ![fun i => N - d i, d]} (hq : ∀ i, IsWordMap (q i)) :
    ∃ φ : ∀ i, MvPolynomial (Fin (Multiset.card ν)) (PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ]
      ∀ n : ℤ, ShiftedHom (constant ℓ _) (wordComplex ℓ (q i)) n,
      IsQuiverAction φ (reverseQuiver out inn) c ∧
        ∀ i f, f.totalDegree ≤ D → φ i f = 0 → f = 0 := by
  obtain ⟨x, hx, hx'⟩ := LineClass.exists_isNontrivial_isInvariant hℓ (by omega : 2 ≤ N)
    (LineClass.exists_isNontrivial hℓ (by rw [Fintype.card_sum, Fintype.card_fin]; omega))
  choose a ha ha' hV using fun i : Seq ν =>
    exists_isContractible (out := out) (inn := inn) (k := k) (w := i.1) (hν i) hd
  have hagree (i j : Seq ν) : AgreeOnSums (a i ≫ q i) (a j ≫ q j) := fun _ _ _ h h' =>
    comp_comp_eq_of_sum_splitLine_eq ⟨ha i, ha' i⟩ ⟨ha j, ha' j⟩ (hq i).comp_flagMap (hq i).sub_one
      (hq j).comp_flagMap (hq j).sub_one h h'
  have e (i : Seq ν) : (direct ℓ (a i ≫ q i))⟦(Nat.card (ChartIndex out inn
      (wordType (fun i => N - d i) i.1)) : ℤ)⟧ ≅ wordComplex ℓ (q i) :=
    have : IsIso (constantUnit ℓ (a i)) := isIso_constantUnit_of_isContractible hℓ
      (flagMap out inn k _ _ ≫ repSpace out inn k _ ↘ Spec (.of k)) (a i) (hV i)
    have : IsIso (directMap (ℓ := ℓ) (a i) (rfl : a i ≫ q i = _)) := by
      unfold directMap
      infer_instance
    (shiftFunctor _ _).mapIso (asIso (directMap (a i) rfl)).symm
  obtain ⟨φ, hφ, hφ'⟩ := exists_isQuiverAction_shift (Γ := reverseQuiver out inn) (c := c)
    (φ := fun i : Seq ν => splitAction x (a i ≫ q i)) e
    (fun b i => ⟨_, fun f n n' e => LineClass.lineAction_comp _ _ _ _ b f e⟩) fun b i => by
      by_cases h : i.1 (lo b) = i.1 (hi b)
      · obtain ⟨t, ht⟩ := exists_splitAction_demazure hℓ hloop hx hx' hN (hagree i i)
          (a := lo b) (b := hi b) rfl h
        have hi : i.swap b = i := Subtype.ext (funext fun r => by
          simp only [Seq.swap, Function.comp_apply, Equiv.swap_apply_def]
          split_ifs with h₁ h₂
          exacts [h₁ ▸ h.symm, h₂ ▸ h, rfl])
        rw [hi]
        refine ⟨-2, t, by rw [h, hc, sub_eq_add_neg], fun f n n' e => (ht f n n' e).trans ?_⟩
        rw [factorCrossOp, factorOp, if_pos h]
      · obtain ⟨t, ht⟩ := exists_splitAction_swap hx' (a := lo b) (b := hi b) rfl
          (hagree i (i.swap b)) rfl
        refine ⟨_, t, ?_, fun f n n' e => (ht f n n' e).trans ?_⟩
        · have := card_chartIndex_wordType_swap out inn (fun i => N - d i) i.1
            (a := lo b) (b := hi b) rfl
          rw [hc' _ _ h]
          change _ = ((Nat.card (ChartIndex out inn
            (wordType _ (i.1 ∘ Equiv.swap (lo b) (hi b)))) : ℕ) : ℤ) - _
          omega
        · rw [factorCrossOp, factorOp_of_ne _ h]
          simp only [crossFactor, arrowFactor, map_pow, map_sub, aeval_X]
          rfl
  exact ⟨φ, hφ, fun i f hf h => eq_zero_of_splitAction_eq_zero hℓ hx hx' hN (a i ≫ q i)
      (by omega) (hφ' i f h)⟩

end ComparisonTheorems.GeometricCanonicalBasis
