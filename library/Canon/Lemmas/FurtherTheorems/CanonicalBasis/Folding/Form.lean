import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Trace

/-!
# The traces of the rotation and Lusztig's form

The products of crossings between two words of fibres that do not change under the rotation are the
terms of the expansion of Lusztig's form of the datum on the words below. So the traces of the
rotation are the coefficients of the form.

* `FurtherTheorems.CanonicalBasis.trace_rotateHoms_eq_coeff`.
-/

open Equiv
open scoped RatFunc

noncomputable section

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup QuantumGroup.PositivityRoute

variable {I : Type} [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ}

variable (ν) in
/-- The variables of the unfolded datum over the variables of the datum. -/
def foldVarEquiv : (Σ x : Var ν, Fin (C.d x.1)) ≃ Var (foldWeight C ν) where
  toFun z := ⟨⟨z.1.1, z.2⟩, z.1.2⟩
  invFun x := ⟨⟨x.1.vertex, x.2⟩, x.1.index⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I]

omit [LinearOrder I] in
/-- A sum over the variables of the unfolded datum. -/
theorem sum_foldVar {M : Type*} [AddCommMonoid M] (f : Var (foldWeight C ν) → M) :
    ∑ x, f x = ∑ x : Var ν, ∑ s : Fin (C.d x.1), f (foldVarEquiv C ν ⟨x, s⟩) := by
  rw [← (foldVarEquiv C ν).sum_comp, Fintype.sum_sigma]

/-- The degree of a permutation of the levels and of its lift to the fibres. -/
theorem permDegree_foldWord (w w' : Word ν) (σ : ∀ i, Perm (Fin (ν i))) :
    permDegree (unfold C) Sigma.fst (place (foldWord C w)) (place (foldWord C w'))
        (levelPerm (foldWeight C ν) fun x => σ x.vertex) =
      permDegree C Sigma.fst (place w) (place w') (levelPerm ν σ) := by
  rw [permDegree, permDegree, sum_foldVar]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ => ?_)
  simp only [sum_foldVar]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    rw [if_neg fun h => lt_irrefl _ h.1]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases hst : s = t
    · rw [hst, if_neg fun h => lt_irrefl _ h.1]
    · have h := pairing_unfold_of_vertex_eq C (x := ⟨x.1, s⟩) (y := ⟨x.1, t⟩) rfl
        fun h => hst (by simpa using h)
      exact (congrArg (ite _ · 0) h).trans (ite_self _)
  · have h : ∀ (s : Fin (C.d x.1)) (t : Fin (C.d y.1)),
        (place (foldWord C w) (foldVarEquiv C ν ⟨x, s⟩) < place (foldWord C w)
            (foldVarEquiv C ν ⟨y, t⟩) ∧
          place (foldWord C w') (levelPerm (foldWeight C ν) (fun x => σ x.vertex)
              (foldVarEquiv C ν ⟨y, t⟩)) <
            place (foldWord C w') (levelPerm (foldWeight C ν) (fun x => σ x.vertex)
              (foldVarEquiv C ν ⟨x, s⟩))) ↔
          place w x < place w y ∧ place w' (levelPerm ν σ y) < place w' (levelPerm ν σ x) :=
      fun s t => and_congr (place_foldWord_lt_iff C w (x := ⟨x.1, s⟩) (y := ⟨y.1, t⟩) hxy)
        (place_foldWord_lt_iff C w' (x := ⟨y.1, t⟩) (y := ⟨x.1, s⟩)
          fun h => hxy ((levelPerm ν σ).injective h).symm)
    simp only [h, ← sum_pairing_unfold C x.1 y.1]
    split_ifs
    · rfl
    · simp

/-- The terms of Lusztig's form on two words: permutations of the levels and monomials. -/
abbrev LevelIndex (w w' : Word ν) (N : ℤ) : Type :=
  {z : (∀ i, Perm (Fin (ν i))) × (Var ν → ℕ) //
    permDegree C Sigma.fst (place w) (place w') (levelPerm ν z.1) +
      2 * ∑ x, ((C.d x.1 * z.2 x : ℕ) : ℤ) = N}

/-- The terms of Lusztig's form as permutations of the variables that keep the colours. -/
theorem card_levelIndex (w w' : Word ν) (N : ℤ) :
    Nat.card {z : {u : Perm (Var ν) // ∀ x, (u x).1 = x.1} × (Var ν → ℕ) //
        permDegree C Sigma.fst (place w) (place w') z.1.1 +
          2 * ∑ x, ((C.d x.1 * z.2 x : ℕ) : ℤ) = N} =
      Nat.card (LevelIndex C w w' N) := by
  refine (Nat.card_congr (Equiv.ofBijective (fun z : LevelIndex C w w' N =>
    ⟨(⟨levelPerm ν z.1.1, fun _ => rfl⟩, z.1.2), z.2⟩) ⟨fun z z' h => ?_, fun z => ?_⟩)).symm
  · have h1 := Prod.ext_iff.1 (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (Perm.sigmaCongrRightHom_injective (congrArg Subtype.val h1.1))
      h1.2)
  · obtain ⟨⟨⟨u, hu⟩, a⟩, hz⟩ := z
    obtain ⟨σ, hσ⟩ := exists_levelPerm ν hu
    obtain rfl : levelPerm ν σ = u := Equiv.ext fun x => (congrFun hσ x).symm
    exact ⟨⟨(σ, a), hz⟩, rfl⟩

/-- The products of crossings that do not change under the rotation are the terms of Lusztig's
form. -/
theorem card_fixedIndex (w w' : Word ν) (N : ℤ) :
    Nat.card (FixedIndex C w w' N) = Nat.card (LevelIndex C w w' N) := by
  have hdeg : ∀ (σ : ∀ i, Perm (Fin (ν i))) (a : Var ν → ℕ),
      permDegree (unfold C) Sigma.fst (place (foldWord C w)) (place (foldWord C w'))
          (levelPerm (foldWeight C ν) fun x => σ x.vertex) +
        2 * ∑ x : Var (foldWeight C ν), ((a ⟨x.1.vertex, x.2⟩ : ℕ) : ℤ) =
      permDegree C Sigma.fst (place w) (place w') (levelPerm ν σ) +
        2 * ∑ x, ((C.d x.1 * a x : ℕ) : ℤ) := fun σ a => by
    rw [permDegree_foldWord, sum_foldVar]
    congr 2
    exact Finset.sum_congr rfl fun x _ => by simp [foldVarEquiv]
  let Φ (z : LevelIndex C w w' N) : FixedIndex C w w' N :=
    ⟨⟨(⟨levelPerm (foldWeight C ν) fun x => z.1.1 x.vertex, fun _ => rfl⟩,
      fun x => z.1.2 ⟨x.1.vertex, x.2⟩), (hdeg _ _).trans z.2⟩, fun _ => rfl, fun _ => rfl⟩
  refine (Nat.card_congr (Equiv.ofBijective Φ ⟨fun z z' h => ?_, fun z => ?_⟩)).symm
  · have h1 := Prod.ext_iff.1 (congrArg Subtype.val (congrArg Subtype.val h))
    have h2 : (fun x : FoldVertex C => z.1.1 x.vertex) = fun x : FoldVertex C => z'.1.1 x.vertex :=
      Perm.sigmaCongrRightHom_injective (β := fun x : FoldVertex C => Fin (ν x.vertex))
        (congrArg Subtype.val h1.1)
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun x => ?_))
    · exact congrFun h2 ⟨i, ⟨0, C.d_pos i⟩⟩
    · exact congrFun h1.2 ⟨⟨x.1, ⟨0, C.d_pos x.1⟩⟩, x.2⟩
  · obtain ⟨⟨⟨⟨u, hu⟩, a⟩, hz⟩, hu', ha⟩ := z
    obtain ⟨σ, hσ⟩ := exists_levelPerm (foldWeight C ν) hu
    obtain rfl : levelPerm (foldWeight C ν) σ = u := Equiv.ext fun x => (congrFun hσ x).symm
    have h1 : σ = fun x : FoldVertex C => σ ⟨x.vertex, ⟨0, C.d_pos x.vertex⟩⟩ :=
      funext fun x => eq_of_finRotate (X := Perm (Fin (ν x.vertex)))
        (f := fun s => σ ⟨x.vertex, s⟩) (fun s => Equiv.ext fun r =>
          eq_of_heq (Sigma.mk.inj_iff.1 (hu' ⟨⟨x.vertex, s⟩, r⟩)).2) _ _
    have h2 : a = fun x => a ⟨⟨x.1.vertex, ⟨0, C.d_pos x.1.vertex⟩⟩, x.2⟩ := funext fun x =>
      eq_of_finRotate (f := fun s => a ⟨⟨x.1.vertex, s⟩, x.2⟩)
        (fun s => ha ⟨⟨x.1.vertex, s⟩, x.2⟩) _ _
    refine ⟨⟨(fun i => σ ⟨i, ⟨0, C.d_pos i⟩⟩, fun x => a ⟨⟨x.1, ⟨0, C.d_pos x.1⟩⟩, x.2⟩),
      (hdeg _ _).symm.trans ?_⟩, ?_⟩
    · rw [← h1]
      exact (congrArg (fun a : Var (foldWeight C ν) → ℕ => _ + 2 * ∑ x, ((a x : ℕ) : ℤ))
        h2.symm).trans hz
    · exact Subtype.ext (Subtype.ext (Prod.ext
        (Subtype.ext (congrArg (levelPerm (foldWeight C ν)) h1.symm)) h2.symm))

/-- The traces of the rotation on the operators between two words of fibres are the coefficients of
Lusztig's form on the words below. -/
theorem trace_rotateHoms_eq_coeff (w w' : Word ν) (N : ℤ) :
    LinearMap.trace ℝ _ (rotateHoms C ν w w' N) =
      (((algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word w.1) (LusztigFree.word w'.1))).coeff N : ℚ) : ℝ) := by
  rw [trace_rotateHoms, coeff_form_word_weighted C Sigma.fst w.1 w'.1
      ((Equiv.ofBijective _ (place_bijective w)).trans (finCongr (length_word w).symm))
      ((Equiv.ofBijective _ (place_bijective w')).trans (finCongr (length_word w').symm))
      (fun x => by simpa [letter] using letter_place w x)
      (fun x => by simpa [letter] using letter_place w' x), Rat.cast_natCast]
  rw [card_fixedIndex, ← card_levelIndex]
  rfl

end FurtherTheorems.CanonicalBasis
