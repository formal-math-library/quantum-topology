import Canon.FockGoncharov.DonaldsonThomas.Proofs.SignCoherence
import Canon.Lemmas.Cluster.Laurent
import Canon.Lemmas.FurtherTheorems.QuantumDouble.LowestTerms
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Quantum seeds return with their coefficients

A quantum seed with principal coefficients mutates to seeds whose monomials have lowest terms in the
frozen variables.  When the coefficients return up to a permutation of the indices, the two seeds
have the same form and their variables are the lowest terms of each other.  In a total order where
larger frozen exponents come first the lowest exponents give an isometry, which forces the variables
to be the same.

## Main statements

* `FurtherTheorems.QuantumDouble.exists_isPointed`: the lowest terms.
* `FurtherTheorems.QuantumDouble.IsFramed.isReordering`: mutations that restore the coefficients
  restore the seed, up to the same permutation of the indices.
-/

open Cluster Cluster.QuantumSeed GarsideBaxter.DonaldsonThomas Matrix

namespace FurtherTheorems.QuantumDouble

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {J : Type*} [Fintype J] [DecidableEq J] {S T : QuantumSeed v F (principalIndices J)}

/-- The exponents of the frozen variables. -/
def frozenDegree (J : Type*) : (J ⊕ J → ℤ) →+ (J → ℤ) where
  toFun α a := α (.inr a)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype J] [DecidableEq J] in
/-- The exponent of a frozen variable. -/
@[simp] theorem frozenDegree_apply (α : J ⊕ J → ℤ) (a : J) : frozenDegree J α a = α (.inr a) := rfl

/-- The seed has principal coefficients, and its form pairs the variable of an index with the frozen
variable of the same index to one and with all other variables to zero. -/
structure IsFramed (S : QuantumSeed v F (principalIndices J)) : Prop where
  /-- The lower half of the exchange matrix is the identity. -/
  lower : ∀ a i, S.B (.inr a) (inlIndex i) = if a = i then 1 else 0
  /-- The variables of two indices commute. -/
  left : ∀ i j, S.Λ (.inl i) (.inl j) = 0
  /-- The variable of an index is paired with the frozen variable of the same index. -/
  mixed : ∀ i a, S.Λ (.inl i) (.inr a) = if i = a then 1 else 0

/-- The form on a vector without frozen part. -/
theorem IsFramed.form_eq (hS : IsFramed S) {α : J ⊕ J → ℤ} (hα : frozenDegree J α = 0)
    (β : J ⊕ J → ℤ) : S.form α β = ∑ i, α (.inl i) * β (.inr i) := by
  have h : ∀ a, α (.inr a) = 0 := fun a => congrFun hα a
  simp [QuantumSeed.form, dotProduct, mulVec, Fintype.sum_sum_type, h, hS.left, hS.mixed]

/-- The rows of the lower half of the exchange matrix mutate as tropical points. -/
theorem matrixMutation_inr (T : QuantumSeed v F (principalIndices J)) (r : J) (a j : J) :
    matrixMutation (fun j : principalIndices J => (j : J ⊕ J)) T.B (inlIndex r) (.inr a)
      (inlIndex j) =
        tropicalXMutation (-squarePart T.B) r (fun i => T.B (.inr a) (inlIndex i)) j := by
  by_cases hj : j = r
  · subst hj
    rw [matrixMutation_of_eq _ _ _ _ _ (.inr rfl), tropicalXMutation, if_pos rfl]
  · obtain ⟨s, hs, hsx⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * T.B (.inr a) (inlIndex r) :=
      (le_total 0 (T.B (.inr a) (inlIndex r))).elim (fun h => ⟨1, .inl rfl, by simpa using h⟩)
        fun h => ⟨-1, .inr rfl, by simpa using h⟩
    have h : (-squarePart T.B) j r = T.B (.inl r) (inlIndex j) :=
      (T.principal_skew (inlIndex r) (inlIndex j)).symm
    have hne : inlIndex j ≠ inlIndex r := fun h => hj (inlEquiv.injective h)
    rw [tropicalXMutation_eq _ _ _ hj hs hsx, h,
      T.matrixMutation_apply_of_ne (inlIndex r) (.inr a) _ Sum.inr_ne_inl hne]
    change _ + _ * T.B (.inl r) (inlIndex j) + _ * max (-T.B (.inl r) (inlIndex j)) 0 = _
    rcases hs with rfl | rfl
    · rw [one_mul] at hsx
      rw [max_eq_left hsx, one_mul]
      linear_combination -T.B (.inr a) (inlIndex r) *
        max_zero_sub_max_neg_zero (T.B (.inl r) (inlIndex j))
    · rw [max_eq_right (by linarith), neg_one_mul]
      ring

/-- The seed after the mutations of a list, the first one first. -/
noncomputable def seedRun (S : QuantumSeed v F (principalIndices J)) (ks : List J) :
    QuantumSeed v F (principalIndices J) :=
  ks.foldl (fun T r => T.mutate (inlIndex r)) S

/-- The run along a list with one more mutation. -/
theorem seedRun_append_singleton (S : QuantumSeed v F (principalIndices J)) (ks : List J) (r : J) :
    seedRun S (ks ++ [r]) = (seedRun S ks).mutate (inlIndex r) := by
  rw [seedRun, List.foldl_append]
  rfl

/-- Mutations reach the seeds at the ends of the runs. -/
theorem reachable_iff_exists_seedRun : Reachable S T ↔ ∃ ks, seedRun S ks = T := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      obtain ⟨i, hi⟩ := hstep
      obtain ⟨ks, rfl⟩ := ih
      obtain ⟨r, rfl⟩ : ∃ r, inlIndex r = i := inlEquiv.surjective i
      exact ⟨ks ++ [r], (seedRun_append_singleton S ks r).trans hi.eq_mutate.symm⟩
  · rintro ⟨ks, rfl⟩
    induction ks using List.reverseRecOn with
    | nil => exact Reachable.refl S
    | append_singleton ks r ih =>
      rw [seedRun_append_singleton]
      exact ih.trans ((seedRun S ks).isMutation_mutate _).reachable

/-- The square part of the exchange matrix follows the mutations. -/
theorem squarePart_seedRun (S : QuantumSeed v F (principalIndices J)) (ks : List J) :
    squarePart (seedRun S ks).B = ks.foldl (matrixMutation id) (squarePart S.B) := by
  induction ks using List.reverseRecOn with
  | nil => rfl
  | append_singleton ks r ih =>
    rw [seedRun_append_singleton, List.foldl_append, ← ih]
    exact squarePart_matrixMutation _ r

/-- The lower half of the exchange matrix follows the tropical points. -/
theorem IsFramed.seedRun_inr (hS : IsFramed S) (ks : List J) (a i : J) :
    (seedRun S ks).B (.inr a) (inlIndex i) =
      tropicalXRun (-squarePart S.B) ks (Pi.single a 1) i := by
  induction ks using List.reverseRecOn generalizing i with
  | nil => simp [seedRun, tropicalXRun, hS.lower, Pi.single_apply, eq_comm]
  | append_singleton ks r ih =>
    rw [seedRun_append_singleton, tropicalXRun_append, foldl_matrixMutation_neg,
      ← squarePart_seedRun, ← funext ih]
    exact matrixMutation_inr _ r a i

/-- **Sign coherence**: the frozen part of a column of the exchange matrix has one sign. -/
theorem IsFramed.exists_sign (hS : IsFramed S) (h : Reachable S T) (i : principalIndices J) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ a, 0 ≤ s * T.B (.inr a) i := by
  obtain ⟨r, rfl⟩ : ∃ r, inlIndex r = i := inlEquiv.surjective i
  obtain ⟨ks, rfl⟩ := reachable_iff_exists_seedRun.1 h
  simp only [hS.seedRun_inr]
  exact exists_sign_tropicalXRun (fun i j => congrArg Neg.neg
    (S.principal_skew (inlIndex i) (inlIndex j))) ks r

/-- The form of a seed with principal coefficients pairs a vector with the column of an index to its
entry at that index. -/
theorem IsFramed.form_col (hS : IsFramed S) (α : J ⊕ J → ℤ) (l : principalIndices J) :
    S.form α (S.col l) = α l := by
  obtain ⟨D, -, hD⟩ := S.exists_form_col
  obtain ⟨r, rfl⟩ : ∃ r, inlIndex r = l := inlEquiv.surjective l
  have h := hD (Pi.single (.inl r) 1) (inlIndex r)
  rw [hS.form_eq (funext fun a => by simp)] at h
  have h1 : S.col (inlIndex r) (.inr r) = 1 := (hS.lower r r).trans (if_pos rfl)
  have h2 : D (inlIndex r) = 1 := by
    simpa [h1, Pi.single_apply, show (inlIndex r : J ⊕ J) = .inl r from rfl] using h.symm
  rw [hD, h2, mul_one]

/-- The monomials of the seed `T` without negative exponents at the variables that mutate have in
the seed `S` lowest terms in the frozen variables, and the map `g` sends their exponents to those of
the lowest terms. -/
structure IsPointed (S T : QuantumSeed v F (principalIndices J))
    (g : (J ⊕ J → ℤ) →+ (J ⊕ J → ℤ)) : Prop where
  /-- The map keeps the form. -/
  form : ∀ α β, S.form (g α) (g β) = T.form α β
  /-- The map keeps the frozen part. -/
  degree : ∀ α, frozenDegree J (g α) = frozenDegree J α
  /-- The form pairs with the columns of the exchange matrix. -/
  col : ∀ α l, T.form α (T.col l) = α l
  /-- The lowest terms. -/
  lowest : ∀ α, (∀ i, 0 ≤ α (.inl i)) → HasLowestTerm S (frozenDegree J) (T.M α) 1 (g α)

/-- The change of exponents in a mutation, for the monomial `e` of the exchange relation. -/
def exponentMap (i : principalIndices J) (e : J ⊕ J → ℤ) : (J ⊕ J → ℤ) →+ (J ⊕ J → ℤ) where
  toFun α := Function.update α i 0 + α i • e
  map_zero' := by simp
  map_add' α β := by
    rw [Pi.add_apply, add_smul, add_add_add_comm]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

/-- The change of exponents away from the mutated index. -/
theorem exponentMap_of_eq_zero (i : principalIndices J) (e : J ⊕ J → ℤ) {α : J ⊕ J → ℤ}
    (h : α i = 0) : exponentMap i e α = α := by
  change Function.update α i 0 + α i • e = α
  rw [h, zero_smul, add_zero, ← h, Function.update_eq_self]

/-- The change of the exponent of the mutated variable. -/
theorem exponentMap_single (i : principalIndices J) (e : J ⊕ J → ℤ) :
    exponentMap i e (Pi.single i 1) = e := by
  change Function.update (Pi.single (i : J ⊕ J) 1 : J ⊕ J → ℤ) i 0 + _ = e
  rw [Pi.single_eq_same, one_smul, Pi.single, Function.update_idem]
  simp

/-- The change of exponents is an involution. -/
theorem exponentMap_exponentMap (i : principalIndices J) {e : J ⊕ J → ℤ} (he : e i = -1)
    (α : J ⊕ J → ℤ) : exponentMap i e (exponentMap i e α) = α := by
  change Function.update (Function.update α i 0 + α i • e) i 0 +
    (Function.update α i 0 + α i • e) i • e = α
  funext j
  by_cases hj : j = i
  · subst hj; simp [he]
  · simp [hj, he]

/-- Both monomials of the exchange relation transport the form of the mutated seed. -/
theorem form_exponentMap (T : QuantumSeed v F (principalIndices J)) (i : principalIndices J)
    {e : J ⊕ J → ℤ} (he : e = T.ePlus i ∨ e = T.eMinus i) (α β : J ⊕ J → ℤ) :
    T.form (exponentMap i e α) (exponentMap i e β) = (T.mutate i).form α β := by
  rcases he with rfl | rfl
  · exact ((T.isMutation_mutate i).form_eq α β).symm
  · have h := (T.isMutation_mutate i).symm.form_eq (exponentMap i (T.eMinus i) α)
      (exponentMap i (T.eMinus i) β)
    have h1 : ∀ γ, (T.mutate i).mutE i γ = exponentMap i (T.eMinus i) γ := fun γ => by
      rw [mutE, T.ePlus_mutate]
      rfl
    rw [h, h1, h1, exponentMap_exponentMap i (T.eMinus_self i),
      exponentMap_exponentMap i (T.eMinus_self i)]

/-- One monomial of an exchange relation has no frozen variables, the other has some. -/
theorem IsPointed.exists_exponents (hS : IsFramed S) (hT : Reachable S T)
    {g : (J ⊕ J → ℤ) →+ (J ⊕ J → ℤ)} (hg : IsPointed S T g) (i : principalIndices J) :
    ∃ e e' : J ⊕ J → ℤ, T.exch i = T.M e + T.M e' ∧ (e = T.ePlus i ∨ e = T.eMinus i) ∧
      frozenDegree J e = 0 ∧ 0 < frozenDegree J e' ∧
      (∀ j, 0 ≤ (e + Pi.single (i : J ⊕ J) 1 : J ⊕ J → ℤ) (.inl j)) ∧
      ∀ j, 0 ≤ (e' + Pi.single (i : J ⊕ J) 1 : J ⊕ J → ℤ) (.inl j) := by
  obtain ⟨r, rfl⟩ : ∃ r, inlIndex r = i := inlEquiv.surjective i
  have hu : ∀ a, (Pi.single (inlIndex r : J ⊕ J) 1 : J ⊕ J → ℤ) (.inr a) = 0 :=
    fun a => Pi.single_eq_of_ne Sum.inr_ne_inl _
  have hcol : frozenDegree J (T.col (inlIndex r)) ≠ 0 := fun h0 => by
    have h := hg.form (Pi.single (inlIndex r : J ⊕ J) 1) (T.col (inlIndex r))
    have h1 : ∀ j, g (T.col (inlIndex r)) (.inr j) = 0 := congrFun ((hg.degree _).trans h0)
    have h2 : frozenDegree J (Pi.single (inlIndex r : J ⊕ J) 1) = 0 := funext hu
    rw [hg.col, Pi.single_eq_same, hS.form_eq ((hg.degree _).trans h2)] at h
    simp [h1] at h
  have hp : ∀ x, (T.ePlus (inlIndex r) + Pi.single (inlIndex r : J ⊕ J) 1 : J ⊕ J → ℤ) x =
      max (T.B x (inlIndex r)) 0 := fun x => by simp [ePlus]
  have hm : ∀ x, (T.eMinus (inlIndex r) + Pi.single (inlIndex r : J ⊕ J) 1 : J ⊕ J → ℤ) x =
      max (-T.B x (inlIndex r)) 0 := fun x => by simp [eMinus]
  have hp' : ∀ a, frozenDegree J (T.ePlus (inlIndex r)) a = max (T.B (.inr a) (inlIndex r)) 0 :=
    fun a => by rw [← hp, Pi.add_apply, hu, add_zero]; rfl
  have hm' : ∀ a, frozenDegree J (T.eMinus (inlIndex r)) a = max (-T.B (.inr a) (inlIndex r)) 0 :=
    fun a => by rw [← hm, Pi.add_apply, hu, add_zero]; rfl
  obtain ⟨s, rfl | rfl, hsign⟩ := hS.exists_sign hT (inlIndex r)
  · simp only [one_mul] at hsign
    refine ⟨_, _, add_comm _ _, .inr rfl, funext fun a => ?_,
      lt_of_le_of_ne (fun a => ?_) fun h => hcol (.trans (funext fun a => ?_) h.symm),
      fun j => ?_, fun j => ?_⟩
    · exact (hm' a).trans (max_eq_right (neg_nonpos.2 (hsign a)))
    · exact (le_max_right _ _).trans_eq (hp' a).symm
    · exact ((hp' a).trans (max_eq_left (hsign a))).symm
    · exact (le_max_right _ _).trans_eq (hm _).symm
    · exact (le_max_right _ _).trans_eq (hp _).symm
  · simp only [neg_one_mul] at hsign
    refine ⟨_, _, rfl, .inl rfl, funext fun a => ?_,
      lt_of_le_of_ne (fun a => ?_) fun h => hcol (neg_eq_zero.1
        (.trans (funext fun a => ?_) h.symm)), fun j => ?_, fun j => ?_⟩
    · exact (hp' a).trans (max_eq_right (neg_nonneg.1 (hsign a)))
    · exact (le_max_right _ _).trans_eq (hm' a).symm
    · exact ((hm' a).trans (max_eq_left (hsign a))).symm
    · exact (le_max_right _ _).trans_eq (hp _).symm
    · exact (le_max_right _ _).trans_eq (hm _).symm

/-- The lowest term of the new variable of a mutation. -/
theorem IsPointed.lowest_exch (hS : IsFramed S) (hT : Reachable S T)
    {g : (J ⊕ J → ℤ) →+ (J ⊕ J → ℤ)} (hg : IsPointed S T g) (i : principalIndices J) :
    ∃ e : J ⊕ J → ℤ, (e = T.ePlus i ∨ e = T.eMinus i) ∧ frozenDegree J e = 0 ∧
      HasLowestTerm S (frozenDegree J) (T.exch i) 1 (g e) := by
  obtain ⟨e, e', hexch, he, he0, he0', hel, hel'⟩ := hg.exists_exponents hS hT i
  refine ⟨e, he, he0, ?_⟩
  set u : J ⊕ J → ℤ := Pi.single (i : J ⊕ J) 1 with hu
  have hu0 : ∀ j, 0 ≤ u j := fun j => by
    rw [hu, Pi.single_apply]
    split_ifs <;> simp
  have h : HasLowestTerm S (frozenDegree J) (T.exch i * T.M u) ((v ^ T.form e u : kˣ) * 1)
      (g (e + u)) := by
    rw [hexch, add_mul, T.M_mul_M, T.M_mul_M, Units.smul_def, Units.smul_def]
    refine ((hg.lowest _ hel).smul _).add
      (Submodule.smul_mem _ _ ((hg.lowest _ hel').mem_of_lt ?_))
    rwa [hg.degree, hg.degree, map_add, map_add, add_lt_add_iff_right, he0]
  have hmem : T.exch i ∈ S.torus := by
    rw [← T.mutate_M_single]
    exact M_mem_torus_of_mutationEquiv
      (hT.trans (T.isMutation_mutate i).reachable).symm.mutationEquiv fun _ _ => hu0 _
  have h' := (hg.lowest u fun _ => hu0 _).of_mul hmem h
  rwa [hg.form, T.form_add_left, T.form_self, add_zero, mul_one, ← Units.val_mul, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, map_add, add_sub_cancel_right] at h'

/-- Mutations keep lowest terms. -/
theorem IsPointed.mutate (hS : IsFramed S) (hT : Reachable S T)
    {g : (J ⊕ J → ℤ) →+ (J ⊕ J → ℤ)} (hg : IsPointed S T g) (i : principalIndices J) :
    ∃ g', IsPointed S (T.mutate i) g' := by
  obtain ⟨e, he, he0, hexch⟩ := hg.lowest_exch hS hT i
  have hform : ∀ α β, S.form (g (exponentMap i e α)) (g (exponentMap i e β)) =
      (T.mutate i).form α β := fun α β => by rw [hg.form, form_exponentMap T i he]
  refine ⟨g.comp (exponentMap i e), hform, fun α => (hg.degree _).trans ?_, fun α l => ?_,
    fun α hα => ?_⟩
  · obtain ⟨r, rfl⟩ : ∃ r, inlIndex r = i := inlEquiv.surjective i
    funext a
    change Function.update α (.inl r) 0 (.inr a) + α (.inl r) * e (.inr a) = α (.inr a)
    rw [Function.update_of_ne Sum.inr_ne_inl, show e (.inr a) = 0 from congrFun he0 a, mul_zero,
      add_zero]
  · rw [(T.isMutation_mutate i).form_eq]
    exact (T.form_mutE_matrixMutation i (fun _ => 1) (fun α l => by rw [hg.col, mul_one]) α l).trans
      (mul_one _)
  · have hadd : ∀ β, HasLowestTerm S (frozenDegree J) ((T.mutate i).M β) 1
        (g (exponentMap i e β)) → HasLowestTerm S (frozenDegree J)
        ((T.mutate i).M (β + Pi.single (i : J ⊕ J) 1)) 1
        (g (exponentMap i e (β + Pi.single (i : J ⊕ J) 1))) := fun β hβ => by
      rw [← T.mutate_M_single, ← exponentMap_single i e] at hexch
      have h := (hβ.mul hexch).smul (v ^ (-(T.mutate i).form β (Pi.single (i : J ⊕ J) 1)) : kˣ)
      rwa [hform, ← Units.smul_def, ← M_add, one_mul, one_mul, ← Units.val_mul, ← zpow_add,
        neg_add_cancel, zpow_zero, Units.val_one, ← map_add, ← map_add] at h
    have key : ∀ n : ℕ, HasLowestTerm S (frozenDegree J)
        ((T.mutate i).M (Function.update α i 0 + n • Pi.single (i : J ⊕ J) 1)) 1
        (g (exponentMap i e (Function.update α i 0 + n • Pi.single (i : J ⊕ J) 1))) := fun n => by
      induction n with
      | zero =>
        have h0 : Function.update α (i : J ⊕ J) 0 i = 0 := Function.update_self _ _ _
        rw [zero_smul, add_zero, T.mutate_M_of_eq_zero i h0, exponentMap_of_eq_zero i e h0]
        refine hg.lowest _ fun j => ?_
        rw [Function.update_apply]
        split_ifs
        exacts [le_rfl, hα j]
      | succ n ih =>
        rw [succ_nsmul, ← add_assoc]
        exact hadd _ ih
    have hα' : Function.update α (i : J ⊕ J) 0 + (α i).toNat • Pi.single (i : J ⊕ J) 1 = α := by
      obtain ⟨r, rfl⟩ : ∃ r, inlIndex r = i := inlEquiv.surjective i
      funext j
      by_cases hj : j = (inlIndex r : J ⊕ J)
      · subst hj
        simpa using (show 0 ≤ α (inlIndex r : J ⊕ J) from hα r)
      · simp [hj]
    have h := key (α i).toNat
    rwa [hα'] at h

/-- The monomials of every seed that mutations reach have lowest terms in the frozen variables. -/
theorem exists_isPointed (hS : IsFramed S) (h : Reachable S T) : ∃ g, IsPointed S T g := by
  induction h with
  | refl => exact ⟨.id _, fun _ _ => rfl, fun _ => rfl, hS.form_col,
      fun α _ => hasLowestTerm_M S _ α⟩
  | @tail T T' hST hstep ih =>
    obtain ⟨i, hi⟩ := hstep
    obtain rfl := hi.eq_mutate
    obtain ⟨g, hg⟩ := ih
    exact hg.mutate hS hST i

/-- Frozen monomials keep their exponents. -/
theorem IsPointed.apply_frozen (hT : Reachable S T) {g : (J ⊕ J → ℤ) →+ (J ⊕ J → ℤ)}
    (hg : IsPointed S T g) {α : J ⊕ J → ℤ} (hα : ∀ i, α (.inl i) = 0) : g α = α := by
  have : Nontrivial k := (algebraMap k F).domain_nontrivial
  have h := hg.lowest α fun i => (hα i).ge
  rw [hT.M_eq_of_forall_eq_zero fun i hi => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact hα j] at h
  exact (h.eq (hasLowestTerm_M S _ α) one_ne_zero one_ne_zero).1

/-- When the coefficients return up to a permutation of the indices, so do the lowest terms. -/
theorem IsPointed.apply_eq (hS : IsFramed S) (hT : Reachable S T)
    {g : (J ⊕ J → ℤ) →+ (J ⊕ J → ℤ)} (hg : IsPointed S T g) {p : Equiv.Perm J}
    (hp : ∀ a i, T.B (.inr a) (inlIndex (p i)) = if a = i then 1 else 0) (α : J ⊕ J → ℤ) :
    g (α ∘ p.symm.sumCongr 1) = α := by
  have hl : ∀ β, frozenDegree J β = 0 → ∀ j, g β (.inl j) = β (inlIndex (p j) : J ⊕ J) :=
    fun β hβ j => by
      have h := hg.form β (T.col (inlIndex (p j)))
      have h1 : ∀ i, g (T.col (inlIndex (p j))) (.inr i) = if i = j then 1 else 0 := fun i =>
        (congrFun (hg.degree _) i).trans (hp i j)
      rw [hg.col, hS.form_eq ((hg.degree β).trans hβ)] at h
      simpa [h1] using h
  let l : J ⊕ J → ℤ := Sum.elim (fun i => α (.inl (p.symm i))) 0
  let r : J ⊕ J → ℤ := Sum.elim 0 fun a => α (.inr a)
  have hsum : α ∘ p.symm.sumCongr 1 = l + r := by
    funext x
    rcases x with i | a <;> simp [l, r]
  rw [hsum, map_add, hg.apply_frozen hT (α := r) fun _ => rfl]
  funext x
  rcases x with i | a
  · have h : g l (.inl i) = α (.inl (p.symm (p i))) := hl l rfl i
    simp [h, r]
  · exact (congrArg (· + r (.inr a)) (congrFun (hg.degree l) a)).trans (zero_add _)

/-- When the coefficients return up to a permutation of the indices, the reordered seed has the old
form, and its monomials without negative exponents at the variables that mutate are their own lowest
terms in the old seed. -/
theorem IsFramed.of_isReordering (hS : IsFramed S) (hT : Reachable S T) {p : Equiv.Perm J}
    (hp : ∀ a i, T.B (.inr a) (inlIndex (p i)) = if a = i then 1 else 0)
    {S' : QuantumSeed v F (principalIndices J)} (hS' : IsReordering (p.symm.sumCongr 1) T S') :
    IsFramed S' ∧ S'.Λ = S.Λ ∧ ∀ α, (∀ i, 0 ≤ α (.inl i)) →
      HasLowestTerm S (frozenDegree J) (S'.M α) 1 α := by
  obtain ⟨g, hg⟩ := exists_isPointed hS hT
  have hΛ : S'.Λ = S.Λ := matrix_eq_of_dotProduct_eq fun α β => by
    have h := hS'.form_eq α β
    rwa [← hg.form, hg.apply_eq hS hT hp, hg.apply_eq hS hT hp] at h
  refine ⟨⟨fun a i => ?_, fun i j => ?_, fun i a => ?_⟩, hΛ, fun α hα => ?_⟩
  · rw [← hp]
    exact hS'.2.1 (.inr a) (inlIndex (p i)) (inlIndex i)
      (congrArg Sum.inl (p.symm_apply_apply i).symm)
  · rw [hΛ, hS.left]
  · rw [hΛ, hS.mixed]
  · have h := hg.lowest (α ∘ p.symm.sumCongr 1) fun i => hα _
    rwa [hg.apply_eq hS hT hp, ← hS'.2.2.2] at h

/-- The form of a seed with principal coefficients is not degenerate. -/
theorem IsFramed.eq_zero (hS : IsFramed S) {α : J ⊕ J → ℤ} (h : ∀ β, S.form β α = 0) : α = 0 := by
  have h1 : frozenDegree J α = 0 := funext fun i => by
    have h2 : frozenDegree J (Pi.single (.inl i) 1) = 0 := funext fun a => by simp
    simpa [Pi.single_apply] using (hS.form_eq h2 α).symm.trans (h _)
  funext x
  rcases x with i | a
  · have h2 := h (Pi.single (.inr i) 1)
    rw [S.form_skew, hS.form_eq h1] at h2
    simpa [Pi.single_apply] using h2
  · exact congrFun h1 a

/-- The exponents have an order in which larger frozen exponents come first. -/
theorem exists_order.{u} (J : Type u) [Finite J] : ∃ (Γ : Type u) (_ : AddCommGroup Γ)
    (_ : LinearOrder Γ) (_ : IsOrderedAddMonoid Γ) (d : (J ⊕ J → ℤ) →+ Γ), Function.Injective d ∧
      ∀ α β, frozenDegree J α < frozenDegree J β → d β < d α := by
  let _ : LinearOrder J := LinearOrder.lift' (Finite.equivFin J) (Finite.equivFin J).injective
  let f : (J ⊕ J → ℤ) →+ Lex (J → ℤ) ×ₗ Lex (J → ℤ) :=
    { toFun α := toLex (toLex (frozenDegree J α), toLex fun i => α (.inl i))
      map_zero' := rfl
      map_add' _ _ := rfl }
  refine ⟨Lex (J → ℤ) ×ₗ Lex (J → ℤ), inferInstance, inferInstance, inferInstance, -f,
    fun α β h => ?_, fun α β h => neg_lt_neg (Prod.Lex.toLex_lt_toLex.2 (.inl ?_))⟩
  · have h1 : f α = f β := neg_injective h
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (toLex.injective h1)
    funext x
    rcases x with i | a
    exacts [congrFun (toLex.injective h3) i, congrFun (toLex.injective h2) a]
  · exact Pi.toLex_strictMono h

section Return

variable {S' : QuantumSeed v F (principalIndices J)} {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {d : (J ⊕ J → ℤ) →+ Γ}

/-- In a total order the exponents of the lowest terms in one seed of the monomials of another are
an isometry. -/
theorem exists_lowestExponents (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) (q : J ⊕ J → J ⊕ J → ℤ)
    (hq : ∀ x, ∃ c : k, c ≠ 0 ∧ HasLowestTerm S d (S'.M (Pi.single x 1)) c (q x)) :
    ∃ g : (J ⊕ J → ℤ) →+ (J ⊕ J → ℤ), (∀ x, g (Pi.single x 1) = q x) ∧
      (∀ α, 0 ≤ α → ∃ c : k, c ≠ 0 ∧ HasLowestTerm S d (S'.M α) c (g α)) ∧
      ∀ α β, S.form (g α) (g β) = S'.form α β := by
  have : IsDomain k := S.algebraMap_injective.isDomain (algebraMap k F)
  let g : (J ⊕ J → ℤ) →+ (J ⊕ J → ℤ) := (Fintype.linearCombination ℤ q).toAddMonoidHom
  have hg : ∀ x, g (Pi.single x 1) = q x := fun x => by simp [g]
  let N : AddSubmonoid (J ⊕ J → ℤ) :=
    { carrier := {α | ∃ c : k, c ≠ 0 ∧ HasLowestTerm S d (S'.M α) c (g α)}
      zero_mem' := ⟨1, one_ne_zero, by
        rw [map_zero, S'.M_zero, ← S.M_zero]
        exact hasLowestTerm_M S d 0⟩
      add_mem' := by
        rintro α β ⟨c, hc, h⟩ ⟨e, he, h'⟩
        refine ⟨_, mul_ne_zero (Units.ne_zero (v ^ (-S'.form α β)))
          (mul_ne_zero (mul_ne_zero hc he) (Units.ne_zero (v ^ S.form (g α) (g β)))), ?_⟩
        rw [S'.M_add, map_add, Units.smul_def]
        exact (h.mul h').smul _ }
  have hN : ∀ α, 0 ≤ α → α ∈ N := fun α hα => by
    have h1 : α = ∑ x, (α x).toNat • (Pi.single x 1 : J ⊕ J → ℤ) := by
      funext y
      simpa [Finset.sum_apply, Pi.single_apply] using hα y
    rw [h1]
    exact N.sum_mem fun x _ => N.nsmul_mem (by
      obtain ⟨c, hc, h⟩ := hq x
      exact ⟨c, hc, by rwa [hg]⟩) _
  have hform : ∀ α ∈ N, ∀ β ∈ N, S.form (g α) (g β) = S'.form α β := by
    rintro α ⟨c, hc, h⟩ β ⟨e, he, h'⟩
    have h1 := h.mul h'
    rw [S'.M_comm, Units.smul_def] at h1
    have h2 := (h1.eq ((h'.mul h).smul _) (mul_ne_zero (mul_ne_zero hc he) (Units.ne_zero _))
      (mul_ne_zero (Units.ne_zero _) (mul_ne_zero (mul_ne_zero he hc) (Units.ne_zero _)))).2
    have h3 : v ^ S.form (g α) (g β) = v ^ (2 * S'.form α β) * v ^ S.form (g β) (g α) := by
      refine Units.ext (mul_left_cancel₀ (mul_ne_zero hc he) (h2.trans ?_))
      rw [Units.val_mul]
      ring
    rw [← zpow_add, S.form_skew (g β), ← mul_inv_eq_one, ← zpow_neg, ← zpow_add] at h3
    have := hv _ h3
    omega
  refine ⟨g, hg, hN, fun α β => ?_⟩
  have h1 := fun α : J ⊕ J → ℤ => hN _ (posPart_nonneg α)
  have h2 := fun α : J ⊕ J → ℤ => hN _ (negPart_nonneg α)
  rw [← posPart_sub_negPart α, ← posPart_sub_negPart β]
  simp only [map_sub, form_sub_left, form_sub_right, hform _ (h1 _) _ (h1 _),
    hform _ (h1 _) _ (h2 _), hform _ (h2 _) _ (h1 _), hform _ (h2 _) _ (h2 _)]

/-- Two seeds with principal coefficients have the same variables when the monomials of either are
their own lowest terms in the other. -/
theorem M_single_eq (hS : IsFramed S) (hS' : IsFramed S') (hv : ∀ n : ℤ, v ^ n = 1 → n = 0)
    (h : ∀ α, (∀ i, 0 ≤ α (.inl i)) → HasLowestTerm S (frozenDegree J) (S'.M α) 1 α)
    (h' : ∀ α, (∀ i, 0 ≤ α (.inl i)) → HasLowestTerm S' (frozenDegree J) (S.M α) 1 α) (i : J) :
    S'.M (Pi.single (.inl i) 1) = S.M (Pi.single (.inl i) 1) := by
  obtain ⟨Γ, _, _, _, d, hd, hdr⟩ := exists_order J
  have hpos : ∀ x : J ⊕ J, (0 : J ⊕ J → ℤ) ≤ Pi.single x 1 :=
    fun x => Pi.single_nonneg.2 zero_le_one
  have hx : ∀ x : J ⊕ J, ∃ a, 0 ≤ frozenDegree J a ∧
      ∃ c : k, c ≠ 0 ∧ HasLowestTerm S d (S'.M (Pi.single x 1)) c a := fun x => by
    obtain ⟨a, ha, c, hc, hac⟩ :=
      exists_hasLowestTerm hd (h _ fun i => hpos x _).mem (S'.M_ne_zero _)
    exact ⟨a, le_trans (fun b => hpos x _) ha, c, hc, hac⟩
  choose q hq hqc using hx
  obtain ⟨g, hgq, hg, hform⟩ := exists_lowestExponents hv q hqc
  have hinj : Function.Injective g := fun α β hαβ => sub_eq_zero.1 (hS'.eq_zero fun γ => by
    rw [← hform, map_sub, hαβ, sub_self, S.form_zero_right])
  have hr : ∀ {i : J}, frozenDegree J (Pi.single (.inl i) 1) = 0 := funext fun a => by simp
  -- the lowest exponents have no frozen part
  have hq0 : frozenDegree J (q (.inl i)) = 0 := by
    refine le_antisymm (fun j => ?_) (hq _)
    have : IsDomain k := S.algebraMap_injective.isDomain (algebraMap k F)
    obtain ⟨f, hf, hfx⟩ := Finsupp.mem_span_image_iff_linearCombination k |>.1
      (h' (Pi.single (.inl j) 1) fun i => hpos _ _).mem
    choose! c hc hlow using hg
    let m : J ⊕ J → ℤ := ∑ a ∈ f.support, a⁻
    have hm : 0 ≤ m := Finset.sum_nonneg fun a _ => negPart_nonneg a
    have ham : ∀ a ∈ f.support, 0 ≤ a + m := fun a ha => neg_le_iff_add_nonneg'.1
      ((neg_le_negPart a).trans (Finset.single_le_sum (fun a _ => negPart_nonneg a) ha))
    have hprod : S.M (Pi.single (.inl j) 1) * S'.M m =
        ∑ a ∈ f.support, (f a * (v ^ S'.form a m : kˣ)) • S'.M (a + m) := by
      rw [← hfx, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by
        rw [smul_mul_assoc, M_mul_M, Units.smul_def, smul_smul]
    obtain ⟨a, ha, h1⟩ := exists_hasLowestTerm_sum hd (S := S) (s := f.support)
      (Finsupp.support_nonempty_iff.2 fun h => S.M_ne_zero (Pi.single (.inl j) 1) (by
        rw [← hfx, h, map_zero]))
      (fun a _ b _ hab => add_right_cancel (hinj hab))
      fun a ha => (hlow (a + m) (ham a ha)).smul (f a * (v ^ S'.form a m : kˣ))
    rw [← hprod] at h1
    have h2 := (h1.eq ((hasLowestTerm_M S d _).mul (hlow m hm)) (mul_ne_zero (mul_ne_zero
      (Finsupp.mem_support_iff.1 ha) (Units.ne_zero _)) (hc _ (ham a ha)))
      (mul_ne_zero (mul_ne_zero one_ne_zero (hc _ hm)) (Units.ne_zero _))).1
    rw [map_add, add_right_cancel_iff] at h2
    have h3 := hform (Pi.single (.inl i) 1) a
    rw [h2, hgq, S.form_skew, hS.form_eq hr, hS'.form_eq hr] at h3
    have h4 : 0 ≤ a (.inr i) := (congrFun hr i).symm.trans_le (hf ha i)
    have h5 : -q (.inl i) (.inr j) = a (.inr i) := by simpa [Pi.single_apply] using h3
    exact neg_nonneg.1 (h4.trans_eq h5.symm)
  by_contra hne
  obtain ⟨a, ha, c, hc, hac⟩ := exists_hasLowestTerm hd
    (h (Pi.single (.inl i) 1) fun j => hpos _ _) (by rwa [one_smul, sub_ne_zero])
  have h1 := hac.add (S.M_mem_Mspan (hdr _ _ ha))
  rw [one_smul, sub_add_cancel] at h1
  obtain ⟨c', hc', h2⟩ := hqc (.inl i)
  rw [(h1.eq h2 hc hc').1, Set.mem_ofPred_eq, hq0, hr] at ha
  exact lt_irrefl _ ha

end Return

/-- **The coefficients determine the seed**: when mutations of a seed with principal coefficients
lead to a seed whose coefficients are those of the first one up to a permutation of the indices,
they lead to the first seed with its indices reordered by that permutation. -/
theorem IsFramed.isReordering (hS : IsFramed S) (hT : Reachable S T)
    (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) {p : Equiv.Perm J}
    (hp : ∀ a i, T.B (.inr a) (inlIndex (p i)) = if a = i then 1 else 0) :
    IsReordering (p.sumCongr 1) S T := by
  have hσ : ∀ j, p.symm.sumCongr (1 : Equiv.Perm J) j ∈ principalIndices J ↔
      j ∈ principalIndices J := fun j => by
    rcases j with i | a <;> simp
  obtain ⟨S', h1⟩ : ∃ S', IsReordering (p.symm.sumCongr 1) T S' := ⟨_, T.isReordering_reorder _ hσ⟩
  obtain ⟨hS', hΛ, hlow⟩ := hS.of_isReordering hT hp h1
  obtain ⟨S₁, hr, hS₁⟩ := Reachable.reorder h1 hT.symm
  have hlow' := (hS'.of_isReordering (p := p.symm) hr (fun a i => by
    rw [← hS.lower]
    exact hS₁.2.1 (.inr a) (inlIndex i) (inlIndex (p.symm i)) rfl) hS₁.symm).2.2
  have hM : ∀ x, S'.M (Pi.single x 1) = S.M (Pi.single x 1) := by
    rintro (i | a)
    · exact M_single_eq hS hS' hv hlow hlow' i
    · have h2 : (Pi.single (.inr a) 1 : J ⊕ J → ℤ) ∘ p.symm.sumCongr 1 = Pi.single (.inr a) 1 := by
        funext x
        rcases x with i | b <;> simp [Pi.single_apply]
      rw [h1.2.2.2, h2, hT.M_eq_of_forall_eq_zero fun i hi => ?_]
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      simp
  have hcol : ∀ l, S'.col l = S.col l := fun l => sub_eq_zero.1 (hS.eq_zero fun β => by
    rw [S.form_sub_right, hS.form_col, ← hS'.form_col β l, QuantumSeed.form, QuantumSeed.form, hΛ,
      sub_self])
  obtain rfl : S' = S := QuantumSeed.ext (Matrix.ext fun x l => congrFun (hcol l) x) hΛ
    (funext (M_eq_of_single hΛ hM))
  exact h1.symm

end FurtherTheorems.QuantumDouble
