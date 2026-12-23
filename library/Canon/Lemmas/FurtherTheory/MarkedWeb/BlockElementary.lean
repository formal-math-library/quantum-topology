import Canon.Topology.Knot.KhovanovRozansky.MOY
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Polynomials symmetric in blocks of variables

The fundamental theorem of symmetric polynomials for several blocks at once: the polynomials
symmetric in the variables of each block are the polynomials in the elementary symmetric
polynomials of the blocks, in one way.  The blocks are treated one after the other.

## Main results

* `FurtherTheory.injective_blockElementary`: uniqueness.
* `FurtherTheory.exists_blockElementary_eq`: existence.
-/

open MvPolynomial

namespace FurtherTheory

variable {S : Type*} (c : S → ℕ) (k : Type*) [CommRing k]

open scoped Classical in
/-- The substitution of the elementary symmetric polynomials of a block for its variables, for
the blocks in a finite set. -/
noncomputable def blockElementary (T : Finset S) :
    MvPolynomial (Σ s, Fin (c s)) k →ₐ[k] MvPolynomial (Σ s, Fin (c s)) k :=
  aeval fun v => if v.1 ∈ T then rename (Sigma.mk v.1) (esymm (Fin (c v.1)) k (v.2 + 1)) else X v

variable {c k}

/-- The variables of the blocks in the set. -/
theorem blockElementary_X_of_mem {T : Finset S} {s : S} (h : s ∈ T) (i : Fin (c s)) :
    blockElementary c k T (X ⟨s, i⟩) = rename (Sigma.mk s) (esymm (Fin (c s)) k (i + 1)) := by
  rw [blockElementary, aeval_X, if_pos h]

/-- The other variables. -/
theorem blockElementary_X_of_notMem {T : Finset S} {v : Σ s, Fin (c s)} (h : v.1 ∉ T) :
    blockElementary c k T (X v) = X v := by
  rw [blockElementary, aeval_X, if_neg h]

/-- The variables of a block outside the set stay. -/
theorem blockElementary_rename {T : Finset S} {s : S} (h : s ∉ T) (p : MvPolynomial (Fin (c s)) k) :
    blockElementary c k T (rename (Sigma.mk s) p) = rename (Sigma.mk s) p := by
  rw [← AlgHom.comp_apply]
  exact congrArg (fun f : MvPolynomial (Fin (c s)) k →ₐ[k] _ => f p) (algHom_ext fun i => by
    rw [AlgHom.comp_apply, rename_X, blockElementary_X_of_notMem h])

/-- The blocks are treated one after the other. -/
theorem blockElementary_cons {T : Finset S} {s : S} (h : s ∉ T) :
    blockElementary c k (Finset.cons s T h) =
      (blockElementary c k T).comp (blockElementary c k {s}) := by
  refine algHom_ext fun v => ?_
  obtain ⟨t, i⟩ := v
  rw [AlgHom.comp_apply]
  by_cases ht : t = s
  · subst ht
    rw [blockElementary_X_of_mem (Finset.mem_cons_self _ _),
      blockElementary_X_of_mem (Finset.mem_singleton_self _), blockElementary_rename h]
  · rw [blockElementary_X_of_notMem (T := {s}) (by simpa using ht)]
    by_cases hT : t ∈ T
    · rw [blockElementary_X_of_mem (Finset.mem_cons_of_mem hT), blockElementary_X_of_mem hT]
    · rw [blockElementary_X_of_notMem (T := T) (v := ⟨t, i⟩) hT,
        blockElementary_X_of_notMem (v := ⟨t, i⟩) (by simp [ht, hT])]

/-- A permutation of the variables within the blocks outside the set commutes with the
substitution. -/
theorem rename_blockElementary {T : Finset S} {φ : ∀ s, Equiv.Perm (Fin (c s))}
    (hφ : ∀ s ∈ T, φ s = 1) (p : MvPolynomial (Σ s, Fin (c s)) k) :
    rename (Equiv.sigmaCongrRight φ) (blockElementary c k T p) =
      blockElementary c k T (rename (Equiv.sigmaCongrRight φ) p) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine congrArg (fun f : MvPolynomial (Σ s, Fin (c s)) k →ₐ[k] _ => f p) (algHom_ext fun v => ?_)
  obtain ⟨t, i⟩ := v
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X]
  by_cases ht : t ∈ T
  · have h1 : Equiv.sigmaCongrRight φ ⟨t, i⟩ = ⟨t, i⟩ := by simp [hφ t ht]
    rw [h1, blockElementary_X_of_mem ht, rename_rename]
    congr 2
    funext j
    simp [hφ t ht]
  · rw [blockElementary_X_of_notMem ht, rename_X, blockElementary_X_of_notMem (by simpa using ht)]

/-- One block: the polynomial ring over the ring of the other variables. -/
theorem exists_splitBlock (s : S) :
    ∃ e : MvPolynomial (Σ s, Fin (c s)) k ≃ₐ[k]
        MvPolynomial (Fin (c s)) (MvPolynomial {v : Σ s, Fin (c s) // v.1 ≠ s} k),
      (∀ i, e (X ⟨s, i⟩) = X i) ∧ ∀ v, e (X v.1) = C (X v) := by
  classical
  let split : (Σ s, Fin (c s)) ≃ Fin (c s) ⊕ {v : Σ s, Fin (c s) // v.1 ≠ s} :=
    { toFun := fun v =>
        if h : v.1 = s then Sum.inl (Fin.cast (congrArg c h) v.2) else Sum.inr ⟨v, h⟩
      invFun := Sum.elim (fun i => ⟨s, i⟩) Subtype.val
      left_inv := by
        rintro ⟨t, i⟩
        by_cases h : t = s
        · subst h; simp
        · simp [h]
      right_inv := by
        rintro (i | ⟨v, hv⟩)
        · simp
        · simp [hv] }
  refine ⟨(renameEquiv k split).trans (sumAlgEquiv k _ _), fun i => ?_, fun v => ?_⟩
  · rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
      show split ⟨s, i⟩ = Sum.inl i by simp [split], sumAlgEquiv_X_inl]
  · rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
      show split v.1 = Sum.inr v by simp [split, v.2], sumAlgEquiv_X_inr]

/-- One block: the substitution is that of the elementary symmetric polynomials over the ring of
the other variables. -/
theorem exists_oneBlock (s : S) :
    Function.Injective (blockElementary c k {s}) ∧
      ∀ p : MvPolynomial (Σ s, Fin (c s)) k,
        (∀ φ : ∀ s, Equiv.Perm (Fin (c s)), (∀ t, t ≠ s → φ t = 1) →
          rename (Equiv.sigmaCongrRight φ) p = p) → ∃ q, blockElementary c k {s} q = p := by
  classical
  obtain ⟨e, he, he'⟩ := exists_splitBlock (c := c) (k := k) s
  let A := MvPolynomial {v : Σ s, Fin (c s) // v.1 ≠ s} k
  have hmap : ∀ p : MvPolynomial (Fin (c s)) k,
      e (rename (Sigma.mk s) p) = map (algebraMap k A) p := fun p => by
    refine congrArg (fun f : MvPolynomial (Fin (c s)) k →ₐ[k] MvPolynomial (Fin (c s)) A => f p)
      (algHom_ext (f := e.toAlgHom.comp (rename (Sigma.mk s))) (g := mapAlgHom (Algebra.ofId k A))
        fun i => ?_)
    simp [he]
  have hcomm : ∀ p, e (blockElementary c k {s} p) = (esymmAlgHom (Fin (c s)) A (c s) (e p)).1 :=
    fun p => by
      refine congrArg (fun f : MvPolynomial (Σ s, Fin (c s)) k →ₐ[k] MvPolynomial (Fin (c s)) A =>
        f p) (algHom_ext (f := e.toAlgHom.comp (blockElementary c k {s}))
          (g := (((symmetricSubalgebra (Fin (c s)) A).val.comp
            (esymmAlgHom (Fin (c s)) A (c s))).restrictScalars k).comp e.toAlgHom) fun v => ?_)
      obtain ⟨t, i⟩ := v
      by_cases h : t = s
      · subst h
        simp [blockElementary_X_of_mem, hmap, he, map_esymm, esymmAlgHom]
      · have h' := he' ⟨⟨t, i⟩, h⟩
        simp only at h'
        simp [blockElementary_X_of_notMem (T := {s}) (v := ⟨t, i⟩) (by simpa using h), h']
  refine ⟨fun p q h => e.injective ?_, fun p hp => ?_⟩
  · refine (esymmAlgHom_fin_bijective A (c s)).1 (Subtype.ext ?_)
    rw [← hcomm, ← hcomm, h]
  · have hsym : (e p).IsSymmetric := fun g => by
      have h := hp (Pi.mulSingle s g) fun t ht => Pi.mulSingle_eq_of_ne ht _
      conv_rhs => rw [← h]
      refine congrArg (fun f : MvPolynomial (Σ s, Fin (c s)) k →ₐ[k] MvPolynomial (Fin (c s)) A =>
        f p) (algHom_ext (f := ((rename g).restrictScalars k).comp e.toAlgHom)
          (g := e.toAlgHom.comp (rename _)) fun v => ?_)
      obtain ⟨t, i⟩ := v
      by_cases h : t = s
      · subst h
        simp [he]
      · have h' : ∀ j, e (X ⟨t, j⟩) = C (X ⟨⟨t, j⟩, h⟩) := fun j => he' ⟨⟨t, j⟩, h⟩
        simp [h', Pi.mulSingle_eq_of_ne h]
    obtain ⟨q, hq⟩ := (esymmAlgHom_fin_bijective A (c s)).2 ⟨e p, hsym⟩
    refine ⟨e.symm q, e.injective ?_⟩
    rw [hcomm, e.apply_symm_apply, hq]

/-- **Uniqueness** in the fundamental theorem for blocks. -/
theorem injective_blockElementary (T : Finset S) : Function.Injective (blockElementary c k T) := by
  induction T using Finset.cons_induction with
  | empty =>
    have h : blockElementary c k ∅ = AlgHom.id k _ := algHom_ext fun v =>
      blockElementary_X_of_notMem (Finset.notMem_empty _)
    rw [h]
    exact fun _ _ => id
  | cons s T hs ih =>
    rw [blockElementary_cons hs, AlgHom.coe_comp]
    exact ih.comp (exists_oneBlock s).1

/-- **Existence** in the fundamental theorem for blocks. -/
theorem exists_blockElementary_eq (T : Finset S) {p : MvPolynomial (Σ s, Fin (c s)) k}
    (hp : ∀ φ : ∀ s, Equiv.Perm (Fin (c s)), (∀ s ∉ T, φ s = 1) →
      rename (Equiv.sigmaCongrRight φ) p = p) : ∃ q, blockElementary c k T q = p := by
  induction T using Finset.cons_induction with
  | empty =>
    exact ⟨p, congrArg (fun f : MvPolynomial (Σ s, Fin (c s)) k →ₐ[k] _ => f p)
      (algHom_ext (g := AlgHom.id k _) fun v =>
        blockElementary_X_of_notMem (Finset.notMem_empty _))⟩
  | cons s T hs ih =>
    obtain ⟨q, rfl⟩ := ih fun φ hφ => hp φ fun t ht => hφ t fun h =>
      ht (Finset.mem_cons_of_mem h)
    obtain ⟨r, rfl⟩ := (exists_oneBlock s).2 q fun φ hφ =>
      injective_blockElementary T <| by
        rw [← rename_blockElementary fun t ht => hφ t fun h => hs (h ▸ ht)]
        exact hp φ fun t ht => hφ t fun h => ht (h ▸ Finset.mem_cons_self _ _)
    exact ⟨r, by rw [blockElementary_cons hs, AlgHom.comp_apply]⟩

/-- The values are symmetric in the variables of each block. -/
theorem blockElementary_mem_blockSymmetric {S : Type} [Fintype S] {c : S → ℕ}
    (p : MvPolynomial (Σ s, Fin (c s)) k) :
    blockElementary c k Finset.univ p ∈ blockSymmetric k c :=
  mem_blockSymmetric_of_rename_eq fun φ => by
    rw [← AlgHom.comp_apply]
    refine congrArg (fun f : MvPolynomial (Σ s, Fin (c s)) k →ₐ[k] _ => f p)
      (algHom_ext fun v => ?_)
    have h : Equiv.sigmaCongrRight φ ∘ Sigma.mk v.1 = Sigma.mk v.1 ∘ φ v.1 := rfl
    rw [AlgHom.comp_apply, blockElementary_X_of_mem (Finset.mem_univ v.1) v.2, rename_rename, h,
      ← rename_rename, rename_esymm]

/-- The polynomials symmetric in the variables of each block are polynomials in the elementary
symmetric polynomials of the blocks. -/
theorem exists_blockElementary_of_mem {S : Type} [Fintype S] {c : S → ℕ}
    {p : MvPolynomial (Σ s, Fin (c s)) k} (hp : p ∈ blockSymmetric k c) :
    ∃ q, blockElementary c k Finset.univ q = p :=
  exists_blockElementary_eq _ fun φ _ => by
    simp only [blockSymmetric, Algebra.mem_iInf, AlgHom.mem_equalizer, AlgHom.id_apply] at hp
    exact hp φ

end FurtherTheory
