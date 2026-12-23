/-
Modules over Laurent polynomials that are lines along every variable.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.LaurentCone

/-!
# Modules that are lines along every variable

## Main definitions

* `FloerTheory.TwistedInfinity.laurentSplit i`: Laurent polynomials as polynomials in one variable.

## Main results

* `FloerTheory.TwistedInfinity.single_mem`: an ideal that contains the coefficients of its elements
  with respect to each variable contains their monomials.
* `FloerTheory.TwistedInfinity.exists_line`: a module that is a line along every variable is a line.
-/

open LaurentPolynomial

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {s : ℕ}

/-- The exponent of the `i`-th variable and those of the others. -/
def splitExponents (i : Fin (s + 1)) : (Fin (s + 1) → ℤ) ≃+ ℤ × (Fin s → ℤ) where
  toEquiv := (Fin.insertNthEquiv (fun _ => ℤ) i).symm
  map_add' _ _ := rfl

/-- Laurent polynomials as Laurent polynomials in the `i`-th variable. -/
def laurentSplit (i : Fin (s + 1)) : Laurent (s + 1) ≃+* (Laurent s)[T;T⁻¹] :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℤ (splitExponents i)).trans AddMonoidAlgebra.curryRingEquiv

theorem laurentSplit_single (i : Fin (s + 1)) (g : Fin (s + 1) → ℤ) (m : ℤ) :
    laurentSplit i (.single g m) = .single (g i) (.single (i.removeNth g) m) := by
  rw [laurentSplit, RingEquiv.trans_apply, AddMonoidAlgebra.mapDomainRingEquiv_single]
  exact AddMonoidAlgebra.curryRingEquiv_single _ _ _

theorem laurentSplit_symm_single (i : Fin (s + 1)) (n : ℤ) (g : Fin s → ℤ) (m : ℤ) :
    (laurentSplit i).symm (.single n (.single g m)) = .single (i.insertNth n g) m := by
  rw [RingEquiv.symm_apply_eq, laurentSplit_single]
  simp

theorem coeff_laurentSplit (i : Fin (s + 1)) (f : Laurent (s + 1)) (n : ℤ) (g : Fin s → ℤ) :
    ((laurentSplit i f).coeff n).coeff g = f.coeff (i.insertNth n g) := by
  change (AddMonoidAlgebra.coeff
    (AddMonoidAlgebra.mapDomainRingEquiv ℤ (splitExponents i) f)) (n, g) = _
  rw [AddMonoidAlgebra.coeff_mapDomainRingEquiv]
  rfl

theorem constants_laurentSplit (i : Fin (s + 1)) : constants (laurentSplit i) = laurentFace i := by
  refine RingHom.ext fun f => (laurentSplit i).symm_apply_eq.2 ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [map_add, map_add, map_add, hf, hf']
  | single g m =>
    rw [← LaurentPolynomial.single_eq_C]
    refine Eq.trans ?_ (congrArg (laurentSplit i) AddMonoidAlgebra.mapDomain_single).symm
    simp [laurentSplit_single, insertZero]

theorem laurentSplit_symm_T (i : Fin (s + 1)) : (laurentSplit i).symm (T 1) = laurentUnit i := by
  have h : i.removeNth (Pi.single i 1 : Fin (s + 1) → ℤ) = 0 := by
    ext j
    simp [Fin.removeNth]
  rw [RingEquiv.symm_apply_eq, laurentUnit, laurentSplit_single, h, Pi.single_eq_same]
  rfl

/-- The part of a Laurent polynomial of one degree in a variable. -/
theorem coeff_laurentSplit_symm_C_mul_T (i : Fin (s + 1)) (f : Laurent (s + 1)) (n : ℤ)
    (g : Fin (s + 1) → ℤ) :
    ((laurentSplit i).symm (C ((laurentSplit i f).coeff n) * T n)).coeff g =
      if g i = n then f.coeff g else 0 := by
  have h (f : Laurent (s + 1)) : f.coeff g = ((laurentSplit i f).coeff (g i)).coeff
      (i.removeNth g) := by
    rw [coeff_laurentSplit, Fin.insertNth_self_removeNth]
  rw [h, RingEquiv.apply_symm_apply, ← LaurentPolynomial.single_eq_C_mul_T, h f,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hn : n = g i
  · rw [if_pos hn, if_pos hn.symm, hn]
  · rw [if_neg hn, if_neg (Ne.symm hn)]
    rfl

/-- An ideal that contains the parts of its elements of each degree in each variable contains their
monomials. -/
theorem single_mem {I : Ideal (Laurent (s + 1))} (hI : ∀ i, ∀ f ∈ I, ∀ n,
    constants (laurentSplit i) ((laurentSplit i f).coeff n) ∈ I) {f : Laurent (s + 1)} (hf : f ∈ I)
    (g : Fin (s + 1) → ℤ) : AddMonoidAlgebra.single g (f.coeff g) ∈ I := by
  classical
  have h (S : Finset (Fin (s + 1))) : ∃ f' ∈ I, ∀ g', f'.coeff g' =
      if ∀ i ∈ S, g' i = g i then f.coeff g' else 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f, hf, by simp⟩
    | insert i S hi hS =>
      obtain ⟨f', hf', h⟩ := hS
      refine ⟨(laurentSplit i).symm (C ((laurentSplit i f').coeff (g i)) * T (g i)), ?_,
        fun g' => ?_⟩
      · rw [map_mul]
        exact I.mul_mem_right _ (hI i f' hf' _)
      · rw [coeff_laurentSplit_symm_C_mul_T, h]
        simp only [Finset.forall_mem_insert, ite_and]
  obtain ⟨f', hf', h⟩ := h Finset.univ
  convert hf'
  ext g'
  rw [h, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hg : g = g'
  · subst hg
    rw [if_pos rfl, if_pos fun _ _ => rfl]
  · rw [if_neg hg, if_neg fun h => hg (funext fun i => (h i (Finset.mem_univ i)).symm)]

variable {V : Type*} [AddCommGroup V] [Module (Laurent (s + 1)) V]
  {H : Submodule (Laurent (s + 1)) V}

/-- **A module that is a line along every variable is a line.** -/
theorem exists_line {χ : Fin (s + 1) → Laurent (s + 1) →+* ℤ} {a : Fin (s + 1) → Laurent (s + 1)}
    {c : Fin (s + 1) → V} (h : ∀ i, IsLineAlong (laurentSplit i) H (χ i) (a i) (c i)) {z : V}
    (hz : z ∈ H) : ∃ n : ℤ, z = n • c 0 := by
  -- the elements act in the same way
  have h₁ (i j : Fin (s + 1)) : a j • c i = c i := by
    obtain ⟨n, hn⟩ := (h j).exists_eq (h i).mem
    have h₁ : a j • a j • c i = a j • c i := by
      rw [hn, smul_comm, (h j).smul, (h j).map_eq_one, one_smul]
    rw [(h i).smul, smul_comm, (h i).smul, smul_smul, ← sub_eq_zero, ← sub_smul] at h₁
    have h₂ := (h i).eq_zero h₁
    rw [← mul_sub_one, mul_eq_zero, sub_eq_zero] at h₂
    rcases h₂ with h₂ | h₂
    · have hu := (((isUnit_T 1).map (laurentSplit j).symm).map (χ i))
      have h₃ := (h j).eq_zero_of_smul (h i).mem (by rw [(h i).smul, h₂, zero_smul]) hu.unit
        ((h i).smul _)
      exact absurd ((h i).eq_zero (n := 1) (by rw [h₃, smul_zero])) one_ne_zero
    · rw [(h i).smul, h₂, one_smul]
  have h₂ (i j : Fin (s + 1)) {z : V} (hz : z ∈ H) : a i • z = a j • z := by
    obtain ⟨m, hm⟩ := (h i).exists_eq hz
    obtain ⟨n, hn⟩ := (h j).exists_eq hz
    calc a i • z = a j • a i • z := by rw [hm, smul_comm, h₁]
      _ = a i • a j • z := smul_comm _ _ _
      _ = a j • z := by rw [hn, smul_comm, h₁]
  -- the polynomials that are zero on the other part
  let I := (H ⊓ LinearMap.ker (LinearMap.lsmul (Laurent (s + 1)) V (a 0))).annihilator
  have hI {f : Laurent (s + 1)} : f ∈ I ↔ ∀ x ∈ H, a 0 • x = 0 → f • x = 0 :=
    Submodule.mem_annihilator.trans ⟨fun h x hx hx' => h x ⟨hx, hx'⟩, fun h x hx => h x hx.1 hx.2⟩
  have hI' (g : Fin (s + 1) → ℤ) : AddMonoidAlgebra.single g ((a 0).coeff g) ∈ I :=
    single_mem (fun i f hf n => hI.2 fun x hx hx' => (h i).coeff_smul (fun y hy hy' =>
      hI.1 hf y hy (by rw [h₂ 0 i hy, hy'])) n x hx (by rw [h₂ i 0 hx, hx']))
      (hI.2 fun _ _ h => h) g
  obtain ⟨n, hn⟩ := (h 0).exists_eq hz
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_zero]
  have hx : z - a 0 • z ∈ H := H.sub_mem hz (H.smul_mem _ hz)
  have hx' : a 0 • (z - a 0 • z) = 0 := by rw [smul_sub, hn, smul_comm, h₁, sub_self]
  have hx'' (g : Fin (s + 1) → ℤ) : (a 0).coeff g • (z - a 0 • z) = 0 := by
    have h₃ : (((a 0).coeff g : ℤ) : Laurent (s + 1)) =
        AddMonoidAlgebra.single (-g) 1 * AddMonoidAlgebra.single g ((a 0).coeff g) := by
      rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
      rfl
    rw [← Int.cast_smul_eq_zsmul (Laurent (s + 1)), h₃, mul_smul, hI.1 (hI' g) _ hx hx', smul_zero]
  generalize z - a 0 • z = x at hx'' ⊢
  rw [← one_smul ℤ x, ← (h 0).map_eq_one, ← AddMonoidAlgebra.sum_coeff_single (a 0),
    Finsupp.sum, map_sum, Finset.sum_smul]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [← mul_one ((a 0).coeff g), ← smul_eq_mul, ← AddMonoidAlgebra.smul_single, map_zsmul,
    smul_assoc, smul_comm, hx'', smul_zero]

end FloerTheory.TwistedInfinity
