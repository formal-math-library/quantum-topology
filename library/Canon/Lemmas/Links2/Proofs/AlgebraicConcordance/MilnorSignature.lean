import Canon.Lemmas.Links2.Proofs.AlgebraicConcordance.Admissible
import Canon.Lemmas.Links2.Proofs.AlgebraicConcordance.HermitianLine

/-!
# The signature invariant of a rational form

The proofs on the concordance of knots attach to an admissible rational form, for each complex
number `z`, the sum of the signatures at `z` of the rank one hermitian forms into which the form
decomposes. This is half of the Milnor signature of the form at `z`.

## Main results

* `Published2.Links.AlgebraicConcordance.milnorSignature_piForm`: the Milnor signatures of an
  orthogonal sum.
* `Published2.Links.AlgebraicConcordance.milnorSignature_atomForm`: the invariant of a family of
  rank one hermitian forms is half of the Milnor signature.
* `Published2.Links.AlgebraicConcordance.milnorSignature_eq_two_mul_formInvariant`: so is the
  invariant of an admissible form.
-/

open Module

universe u v

-- one `ℚ`-algebra structure on the fields of atoms
attribute [local instance 10000] AdjoinRoot.instAlgebra

namespace Published2.Links.AlgebraicConcordance

open Published2.AlgebraicConcordance

/-- The orthogonal sum of a finite family of admissible forms is admissible. -/
theorem isAdmissible_piForm {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℚ (U i)] {B : ∀ i, LinearMap.BilinForm ℚ (U i)} (hB : ∀ i, IsAdmissible (B i)) :
    IsAdmissible (AlgConc.piForm B) :=
  have (i : ι) := (hB i).finiteDimensional
  (isAdmissible_iff _).2 ⟨inferInstance, .pi fun i ↦ ((isAdmissible_iff _).1 (hB i)).2⟩

/-- **The Milnor signatures of the orthogonal sum** of a finite family of admissible forms are the
sums of their Milnor signatures. -/
theorem milnorSignature_piForm {ι : Type u} [Fintype ι] {U : ι → Type v} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℚ (U i)] {B : ∀ i, LinearMap.BilinForm ℚ (U i)} (hB : ∀ i, IsAdmissible (B i))
    (z : ℂ) : milnorSignature (AlgConc.piForm B) (isAdmissible_piForm hB) z =
      ∑ i, milnorSignature (B i) (hB i) z := by
  refine Fintype.induction_empty_option (P := fun α _ ↦ ∀ {U : α → Type v}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)] {B : ∀ i, LinearMap.BilinForm ℚ (U i)}
    (hB : ∀ i, IsAdmissible (B i)), milnorSignature (AlgConc.piForm B) (isAdmissible_piForm hB) z =
      ∑ i, milnorSignature (B i) (hB i) z) ?_ ?_ ?_ ι hB
  · intro α β _ e ih U _ _ B hB
    let := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp, ← ih fun i ↦ hB (e i)]
    refine milnorSignature_congr _ _ (LinearEquiv.piCongrLeft ℚ U e) (fun u v ↦ ?_) z
    rw [AlgConc.piForm_apply, AlgConc.piForm_apply, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg₂ (fun a b ↦ B (e i) a b) (Equiv.piCongrLeft_apply_apply U e u i)
      (Equiv.piCongrLeft_apply_apply U e v i)
  · intro U _ _ B hB
    exact milnorSignature_eq_zero_of_isotropic _ (P := ⊥) (fun u _ v _ ↦ by simp)
      (by rw [finrank_bot, finrank_zero_of_subsingleton]) z
  · intro α _ ih U _ _ B hB
    rw [Fintype.sum_option, ← ih fun i ↦ hB (some i), ← milnorSignature_orthogonalSum _ _
      ((hB none).orthogonalSum (isAdmissible_piForm fun i ↦ hB (some i)))]
    refine (milnorSignature_congr _ _ (LinearEquiv.piOptionEquivProd ℚ) (fun u v ↦ ?_) z).symm
    rw [AlgConc.piForm_apply, Fintype.sum_option, ← AlgConc.piForm_apply]
    rfl

/-- The form of a family of rank one hermitian forms is admissible. -/
theorem isAdmissible_atomForm {ι : Type*} [Fintype ι] (A : ι → AlgConc.Atom) :
    IsAdmissible (AlgConc.atomForm A) :=
  isAdmissible_piForm fun i ↦ (atomEquiv (A i)).isAdmissible_seifertForm

/-- **The invariant of a family of rank one hermitian forms is half of the Milnor signature** of
the orthogonal sum of their Seifert forms. -/
theorem milnorSignature_atomForm {ι : Type*} [Fintype ι] (A : ι → AlgConc.Atom) (z : ℂ) :
    milnorSignature (AlgConc.atomForm A) (isAdmissible_atomForm A) z =
      2 * AlgConc.atomInvariant A z := by
  rw [AlgConc.atomInvariant_apply, Finset.mul_sum]
  refine (milnorSignature_piForm (fun i ↦ (atomEquiv (A i)).isAdmissible_seifertForm) z).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [HermitianLine.milnorSignature_seifertForm, signature_atomEquiv]

/-- **The invariant of an admissible rational form is half of its Milnor signature**, at every
complex number. -/
theorem milnorSignature_eq_two_mul_formInvariant {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (B : LinearMap.BilinForm ℚ V) (hB : IsAdmissible B) (z : ℂ) :
    milnorSignature B hB z = 2 * AlgConc.formInvariant B z := by
  obtain ⟨ι, _, A, ⟨L, hL, hd⟩, h⟩ :=
    AlgConc.exists_decomposition_invariant ((isAdmissible_iff B).1 hB).2
  have hA := (isAdmissible_atomForm A).neg
  have h0 := milnorSignature_eq_zero_of_isotropic (hB.orthogonalSum hA) (P := L) hL hd z
  rw [milnorSignature_orthogonalSum hB hA, milnorSignature_neg (isAdmissible_atomForm A),
    milnorSignature_atomForm, ← h] at h0
  linarith

end Published2.Links.AlgebraicConcordance
