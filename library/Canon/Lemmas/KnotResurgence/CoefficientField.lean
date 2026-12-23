/-
The field of the coefficients of the series of a Neumann–Zagier datum.
-/
import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.KnotResurgence.ConjugateSeries

/-!
# The field of the coefficients

The one-loop invariant and the coefficients of the series of a Neumann–Zagier datum lie in the field
that the shapes generate: an automorphism of the complex numbers that fixes the shapes fixes them.

## Main results

* `Complex.exists_algEquiv_apply_ne`: a complex number outside a subfield is moved by an
  automorphism over the subfield.
* `NeumannZagierDatum.oneLoop_mem_closure`,
  `NeumannZagierDatum.coeff_perturbativeSeries_mem_closure`: the field of the coefficients.
-/

open MvPolynomial in
/-- **A complex number outside a subfield is moved** by an automorphism of the complex numbers over
the subfield. -/
theorem Complex.exists_algEquiv_apply_ne {K : Type*} [Field K] [Algebra K ℂ] {z : ℂ}
    (hz : z ∉ Set.range (algebraMap K ℂ)) : ∃ σ : ℂ ≃ₐ[K] ℂ, σ z ≠ z := by
  have : CharZero K := (algebraMap K ℂ).charZero
  by_cases h : IsAlgebraic K z
  · let Q := algebraicClosure K ℂ
    have : IsAlgClosure K Q := algebraicClosure.isAlgClosure K ℂ
    have : IsGalois K Q := IsAlgClosure.isGalois K Q
    have hz' : (⟨z, mem_algebraicClosure_iff.2 h⟩ : Q) ∉ Set.range (algebraMap K Q) :=
      fun ⟨a, ha⟩ => hz ⟨a, congrArg Subtype.val ha⟩
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed] at hz'
    push Not at hz'
    obtain ⟨τ, hτ⟩ := hz'
    obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' Q ℂ
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_aeval_of_isTranscendenceBasis v hv
      (MvPolynomial.mapEquiv ι τ.toRingEquiv)
    have hσ' (a : Q) : σ a = τ a := by simpa using hσ (C a)
    refine ⟨.ofRingEquiv (f := σ) fun a => ?_, fun h2 => hτ (Subtype.ext ((hσ' _).symm.trans h2))⟩
    exact (hσ' (algebraMap K Q a)).trans (congrArg Subtype.val (τ.commutes a))
  · have hind : AlgebraicIndepOn K id ({z} : Set ℂ) :=
      (algebraicIndependent_singleton_iff (x := fun x : ({z} : Set ℂ) => id (x : ℂ))
        ⟨z, rfl⟩).2 h
    obtain ⟨t, hzt, ht⟩ := exists_isTranscendenceBasis_superset hind
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_aeval_of_isTranscendenceBasis _ ht
      (MvPolynomial.shiftEquiv fun _ : t => (1 : K)).toRingEquiv
    refine ⟨.ofRingEquiv (f := σ) fun a => ?_, fun h2 => ?_⟩
    · have h1 := hσ (C a)
      rw [aeval_C] at h1
      exact h1.trans ((congrArg _ ((MvPolynomial.shiftEquiv _).commutes a)).trans (aeval_C _ a))
    have h1 : σ z = z + 1 := by
      simpa [MvPolynomial.shiftEquiv_X] using hσ (X ⟨z, hzt rfl⟩)
    exact one_ne_zero (left_eq_add.1 (h2.symm.trans h1))

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- A number that the conjugates of a datum turn into its conjugates lies in the field of the
shapes. -/
theorem mem_closure_of_conjugate {f : NeumannZagierDatum ι → ℂ}
    (hf : ∀ σ : ℂ →+* ℂ, f (D.conjugate σ) = σ (f D)) :
    f D ∈ Subfield.closure (Set.range D.z) := by
  by_contra h
  obtain ⟨σ, hσ⟩ := Complex.exists_algEquiv_apply_ne (K := Subfield.closure (Set.range D.z))
    (z := f D) fun ⟨a, ha⟩ => h (ha ▸ a.2)
  have hz : (fun t => (σ : ℂ →+* ℂ) (D.z t)) = fun t => RingHom.id ℂ (D.z t) := funext fun t =>
    σ.commutes ⟨D.z t, Subfield.subset_closure (Set.mem_range_self t)⟩
  have hD : D.conjugate σ = D.conjugate (RingHom.id ℂ) := by simp only [conjugate, hz]
  exact hσ ((hf σ).symm.trans (congrArg f hD))

/-- **The one-loop invariant** lies in the field of the shapes. -/
theorem oneLoop_mem_closure : D.oneLoop ∈ Subfield.closure (Set.range D.z) :=
  D.mem_closure_of_conjugate (f := oneLoop) fun σ => ConjugateSeries.oneLoop_conjugate D σ

/-- **The coefficients of the series** lie in the field of the shapes. -/
theorem coeff_perturbativeSeries_mem_closure (k : ℕ) :
    PowerSeries.coeff k D.perturbativeSeries ∈ Subfield.closure (Set.range D.z) :=
  D.mem_closure_of_conjugate (f := fun D => PowerSeries.coeff k D.perturbativeSeries) fun σ =>
    ConjugateSeries.coeff_perturbativeSeries_conjugate D σ k

end NeumannZagierDatum
