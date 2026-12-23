import Canon.Grid.MarkedComplex
import Canon.Lemmas.Grid.FilteredEquiv

/-!
# Filtered quasi-isomorphism of marked grid complexes

For signs that can serve, two marked grid diagrams are related by `Grid.Diagram.FilteredEquiv`
exactly when their grid complexes over the variables of the marked columns are quasi-isomorphic as
filtered chain complexes, in the sense of `Grid.FilteredQuasiIsomorphic`.

## Main results

* `Published3.Links.FilteredEquiv.filteredQuasiIsomorphicAlong_iff`: comparison along renamings of
  the variables is quasi-isomorphism over the smaller polynomial ring.
* `Published3.Links.FilteredEquiv.filteredEquiv_iff`
-/

universe u v w w'

namespace Published3.Links.FilteredEquiv

open Grid

section Along

variable {k : Type u} [CommRing k] {σ τ τ' : Type w} {ι : Type w'} {g : σ → ι → ℚ} {A B : Type v}
  [AddCommGroup A] [AddCommGroup B] [Module (MvPolynomial τ k) A] [Module (MvPolynomial τ' k) B]
  (u : σ → τ) (u' : σ → τ')
  [Module (MvPolynomial σ k) A] [Module (MvPolynomial σ k) B]
  (hA : ∀ (p : MvPolynomial σ k) (a : A), p • a = MvPolynomial.rename u p • a)
  (hB : ∀ (p : MvPolynomial σ k) (b : B), p • b = MvPolynomial.rename u' p • b)
  {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial τ k) A}
  {levelA' : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
  {dA : A →ₗ[MvPolynomial τ k] A} {dA' : A →ₗ[MvPolynomial σ k] A}
  {gradeB : ℤ → AddSubgroup B} {levelB : (ι → ℚ) → Submodule (MvPolynomial τ' k) B}
  {levelB' : (ι → ℚ) → Submodule (MvPolynomial σ k) B}
  {dB : B →ₗ[MvPolynomial τ' k] B} {dB' : B →ₗ[MvPolynomial σ k] B}

include hA hB in
/-- The comparison of complexes over two polynomial rings along renamings of the variables is the
quasi-isomorphism of these complexes over the smaller polynomial ring. -/
theorem filteredQuasiIsomorphicAlong_iff (hlA : ∀ s a, a ∈ levelA' s ↔ a ∈ levelA s)
    (hdA : ∀ a, dA' a = dA a) (hlB : ∀ s b, b ∈ levelB' s ↔ b ∈ levelB s)
    (hdB : ∀ b, dB' b = dB b) :
    FilteredQuasiIsomorphicAlong g u u' gradeA levelA dA gradeB levelB dB ↔
      FilteredQuasiIsomorphic g gradeA levelA' dA' gradeB levelB' dB' := by
  constructor
  · rintro ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩
    refine ⟨C, i1, i2, gradeC, levelC, dC, hC,
      ⟨{ toFun := φ, map_add' := φ.map_add, map_smul' := fun p c => ?_ }, ?_⟩,
      { toFun := ψ, map_add' := ψ.map_add, map_smul' := fun p c => ?_ }, ?_⟩
    · rw [RingHom.id_apply, φ.map_smulₛₗ, hA]
      rfl
    · simpa only [IsFilteredQuasiIso, LinearMap.coe_mk, AddHom.coe_mk, hlA, hdA] using hφ
    · rw [RingHom.id_apply, ψ.map_smulₛₗ, hB]
      rfl
    · simpa only [IsFilteredQuasiIso, LinearMap.coe_mk, AddHom.coe_mk, hlB, hdB] using hψ
  · rintro ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩
    refine ⟨C, i1, i2, gradeC, levelC, dC, hC,
      ⟨{ toFun := φ, map_add' := φ.map_add, map_smul' := fun p c => ?_ }, ?_⟩,
      { toFun := ψ, map_add' := ψ.map_add, map_smul' := fun p c => ?_ }, ?_⟩
    · rw [φ.map_smul, hA]
      rfl
    · simpa only [IsFilteredQuasiIso, LinearMap.coe_mk, AddHom.coe_mk, hlA, hdA] using hφ
    · rw [ψ.map_smul, hB]
      rfl
    · simpa only [IsFilteredQuasiIso, LinearMap.coe_mk, AddHom.coe_mk, hlB, hdB] using hψ

end Along

/-- **Filtered quasi-isomorphism of marked grid complexes**: for signs that can serve, the relation
of the proofs is the quasi-isomorphism of the filtered grid complexes over the variables of the
marked columns. -/
theorem filteredEquiv_iff {n n' l : ℕ} (k : Type u) [CommRing k] (G : Diagram n) (G' : Diagram n')
    (m : Fin l → Fin n) (m' : Fin l → Fin n') (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ} (hS : IsSignFunction k S)
    (hS' : IsSignFunction k S') :
    G.FilteredEquiv k G' m m' e e' S S' ↔
      FilteredQuasiIsomorphic (fun i : Fin l => Pi.single i (1 : ℚ))
        (G.markedGridComplex k S m e).2.1 (G.markedGridComplex k S m e).2.2
        (G.markedGridComplex k S m e).1 (G'.markedGridComplex k S' m' e').2.1
        (G'.markedGridComplex k S' m' e').2.2 (G'.markedGridComplex k S' m' e').1 := by
  have hd := G.gridDifferential_eq k S hS
  have hd' := G'.gridDifferential_eq k S' hS'
  let _ : Module (MvPolynomial (Fin l) k) (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
    (markedGridModule k m).isModule
  let _ : Module (MvPolynomial (Fin l) k) (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') k) :=
    (markedGridModule k m').isModule
  exact filteredQuasiIsomorphicAlong_iff m m' (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => Iff.rfl) (fun a => DFunLike.congr_fun hd a)
    (fun _ _ => Iff.rfl) fun b => DFunLike.congr_fun hd' b

end Published3.Links.FilteredEquiv
