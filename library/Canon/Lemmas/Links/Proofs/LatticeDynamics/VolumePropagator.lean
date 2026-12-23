import Canon.Lemmas.LatticeDynamics.VolumeLimit
import Canon.Lemmas.Quantum.Lattice.Propagator
import Canon.Published.Lattice.VolumePropagator
import Canon.Quantum.Lattice.QuasiLocal

/-!
# Propagators of time-dependent interactions in finite volumes

For a time-dependent interaction on a quantum lattice system the propagator of a finite volume is
the solution of the Schrödinger equation of its Hamiltonian.  In
`Published.Lattice.IsVolumePropagator` it consists of operators of the volume, for the times in
`[0, 1]`; in `LatticeDynamics.IsVolumePropagator` of elements of an algebra that contains the terms
of the interaction, for all times, and the equation has the opposite sign.  In the quasi-local
algebra the two agree.

## Main results

* `Published.Links.VolumePropagator.isVolumePropagator_iff`: the propagators of the first kind are
  the restrictions of those of the second kind.
* `Published.Links.VolumePropagator.exists_isVolumePropagator`: every propagator of the second kind
  restricts to one of the first kind.
-/

open Set Quantum Quantum.Lattice Quantum.SpectralFlow
open scoped CStarAlgebra

namespace Published.Links.VolumePropagator

section Extension

variable {A : Type*} [CStarAlgebra A] {D U : ℝ → A}

/-- The solution for a constant generator. -/
theorem exists_solution {c : A} (hc : IsSelfAdjoint c) (a : ℝ) : ∃ W : ℝ → A, W a = 1 ∧
    (∀ t, W t ∈ unitary A) ∧ ∀ t, HasDerivAt W (-(Complex.I • (c * W t))) t := by
  obtain ⟨U, h1, h2, h3, -⟩ := LatticeDynamics.exists_propagator (D := fun _ => c) (C := ‖c‖₊)
    continuous_const (fun _ => hc) fun _ => le_rfl
  exact ⟨U a, h1 a, h2 a, h3 a⟩

/-- A propagator on `[0, 1]` continues to all times, with a constant generator outside. -/
theorem exists_extension (hU : IsPropagator D 0 U) : ∃ G : ℝ → A, EqOn G U (Icc 0 1) ∧
    (∀ t, G t ∈ unitary A) ∧
      ∀ t, HasDerivAt G (-(Complex.I • (D (projIcc 0 1 zero_le_one t) * G t))) t := by
  obtain ⟨W, hW, hWu, hW'⟩ := exists_solution (hU.isSelfAdjoint (t := 0) (by simp)) 0
  obtain ⟨Z, hZ, hZu, hZ'⟩ := exists_solution (hU.isSelfAdjoint (t := 1) (by simp)) 1
  let G (t : ℝ) : A := if t < 0 then W t * U 0 else if t ≤ 1 then U t else Z t * U 1
  have h0 : ∀ t ≤ 0, G t = W t * U 0 := fun t ht => by
    obtain ht | rfl := ht.lt_or_eq
    · exact if_pos ht
    · simp [G, hW]
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, G t = U t := fun t ht => by simp [G, ht.1.not_gt, ht.2]
  have h2 : ∀ t ≥ 1, G t = Z t * U 1 := fun t ht => by
    obtain ht | rfl := ht.lt_or_eq
    · simp [G, ht.not_ge, (zero_lt_one.trans ht).not_gt]
    · simp [G, hZ]
  refine ⟨G, h1, fun t => ?_, fun t => ?_⟩
  · obtain ht | ht := le_total t 0
    · exact h0 t ht ▸ mul_mem (hWu t) (hU.mem_unitary 0 (by simp))
    obtain ht' | ht' := le_total t 1
    · exact h1 t ⟨ht, ht'⟩ ▸ hU.mem_unitary t ⟨ht, ht'⟩
    · exact h2 t ht' ▸ mul_mem (hZu t) (hU.mem_unitary 1 (by simp))
  · have key {S : Set ℝ} {v : A} (hS : IsClosed S) (h : t ∈ S → HasDerivWithinAt G v S t) :
        HasDerivWithinAt G v S t := by
      by_cases ht : t ∈ S
      exacts [h ht, HasFDerivWithinAt.of_notMem_closure (hS.closure_eq.symm ▸ ht)]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := 1), ← Iic_union_Icc_eq_Iic zero_le_one]
    refine ((key isClosed_Iic fun ht => ?_).union (key isClosed_Icc fun ht => ?_)).union
      (key isClosed_Ici fun ht => ?_)
    · rw [h0 t ht, projIcc_of_le_left zero_le_one ht]
      exact (((hW' t).mul_const (U 0)).hasDerivWithinAt.congr h0 (h0 t ht)).congr_deriv (by
        simp [mul_assoc])
    · rw [h1 t ht, projIcc_of_mem zero_le_one ht]
      exact ((hU.hasDerivWithinAt t ht).congr h1 (h1 t ht)).congr_deriv (neg_smul _ _)
    · rw [h2 t ht, projIcc_of_right_le zero_le_one ht]
      exact (((hZ' t).mul_const (U 1)).hasDerivWithinAt.congr h2 (h2 t ht)).congr_deriv (by
        simp [mul_assoc])

end Extension

section Slice

variable {A : Type*} [CStarAlgebra A] {n : Type*} [Fintype n]

/-- An algebra that contains the operators on a finite-dimensional space projects to them by a
continuous map that is linear for the multiplication by these operators on the left. -/
theorem exists_slice (ι : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →⋆ₐ[ℂ] A)
    (hι : Function.Injective ι) : ∃ E : A →L[ℂ] EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n,
      E 1 = 1 ∧ ∀ b a, E (ι b * a) = b * E a := by
  classical
  obtain _ | _ := subsingleton_or_nontrivial A
  · have := hι.subsingleton
    exact ⟨0, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨φ, -, hφ⟩ := exists_dual_vector' ℂ (1 : A)
  rw [norm_one, RCLike.ofReal_one] at hφ
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  let e (i j : n) : Matrix n n ℂ := Matrix.single i j 1
  let C : A →ₗ[ℂ] Matrix n n ℂ :=
    { toFun a := .of fun i l => φ (∑ k, ι (T (e k i)) * a * ι (T (e l k)))
      map_add' a b := by ext; simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' c a := by ext; simp [Finset.mul_sum] }
  have hC : Continuous C := continuous_matrix fun i l => φ.continuous.comp (by fun_prop)
  have h1 : C 1 = 1 := by
    ext i l
    have : ∑ k, e k i * e l k = if i = l then 1 else 0 := by
      split_ifs with h
      · subst h
        simp [e, Matrix.sum_single_one]
      · simp [e, h]
    simp only [C, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, mul_one]
    simp only [← map_mul, ← map_sum, this]
    split_ifs with h <;> simp [h, hφ, Matrix.one_apply]
  have h2 (B : Matrix n n ℂ) (a : A) : C (ι (T B) * a) = B * C a := by
    have (k i : n) : e k i * B = ∑ m, B i m • e k m := by
      ext p q
      by_cases h : k = p <;> simp [e, h, Matrix.sum_apply, Matrix.single_apply, Matrix.mul_apply]
    ext i l
    simp only [C, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.mul_apply, ← mul_assoc]
    simp only [← map_mul, this, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      smul_eq_mul]
    exact Finset.sum_comm
  refine ⟨⟨T.toAlgEquiv.toLinearMap ∘ₗ C,
    T.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp hC⟩,
    (congrArg T h1).trans (map_one T), fun b a => ?_⟩
  obtain ⟨B, rfl⟩ := T.surjective b
  exact (congrArg T (h2 B a)).trans (map_mul T _ _)

end Slice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
  {Φ : ℝ → ∀ X : Finset V, VolumeOp d X} {Λ : Finset V}
include hι

/-- The Hamiltonian of a finite volume in the quasi-local algebra. -/
theorem apply_volumeHamiltonian (Φ : ∀ X : Finset V, VolumeOp d X) (Λ : Finset V) :
    ι Λ (volumeHamiltonian Φ Λ) = ∑ X ∈ Λ.powerset, ι X (Φ X) := by
  simp only [volumeHamiltonian, map_sum, hι.apply_includeOp]
  exact Finset.sum_coe_sort Λ.powerset fun X => ι X (Φ X)

/-- A propagator in the quasi-local algebra for all times restricts to the propagator of the volume
for the times in `[0, 1]`. -/
theorem exists_isVolumePropagator {Φ' : Finset V → ℝ → A} {U' : ℝ → ℝ → A}
    (h : LatticeDynamics.IsVolumePropagator Φ' Λ U')
    (hΦ : ∀ X ⊆ Λ, ∀ t ∈ Icc (0 : ℝ) 1, Φ' X t = -ι X (Φ t X)) :
    ∃ U : ℝ → ℝ → VolumeOp d Λ, Published.Lattice.IsVolumePropagator Φ Λ U ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, U' s t = ι Λ (U t s) := by
  obtain ⟨E, hE1, hE⟩ := exists_slice (ι Λ) (hι.injective Λ)
  have hP : ∀ s ∈ Icc (0 : ℝ) 1, IsPropagator (fun t => ι Λ (volumeHamiltonian (Φ t) Λ)) s (U' s) :=
    fun s hs => ⟨hs, fun t _ => h.mem_unitary s t, h.self s, fun t ht =>
      (h.hasDerivAt s t).hasDerivWithinAt.congr_deriv (by
        rw [LatticeDynamics.generatorField, apply_volumeHamiltonian hι, neg_smul,
          Finset.sum_congr rfl fun X hX => hΦ X (Finset.mem_powerset.1 hX) t ht,
          Finset.sum_neg_distrib, neg_neg])⟩
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => E (U' s t))
      ((-Complex.I) • (volumeHamiltonian (Φ t) Λ * E (U' s t))) (Icc 0 1) t := fun s hs t ht =>
    ((E.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      ((hP s hs).hasDerivWithinAt t ht)).congr_deriv ((map_smul E _ _).trans (by rw [hE]))
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, U' s t = ι Λ (E (U' s t)) := fun s hs =>
    (hP s hs).eqOn_solution (by rw [h.self, hE1, map_one]) fun t ht =>
      (({ (ι Λ).toAlgHom.toLinearMap.restrictScalars ℝ with cont := map_continuous (ι Λ) } :
        VolumeOp d Λ →L[ℝ] A).hasFDerivAt.comp_hasDerivWithinAt t (hd s hs t ht)).congr_deriv
          ((map_smul (ι Λ) _ _).trans (by rw [map_mul]))
  refine ⟨fun t s => E (U' s t), fun s hs => ⟨hs, fun t ht => ?_, ?_, hd s hs⟩, heq⟩
  · have hu := h.mem_unitary s t
    rw [heq s hs t ht] at hu
    exact ⟨hι.injective Λ (by rw [map_mul, map_star, map_one]; exact hu.1),
      hι.injective Λ (by rw [map_mul, map_star, map_one]; exact hu.2)⟩
  · exact (congrArg E (h.self s)).trans hE1

/-- **Propagators in finite volumes.**  A family of operators of a finite volume is the propagator
`Published.Lattice.IsVolumePropagator` of a time-dependent interaction exactly when it is the
restriction to the times in `[0, 1]` of a propagator `LatticeDynamics.IsVolumePropagator` in the
quasi-local algebra, for the interaction with the opposite sign, continued by constants. -/
theorem isVolumePropagator_iff {U : ℝ → ℝ → VolumeOp d Λ} :
    Published.Lattice.IsVolumePropagator Φ Λ U ↔ ∃ U' : ℝ → ℝ → A,
      LatticeDynamics.IsVolumePropagator (fun X t => -ι X (Φ (projIcc 0 1 zero_le_one t) X)) Λ U' ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, U' s t = ι Λ (U t s) := by
  constructor
  · intro hU
    obtain ⟨G, hG, hGu, hG'⟩ := exists_extension ((hU 0 (by simp)).map (ι Λ))
    have hd (s t : ℝ) := (hG' t).mul_const (star (G s))
    refine ⟨fun s t => G t * star (G s), ⟨fun s => Unitary.mul_star_self_of_mem (hGu s),
      fun s t => mul_mem (hGu t) (Unitary.star_mem (hGu s)), fun s t => (hd s t).congr_deriv ?_,
      fun r s t => ?_⟩, fun s hs => ?_⟩
    · rw [LatticeDynamics.generatorField, apply_volumeHamiltonian hι, Finset.sum_neg_distrib,
        neg_neg, neg_mul, smul_mul_assoc, mul_assoc]
    · rw [mul_assoc, ← mul_assoc (star (G r)), Unitary.star_mul_self_of_mem (hGu r), one_mul]
    · refine fun t ht => (((hU s hs).map (ι Λ)).eqOn_solution (V := fun t => G t * star (G s))
        (Unitary.mul_star_self_of_mem (hGu s)) (fun t ht => ?_) ht).symm
      refine (hd s t).hasDerivWithinAt.congr_deriv ?_
      rw [projIcc_of_mem zero_le_one ht, neg_mul, smul_mul_assoc, mul_assoc, neg_smul]
  · rintro ⟨U', h, hU⟩
    obtain ⟨W, hW, hUW⟩ := exists_isVolumePropagator hι (Φ := Φ) h fun X _ t ht => by
      rw [projIcc_of_mem zero_le_one ht]
    have heq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, U t s = W t s := fun s hs t ht =>
      hι.injective Λ ((hU s hs t ht).symm.trans (hUW s hs t ht))
    exact fun s hs => ⟨hs, fun t ht => heq s hs t ht ▸ (hW s hs).mem_unitary t ht,
      (heq s hs s hs).trans (hW s hs).apply_self, fun t ht =>
        (((hW s hs).hasDerivWithinAt t ht).congr (heq s hs) (heq s hs t ht)).congr_deriv (by
          rw [heq s hs t ht])⟩

end Published.Links.VolumePropagator
