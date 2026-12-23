import Canon.Lemmas.FurtherTheory.GluedManifold.PuncturedPlane
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Homology

/-!
# Manifolds that are not glued from disks

A space glued from disks has homology of finite type.  So the disjoint union of infinitely many
disks is not glued from disks, and neither is the plane without the integers, a connected surface
of infinite type.  The latter has a collar-gluing with two planes as its pieces; its collar, a
disjoint union of infinitely many disks, is not glued from disks.

## Main results

* `FurtherTheory.GluedManifold.IsGluedClass.not_of_homeomorph_nat_prod`: the disjoint union of
  infinitely many disks.
* `FurtherTheory.GluedManifold.IsGluedClass.not_of_homeomorph_compl_int`: the plane without the
  integers is not glued from disks.
* `FurtherTheory.GluedManifold.IsGluedClass.exists_isCollarGluing_not`: the union of two pieces
  glued from disks along a collar that is not.
-/

universe u

open AlgebraicTopology FactorizationHomology Set

namespace FurtherTheory.GluedManifold

variable {n : ℕ} {P : ∀ (M : Type u) [TopologicalSpace M], Prop} {M : Type u} [TopologicalSpace M]

/-- The disjoint union of infinitely many disks is not glued from disks. -/
theorem IsGluedClass.not_of_homeomorph_nat_prod (hP : IsGluedClass n P)
    (e : M ≃ₜ ℕ × EuclideanSpace ℝ (Fin n)) : ¬ P M := fun h => by
  obtain ⟨N, hN⟩ := hP.exists_isHomologyFinite h
  have := finite_of_isHomologyFinite hN (continuous_fst.comp e.continuous)
    (Prod.fst_surjective.comp e.surjective)
  exact not_finite ℕ

/-- The product of the line and the real line without the integers has infinitely many connected
components, so its homology is not of finite type. -/
theorem not_isHomologyFinite_prod_real (e : M ≃ₜ ↥(range ((↑) : ℤ → ℝ))ᶜ) (N : ℕ) :
    ¬ IsHomologyFinite (M × ℝ) N := fun h => by
  have hg : Continuous fun x : ↥(range ((↑) : ℤ → ℝ))ᶜ => ⌊(x : ℝ)⌋ := by
    refine continuous_discrete_rng.2 fun k => ?_
    convert (isOpen_Ioo (a := (k : ℝ)) (b := k + 1)).preimage continuous_subtype_val using 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, Int.floor_eq_iff, mem_Ioo, le_iff_lt_or_eq]
    exact and_congr_left fun _ => or_iff_left fun h => x.2 ⟨k, h⟩
  have := finite_of_isHomologyFinite h (hg.comp (e.continuous.comp continuous_fst)) fun k => by
    have hk : (k : ℝ) + 1 / 2 ∈ (range ((↑) : ℤ → ℝ))ᶜ := by
      rintro ⟨m, hm⟩
      have : (2 * m : ℝ) = 2 * k + 1 := by linarith
      norm_cast at this
      omega
    exact ⟨(e.symm ⟨_, hk⟩, 0), by simp [Int.floor_eq_iff]; norm_num⟩
  exact not_finite ℤ

/-- The plane without the integers is connected. -/
theorem isConnected_compl_range_int : IsConnected (range ((↑) : ℤ → ℂ))ᶜ :=
  (countable_range _).isConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)

/-- The plane without the integers has a collar-gluing with two planes as its pieces and the real
line without the integers as its hypersurface. -/
theorem exists_isCollarGluing_of_homeomorph_compl_int (e : M ≃ₜ ↥(range ((↑) : ℤ → ℂ))ᶜ) :
    ∃ f : C(M, ℝ), IsCollarGluing 2 f ∧
      Nonempty ((f ⁻¹' Ico (-1 : ℝ) 1) ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      Nonempty ((f ⁻¹' Ioc (-1 : ℝ) 1) ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      Nonempty ((f ⁻¹' {(0 : ℝ)}) ≃ₜ ↥(range ((↑) : ℤ → ℝ))ᶜ) := by
  obtain ⟨f, hf, ⟨e₁⟩, ⟨e₂⟩, ⟨e₀⟩⟩ := exists_isCollarGluing_compl_range_int
  have h (s : Set ℝ) : Nonempty ((f.comp ⟨e, e.continuous⟩ : C(M, ℝ)) ⁻¹' s ≃ₜ f ⁻¹' s) :=
    ⟨e.subtype fun _ => Iff.rfl⟩
  exact ⟨_, isCollarGluing_comp_homeomorph hf e, ⟨(h _).some.trans e₁⟩, ⟨(h _).some.trans e₂⟩,
    ⟨(h _).some.trans e₀⟩⟩

/-- **A connected surface that is not glued from disks**, although it has a collar-gluing with two
planes as its pieces: the plane without the integers. -/
theorem IsGluedClass.not_of_homeomorph_compl_int (hP : IsGluedClass 2 P)
    (e : M ≃ₜ ↥(range ((↑) : ℤ → ℂ))ᶜ) : ¬ P M := fun h => by
  obtain ⟨f, hf, ⟨e₁⟩, ⟨e₂⟩, ⟨e₀⟩⟩ := exists_isCollarGluing_of_homeomorph_compl_int e
  obtain ⟨N, hN⟩ := hP.exists_isHomologyFinite h
  have := e₁.contractibleSpace
  have := e₂.contractibleSpace
  exact not_isHomologyFinite_prod_real e₀ (N + 1) (isHomologyFinite_collar hf
    (hN.mono N.le_succ) (isHomologyFinite_of_contractibleSpace.mono (by simp))
    (isHomologyFinite_of_contractibleSpace.mono (by simp)))

/-- A connected surface and a collar-gluing of it such that the two pieces are glued from disks but
neither the collar nor the surface is. -/
theorem IsGluedClass.exists_isCollarGluing_not (hP : IsGluedClass 2 P) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ConnectedSpace M) (f : C(M, ℝ)),
      IsCollarGluing 2 f ∧ P (f ⁻¹' Ico (-1 : ℝ) 1) ∧ P (f ⁻¹' Ioc (-1 : ℝ) 1) ∧
        ¬ P ((f ⁻¹' {(0 : ℝ)}) × ℝ) ∧ ¬ P M := by
  have e : ULift.{u} ↥(range ((↑) : ℤ → ℂ))ᶜ ≃ₜ ↥(range ((↑) : ℤ → ℂ))ᶜ := Homeomorph.ulift
  have := isConnected_iff_connectedSpace.1 isConnected_compl_range_int
  obtain ⟨f, hf, ⟨e₁⟩, ⟨e₂⟩, ⟨e₀⟩⟩ := exists_isCollarGluing_of_homeomorph_compl_int e
  exact ⟨_, _, e.symm.surjective.connectedSpace e.symm.continuous, f, hf,
    hP.disks _ 1 (e₁.trans (Homeomorph.uniqueProd (Fin 1) _).symm),
    hP.disks _ 1 (e₂.trans (Homeomorph.uniqueProd (Fin 1) _).symm),
    fun h => (hP.exists_isHomologyFinite h).elim (not_isHomologyFinite_prod_real e₀),
    hP.not_of_homeomorph_compl_int e⟩

end FurtherTheory.GluedManifold
