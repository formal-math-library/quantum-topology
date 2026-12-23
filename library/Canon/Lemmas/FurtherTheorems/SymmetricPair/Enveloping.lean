/-
Elements of a semisimple Lie algebra in its enveloping algebra.
-/
import Canon.Lemmas.FurtherTheory.ClassicalLimit.Lattice
import Canon.Lemmas.FurtherTheory.ClassicalLimit.Specialisation
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius
import Canon.Lemmas.QuantumGroup.SerreLadder
import Canon.Lemmas.RootSystem.CartanDet

/-!
# The elements of a semisimple Lie algebra in its enveloping algebra

* `FurtherTheorems.SymmetricPair.linearIndependent_h`: the `h_i` are linearly independent in `U(𝔤)`.
* `FurtherTheorems.SymmetricPair.ι_apply_eq_of_mem_adjoin`: an automorphism fixes the image in `U(𝔤)`
  of every `x` in `𝔤` that lies in the enveloping algebra of its fixed points.
-/

namespace FurtherTheorems.SymmetricPair

open QuantumGroup CartanDatum FurtherTheory.ClassicalLimit Finsupp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The generators `f_i` of the enveloping algebra do not vanish. -/
theorem f_ne_zero (hC : C.IsFiniteType) (i : I) : Enveloping.f C i ≠ 0 := by
  intro h
  obtain ⟨sp, hsp⟩ := Uq.exists_isQuotientSpecialisation hC
  obtain ⟨y, z, hyz⟩ := (hsp.2.2.2 ⟨_, Uq.F_mem_classicalForm i⟩).1 ((hsp.apply_F i).trans h)
  -- so `(q - 1)⁻¹ F_i` lies in `U_A`
  have hF : (RatFunc.X - 1 : RatFunc ℂ)⁻¹ • Uq.F (RatFunc ℂ) (genericParameter ℂ)
      (RootDatum.rootLattice C) i ∈ Uq.classicalForm C := by
    change Uq.F (RatFunc ℂ) (genericParameter ℂ) (RootDatum.rootLattice C) i = _ at hyz
    rw [hyz, smul_add, inv_smul_smul₀ X_sub_one_ne_zero, Finset.smul_sum]
    refine add_mem y.2 (sum_mem fun l _ => ?_)
    rw [← smul_mul_assoc]
    exact mul_mem (Uq.smul_K_sub_one_mem_classicalForm _) (z l).2
  -- and with it the coefficient
  obtain ⟨W, hW, -, hint⟩ := Uq.exists_integralWordBasis (C := C)
  have hi : [i] ∈ W := by
    by_contra hi
    have h0 := hW [i]
    rw [show {J | J ∈ W ∧ J.Perm [i]} = ∅ from Set.eq_empty_of_forall_notMem fun J hJ =>
      hi (List.perm_singleton.1 hJ.2 ▸ hJ.1), Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot] at h0
    exact Uq.pow_F_ne_zero (k := RatFunc ℂ) (q := genericParameter ℂ) (RootDatum.rootLattice C) i 1
      (by simpa [Uq.negWord] using h0)
  have h1 := hint (single [i] ((RatFunc.X - 1 : RatFunc ℂ)⁻¹ • 1))
    ((Finset.coe_subset.2 support_single_subset).trans (by simpa using hi)) (fun J => ?_)
    (by simpa [Uq.negWord] using hF) [i]
  · rw [single_eq_same] at h1
    have h2 := Uq.map_X_sub_one_smul hsp.2.1 (x := 1) (y := ⟨_, h1⟩)
      (smul_inv_smul₀ X_sub_one_ne_zero _).symm
    rw [map_one] at h2
    exact one_ne_zero ((map_one (Bialgebra.counitAlgHom ℂ C.Enveloping)).symm.trans
      ((congrArg _ h2).trans (map_zero _)))
  · rw [single_apply]
    split_ifs
    · exact Subalgebra.smul_mem _ (one_mem _) _
    · exact zero_mem _

/-- The generators `h_i` of the enveloping algebra are linearly independent. -/
theorem linearIndependent_h (hC : C.IsFiniteType) : LinearIndependent ℂ (Enveloping.h C) := by
  refine Fintype.linearIndependent_iff.2 fun z hz => ?_
  have h : ∀ j, ∑ i, z i * (C.cartan i j : ℂ) = 0 := fun j => by
    have h := congrArg (fun x => x * Enveloping.f C j - Enveloping.f C j * x) hz
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc,
      mul_smul_comm, ← smul_sub, Enveloping.lie_h_f, zero_mul, mul_zero, sub_zero, smul_smul,
      ← Finset.sum_smul] at h
    simpa using (smul_eq_zero.1 h).resolve_right (f_ne_zero hC j)
  have hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    rw [show (C.cartan.map (Int.cast : ℤ → ℂ)) = (Int.castRingHom ℂ).mapMatrix C.cartan from rfl,
      ← RingHom.map_det]
    exact Int.cast_ne_zero.2 hC.det_cartan_pos.ne'
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet (funext h))

omit [Fintype I] in
/-- An element of `𝔤` that lies in the enveloping algebra of the fixed points of an automorphism has
the same image in `U(𝔤)` as its value. -/
theorem ι_apply_eq_of_mem_adjoin
    (θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan)
    {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (h : (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping) ∈
      Algebra.adjoin ℂ {z : C.Enveloping | ∃ x, θ x = x ∧
        z = (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping)}) :
    (UniversalEnvelopingAlgebra.ι ℂ (θ x) : C.Enveloping) = UniversalEnvelopingAlgebra.ι ℂ x := by
  let Θ : C.Enveloping →ₐ[ℂ] C.Enveloping := UniversalEnvelopingAlgebra.lift ℂ
    ((UniversalEnvelopingAlgebra.ι ℂ).comp (θ : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ _))
  have hΘ (x) : Θ (UniversalEnvelopingAlgebra.ι ℂ x) = UniversalEnvelopingAlgebra.ι ℂ (θ x) :=
    UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x
  have hfix : Algebra.adjoin ℂ {z : C.Enveloping | ∃ x, θ x = x ∧
      z = (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping)} ≤
      AlgHom.equalizer Θ (AlgHom.id ℂ _) := Algebra.adjoin_le <| by
    rintro _ ⟨x, hx, rfl⟩
    exact (hΘ x).trans (congrArg _ hx)
  exact (hΘ x).symm.trans (hfix h)

end FurtherTheorems.SymmetricPair
