/-
The fibres of the moduli algebra over the open cell are simple.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.Centre
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.ClassicalObjects
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.InvertibleBottom
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LowestPower
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.StablePoint

/-!
# The fibres over the open cell are simple

A fibre of the moduli algebra at a point of `G ^ (2 g)` which the moment map sends to the open cell
is simple: the lowest coefficients of the matrix of the boundary are invertible there, so all ideals
over the point are stable under the small quantum group, and there is only one such proper ideal.

* `FurtherTheorems.PuncturedSurface.isSimplePoint_of_lowestCoefficient`.
-/

open QuantumGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety ShortProofs

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- The fibres of the moduli algebra are not zero. -/
theorem map_ker_ne_top (hD : D.qRoot ^ orderOf q = 1) (hFr : IsFrobeniusMap D g Fr)
    (x : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ) : (RingHom.ker x).map Fr ≠ ⊤ := by
  have hZ : ∀ z a, Fr z * a = a * Fr z := fun z a => (Subalgebra.mem_center_iff.1
    (transparentSubalgebra_le_center hFr.1 (RibbonDatum.bicharacter_nsmul_left hD)
      (range_le_transparentSubalgebra hFr ⟨z, rfl⟩)) a).symm
  let _ : Algebra (FramedRing (ClassicalFunctions G) g) (moduliAlgebra D g) :=
    Fr.toRingHom.toAlgebra' hZ
  obtain ⟨κ, _, ψ, c, hψ, hc⟩ := exists_frobenius_dualBasis hD hFr
  obtain ⟨_, _⟩ := finite_and_projective_of_dualBasis (fun i =>
    { toFun := ψ i, map_add' := map_add (ψ i), map_smul' := hψ i }) c hc
  obtain ⟨φ, hφ⟩ := exists_dual_apply_one (Z := FramedRing (ClassicalFunctions G) g)
    (A := moduliAlgebra D g) (ShortProofs.CharacterVariety.Model.injective_of_isFrobeniusMap hFr)
  intro h
  have h1 : (1 : moduliAlgebra D g) ∈ (RingHom.ker x).map (algebraMap _ (moduliAlgebra D g)) :=
    h.ge Submodule.mem_top
  rw [mem_map_algebraMap_iff] at h1
  have h2 := Submodule.mem_map_of_mem (f := φ) h1
  rw [hφ, Submodule.map_smul''] at h2
  have h3 : x 1 = 0 := (Submodule.smul_le.2 fun r hr n _ => (RingHom.ker x).mul_mem_right n hr :
    RingHom.ker x • (⊤ : Submodule _ _).map φ ≤ RingHom.ker x) h2
  rw [map_one] at h3
  exact one_ne_zero h3

/-- **The fibres over the open cell are simple**, the open cell being where the functions of lowest
weight do not vanish. -/
theorem isSimplePoint_of_lowestCoefficient (hD : D.qRoot ^ orderOf q = 1)
    (hf : ∀ x : Λ, (∀ y, D.bicharacter x y ^ 2 = 1) → ∃ z, x = orderOf q • z)
    (hFr : IsFrobeniusMap D g Fr)
    {x : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ}
    (hx : ∀ (y : Λ) (c : ClassicalFunctions G), IsLowestCoefficient y c →
      x (momentMap (ClassicalFunctions G) g c) ≠ 0) : IsSimplePoint Fr x := by
  refine ⟨map_ker_ne_top hD hFr x, fun J _ hJ htop a ha => ?_⟩
  have hq := hFr.1
  have hZ : ∀ z a, Fr z * a = a * Fr z := fun z a => (Subalgebra.mem_center_iff.1
    (transparentSubalgebra_le_center hq (RibbonDatum.bicharacter_nsmul_left hD)
      (range_le_transparentSubalgebra hFr ⟨z, rfl⟩)) a).symm
  have hI : ((RingHom.ker x).map Fr).IsTwoSided := ⟨fun {a} b ha => by
    induction ha using Submodule.span_induction with
    | mem a h =>
      obtain ⟨z, hz, rfl⟩ := h
      rw [hZ]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem Fr hz)
    | zero => rw [zero_mul]; exact zero_mem _
    | add a a' _ _ h h' => rw [add_mul]; exact add_mem h h'
    | smul c a _ h => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c h⟩
  have : Nontrivial (moduliAlgebra D g ⧸ J) := Ideal.Quotient.nontrivial_iff.2 htop
  let π : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D g ⧸ J := Ideal.Quotient.mkₐ ℂ J
  let π' : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D g ⧸ (RingHom.ker x).map Fr :=
    Ideal.Quotient.mkₐ ℂ _
  have hval : ∀ (K : Ideal (moduliAlgebra D g)) [K.IsTwoSided], (∀ z, x z = 0 → Fr z ∈ K) →
      ∀ z, Ideal.Quotient.mkₐ ℂ K (Fr z) = algebraMap ℂ _ (x z) := fun K _ hK z => by
    have h1 := hK (z - algebraMap ℂ _ (x z)) (by
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self])
    rw [map_sub, AlgHom.commutes] at h1
    exact Ideal.Quotient.eq.2 h1
  have hJ' := hval J hJ
  refine Ideal.Quotient.eq_zero_iff_mem.1 (apply_eq_zero_of_stable hq hD hf (π := π) (π' := π')
    (fun u hu a ha => apply_act_eq_zero_of_isUnit hq hD hf (fun V y hy hV v hv φ hφ h1 => ?_) hu ha)
    (fun t ht => ?_) (Ideal.Quotient.eq_zero_iff_mem.2 ha))
  · obtain ⟨c, hc⟩ := exists_isLowestCoefficient hy
    refine (isUnit_pow_iff (zero_lt_one.trans hq.one_lt).ne').1 ?_
    rw [← map_pow, coef_momentMatrix_pow hD hFr (hV.isLowestVector hv) hφ h1 hc]
    have h2 : π (Fr (momentMap (ClassicalFunctions G) g c)) = _ := hJ' _
    rw [h2]
    exact (IsUnit.mk0 _ (hx y c hc)).map (algebraMap ℂ _)
  · obtain ⟨z, rfl⟩ := transparentSubalgebra_le_range hq
      (RibbonDatum.bicharacter_nsmul_left hD) hFr ht
    exact ⟨x z, hJ' z, hval _ (fun z hz => Ideal.mem_map_of_mem Fr hz) z⟩

end FurtherTheorems.PuncturedSurface

end
