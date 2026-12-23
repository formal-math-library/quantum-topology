/-
The symmetric functions of the X and of the Y generate all operators on the space of the torus.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Basis

/-!
# All operators on the space of the torus

At a root of unity the symmetric functions of the `Y` contain the projections onto the lines of
the eigenvectors, and the symmetric function of the `X` that is the indicator of `t^(-ρ)` has no
vanishing matrix entry in a basis of eigenvectors.  So together they generate every endomorphism
of the space of the torus.

## Main results

* `FurtherTheorems.RefinedTorusKnots.subalgebra_eq_top`: matrix units from projections and one full
  matrix.
* `FurtherTheorems.RefinedTorusKnots.eq_top_of_symmetric_mem`: the operators of the symmetric functions
  of `X` and of `Y` generate all endomorphisms.
-/

noncomputable section

open Finset DAHA.TypeA

namespace FurtherTheorems.RefinedTorusKnots

/-- A subalgebra of endomorphisms that contains the projections onto the lines of a basis and an
endomorphism without a vanishing matrix entry contains every endomorphism. -/
theorem subalgebra_eq_top {ι K V : Type*} [Fintype ι] [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis ι K V) (D : Subalgebra K (Module.End K V))
    (hE : ∀ i, (b.coord i).smulRight (b i) ∈ D) {A : Module.End K V} (hA : A ∈ D)
    (h : ∀ i j, b.coord i (A (b j)) ≠ 0) : D = ⊤ := by
  classical
  rw [eq_top_iff]
  intro X _
  have hunit : ∀ i j, (b.coord j).smulRight (b i) ∈ D := fun i j => by
    have hm := D.smul_mem (D.mul_mem (D.mul_mem (hE i) hA) (hE j)) (b.coord i (A (b j)))⁻¹
    convert hm using 1
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, Module.End.mul_apply, map_smul,
      smul_smul]
    rw [mul_left_comm, inv_mul_cancel₀ (h i j), mul_one]
  have hX : X = ∑ i, ∑ j, b.coord i (X (b j)) • (b.coord j).smulRight (b i) := b.ext fun l => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self]
    rw [← b.sum_repr (X (b l))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single l (fun j _ hj => by simp [hj.symm]) (by simp)]
    simp
  rw [hX]
  exact D.sum_mem fun i _ => D.sum_mem fun j _ => D.smul_mem (hunit i j) _

variable {K : Type*} [Field K] {n M β : ℕ} [NeZero M] {r v : Kˣ}
  {P : (Fin (n + 1) → ZMod M) → Laurent K n}
  (hβ : 0 < β) (hM : β * (n + 1) < M) (hq : IsPrimitiveRoot (r ^ 2) M)
  (ht : v ^ 2 = (r ^ 2) ^ β)
  (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (P p))

include hβ hM hq ht hP in
/-- The weight of the set of an admissible point is not zero. -/
theorem setWeight_ne_zero {p : Fin (n + 1) → ZMod M} (hp : IsAdmissiblePoint β p) :
    setWeight (r ^ 2) β n (univ.image p) ≠ 0 := by
  classical
  intro h0
  obtain ⟨g, hg, hgP⟩ := exists_fourierMap_eq hβ hM hq ht hP (sq r).symm (hP p hp).1
  set F : symmetricLaurent K n := ⟨_, mem_symmetricLaurent.2 (simpleSwap_fourierMap hP hg)⟩
  set Q : symmetricLaurent K n := ⟨P p, mem_symmetricLaurent.2 (hP p hp).1⟩
  have hFQ : pointCoefficient r v β M F = pointCoefficient r v β M Q := by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_pointCoefficient hβ hM hq ht hP,
      mem_evaluationKernel_iff hβ hM hq ht hP]
    exact hgP
  have h := congrFun hFQ ⟨univ.image p, image_mem_admissibleSets hp⟩
  rw [pointCoefficient_fourierMap hP hβ hq hg rfl hp, h0, zero_mul,
    IsPointEigenvector.pointCoefficient_eq hβ hq hp (Q := Q) (hP p hp)] at h
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h
  exact (hP p hp).2.1 h.symm

omit [NeZero M] in
/-- The operator of a symmetric function of the `Y` on an eigenvector. -/
theorem actsOn_yLaurent_apply {p : Fin (n + 1) → ZMod M} {Q : symmetricLaurent K n}
    (hQ : IsPointEigenvector (r ^ 2) v p (Q : Laurent K n)) (f : symmetricLaurent K n)
    {A : Module.End K (TorusSpace n r v)}
    (hA : ActsOnTorusSpace (yLaurent (f : Laurent K n)) A) :
    A (Submodule.Quotient.mk Q) =
      evalPoint (pointCoord (r ^ 2) v p) (f : Laurent K n) • Submodule.Quotient.mk Q := by
  rw [InducesOnTorus.apply (g := evalPoint (pointCoord (r ^ 2) v p) (f : Laurent K n) • Q) hA
    (hQ.2.2 _ (mem_symmetricLaurent.1 f.2)).symm]
  rfl

include hβ hM hq ht hP in
/-- **The symmetric functions of the `X` and of the `Y` generate every endomorphism of the space
of the torus.** -/
theorem eq_top_of_symmetric_mem (D : Subalgebra K (Module.End K (TorusSpace n r v)))
    (hX : ∀ (f : symmetricLaurent K n) (A : Module.End K (TorusSpace n r v)),
      ActsOnTorusSpace (scaledOfLaurent (f : Laurent K n)) A → A ∈ D)
    (hY : ∀ (f : symmetricLaurent K n) (A : Module.End K (TorusSpace n r v)),
      ActsOnTorusSpace (yLaurent (f : Laurent K n)) A → A ∈ D) : D = ⊤ := by
  classical
  obtain ⟨e, he⟩ := exists_torusEquiv hβ hM hq ht hP
  set b := (Pi.basisFun K {S // S ∈ admissibleSets n M β}).map e.symm with hb
  have hpt : ∀ S : {S // S ∈ admissibleSets n M β}, ∃ (p : Fin (n + 1) → ZMod M)
      (hp : IsAdmissiblePoint β p), S = ⟨univ.image p, image_mem_admissibleSets hp⟩ := fun S => by
    obtain ⟨p, hp, hS⟩ := mem_image.1 S.2
    exact ⟨p, (mem_filter.1 hp).2, Subtype.ext hS.symm⟩
  choose p hp hS using hpt
  set Q : {S // S ∈ admissibleSets n M β} → symmetricLaurent K n :=
    fun S => ⟨P (p S), mem_symmetricLaurent.2 (hP _ (hp S)).1⟩
  have hQ : ∀ S, IsPointEigenvector (r ^ 2) v (p S) (Q S : Laurent K n) := fun S => hP _ (hp S)
  have hbQ : ∀ S, b S = (evalRho v (Q S : Laurent K n))⁻¹ • Submodule.Quotient.mk (Q S) :=
    fun S => e.injective (by
      rw [map_smul, he, (hQ S).pointCoefficient_eq hβ hq (hp S), smul_smul,
        inv_mul_cancel₀ (hQ S).2.1, one_smul, hb, Module.Basis.map_apply,
        LinearEquiv.apply_symm_apply, Pi.basisFun_apply, ← hS])
  have hcoord : ∀ S z, b.coord S z = e z S := fun S z => by
    rw [hb, Module.Basis.coord_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm, Pi.basisFun_repr]
  set ind : {S // S ∈ admissibleSets n M β} → symmetricLaurent K n :=
    fun S => ⟨setIndicator (r ^ 2) v S.1, mem_symmetricLaurent.2 (simpleSwap_setIndicator _ _ _)⟩
  have hval : ∀ S T, evalPoint (pointCoord (r ^ 2) v (p T)) (ind S : Laurent K n) =
      if T = S then 1 else 0 := fun S T => by
    rw [evalPoint_setIndicator hβ hq S.2 (hp T)]
    refine if_congr ⟨fun h => (hS T).trans (Subtype.ext h), fun h => ?_⟩ rfl rfl
    rw [← h]
    exact (congrArg Subtype.val (hS T)).symm
  set ρS : {S // S ∈ admissibleSets n M β} :=
    ⟨univ.image (rhoPoint n M β), image_mem_admissibleSets (isAdmissiblePoint_rhoPoint hM)⟩
  obtain ⟨A, hA⟩ := exists_actsOnTorusSpace hβ hM hq ht hP
    (ofLaurent_mem_finiteHeckeCentralizer (r := r) (v := v) (ind ρS).2)
  have hkey : ∀ f g : symmetricLaurent K n,
      (f : Laurent K n) - g ∈ vanishingSubmodule (r ^ 2) v β M →
        (Submodule.Quotient.mk f : TorusSpace n r v) = Submodule.Quotient.mk g := fun f g =>
    (torusMk_eq_iff hβ hM hq ht hP).2
  -- the indicator of `t^(-ρ)` maps every vector of the basis to its own class
  have hAb : ∀ T, A (b T) = Submodule.Quotient.mk (ind ρS) := fun T => by
    obtain ⟨g, hg, hAg⟩ := hA (Q T)
    rw [hbQ, map_smul, hAg, ← Submodule.Quotient.mk_smul]
    refine hkey _ _ fun p' hp' => ?_
    rw [map_sub, Subalgebra.coe_smul, map_smul, hg, polynomialRep_ofLaurent, map_mul,
      evalPoint_setIndicator hβ hq ρS.2 hp', smul_eq_mul]
    split_ifs with h
    · rw [evalPoint_eq_of_image_eq (hp'.injective hβ) h (hQ T).1,
        evalPoint_rhoPoint hq.pow_eq_one ht, one_mul, inv_mul_cancel₀ (hQ T).2.1, sub_self]
    · rw [zero_mul, mul_zero, sub_self]
  set δ : symmetricLaurent K n :=
    ⟨deltaFunction (r ^ 2) v β P, mem_symmetricLaurent.2 (simpleSwap_deltaFunction (β := β) hP)⟩
  set c := evalPoint (pointCoord (r ^ 2) v (rhoPoint n M β)) (δ : Laurent K n)
  have hδ : (Submodule.Quotient.mk δ : TorusSpace n r v) = c • Submodule.Quotient.mk (ind ρS) := by
    rw [← Submodule.Quotient.mk_smul]
    refine hkey _ _ fun p' hp' => ?_
    rw [map_sub, Subalgebra.coe_smul, map_smul, evalPoint_setIndicator hβ hq ρS.2 hp', smul_eq_mul]
    split_ifs with h
    · rw [evalPoint_eq_of_image_eq (hp'.injective hβ) h (mem_symmetricLaurent.1 δ.2), mul_one,
        sub_self]
    · rw [mul_zero, sub_zero]
      exact evalPoint_deltaFunction_eq_zero hβ hM hq ht hP hp' fun h' => h (by rw [h'])
  refine subalgebra_eq_top b D (fun S => ?_) (hX _ A hA) fun S T => ?_
  · obtain ⟨B, hB⟩ := exists_actsOnTorusSpace hβ hM hq ht hP (H := yLaurent (ind S : Laurent K n))
      (mem_finiteHeckeCentralizer.2 fun i _ =>
        (commute_tUnit_yLaurent (mem_symmetricLaurent.1 (ind S).2) i).symm)
    convert hY _ B hB using 1
    refine b.ext fun T => ?_
    have hBT : B (b T) = (if T = S then 1 else 0 : K) • b T := by
      rw [hbQ T, map_smul, actsOn_yLaurent_apply (hQ T) _ hB, hval, smul_comm]
    rw [hBT, LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [zero_smul, zero_smul]
  · rw [hAb, hcoord]
    intro h0
    have h1 := congrArg (fun z => e z S) hδ
    simp only [map_smul, Pi.smul_apply, h0, smul_zero] at h1
    rw [he, pointCoefficient_apply, pairing_deltaFunction hP (mem_symmetricLaurent.1 (ind S).2)]
      at h1
    refine setWeight_ne_zero hβ hM hq ht hP (hp S) (Eq.trans ?_ h1)
    rw [weightSum_apply, setWeight, ← filter_filter]
    refine (sum_filter _ _).trans (sum_congr rfl fun p' hp' => ?_)
    rw [evalPoint_setIndicator hβ hq S.2 (mem_filter.1 hp').2,
      show S.1 = univ.image (p S) from congrArg Subtype.val (hS S)]
    split_ifs <;> simp

end FurtherTheorems.RefinedTorusKnots

end
