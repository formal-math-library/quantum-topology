/-
The homology of a tensor product of complex vector spaces with differentials.
-/
import Canon.InstantonFloer.Admissible.Complex
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Künneth's formula over the complex numbers

A differential `D` on `A` that anticommutes with an involution `ε`, and a differential `d` on `V`,
give the differential `D ⊗ 1 + ε ⊗ d` on `A ⊗ V`.  No gradings are needed.  Over a field a space
with a differential is homotopy equivalent to its homology; so the homology of the tensor product is
the tensor product of the homologies.

## Main results

* `FurtherProofs.AdmissibleFloer.exists_homotopy_homology`: a space with a differential is
  homotopy equivalent to its homology.
* `FurtherProofs.AdmissibleFloer.exists_tensorEquiv`: Künneth's formula.
-/

open InstantonFloer.Admissible TensorProduct

namespace FurtherProofs.AdmissibleFloer

variable {A V : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V]
  {D ε : A →ₗ[ℂ] A} {d : V →ₗ[ℂ] V}

/-- **A space with a differential is homotopy equivalent to its homology.** -/
theorem exists_homotopy_homology (hD : D ∘ₗ D = 0) :
    ∃ (i : CyclesModBoundaries D →ₗ[ℂ] A) (p : A →ₗ[ℂ] CyclesModBoundaries D) (h : A →ₗ[ℂ] A),
      D ∘ₗ i = 0 ∧ p ∘ₗ D = 0 ∧ p ∘ₗ i = LinearMap.id ∧
        (∀ z : LinearMap.ker D, p z = (boundariesIn D).mkQ z) ∧
          D ∘ₗ h + h ∘ₗ D = LinearMap.id - i ∘ₗ p := by
  have hD' : ∀ a, D (D a) = 0 := LinearMap.congr_fun hD
  obtain ⟨s, hs⟩ := (boundariesIn D).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  obtain ⟨t, ht⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  have hs' : ∀ c, (boundariesIn D).mkQ (s c) = c := LinearMap.congr_fun hs
  have ht' : ∀ c : LinearMap.range D, D (t c) = c := fun c =>
    congrArg Subtype.val (LinearMap.congr_fun ht c)
  let r : A →ₗ[ℂ] LinearMap.ker D :=
    (LinearMap.id - t ∘ₗ D.rangeRestrict).codRestrict _ fun a => by simp [ht']
  have hr : ∀ a, (r a : A) = a - t (D.rangeRestrict a) := fun a => rfl
  have hr' : ∀ z : LinearMap.ker D, r z = z := fun z => Subtype.ext <| by
    rw [hr, show D.rangeRestrict z = 0 from Subtype.ext z.2, map_zero, sub_zero]
  let p : A →ₗ[ℂ] CyclesModBoundaries D := (boundariesIn D).mkQ ∘ₗ r
  have hp : ∀ z : LinearMap.ker D, p z = (boundariesIn D).mkQ z := fun z => congrArg _ (hr' z)
  have hpD : ∀ a, p (D a) = 0 := fun a =>
    (hp ⟨D a, hD' a⟩).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩)
  have hrs : ∀ a, r a - s (p a) ∈ boundariesIn D := fun a =>
    (Submodule.Quotient.mk_eq_zero _).1 <| by
      rw [Submodule.Quotient.mk_sub]
      exact sub_eq_zero.2 (hs' _).symm
  refine ⟨(LinearMap.ker D).subtype ∘ₗ s, p,
    t ∘ₗ ((LinearMap.ker D).subtype ∘ₗ (r - s ∘ₗ p)).codRestrict _ hrs,
    LinearMap.ext fun c => (s c).2, LinearMap.ext hpD,
    LinearMap.ext fun c => (hp (s c)).trans (hs' c), hp, LinearMap.ext fun a => ?_⟩
  have h1 : D (t ⟨_, hrs a⟩) = r a - s (p a) := ht' _
  have h2 : (⟨_, hrs (D a)⟩ : LinearMap.range D) = D.rangeRestrict a := Subtype.ext <| by
    change (r (D a) : A) - s (p (D a)) = D a
    rw [hpD, map_zero, hr' ⟨D a, hD' a⟩]
    exact sub_zero _
  change D (t ⟨_, hrs a⟩) + t ⟨_, hrs (D a)⟩ = a - s (p a)
  rw [h1, h2, hr]
  abel

/-- **Künneth's formula.** -/
theorem exists_tensorEquiv (hD : D ∘ₗ D = 0) (hd : d ∘ₗ d = 0) (hε : ε ∘ₗ ε = LinearMap.id)
    (hDε : D ∘ₗ ε = -(ε ∘ₗ D)) :
    ∃ k : CyclesModBoundaries D ⊗[ℂ] CyclesModBoundaries d ≃ₗ[ℂ]
        CyclesModBoundaries (TensorProduct.map D LinearMap.id + TensorProduct.map ε d),
      ∀ (a : LinearMap.ker D) (v : LinearMap.ker d)
        (h : (a : A) ⊗ₜ[ℂ] (v : V) ∈
          LinearMap.ker (TensorProduct.map D LinearMap.id + TensorProduct.map ε d)),
        k ((boundariesIn D).mkQ a ⊗ₜ (boundariesIn d).mkQ v) = (boundariesIn _).mkQ ⟨_, h⟩ := by
  obtain ⟨i, p, h, hi, hpD, hpi, hp, hh⟩ := exists_homotopy_homology hD
  obtain ⟨j, q, k, hj, hqd, hqj, hq, hk⟩ := exists_homotopy_homology hd
  set E := TensorProduct.map D LinearMap.id + TensorProduct.map ε d with hE
  have h1 : E ∘ₗ TensorProduct.map i j = 0 := by
    simp [hE, LinearMap.add_comp, ← TensorProduct.map_comp, hi, hj]
  have h2 : TensorProduct.map p q ∘ₗ E = 0 := by
    simp [hE, LinearMap.comp_add, ← TensorProduct.map_comp, hpD, hqd]
  have h3 : TensorProduct.map p q ∘ₗ TensorProduct.map i j = LinearMap.id := by
    rw [← TensorProduct.map_comp, hpi, hqj, TensorProduct.map_id]
  -- the homotopies of the factors give one of the product
  let K := TensorProduct.map ε k + TensorProduct.map h (j ∘ₗ q)
  have h4 : E ∘ₗ K + K ∘ₗ E = LinearMap.id - TensorProduct.map i j ∘ₗ TensorProduct.map p q := by
    refine TensorProduct.ext' fun a v => ?_
    have e1 := congrArg (a ⊗ₜ[ℂ] ·) (LinearMap.congr_fun hk v)
    have e2 := congrArg (· ⊗ₜ[ℂ] j (q v)) (LinearMap.congr_fun hh a)
    have e3 : ε (ε a) = a := LinearMap.congr_fun hε a
    have e4 : D (ε a) = -ε (D a) := LinearMap.congr_fun hDε a
    have e5 : d (j (q v)) = 0 := LinearMap.congr_fun hj (q v)
    have e6 : q (d v) = 0 := LinearMap.congr_fun hqd v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      tmul_add, tmul_sub, add_tmul, sub_tmul] at e1 e2
    simp only [hE, K, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_tmul,
      LinearMap.id_apply, map_add, e3, e4, e5, e6, map_zero, tmul_zero, neg_tmul]
    linear_combination (norm := module) e1 + e2
  let f : CyclesModBoundaries D ⊗[ℂ] CyclesModBoundaries d →ₗ[ℂ] CyclesModBoundaries E :=
    (boundariesIn E).mkQ ∘ₗ (TensorProduct.map i j).codRestrict _ (LinearMap.congr_fun h1)
  let g : CyclesModBoundaries E →ₗ[ℂ] CyclesModBoundaries D ⊗[ℂ] CyclesModBoundaries d :=
    (boundariesIn E).liftQ (TensorProduct.map p q ∘ₗ (LinearMap.ker E).subtype) <| by
      rintro ⟨_, hx⟩ ⟨y, rfl⟩
      exact LinearMap.congr_fun h2 y
  have hfg : f ∘ₗ g = LinearMap.id := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨x, rfl⟩ := (boundariesIn E).mkQ_surjective c
    refine ((Submodule.Quotient.eq (boundariesIn E)).2 ⟨K x, ?_⟩).symm
    have h5 := LinearMap.congr_fun h4 (x : A ⊗[ℂ] V)
    rwa [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 x.2,
      map_zero, add_zero] at h5
  exact ⟨LinearEquiv.ofLinearMap f g hfg h3, fun a v h =>
    ((LinearEquiv.ofLinearMap f g hfg h3).symm_apply_eq.1
      (congrArg₂ (· ⊗ₜ[ℂ] ·) (hp a) (hq v))).symm⟩

end FurtherProofs.AdmissibleFloer
