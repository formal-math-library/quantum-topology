/-
Determinants of the canonical R-matrix and of the Drinfeld element of a Drinfeld double, with
exponents in the dimension of the Hopf algebra itself.
-/
import Canon.Lemmas.Hopf.DoubleCenter.Action
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.DoubleInvolutory
import Canon.Lemmas.Hopf.DrinfeldElementDet

/-!
# Determinants on the Drinfeld double

Let `H` be a Hopf algebra of dimension `n` over a field, and `R₀ ∈ H ⊗ A` an invertible element
with `(Δ ⊗ id) R₀ = (R₀)₁₃ (R₀)₂₃`, for an algebra `A`. On the tensor product of a representation
of `H` and one of `A` the determinant of `R₀` is an `n`-th root of unity. For the canonical
element of `H ⊗ H*` this gives Etingof and Gelaki's lemma: as the double is free over `H` and over
`H*`, the Drinfeld element `u` of `D(H)` has `det (ρ u) ^ (n ^ 2) = 1` in every representation.

* `Hopf.det_pairRep_pow_of_rTensor_comul`: the determinant of `R₀`.
* `Hopf.DrinfeldDouble.det_apply_drinfeldElement_pow_sq`: the determinant of `u`.
-/

open Coalgebra HopfAlgebra TensorProduct

namespace Hopf

/-- For an invertible `R₀ ∈ H ⊗ A` with `(Δ ⊗ id) R₀ = (R₀)₁₃ (R₀)₂₃`, the determinant of `R₀` on
a tensor product of representations is a root of unity of order dividing `dim H`. -/
theorem det_pairRep_pow_of_rTensor_comul {k H A V W : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [Semiring A] [Algebra k A] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {R₀ : H ⊗[k] A} (hu : IsUnit R₀)
    (hR : (comul (R := k) (A := H)).rTensor A R₀ =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k A) R₀ *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k A) R₀)
    (σ : H →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) :
    LinearMap.det (pairRep σ τ R₀) ^ Module.finrank k H = 1 := by
  let L := Algebra.lmul k H
  set Φ := pairRep (pairRep L σ) τ with hΦ
  let incl₁ : H ⊗[k] A →ₐ[k] (H ⊗[k] H) ⊗[k] A :=
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k A)
  let incl₂ : H ⊗[k] A →ₐ[k] (H ⊗[k] H) ⊗[k] A :=
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k A)
  let T := TensorProduct.congr (legTwistEquiv σ) (LinearEquiv.refl k W)
  have hconj : ∀ X : H ⊗[k] A,
      Φ ((comul (R := k) (A := H)).rTensor A X) = T.conj (Φ (incl₁ X)) := by
    intro X
    induction X with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      refine TensorProduct.ext' fun z w => ?_
      obtain ⟨y, rfl⟩ := (legTwistEquiv σ).surjective z
      have hy := LinearMap.congr_fun (legTwistEquiv_conj σ a) (legTwistEquiv σ y)
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at hy
      rw [LinearEquiv.conj_apply_apply]
      simp only [hΦ, T, incl₁, LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply, pairRep_tmul,
        TensorProduct.congr_symm_tmul, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.refl_symm, map_one,
        Module.End.one_eq_id, hy, L]
      rfl
  have hleg : ∀ X : H ⊗[k] A, Φ (incl₂ X) =
      (TensorProduct.assoc k H V W).symm.conj
        (TensorProduct.map LinearMap.id (pairRep σ τ X)) := by
    intro X
    induction X with
    | zero => simp
    | add s t hs ht => simp only [map_add, TensorProduct.map_add_right, hs, ht]
    | tmul a b =>
      refine TensorProduct.ext_threefold fun x v w => ?_
      simp [hΦ, incl₂, L]
  refine det_pow_finrank_eq_one T ((hu.map incl₁).map Φ) ?_ (hleg R₀)
  rw [← map_mul, ← hR]
  exact hconj R₀

namespace DrinfeldDouble

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

variable (k H) in
/-- The canonical element `∑ eᵢ ⊗ eⁱ` of `H ⊗ H*` in the dual algebra. -/
noncomputable def canonicalTensor : H ⊗[k] Dual k H :=
  (Dual.linearEquiv k H).symm.toLinearMap.lTensor H
    (TensorProduct.comm k (Module.Dual k H) H ((dualTensorHomEquiv k H H).symm LinearMap.id))

/-- The canonical R-matrix is the image of the canonical element. -/
theorem rMatrix_eq_map_canonicalTensor :
    rMatrix k H =
      Algebra.TensorProduct.map (inrAlgHom k H) (inlAlgHom k H) (canonicalTensor k H) := by
  unfold rMatrix canonicalTensor
  generalize TensorProduct.comm k (Module.Dual k H) H _ = z
  induction z with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a f => rfl

variable (k H) in
/-- A linear left inverse `f ⊗ h ↦ f 1 • h` of the inclusion of `H`. -/
noncomputable def inrInv : DrinfeldDouble k H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ (Dual.counit k H).rTensor H

variable (k H) in
/-- A linear left inverse `f ⊗ h ↦ ε h • f` of the inclusion of the linear forms. -/
noncomputable def inlInv : DrinfeldDouble k H →ₗ[k] Dual k H :=
  (TensorProduct.rid k (Dual k H)).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H)

/-- `inrInv` is a left inverse of `inr`. -/
theorem inrInv_inr (x : H) : inrInv k H (inr k H x) = x := by
  change TensorProduct.lid k H ((Dual.counit k H).rTensor H ((1 : Dual k H) ⊗ₜ[k] x)) = x
  simp

/-- `inlInv` is a left inverse of `inl`. -/
theorem inlInv_inl (f : Dual k H) : inlInv k H (inl k H f) = f := by
  change TensorProduct.rid k (Dual k H)
    ((Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H) (f ⊗ₜ[k] (1 : H))) = f
  simp

/-- The product of the two inclusions is injective on `H ⊗ H*`. -/
theorem injective_map_inr_inl :
    Function.Injective (Algebra.TensorProduct.map (inrAlgHom k H) (inlAlgHom k H)) := by
  refine Function.LeftInverse.injective
    (g := TensorProduct.map (inrInv k H) (inlInv k H)) fun z => ?_
  induction z with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht]
  | tmul a f =>
    rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul]
    exact congrArg₂ _ (inrInv_inr a) (inlInv_inl f)

/-- The canonical element of `H ⊗ H*` is invertible. -/
theorem isUnit_canonicalTensor : IsUnit (canonicalTensor k H) := by
  let e := Algebra.TensorProduct.map (inrAlgHom k H) (inlAlgHom k H)
  have hu : IsUnit (e (canonicalTensor k H)) := by
    rw [← rMatrix_eq_map_canonicalTensor]
    exact isUnit_rMatrix k H
  have hinj : Function.Injective (LinearMap.mulLeft k (canonicalTensor k H)) := by
    intro x y hxy
    refine injective_map_inr_inl (hu.mul_left_cancel ?_)
    rw [← map_mul, ← map_mul]
    exact congrArg e hxy
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj 1
  have hy' : canonicalTensor k H * y = 1 := hy
  refine ⟨⟨_, y, hy', hinj ?_⟩, rfl⟩
  simp only [LinearMap.mulLeft_apply, ← mul_assoc, hy', one_mul, mul_one]

/-- The first hexagon identity in `(H ⊗ H) ⊗ H*`. -/
theorem rTensor_comul_canonicalTensor :
    (Coalgebra.comul (R := k) (A := H)).rTensor (Dual k H) (canonicalTensor k H) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k (Dual k H))
          (canonicalTensor k H) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k (Dual k H))
          (canonicalTensor k H) := by
  let j := inrAlgHom k H
  let i := inlAlgHom k H
  let e := Algebra.TensorProduct.map (Algebra.TensorProduct.map j j) i
  have hinj : Function.Injective e := by
    refine Function.LeftInverse.injective
      (g := TensorProduct.map (TensorProduct.map (inrInv k H) (inrInv k H)) (inlInv k H))
      fun z => ?_
    induction z with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, hs, ht]
    | tmul w f =>
      rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul]
      refine congrArg₂ _ ?_ (inlInv_inl f)
      induction w with
      | zero => simp
      | add s t hs ht => rw [map_add, map_add, hs, ht]
      | tmul a b =>
        rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul]
        exact congrArg₂ _ (inrInv_inr a) (inrInv_inr b)
  apply hinj
  have h₁ : ∀ z, e ((Coalgebra.comul (R := k) (A := H)).rTensor (Dual k H) z) =
      (Coalgebra.comul (R := k) (A := DrinfeldDouble k H)).rTensor (DrinfeldDouble k H)
        (Algebra.TensorProduct.map j i z) := by
    intro z
    induction z with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a f =>
      simp only [e, LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul]
      exact congrArg₂ _ (comul_inr k H a).symm rfl
  have h₂ : ∀ z, e (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k (Dual k H)) z) = leg13 k (Algebra.TensorProduct.map j i z) := by
    intro z
    induction z with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a f => simp [e, leg13]
  have h₃ : ∀ z, e (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k (Dual k H)) z) = leg23 k (Algebra.TensorProduct.map j i z) := by
    intro z
    induction z with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a f => simp [e, leg23]
  rw [h₁, map_mul, h₂, h₃, ← rMatrix_eq_map_canonicalTensor]
  exact (isUniversalRMatrix_rMatrix k H).comul_fst

/-- The canonical element has an `n`-th root of unity as determinant on every tensor product of
representations, `n = dim H`. -/
theorem det_pairRep_canonicalTensor_pow {V W : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : H →ₐ[k] Module.End k V) (τ : Dual k H →ₐ[k] Module.End k W) :
    LinearMap.det (pairRep σ τ (canonicalTensor k H)) ^ Module.finrank k H = 1 :=
  det_pairRep_pow_of_rTensor_comul (A := Dual k H) (R₀ := canonicalTensor k H)
    (isUnit_canonicalTensor (k := k) (H := H)) (rTensor_comul_canonicalTensor (k := k) (H := H)) σ τ

/-- The canonical R-matrix acts as the canonical element, on the restrictions. -/
theorem pairRep_rMatrix {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : DrinfeldDouble k H →ₐ[k] Module.End k V)
    (τ : DrinfeldDouble k H →ₐ[k] Module.End k W) :
    pairRep ρ τ (rMatrix k H) =
      pairRep (ρ.comp (inrAlgHom k H)) (τ.comp (inlAlgHom k H)) (canonicalTensor k H) := by
  rw [rMatrix_eq_map_canonicalTensor]
  generalize canonicalTensor k H = z
  induction z with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a f => simp

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : DrinfeldDouble k H →ₐ[k] Module.End k V)

/-- Determinants are unchanged, up to a power, by a multiplicity space on the first factor. -/
theorem det_pairRep_of_conj_left {A B W X U : Type*} [Semiring A] [Algebra k A]
    [Semiring B] [Algebra k B]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] [AddCommGroup U] [Module k U]
    {σ : A →ₐ[k] Module.End k W} {σ' : A →ₐ[k] Module.End k U} (τ : B →ₐ[k] Module.End k V)
    (e : W ⊗[k] X ≃ₗ[k] U) (h : ∀ a, σ' a = e.conj (TensorProduct.map (σ a) LinearMap.id))
    (z : A ⊗[k] B) :
    LinearMap.det (pairRep σ' τ z) =
      LinearMap.det (pairRep σ τ z) ^ Module.finrank k X := by
  let T : (W ⊗[k] V) ⊗[k] X ≃ₗ[k] U ⊗[k] V :=
    (TensorProduct.rightComm k W V X).trans (TensorProduct.congr e (LinearEquiv.refl k V))
  have hT : pairRep σ' τ z = T.conj (TensorProduct.map (pairRep σ τ z) LinearMap.id) := by
    induction z with
    | zero => simp
    | add s t hs ht => simp only [map_add, TensorProduct.map_add_left, hs, ht]
    | tmul a b =>
      refine TensorProduct.ext' fun u v => ?_
      obtain ⟨y, rfl⟩ := e.surjective u
      induction y with
      | zero => simp
      | add s t hs ht => rw [map_add, TensorProduct.add_tmul, map_add, map_add, hs, ht]
      | tmul w x =>
        rw [LinearEquiv.conj_apply_apply, pairRep_tmul, pairRep_tmul, TensorProduct.map_tmul, h,
          LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
        simp [T]
  rw [hT, det_linearEquiv_conj, det_tensorProduct_map, LinearMap.det_id, one_pow, mul_one]

/-- The canonical R-matrix has determinant `1` on the tensor product of the regular
representation with any representation. -/
theorem det_pairRep_lmul_rMatrix :
    LinearMap.det (pairRep (Algebra.lmul k (DrinfeldDouble k H)) ρ (rMatrix k H)) = 1 := by
  let e : H ⊗[k] Dual k H ≃ₗ[k] DrinfeldDouble k H :=
    LinearEquiv.ofBijective (mulInrInl k H) (mulInrInl_bijective k H)
  rw [pairRep_rMatrix, det_pairRep_of_conj_left (σ := Algebra.lmul k H) _ e,
    (Dual.linearEquiv k H).finrank_eq, Subspace.dual_finrank_eq]
  · exact det_pairRep_canonicalTensor_pow _ _
  intro a
  refine LinearMap.ext fun d => ?_
  obtain ⟨y, rfl⟩ := e.surjective d
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction y with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul h f =>
    change inr k H a * (inr k H h * inl k H f) = inr k H (a * h) * inl k H f
    rw [← mul_assoc, inr_mul_inr]

/-- Determinants are unchanged, up to a power, by a multiplicity space on the second factor. -/
theorem det_pairRep_of_conj_right {A B W X U : Type*} [Semiring A] [Algebra k A]
    [Semiring B] [Algebra k B]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] [AddCommGroup U] [Module k U]
    (σ : A →ₐ[k] Module.End k V) {τ : B →ₐ[k] Module.End k W} {τ' : B →ₐ[k] Module.End k U}
    (e : W ⊗[k] X ≃ₗ[k] U) (h : ∀ b, τ' b = e.conj (TensorProduct.map (τ b) LinearMap.id))
    (z : A ⊗[k] B) :
    LinearMap.det (pairRep σ τ' z) =
      LinearMap.det (pairRep σ τ z) ^ Module.finrank k X := by
  let T : (V ⊗[k] W) ⊗[k] X ≃ₗ[k] V ⊗[k] U :=
    (TensorProduct.assoc k V W X).trans (TensorProduct.congr (LinearEquiv.refl k V) e)
  have hT : pairRep σ τ' z = T.conj (TensorProduct.map (pairRep σ τ z) LinearMap.id) := by
    induction z with
    | zero => simp
    | add s t hs ht => simp only [map_add, TensorProduct.map_add_left, hs, ht]
    | tmul a b =>
      refine TensorProduct.ext' fun v u => ?_
      obtain ⟨y, rfl⟩ := e.surjective u
      induction y with
      | zero => simp
      | add s t hs ht => rw [map_add, TensorProduct.tmul_add, map_add, map_add, hs, ht]
      | tmul w x =>
        rw [LinearEquiv.conj_apply_apply, pairRep_tmul, pairRep_tmul, TensorProduct.map_tmul, h,
          LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
        simp [T]
  rw [hT, det_linearEquiv_conj, det_tensorProduct_map, LinearMap.det_id, one_pow, mul_one]

/-- The canonical R-matrix has determinant `1` on the tensor product of any representation with
the regular representation. -/
theorem det_pairRep_rMatrix_lmul :
    LinearMap.det (pairRep ρ (Algebra.lmul k (DrinfeldDouble k H)) (rMatrix k H)) = 1 := by
  let e : Dual k H ⊗[k] H ≃ₗ[k] DrinfeldDouble k H := LinearEquiv.refl k _
  rw [pairRep_rMatrix, det_pairRep_of_conj_right (τ := Algebra.lmul k (Dual k H)) _ e]
  · exact det_pairRep_canonicalTensor_pow _ _
  intro f
  refine LinearMap.ext fun d => ?_
  obtain ⟨y, rfl⟩ := e.surjective d
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction y with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul g h =>
    have he : ∀ g' : Dual k H, e (g' ⊗ₜ[k] h) = inl k H g' * inr k H h :=
      fun g' => (inl_mul_inr k H g' h).symm
    change inl k H f * e (g ⊗ₜ[k] h) = e ((f * g) ⊗ₜ[k] h)
    rw [he, he, ← mul_assoc, inl_mul_inl]

/-- **The lemma of Etingof and Gelaki on the Drinfeld element.** For the Drinfeld element `u` of
the double of a Hopf algebra of dimension `n`, `det (ρ u) ^ (n ^ 2) = 1`. -/
theorem det_apply_drinfeldElement_pow_sq :
    LinearMap.det (ρ (drinfeldElement k (rMatrix k H))) ^ (Module.finrank k H ^ 2) = 1 := by
  set D := DrinfeldDouble k H
  let L := Algebra.lmul k D
  set u := drinfeldElement k (rMatrix k H) with hu
  have hR := isUniversalRMatrix_rMatrix k H
  have h := congrArg (fun z => LinearMap.det (pairRep L ρ z)) hR.comul_drinfeldElement_mul
  simp only [map_mul, pairRep_tmul, det_tensorProduct_map, ← hu] at h
  have hT : LinearMap.det (pairRep L ρ (Coalgebra.comul (R := k) u)) =
      LinearMap.det (L u) ^ Module.finrank k V := by
    change LinearMap.det (tensorRep L ρ u) = _
    rw [← legTwistEquiv_conj, det_linearEquiv_conj, det_tensorProduct_map, LinearMap.det_id,
      one_pow, mul_one]
  have hne : IsUnit (LinearMap.det (L u) ^ Module.finrank k V) :=
    (IsUnit.map (LinearMap.det (M := D)) (hR.isUnit_drinfeldElement.map L)).pow _
  have h21 : LinearMap.det (pairRep L ρ (TensorProduct.comm k D D (rMatrix k H))) =
      LinearMap.det (pairRep ρ L (rMatrix k H)) := det_pairRep_comm L ρ _
  rw [hT] at h
  erw [h21, det_pairRep_rMatrix_lmul ρ, det_pairRep_lmul_rMatrix ρ] at h
  rw [mul_one, finrank_eq_sq] at h
  exact (hne.mul_eq_left.1 (by simpa using h.symm))

end DrinfeldDouble

end Hopf
