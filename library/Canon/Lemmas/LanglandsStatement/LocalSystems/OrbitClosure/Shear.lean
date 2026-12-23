/-
Free actions on families with a connection along a curve.
-/
import Canon.Lemmas.AffineGroup.Cohomological.FreeQuotient
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Horizontal

/-!
# Free actions along a curve

An action of a group on an affine scheme over a curve with a connection is free if it is free over
one point of the curve and the functions are a locally finite module.

* `LanglandsStatement.OrbitClosure.surjective_shear`
-/

noncomputable section

open Coalgebra TensorProduct
open LanglandsStatement.ProjectiveLine (baseDerivation)

universe u

namespace LanglandsStatement.OrbitClosure

/-- The tensor product of a locally finite module with a vector space is locally finite. -/
theorem IsLocallyFinite.rTensor {k S M : Type*} [Field k] [CommRing S] [Algebra k S]
    [AddCommGroup M] [Module S M] [Module k M] [IsScalarTower k S M] {δ : M →ₗ[k] M}
    (h : IsLocallyFinite S (δ : M →+ M)) (E : Type*) [AddCommGroup E] [Module k E] :
    IsLocallyFinite S (δ.rTensor E : M ⊗[k] E →+ M ⊗[k] E) := fun x ↦ by
  induction x with
  | zero => exact ⟨⊥, Submodule.fg_bot, by simp, zero_mem _⟩
  | tmul x e =>
    obtain ⟨N, h₁, h₂, h₃⟩ := h x
    let f : M →ₗ[S] M ⊗[k] E := (AlgebraTensorModule.mk k S M E).flip e
    refine ⟨N.map f, h₁.map f, ?_, x, h₃, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨δ y, h₂ y hy, rfl⟩
  | add x y hx hy =>
    obtain ⟨N₁, a₁, b₁, c₁⟩ := hx
    obtain ⟨N₂, a₂, b₂, c₂⟩ := hy
    refine ⟨N₁ ⊔ N₂, a₁.sup a₂, fun y hy ↦ ?_, add_mem (Submodule.mem_sup_left c₁)
      (Submodule.mem_sup_right c₂)⟩
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (b₁ _ h₁)) (Submodule.mem_sup_right (b₂ _ h₂))

variable {k H R A T K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] [CommRing T] [Algebra k T] [Algebra (R ⊗[k] A) T]
  [IsScalarTower k (R ⊗[k] A) T] [CommRing K] [Algebra k K] {P : RightComodule k H T}
  {D : Derivation k A A} {w : A →ₐ[k] k} {τ : A}

/-- **An action that is free over one point of the curve is free** if it has a connection and the
functions are locally finite. -/
theorem surjective_shear [CharZero k] [IsNoetherianRing (R ⊗[k] A)] (hP : P.IsAlgebraCoaction)
    {δ : Derivation k T T} (hδ : P.IsEquivariant P δ)
    (hδ' : ∀ s, δ (algebraMap (R ⊗[k] A) T s) = algebraMap _ T (baseDerivation R D s))
    (hfin : IsLocallyFinite (R ⊗[k] A) ((δ : T →ₗ[k] T) : T →+ T)) (hD : D.IsSimple)
    (hw : D.IsEulerAt (RingHom.ker w) τ) (φ : T →ₐ[k] K)
    (hker : ∀ x, φ.toLinearMap.rTensor H (P.coact x) = 0 →
      x ∈ RingHom.ker (valueAt R w) • (⊤ : Submodule (R ⊗[k] A) T))
    (hsurj : ∀ h : H, ∃ x, φ.toLinearMap.rTensor H (P.coact x) = 1 ⊗ₜ h) :
    Function.Surjective hP.shear := by
  set m := RingHom.ker (valueAt R w)
  have hsmul (s : R ⊗[k] A) (z : T ⊗[k] H) : s • z = (algebraMap _ T s ⊗ₜ 1) * z := by
    induction z with
    | zero => simp
    | add y z hy hz => rw [smul_add, hy, hz, mul_add]
    | tmul t h => simp [Algebra.smul_def]
  -- the image of the shear map, a stable submodule
  have hmul (t : T) {z : T ⊗[k] H} (hz : z ∈ Set.range hP.shear) :
      (t ⊗ₜ 1) * z ∈ Set.range hP.shear := by
    obtain ⟨z, rfl⟩ := hz
    exact ⟨(t ⊗ₜ 1) * z, by simp [hP.coact_one]⟩
  let N : Submodule (R ⊗[k] A) (T ⊗[k] H) :=
    { carrier := Set.range hP.shear
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add _ _ _⟩
      smul_mem' := fun s z hz ↦ hsmul s z ▸ hmul _ hz }
  let δH : T ⊗[k] H →+ T ⊗[k] H := ((δ : T →ₗ[k] T).rTensor H : T ⊗[k] H →ₗ[k] T ⊗[k] H)
  have hδH (t : T) (z : T ⊗[k] H) : δH ((t ⊗ₜ 1) * z) = (δ t ⊗ₜ 1) * z + (t ⊗ₜ 1) * δH z := by
    induction z with
    | zero => simp
    | add y z hy hz => simp only [mul_add, map_add, hy, hz]; abel
    | tmul a h => simp [δH, add_tmul, mul_comm a, add_comm]
  have hN : ∀ z ∈ N, δH z ∈ N := by
    rintro _ ⟨z, rfl⟩
    induction z with
    | zero => simp
    | add y z hy hz => simpa only [map_add] using add_mem hy hz
    | tmul a b =>
      rw [hP.shear_tmul, hδH]
      refine add_mem (hmul _ ⟨1 ⊗ₜ b, ?_⟩) (hmul _ ⟨1 ⊗ₜ δ b, ?_⟩)
      · simp [← Algebra.TensorProduct.one_def]
      · rw [hP.shear_tmul, ← Algebra.TensorProduct.one_def, one_mul]
        exact (hδ.apply b).symm
  -- a tensor that vanishes at the point
  let ψ : T →ₐ[k] K ⊗[k] H := (Algebra.TensorProduct.map φ (AlgHom.id k H)).comp hP.algHom
  let Ψ : T ⊗[k] H →ₐ[k] (K ⊗[k] H) ⊗[k] H := Algebra.TensorProduct.map ψ (AlgHom.id k H)
  have hΨ {z : T ⊗[k] H} (hz : Ψ z = 0) : z ∈ m • (⊤ : Submodule (R ⊗[k] A) (T ⊗[k] H)) := by
    obtain ⟨y, rfl⟩ := (Module.Flat.rTensor_exact H
      (LinearMap.exact_subtype_ker_map ψ.toLinearMap) z).1 hz
    clear hz
    induction y with
    | zero => simp
    | add y z hy hz => simpa only [map_add] using add_mem hy hz
    | tmul c h =>
      have := Submodule.mem_map_of_mem (f := (AlgebraTensorModule.mk k (R ⊗[k] A) T H).flip h)
        (hker c c.2)
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
  have hcoact (y : T) {h : H} (hy : φ.toLinearMap.rTensor H (P.coact y) = 1 ⊗ₜ h) :
      Ψ (P.coact y) = (Algebra.TensorProduct.assoc k k k K H H).symm (1 ⊗ₜ comul h) := by
    have h₁ (z : T ⊗[k] H) : Algebra.TensorProduct.assoc k k k K H H (Ψ z) =
        φ.toLinearMap.rTensor (H ⊗[k] H) (TensorProduct.assoc k T H H (P.coact.rTensor H z)) := by
      induction z with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul t g =>
        simp only [Ψ, ψ, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, AlgHom.id_apply,
          LinearMap.rTensor_tmul, RightComodule.IsAlgebraCoaction.algHom_apply]
        induction P.coact t with
        | zero => simp
        | add y z hy hz => simp only [map_add, add_tmul, hy, hz]
        | tmul a b => simp
    refine (AlgEquiv.eq_symm_apply _).2 ?_
    rw [h₁, P.assoc_rTensor_coact, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hy, LinearMap.lTensor_tmul]
  have h₁ (h : H) : ∃ n ∈ N, 1 ⊗ₜ h - n ∈ m • (⊤ : Submodule (R ⊗[k] A) (T ⊗[k] H)) := by
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset (comul (R := k) h)
    choose x hx using fun p : H × H ↦ hsurj (HopfAlgebra.antipode k p.1)
    choose y hy using fun p : H × H ↦ hsurj p.2
    refine ⟨∑ p ∈ s, (x p ⊗ₜ 1) * P.coact (y p), sum_mem fun p _ ↦ ⟨x p ⊗ₜ y p, by simp⟩, hΨ ?_⟩
    have h₂ (p : H × H) : Ψ ((x p ⊗ₜ 1) * P.coact (y p)) =
        (Algebra.TensorProduct.assoc k k k K H H).symm
          (1 ⊗ₜ ((HopfAlgebra.antipode k p.1 ⊗ₜ 1) * comul p.2)) := by
      have h₃ : Ψ (x p ⊗ₜ 1) = (Algebra.TensorProduct.assoc k k k K H H).symm
          (1 ⊗ₜ (HopfAlgebra.antipode k p.1 ⊗ₜ 1)) :=
        congrArg (· ⊗ₜ[k] (1 : H)) (hx p)
      rw [map_mul, h₃, hcoact _ (hy p), ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [map_sub, map_sum, Finset.sum_congr rfl fun p _ ↦ h₂ p, ← map_sum, ← tmul_sum,
      RightComodule.sum_antipode_tmul_mul_comul hs]
    simp [Ψ, ← Algebra.TensorProduct.one_def]
  let δM : (T ⊗[k] H) ⧸ N →+ (T ⊗[k] H) ⧸ N :=
    QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup δH hN
  have hM := ((hfin.rTensor H).of_surjective (δ' := δM) N.mkQ N.mkQ_surjective fun _ ↦ rfl).eq_zero
    (fun s x ↦ ?_) hD hw fun x _ ↦ ?_
  · exact fun z ↦ (Submodule.Quotient.mk_eq_zero N).1 (hM (N.mkQ z))
  · obtain ⟨z, rfl⟩ := N.mkQ_surjective x
    refine congrArg N.mkQ (?_ : δH (s • z) = baseDerivation R D s • z + s • δH z)
    rw [hsmul, hδH, hδ', hsmul, hsmul]
  · obtain ⟨z, rfl⟩ := N.mkQ_surjective x
    have hz : z ∈ N ⊔ m • (⊤ : Submodule (R ⊗[k] A) (T ⊗[k] H)) := by
      induction z with
      | zero => exact zero_mem _
      | add y z hy hz => exact add_mem (hy trivial) (hz trivial)
      | tmul t h =>
        obtain ⟨n, hn, hn'⟩ := h₁ h
        have e : (t ⊗ₜ h : T ⊗[k] H) = (t ⊗ₜ 1) * n + (t ⊗ₜ 1) * (1 ⊗ₜ h - n) := by
          rw [← mul_add, add_sub_cancel, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [e]
        refine add_mem (Submodule.mem_sup_left (hmul t hn)) (Submodule.mem_sup_right ?_)
        refine Submodule.smul_induction_on hn' (fun a ha y _ ↦ ?_) fun y z hy hz ↦ ?_
        · rw [mul_smul_comm]
          exact Submodule.smul_mem_smul ha Submodule.mem_top
        · rw [mul_add]
          exact add_mem hy hz
    obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
    rw [map_add, show N.mkQ n = 0 from (Submodule.Quotient.mk_eq_zero N).2 hn, zero_add]
    have := Submodule.mem_map_of_mem (f := N.mkQ) hy
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this

end LanglandsStatement.OrbitClosure
