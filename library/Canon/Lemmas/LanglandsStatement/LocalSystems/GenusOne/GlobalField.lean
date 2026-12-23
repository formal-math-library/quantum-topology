import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Dedekind
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Coordinates

/-!
# Vector fields on a curve of genus one

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_globalField`: a curve of genus one has a vector
  field without zeros.
-/

open AlgebraicSet CurveField Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- In genus one every differential has a multiple without zeros and poles. -/
theorem CurveField.exists_forall_ord_eq_neg_formOrder {k K : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Field K] [Algebra k K] [IsCurveField k K] (hg : genus k K = 1) {ω : Ω[K⁄k]}
    (hω : ω ≠ 0) : ∃ f : K, f ≠ 0 ∧ ∀ x : Place k K, ord x f = -formOrder x ω := by
  have h0 : divisorLattice (0 : Place k K →₀ ℤ) = regular :=
    funext fun x ↦ by simp [divisorLattice, ordGE_zero]
  have h1 := finrank_H1_divisorLattice hω 0
  rw [h0, sub_zero] at h1
  have := nontrivial_of_finrank_pos (one_pos.trans_eq (hg.symm.trans h1))
  obtain ⟨⟨f, hf⟩, hf0⟩ := exists_ne (0 : H0 (divisorLattice (formDivisor ω)))
  replace hf0 : f ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
  have h2 (x) : 0 ≤ (principal (k := k) f + formDivisor ω) x := by
    have := (mem_H0.1 hf x).resolve_left hf0
    rw [Finsupp.add_apply, principal_apply]
    omega
  have h3 : degree (principal (k := k) f + formDivisor ω) = 0 := by
    have h3 : degree (principal (k := k) f + formDivisor ω) = degree (principal (k := k) f) +
      degree (formDivisor ω) := Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl
    rw [h3, degree_principal, degree_formDivisor hω, hg]
    rfl
  refine ⟨f, hf0, fun x ↦ eq_neg_of_add_eq_zero_left ?_⟩
  by_contra h
  exact h ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ h2 x).1 h3 x (Finsupp.mem_support_iff.2 h))

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : TwoChartCurve k}
  {E : C.CoordinateFields}

/-- **A curve of genus one has a vector field without zeros.** -/
theorem exists_globalField (hE : E.IsDual) (hg : finrank k (C.A ⧸
      (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) = 1) :
    ∃ (u₀ : C.A₀ˣ) (u₁ : C.A₁ˣ), C.i₀ u₀ = E.g * C.i₁ u₁ := by
  have := C.isDomain₀ (K := k)
  have := C.isDomain₁ (K := k)
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  let F := FractionRing C.A
  let ψ : k ⊗[k] C.A →ₐ[k] F :=
    (IsScalarTower.toAlgHom k C.A F).comp (Algebra.TensorProduct.lid k C.A).toAlgHom
  have hψ1 (a : C.A) : ψ (1 ⊗ₜ a) = algebraMap C.A F a := by simp [ψ]
  have hF := IsFractionRing.injective C.A F
  have hψ : TwoChartCurve.IsFunctionField ψ :=
    ⟨hF.comp (Algebra.TensorProduct.lid k C.A).injective, fun z ↦ by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := C.A) z
      exact ⟨1 ⊗ₜ a, 1 ⊗ₜ b, by rw [hψ1, hψ1]⟩⟩
  have := hψ.isCurveField
  obtain ⟨ω, hω, h₀, h₁⟩ := hE.exists_form hψ
  obtain ⟨f, hf0, hf⟩ := exists_forall_ord_eq_neg_formOrder
    ((C.genus_eq_finrank_quotient F).trans hg) hω
  have hunit {B : Type u} [CommRing B] [Algebra k B] {φ : B →ₐ[k] C.A}
      (hφ : Function.Injective φ) {t f : F}
      (h : ∀ z, z ∈ Set.range (fun b ↦ algebraMap C.A F (φ b)) ↔ IsRegularAway k t z)
      (hf0 : f ≠ 0) (hf : ∀ x : Place k F, t ∈ x.ring → ord x f = 0) :
      ∃ u : Bˣ, algebraMap C.A F (φ u) = f := by
    obtain ⟨a, ha : algebraMap C.A F (φ a) = f⟩ :=
      (h f).2 fun x hx ↦ (mem_ring_iff x hf0).2 (hf x hx).ge
    obtain ⟨b, hb : algebraMap C.A F (φ b) = f⁻¹⟩ := (h f⁻¹).2 fun x hx ↦
      (mem_ring_iff x (inv_ne_zero hf0)).2 (by rw [ord_inv, hf x hx, neg_zero])
    have hab : a * b = 1 := (hF.comp hφ) (by
      simp only [Function.comp_apply, map_mul, map_one, ha, hb, mul_inv_cancel₀ hf0])
    exact ⟨.mkOfMulEqOne a b hab, ha⟩
  have hC : ψ (C.coord k) = C.coordField F := hψ1 _
  have hg0 : algebraMap C.A F E.g ≠ 0 := (E.g.isUnit.map _).ne_zero
  obtain ⟨u₁, hu₁⟩ := hunit C.injective₁ (C.mem_range_iff₁ F) (inv_ne_zero hf0) fun x hx ↦ by
    rw [ord_inv, hf, neg_neg, h₁ x (hC ▸ hx)]
  obtain ⟨u₀, hu₀⟩ := hunit C.injective₀ (C.mem_range_iff₀ F) (mul_ne_zero hg0 (inv_ne_zero hf0))
    fun x hx ↦ by
      rw [ord_mul x hg0 (inv_ne_zero hf0), ord_inv, hf, neg_neg, h₀ x (hC ▸ hx), hψ1,
        add_neg_cancel]
  exact ⟨u₀, u₁, hF (by rw [map_mul, hu₀, hu₁])⟩

end ClassicalLanglands.BunG.TwoChartTorsor
