import Canon.Geometry.Conifold.SolidTorus
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.Geometry.Conifold.HolomorphicVolume
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Isotropic immersions of three dimensions are Lagrangian

In a space of dimension at most seven on which an alternating form is nondegenerate, an isotropic
space of dimension three is its own orthogonal.  So an isotropic immersion of `ℝ × ℂ` into the
cotangent bundle of the three-sphere, or into the resolved conifold with a Kähler form, is
Lagrangian.

## Main results

* `ConifoldTransition.isLagrangianImmersion_cotangentSphere`
* `ConifoldTransition.isLagrangianImmersion_resolvedConifold`
-/

open scoped ContDiff RealInnerProductSpace
open Module

noncomputable section

namespace ConifoldTransition

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {η : V [⋀^Fin 2]→L[ℝ] ℝ} {S : Submodule ℝ V} {L : ℝ × ℂ →L[ℝ] V}

/-- A vector of `S` orthogonal to an isotropic space of dimension three lies in it. -/
theorem mem_range_of_isotropic (hS : finrank ℝ S ≤ 7)
    (hnd : ∀ v ∈ S, (∀ w ∈ S, η ![v, w] = 0) → v = 0) (hL : Function.Injective L)
    (hLS : ∀ u, L u ∈ S) (hiso : ∀ u v, η ![L u, L v] = 0) {w : V} (hw : w ∈ S)
    (h : ∀ u, η ![L u, w] = 0) : w ∈ Set.range L := by
  by_contra hn
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := ContinuousLinearMap.coeLM ℝ |>.comp
    (pullbackBilinear (ContinuousLinearMap.id ℝ V) η).toLinearMap
  have hB : ∀ a b, B a b = η ![a, b] := fun a b => pullbackBilinear_apply _ η a b
  have hsw : ∀ a b, η ![b, a] = -η ![a, b] := fun a b => by
    simpa [pullbackBilinear_apply] using pullbackBilinear_antisymm (ContinuousLinearMap.id ℝ V) η a b
  let R := LinearMap.range L.toLinearMap
  let W := R ⊔ Submodule.span ℝ {w}
  have hWS : W ≤ S := sup_le (by rintro _ ⟨u, rfl⟩; exact hLS u) (by simpa)
  have hW : finrank ℝ W = 4 := by
    have hd : Disjoint R (Submodule.span ℝ {w}) := by
      rw [Submodule.disjoint_span_singleton]
      exact fun hm => absurd hm hn
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq R (Submodule.span ℝ {w})
    rw [disjoint_iff.1 hd, finrank_bot, finrank_span_singleton (fun e => hn ⟨0, by rw [map_zero, e]⟩),
      LinearMap.finrank_range_of_inj hL] at h1
    simpa [Complex.finrank_real_complex] using h1
  have hWiso : ∀ a ∈ W, ∀ b ∈ W, B a b = 0 := fun a ha b hb => by
    obtain ⟨_, ⟨u, rfl⟩, _, hc, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨_, ⟨v, rfl⟩, _, hd, rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hd
    have hww : η ![w, w] = 0 := by have := hsw w w; linarith
    simp [map_add, map_smul, hB, hiso, h, hsw (L v) w, hww]
  let ψ : W →ₗ[ℝ] Module.Dual ℝ S :=
    { toFun := fun a => (B a.1).comp S.subtype
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun a ha =>
    Subtype.ext (hnd _ (hWS a.2) fun v hv => by
      simpa [ψ, hB] using DFunLike.congr_fun ha (⟨v, hv⟩ : S))
  let φ : S →ₗ[ℝ] Module.Dual ℝ W := ψ.dualMap.comp (Module.Dual.eval ℝ S)
  have hrank : finrank ℝ (LinearMap.range φ) = 4 := by
    rw [LinearMap.range_comp_of_range_eq_top, LinearMap.finrank_range_dualMap_eq_finrank_range,
      LinearMap.finrank_range_of_inj hψ, hW]
    exact LinearMap.range_eq_top.2 (Module.evalEquiv ℝ S).surjective
  have hker : Submodule.comap S.subtype W ≤ LinearMap.ker φ := fun v hv =>
    LinearMap.ext fun a => by simpa [φ, ψ] using hWiso _ a.2 _ hv
  have h4 := (Submodule.finrank_mono hker).trans_eq' (by
    rw [(Submodule.comapSubtypeEquivOfLe hWS).finrank_eq, hW])
  have := φ.finrank_range_add_finrank_ker
  omega

end Linear

/-- The form pulls back to zero by a Lagrangian immersion. -/
theorem IsLagrangianImmersion.isotropic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → Set V} {η : V → V [⋀^Fin 2]→L[ℝ] ℝ} {i : ℝ × ℂ → V}
    (h : IsLagrangianImmersion T η i) (x u v : ℝ × ℂ) :
    η (i x) ![fderiv ℝ i x u, fderiv ℝ i x v] = 0 :=
  (((h.2 x).2 _).2 ⟨v, rfl⟩).2 u

/-- An isotropic immersion of `ℝ × ℂ` in `T^*S³` is Lagrangian. -/
theorem isLagrangianImmersion_cotangentSphere
    {i : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hc : ContDiff ℝ ∞ i)
    (hm : ∀ x, i x ∈ cotangentSphere) (hinj : ∀ x, Function.Injective (fderiv ℝ i x))
    (hiso : ∀ x u v, canonicalForm (i x) ![fderiv ℝ i x u, fderiv ℝ i x v] = 0) :
    IsLagrangianImmersion cotangentSphereTangent canonicalForm i := by
  refine ⟨hc, fun x => ⟨hinj x, fun w => ?_⟩⟩
  have hT : ∀ u, fderiv ℝ i x u ∈ cotangentSphereTangent (i x) := fun u =>
    fderiv_mem_cotangentSphereTangent (hc.differentiable (by simp) x)
      (Filter.Eventually.of_forall hm) u
  refine ⟨fun ⟨hw, h⟩ => ?_, by rintro ⟨v, rfl⟩; exact ⟨hT v, fun u => hiso x u v⟩⟩
  set a := i x
  let Q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ × ℝ :=
    ((innerₛₗ ℝ a.1).comp (LinearMap.fst ℝ _ _)).prod
      ((innerₛₗ ℝ a.2).comp (LinearMap.fst ℝ _ _) + (innerₛₗ ℝ a.1).comp (LinearMap.snd ℝ _ _))
  have hQ : ∀ v, v ∈ LinearMap.ker Q ↔ v ∈ cotangentSphereTangent a := fun v => by
    simp [Q, cotangentSphereTangent, real_inner_comm v.1 a.2]
  have hrank : finrank ℝ (LinearMap.ker Q) ≤ 7 := by
    have h0 : LinearMap.range Q ≠ ⊥ := fun e => by
      have h1 : Q (a.1, 0) = 0 := (Submodule.mem_bot ℝ).1 (e ▸ ⟨_, rfl⟩)
      simp [Q] at h1
      simpa [a, h1.1] using (hm x).1
    have h8 := Q.finrank_range_add_finrank_ker
    have h1 := Submodule.one_le_finrank_iff.2 h0
    simp at h8
    omega
  exact mem_range_of_isotropic hrank
    (fun v hv h' => eq_zero_of_canonicalForm_eq_zero (hm x) ((hQ v).1 hv) fun w' hw' =>
      h' w' ((hQ w').2 hw'))
    (hinj x) (fun u => (hQ _).2 (hT u)) (hiso x) ((hQ w).2 hw) h

/-- An isotropic immersion of `ℝ × ℂ` in the resolved conifold is Lagrangian for a Kähler form. -/
theorem isLagrangianImmersion_resolvedConifold
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsKahlerForm η) {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hc : ContDiff ℝ ∞ i)
    (hm : ∀ x, i x ∈ resolvedConifold) (hinj : ∀ x, Function.Injective (fderiv ℝ i x))
    (hiso : ∀ x u v, η (i x) ![fderiv ℝ i x u, fderiv ℝ i x v] = 0) :
    IsLagrangianImmersion resolvedConifoldTangent η i := by
  refine ⟨hc, fun x => ⟨hinj x, fun w => ?_⟩⟩
  have hT : ∀ u, fderiv ℝ i x u ∈ resolvedConifoldTangent (i x) := fun u =>
    fderiv_mem_resolvedConifoldTangent (hc.differentiable (by simp) x)
      (Filter.Eventually.of_forall hm) u
  refine ⟨fun ⟨hw, h⟩ => ?_, by rintro ⟨v, rfl⟩; exact ⟨hT v, fun u => hiso x u v⟩⟩
  set a := i x
  let S : Submodule ℝ ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :=
    { carrier := resolvedConifoldTangent a
      add_mem' := fun {u v} hu hv => by
        simpa using sum_smul_mem_resolvedConifoldTangent (v := ![u, v]) (hm x)
          (fun k => by fin_cases k; exacts [hu, hv]) ![1, 1]
      zero_mem' := by
        simpa using sum_smul_mem_resolvedConifoldTangent (x := a) (v := (![] : Fin 0 → _)) (hm x)
          (fun k => k.elim0) ![]
      smul_mem' := fun c v hv => by
        simpa using sum_smul_mem_resolvedConifoldTangent (v := ![v]) (hm x)
          (fun k => by fin_cases k; exact hv) ![c] }
  -- a row of the matrix and the velocity of the line determine a tangent vector
  obtain ⟨i₀, i₁, h01, hP⟩ : ∃ i₀ i₁ : Fin 2, i₀ ≠ i₁ ∧ lineProjection a.1 i₁ i₁ ≠ 1 := by
    by_cases h0 : lineProjection a.1 0 0 = 1
    · refine ⟨0, 1, by decide, ?_⟩
      simp [lineProjection] at h0 ⊢
      intro h1
      exact two_ne_zero (α := ℂ) (by linear_combination (-2 : ℂ) * (h0 + h1))
    · exact ⟨1, 0, by decide, h0⟩
  let Φ : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] (Fin 3 → ℝ) × (Fin 2 → ℂ) :=
    (LinearMap.fst ℝ _ _).prod ((LinearMap.proj i₀).comp (LinearMap.snd ℝ _ _))
  have hrank : finrank ℝ S ≤ 7 := by
    have hΦ : Function.Injective (Φ.comp S.subtype) :=
      (injective_iff_map_eq_zero (Φ.comp S.subtype)).2 fun v hv => by
      have hu : v.1.1 = 0 := congrArg Prod.fst hv
      have hrow : v.1.2 i₀ = 0 := congrArg Prod.snd hv
      have he := v.2.2.2
      have h0 : lineProjectionDeriv (0 : Fin 3 → ℝ) = 0 := by
        ext j k
        fin_cases j <;> fin_cases k <;> simp [lineProjectionDeriv]
      rw [hu, h0, Matrix.zero_mul, zero_add] at he
      refine Subtype.ext (Prod.ext hu (funext fun j => funext fun k => ?_))
      have hk := congrFun (congrFun he i₁) k
      have hr : v.1.2 i₀ k = 0 := congrFun hrow k
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        show Finset.univ.erase i₀ = {i₁} by ext l; simp; omega,
        Finset.sum_singleton] at hk
      simp [hr] at hk
      have h1 : v.1.2 i₁ k = 0 := (mul_eq_zero.1 (show (lineProjection a.1 i₁ i₁ - 1) *
        v.1.2 i₁ k = 0 by linear_combination hk)).resolve_left (sub_ne_zero.2 hP)
      rcases eq_or_ne j i₀ with rfl | hj
      · exact hr
      · rwa [show j = i₁ by omega]
    have := LinearMap.finrank_le_finrank_of_injective hΦ
    simpa [Complex.finrank_real_complex, Module.finrank_pi_fintype] using this
  refine mem_range_of_isotropic (S := S) hrank (fun v hv h' => ?_) (hinj x) hT (hiso x) hw h
  by_contra hv0
  have hJ := add_complexStructure_mem_tangent (hm x) S.zero_mem hv
  rw [zero_add] at hJ
  exact ((hη.2 a (hm x)).2.2 v hv hv0).ne' (h' _ hJ)

end ConifoldTransition
