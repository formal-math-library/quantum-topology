/-
Open parts of models of curves over a line, and the values of polynomials at their boundary.
-/
import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.Model
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.LineCharts
import Mathlib.Algebra.Group.Pi.Units

/-!
# Open parts of models of curves

Let `C` be the model of a curve over the line `V[X]`, with the sections `h = 0`. We consider the
open part `g ≠ 0` of `C`, for a polynomial `g` whose values at the zeros of `h` are zero or
invertible. It is a smooth curve, and its closed part `h = 0` is a disjoint union of sections.

## Main results

* `IsCurveModel.isLocallyEtaleOverLine`: étale algebras over the model are smooth curves.
* `IsCurveModel.exists_surjective_away`: the sections in the open part.
* `eventually_eval_eq_zero_or_isUnit`: the condition on `g` and `h` holds over large subrings.
-/

universe u

open Polynomial Filter

attribute [local instance] Polynomial.algebra

namespace ComparisonTheorems.GeometricCanonicalBasis

namespace IsCurveModel

variable {V B : Type u} [CommRing V] [CommRing B] [Algebra V B] [Algebra V[X] B]
  [IsScalarTower V V[X] B] {h : V[X]} {n : ℕ} (H : IsCurveModel B h n) (C : Type u) [CommRing C]
  [Algebra V C] [Algebra (integralClosure V[X] B) C] [IsScalarTower V (integralClosure V[X] B) C]

include H

/-- Étale algebras over the model are locally étale over a line. -/
theorem isLocallyEtaleOverLine [Algebra.Etale (integralClosure V[X] B) C] :
    IsLocallyEtaleOverLine V C := by
  intro P hP
  obtain ⟨g, hg, u, hu⟩ := H.exists_etale (P.comap (algebraMap (integralClosure V[X] B) C))
  let c := algebraMap (integralClosure V[X] B) C g
  let D := Localization.Away g
  let D' := Localization.Away c
  have hD : IsEtaleOverLine V D := by
    let _ : Algebra V[X] D := (aeval u : V[X] →ₐ[V] D).toAlgebra
    exact ⟨inferInstance, .of_algebraMap_eq fun v ↦ ((aeval u).commutes v).symm, hu⟩
  have hgD : IsUnit (algebraMap (integralClosure V[X] B) D' g) := by
    rw [IsScalarTower.algebraMap_apply _ C D']
    exact IsLocalization.Away.algebraMap_isUnit c
  let : Algebra D D' := (IsLocalization.Away.lift g hgD).toAlgebra
  have : IsScalarTower (integralClosure V[X] B) D D' := .of_algebraMap_eq fun x ↦
    (IsLocalization.Away.lift_eq g hgD x).symm
  have : IsScalarTower V (integralClosure V[X] B) D' := .to₁₂₄ V _ C D'
  have : IsScalarTower V D D' := .to₁₃₄ V (integralClosure V[X] B) D D'
  have : Algebra.Etale C D' := .of_isLocalizationAway c
  have : Algebra.Etale (integralClosure V[X] B) D' := .comp _ C D'
  have : Algebra.Etale (integralClosure V[X] B) D := .of_isLocalizationAway g
  have : Algebra.Etale D D' := .of_restrictScalars (integralClosure V[X] B) D D'
  exact ⟨c, hg, hD.of_etale D'⟩

/-- Let `g` be a polynomial whose values at the zeros of `h` are zero or invertible. The zeros of
`h` in the open part `g ≠ 0` of the model are disjoint sections. -/
theorem exists_surjective_away [IsReduced V] {g : V[X]}
    (hg : ∀ r : V, h.eval r = 0 → g.eval r = 0 ∨ IsUnit (g.eval r))
    [IsLocalization.Away (algebraMap V[X] (integralClosure V[X] B) g) C] :
    ∃ (m : ℕ) (s : C →ₐ[V] (Fin m → V)), Function.Surjective s ∧ RingHom.ker s = (Ideal.span
      {algebraMap (integralClosure V[X] B) C (algebraMap V[X] _ h)}).radical := by
  classical
  obtain ⟨s, hs, hk⟩ := H.exists_sections
  let η := algebraMap V[X] (integralClosure V[X] B) h
  let γ := algebraMap V[X] (integralClosure V[X] B) g
  have hs' (f : V[X]) (i : Fin n) : s (algebraMap V[X] _ f) i =
      f.eval (s (algebraMap V[X] _ X) i) := by
    let φ : V[X] →ₐ[V] V := ((Pi.evalAlgHom V (fun _ ↦ V) i).comp s).comp
      (IsScalarTower.toAlgHom V V[X] (integralClosure V[X] B))
    exact (congrArg φ (aeval_X_left_apply f)).symm.trans (aeval_algHom_apply φ X f).symm
  have hη : s η = 0 := hk.ge (Ideal.le_radical (Ideal.mem_span_singleton_self _))
  have hγ (i : Fin n) : s γ i = 0 ∨ IsUnit (s γ i) := by
    rw [hs']
    exact hg _ ((hs' h i).symm.trans (congrFun hη i))
  let J := {i : Fin n // IsUnit (s γ i)}
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let ρ : (Fin n → V) →ₐ[V] (Fin (Fintype.card J) → V) :=
    AlgHom.pi fun j ↦ Pi.evalAlgHom V (fun _ ↦ V) (e j).1
  have hρ : Function.Surjective ρ :=
    (Subtype.val_injective.comp e.injective).surjective_comp_right
  have hγ' : IsUnit (ρ.comp s γ) := Pi.isUnit_iff.2 fun j ↦ (e j).2
  let s' : C →ₐ[V] (Fin (Fintype.card J) → V) := IsLocalization.liftAlgHom (M := .powers γ)
    (f := ρ.comp s) (by
      rintro ⟨_, m, rfl⟩
      rw [map_pow]
      exact hγ'.pow m)
  have hs'' (x) : s' (algebraMap _ C x) = ρ (s x) := IsLocalization.lift_eq _ _
  refine ⟨_, s', fun y ↦ ?_, le_antisymm (fun c hc ↦ ?_) ?_⟩
  · obtain ⟨x, rfl⟩ := (hρ.comp hs) y
    exact ⟨_, hs'' x⟩
  · obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj γ c
    have hu : IsUnit (algebraMap _ C γ) := IsLocalization.Away.algebraMap_isUnit γ
    have hx' : ρ (s x) = 0 := by
      rw [← hs'', ← hx, map_mul, RingHom.mem_ker.1 hc, zero_mul]
    have hγx : γ * x ∈ RingHom.ker s := by
      refine funext fun i ↦ (congrFun (map_mul s γ x) i).trans ?_
      by_cases hi : IsUnit (s γ i)
      · exact mul_eq_zero_of_right _ ((congrFun hx' (e.symm ⟨i, hi⟩)).symm.trans
          (congrArg (fun j : J ↦ s x j) (e.apply_symm_apply ⟨i, hi⟩))).symm
      · exact mul_eq_zero_of_left ((hγ i).resolve_right hi) _
    obtain ⟨k, hk'⟩ := hk.le hγx
    refine ⟨k, Ideal.mem_span_singleton.2 ?_⟩
    have h₁ := map_dvd (algebraMap (integralClosure V[X] B) C) (Ideal.mem_span_singleton.1 hk')
    rw [map_pow, map_mul, ← hx, mul_left_comm, ← pow_succ', mul_pow] at h₁
    exact (((hu.pow (m + 1)).pow k).dvd_mul_right).1 h₁
  · have hrad : (RingHom.ker s').IsRadical := fun c ⟨k, hc⟩ ↦
      IsReduced.eq_zero (s' c) ⟨k, (map_pow s' c k).symm.trans hc⟩
    exact hrad.radical_le_iff.2 ((Ideal.span_singleton_le_iff_mem _).2
      ((hs'' η).trans ((congrArg ρ hη).trans (map_zero ρ))))

end IsCurveModel

/-- Over a large subring the values of `g` at the zeros of `h` are zero or invertible. -/
theorem eventually_eval_eq_zero_or_isUnit {A : Type*} (Ω : Type*) [CommRing A] [IsDomain A]
    [Field Ω] [Algebra A Ω] [FaithfulSMul A Ω] (g : A[X]) {h : A[X]} (hh : h ≠ 0) :
    ∀ᶠ V : Subalgebra A Ω in largeSubalgebras A Ω, ∀ r : V,
      (h.map (algebraMap A V)).eval r = 0 → (g.map (algebraMap A V)).eval r = 0 ∨
        IsUnit ((g.map (algebraMap A V)).eval r) := by
  classical
  filter_upwards [(eventually_all_finset (h.aroots Ω).toFinset).2
    fun r _ ↦ eventually_mem A (g.aeval r)⁻¹] with V hV r hr
  have key (p : A[X]) : ((p.map (algebraMap A V)).eval r : V).1 = p.aeval (r : Ω) := by
    rw [eval_map_algebraMap]
    exact (aeval_algHom_apply V.val r p).symm
  have h₁ : (r : Ω) ∈ (h.aroots Ω).toFinset := by
    rw [Multiset.mem_toFinset, mem_aroots]
    exact ⟨hh, (key h).symm.trans (congrArg Subtype.val hr)⟩
  by_cases h₀ : g.aeval (r : Ω) = 0
  · exact .inl (Subtype.ext ((key g).trans h₀))
  · exact .inr (.of_mul_eq_one ⟨_, hV r h₁⟩ (Subtype.ext
      ((congrArg (· * _) (key g)).trans (mul_inv_cancel₀ h₀))))

end ComparisonTheorems.GeometricCanonicalBasis
