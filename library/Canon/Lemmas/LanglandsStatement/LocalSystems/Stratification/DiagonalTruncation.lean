import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.EtaleCoordinate
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Neighbourhoods of the diagonal in an étale coordinate

For an algebra `B` over a ring `k` containing `ℚ` that is formally étale over `k[X]`, the
`n`th neighbourhood of the diagonal of `B` is `B[h] / (h^(n+1))`: the first factor gives the
constants and `h` is the difference of the two coordinates. This is how an isomorphism of the two
pullbacks of a torsor to the first neighbourhood becomes a connection along the coordinate vector
field, and how the formal completion of the diagonal becomes the de Rham groupoid.

## Main results

* `DerivedGeometry.DeRhamLine.exists_algEquiv_truncation`: the identification.
-/

open Polynomial
open scoped TensorProduct

namespace DerivedGeometry.DeRhamLine

universe u v

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : Type v} [CommRing B] [Algebra k B]
  [Algebra k[X] B] [IsScalarTower k k[X] B] [Algebra.FormallyEtale k[X] B]

omit [Algebra ℚ k] in
/-- The Taylor transport of the coordinate vector field moves the coordinate by the displacement
and every element by a multiple of it. -/
theorem exists_algHom_transport {R : Type*} [CommRing R] [Algebra k R] [Algebra ℚ R]
    (c : B →ₐ[k] R) {h : R} (hh : IsNilpotent h) :
    ∃ τ : B →ₐ[k] R, τ (algebraMap k[X] B X) = c (algebraMap k[X] B X) + h ∧
      ∀ b, τ b - c b ∈ Ideal.span {h} := by
  obtain ⟨D, hD, -⟩ := existsUnique_derivation_coordinate (k := k) (B := B)
  obtain ⟨τ, hτ⟩ := exists_algHom_eq_taylor D c hh
  obtain ⟨p, hp⟩ := hh
  refine ⟨τ, ?_, fun b => ?_⟩
  · have hpow : ∀ i, ((D : B →ₗ[k] B) ^ (i + 1 + 1)) (algebraMap k[X] B X) = 0 := fun i => by
      simp [pow_succ, hD]
    rw [hτ, taylor_apply _ (pow_eq_zero_of_le (show p ≤ p + 2 by omega) hp),
      Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
        rw [hpow, map_zero, smul_zero]]
    simp [dividedPow, hD, add_comm]
  · rw [hτ, taylor_apply _ (pow_eq_zero_of_le p.le_succ hp), Finset.sum_range_succ']
    simp only [pow_zero, Module.End.one_apply, dividedPow_zero, one_smul,
      AlgHom.toLinearMap_apply, add_sub_cancel_right]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
    rw [dividedPow, pow_succ, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self h)

/-- The `n`th neighbourhood of the diagonal is a truncated polynomial ring over the first
factor. -/
theorem exists_algEquiv_truncation (n : ℕ) :
    ∃ e : (B ⊗[k] B ⧸ KaehlerDifferential.ideal k B ^ (n + 1)) ≃ₐ[k]
        (B[X] ⧸ Ideal.span {(X : B[X]) ^ (n + 1)}),
      (∀ b : B, e (Ideal.Quotient.mk _ (b ⊗ₜ 1)) = Ideal.Quotient.mk _ (C b)) ∧
        e (Ideal.Quotient.mk _ (1 ⊗ₜ algebraMap k[X] B X - algebraMap k[X] B X ⊗ₜ 1)) =
          Ideal.Quotient.mk _ X := by
  let R := B[X] ⧸ Ideal.span {(X : B[X]) ^ (n + 1)}
  let : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  let c : B →ₐ[k] R := (Ideal.Quotient.mkₐ k _).comp (IsScalarTower.toAlgHom k B B[X])
  set h : R := Ideal.Quotient.mk _ X with hh
  have hn : h ^ (n + 1) = 0 := by
    rw [hh, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨τ, hτt, hτc⟩ := exists_algHom_transport c ⟨n + 1, hn⟩
  set t := algebraMap k[X] B X with ht
  let F : B ⊗[k] B →ₐ[k] R := Algebra.TensorProduct.lift c τ fun _ _ => Commute.all _ _
  have hF : ∀ b, F (1 ⊗ₜ b - b ⊗ₜ 1) ∈ Ideal.span {h} := fun b => by
    have hb : F (1 ⊗ₜ b - b ⊗ₜ 1) = τ b - c b := by simp [F]
    rw [hb]
    exact hτc b
  have hFI : ∀ x ∈ KaehlerDifferential.ideal k B ^ (n + 1), F x = 0 := fun x hx => by
    have h₁ : (KaehlerDifferential.ideal k B).map F ≤ Ideal.span {h} := by
      rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact hF b
    have h₂ := Ideal.pow_right_mono h₁ (n + 1) (Ideal.map_pow F _ (n + 1) ▸
      Ideal.mem_map_of_mem F hx)
    rwa [Ideal.span_singleton_pow, hn, Ideal.span_singleton_zero, Ideal.mem_bot] at h₂
  let Q := B ⊗[k] B ⧸ KaehlerDifferential.ideal k B ^ (n + 1)
  let π : B ⊗[k] B →ₐ[k] Q := Ideal.Quotient.mkₐ k _
  let d : Q := π (1 ⊗ₜ t - t ⊗ₜ 1)
  let l : B →ₐ[k] Q := π.comp Algebra.TensorProduct.includeLeft
  let G₀ : B[X] →ₐ[k] Q :=
    { Polynomial.eval₂RingHom l.toRingHom d with
      commutes' := fun r => by simp [Polynomial.algebraMap_apply] }
  have hG₀ : ∀ x ∈ Ideal.span {(X : B[X]) ^ (n + 1)}, G₀ x = 0 := fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
    have hd : d ^ (n + 1) = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.pow_mem_pow (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k t) _)
    simp [G₀, hd]
  let E : Q →ₐ[k] R := Ideal.Quotient.liftₐ _ F hFI
  let G : R →ₐ[k] Q := Ideal.Quotient.liftₐ _ G₀ hG₀
  have hEπ : ∀ x, E (π x) = F x := fun _ => rfl
  have hGπ : ∀ x, G (Ideal.Quotient.mk _ x) = G₀ x := fun _ => rfl
  have hEl : ∀ b, E (π (b ⊗ₜ 1)) = c b := fun b => by simp [hEπ, F]
  have hEd : E d = h := by
    rw [hEπ]
    simp [F, hτt]
  have hGc : ∀ b, G (c b) = l b := fun b => (hGπ _).trans (Polynomial.eval₂_C _ _)
  have hGh : G h = d := (hGπ _).trans (Polynomial.eval₂_X _ _)
  have hEG : E.comp G = AlgHom.id k R := by
    refine Ideal.Quotient.algHom_ext k (Polynomial.algHom_ext' ?_ ?_)
    · ext b
      change E (G (c b)) = c b
      rw [hGc]
      exact hEl b
    · change E (G h) = h
      rw [hGh, hEd]
  have hGE : G.comp E = AlgHom.id k Q := by
    refine Ideal.Quotient.algHom_ext k (Algebra.TensorProduct.ext ?_ ?_)
    · ext b
      change G (E (π (b ⊗ₜ 1))) = π (b ⊗ₜ 1)
      rw [hEl, hGc]
      rfl
    · have hEr : ∀ b, E (π (1 ⊗ₜ b)) = τ b := fun b => by simp [hEπ, F]
      refine AlgHom.ext fun b => ?_
      change G (E (π (1 ⊗ₜ b))) = π (1 ⊗ₜ b)
      rw [hEr]
      refine DFunLike.congr_fun (algHom_ext_of_nilpotent_ideal
        (f := G.comp τ) (g := π.comp Algebra.TensorProduct.includeRight)
        (I := (KaehlerDifferential.ideal k B).map π) ⟨n + 1, ?_⟩ (fun b => ?_) ?_) b
      · rw [← Ideal.map_pow]
        exact Ideal.map_quotient_self _
      · have hGI : Ideal.map G (Ideal.span {h}) ≤ (KaehlerDifferential.ideal k B).map π := by
          rw [Ideal.map_span, Set.image_singleton, hGh, Ideal.span_singleton_le_iff_mem]
          exact Ideal.mem_map_of_mem π (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k t)
        have h₁ := hGI (Ideal.mem_map_of_mem G (hF b))
        have h₂ : G (F (1 ⊗ₜ b - b ⊗ₜ 1)) = G (τ b) - l b := by simp [F, hGc]
        rw [h₂] at h₁
        have h₃ := Ideal.sub_mem _ h₁
          (Ideal.mem_map_of_mem π (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k b))
        simpa [l] using h₃
      · rw [← ht, AlgHom.comp_apply, hτt, map_add, hGc, hGh]
        simp [l, d]
  exact ⟨AlgEquiv.ofAlgHom E G hEG hGE, hEl, hEd⟩

end DerivedGeometry.DeRhamLine
