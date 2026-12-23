/-
Exactness of a triangle of chain maps from one relation between maps and homotopies.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Family
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.HomologyMap

/-!
# The relation of the triangle

Let `V → W → U → V` be chain maps `f`, `g` and `k`, and let `h₁`, `h₂` and `h₃` be homotopies from
multiples of the composites to zero.  In finite dimensions the triangle is exact at `W` on homology
if `f ∘ h₂ - h₃ ∘ g` is bijective up to homotopy.  A matrix is bijective if all entries off the
diagonal go down in some order.

## Main results

* `FurtherProofs.AdmissibleFloer.bijective_mapOfMatrix`: matrices which are triangular.
* `FurtherProofs.AdmissibleFloer.range_eq_ker_of_relation`: exactness.
-/

noncomputable section

open InstantonFloer.Admissible

namespace FurtherProofs.AdmissibleFloer

/-- **A triangular matrix is bijective** if the entries on the diagonal are not zero. -/
theorem bijective_mapOfMatrix {α : Type*} [Finite α] {n : α → α → ℂ} (e : α → ℝ)
    (hn : ∀ x, n x x ≠ 0) (he : ∀ x y, x ≠ y → e x ≤ e y → n x y = 0) :
    Function.Bijective (mapOfMatrix n) := by
  have := Fintype.ofFinite α
  have h1 : Function.Injective (mapOfMatrix n) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hv'
    obtain ⟨y, hy, hy'⟩ := v.support.exists_max_image e (Finsupp.support_nonempty_iff.2 hv')
    have h2 := DFunLike.congr_fun hv y
    rw [mapOfMatrix_apply,
      Finset.sum_eq_single_of_mem y (Finset.mem_univ y) fun x _ hxy => ?_] at h2
    · exact mul_ne_zero (Finsupp.mem_support_iff.1 hy) (hn y) h2
    · by_cases hx : v x = 0
      · rw [hx, zero_mul]
      · rw [he x y hxy (hy' x (Finsupp.mem_support_iff.2 hx)), mul_zero]
  exact ⟨h1, LinearMap.injective_iff_surjective.1 h1⟩

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] {D : V →ₗ[ℂ] V} {E : W →ₗ[ℂ] W} {F : U →ₗ[ℂ] U}
  {f : V →ₗ[ℂ] W} {g : W →ₗ[ℂ] U} {k : U →ₗ[ℂ] V} {h₁ : V →ₗ[ℂ] U} {h₂ : W →ₗ[ℂ] V}
  {h₃ : U →ₗ[ℂ] W} {c c' : ℂ}

/-- **Exactness in the middle of a triangle** in finite dimensions, from one map which is bijective
up to homotopy. -/
theorem range_eq_ker_of_relation [FiniteDimensional ℂ W] (hf : E ∘ₗ f = f ∘ₗ D)
    (hg : F ∘ₗ g = g ∘ₗ E) (hE : E ∘ₗ E = 0) (hc' : c' ≠ 0) (e₁ : F ∘ₗ h₁ + h₁ ∘ₗ D = c' • g ∘ₗ f)
    (hk : D ∘ₗ k = k ∘ₗ F) (e₂ : D ∘ₗ h₂ + h₂ ∘ₗ E = c • k ∘ₗ g)
    (e₃ : E ∘ₗ h₃ + h₃ ∘ₗ F = c • f ∘ₗ k) {B K : W →ₗ[ℂ] W} (hB : Function.Bijective B)
    (r : f ∘ₗ h₂ - h₃ ∘ₗ g = B + E ∘ₗ K - K ∘ₗ E) :
    LinearMap.range (homologyMap f hf) = LinearMap.ker (homologyMap g hg) := by
  set Z : Submodule ℂ W := LinearMap.ker E ⊓ (LinearMap.range F).comap g
  set R : Submodule ℂ W := (LinearMap.ker D).map f ⊔ LinearMap.range E
  have h1 : R ≤ Z := by
    refine sup_le ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨mem_ker_of_comp_eq hf v hv, c'⁻¹ • h₁ v, ?_⟩
      have h := LinearMap.congr_fun e₁ v
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 hv,
        map_zero, add_zero] at h
      rw [map_smul, h]
      exact inv_smul_smul₀ hc' _
    · rintro _ ⟨w, rfl⟩
      exact ⟨LinearMap.congr_fun hE w, g w, LinearMap.congr_fun hg w⟩
  have h2 : Z.map B ≤ R := by
    rintro _ ⟨x, ⟨hx, u, hu⟩, rfl⟩
    have hx' : E x = 0 := hx
    have a1 := LinearMap.congr_fun r x
    have a2 := LinearMap.congr_fun e₂ x
    have a3 := LinearMap.congr_fun e₃ u
    have a4 := LinearMap.congr_fun hk u
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      hx', map_zero, add_zero, sub_zero, hu] at a1 a2 a3 a4
    refine Submodule.mem_sup.2 ⟨f (h₂ x - c • k u), ⟨_, ?_, rfl⟩, E (h₃ u - K x), ⟨_, rfl⟩, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, a2, a4, sub_self]
    · rw [map_sub, map_sub, map_smul, ← a3, eq_sub_of_add_eq a1.symm]
      abel
  have h3 : R = Z := Submodule.eq_of_le_of_finrank_le h1
    ((Z.equivMapOfInjective B hB.1).finrank_eq.trans_le (Submodule.finrank_mono h2))
  refine le_antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, rfl⟩
    obtain ⟨v, rfl⟩ := (boundariesIn D).mkQ_surjective p
    rw [LinearMap.mem_ker, homologyMap_mk, homologyMap_mk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact (h1 (Submodule.mem_sup_left ⟨v, v.2, rfl⟩)).2
  · obtain ⟨⟨y, hy⟩, rfl⟩ := (boundariesIn E).mkQ_surjective q
    rw [LinearMap.mem_ker, homologyMap_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨_, ⟨v, hv, rfl⟩, _, ⟨z, rfl⟩, h⟩ := Submodule.mem_sup.1 (h3.ge ⟨hy, hq⟩)
    refine ⟨(boundariesIn D).mkQ ⟨v, hv⟩, ?_⟩
    rw [homologyMap_mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-z, ?_⟩
    change E (-z) = f v - y
    rw [← h, map_neg]
    abel

end FurtherProofs.AdmissibleFloer
