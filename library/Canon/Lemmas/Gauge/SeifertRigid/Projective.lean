/-
Groups with the representations of a Seifert group over the projective plane.
-/
import Canon.Lemmas.Gauge.SeifertRigid.Classes

/-!
# Seifert relations over the projective plane

A group receiving, for all solutions of the relations of a Seifert manifold over the projective
plane with at least two exceptional fibres, a homomorphism with the right value on one element
has infinitely many classes of homomorphisms into `SU(2)`.

## Main result

* `Gauge.not_finite_representations_of_projective`.
-/

open Matrix Quaternion
open scoped Quaternion

noncomputable section

namespace Gauge

/-- If every solution of `Y ^ q * H ^ p = 1`, `A ^ 2 * H ^ b = ∏ Y` with central `H` gives a
homomorphism into `SU(2)` sending `a` to a conjugate of the product of the first two `Y`, and
there are at least two relations, the classes of homomorphisms into `SU(2)` are infinitely
many. -/
theorem not_finite_representations_of_projective {π : Type*} [Group π] {L : List (ℕ × ℤ)}
    (hlen : 2 ≤ L.length) (hL : ∀ x ∈ L, 2 ≤ x.1 ∧ IsCoprime x.2 (x.1 : ℤ)) (b : ℤ) (a : π)
    (hlift : ∀ (H A : specialUnitaryGroup (Fin 2) ℂ), (∀ g, Commute H g) → H ^ 2 = 1 →
      ∀ Ys : List (specialUnitaryGroup (Fin 2) ℂ),
        List.Forall₂ (fun Y x => Y ^ x.1 * H ^ x.2 = 1) Ys L → A ^ 2 * H ^ b = Ys.prod →
          ∃ (φ : π →* specialUnitaryGroup (Fin 2) ℂ) (g : specialUnitaryGroup (Fin 2) ℂ),
            φ a = g * (Ys.take 2).prod * g⁻¹) :
    ¬ ∃ T : Finset (π →* specialUnitaryGroup (Fin 2) ℂ), ∀ φ : π →* _, ∃ ψ ∈ T, ∃ g,
      ∀ c, φ c = g * ψ c * g⁻¹ := by
  classical
  rintro ⟨T, hT⟩
  set f := specialUnitaryToQuaternion
  have hinj := injective_specialUnitaryToQuaternion
  refine Quaternion.infinite_re_mul_projective hlen hL b
    ((T.finite_toSet.image fun ψ => (f (ψ a)).re).subset ?_)
  rintro t ⟨A, Xs, hA, hXs, hprod, rfl⟩
  have hsurj : ∀ Q : ℍ[ℝ], normSq Q = 1 → ∃ G, f G = Q := by
    intro Q hQ
    have hn : ‖Q‖ = 1 := by
      rw [normSq_eq_norm_mul_self] at hQ
      nlinarith [norm_nonneg Q]
    exact ⟨sphereMulEquivSpecialUnitaryGroup ⟨Q, by simp [hn]⟩,
      by simp [f, specialUnitaryToQuaternion_apply]⟩
  obtain ⟨H, hH⟩ := hsurj (-1) (by simp)
  have hcent : ∀ g, Commute H g := fun g => hinj (by
    rw [map_mul, map_mul, show specialUnitaryToQuaternion H = (-1 : ℍ[ℝ]) from hH, neg_one_mul,
      mul_neg_one])
  have hH2 : H ^ 2 = 1 := hinj (by
    rw [map_pow, map_one, show specialUnitaryToQuaternion H = (-1 : ℍ[ℝ]) from hH, neg_one_sq])
  obtain ⟨Ys, hYs⟩ : ∃ Ys : List (specialUnitaryGroup (Fin 2) ℂ), Ys.map f = Xs := by
    clear hprod hlift hlen hL
    induction hXs with
    | nil => exact ⟨[], rfl⟩
    | cons h _ ih =>
      obtain ⟨Ys, rfl⟩ := ih
      obtain ⟨Y, rfl⟩ := hsurj _ h.1
      exact ⟨Y :: Ys, rfl⟩
  subst hYs
  obtain ⟨B, hB⟩ := hsurj A⁻¹ (by rw [map_inv₀, hA, inv_one])
  have hA0 : A ≠ 0 := normSq_ne_zero.1 (by rw [hA]; exact one_ne_zero)
  have hsq : ∀ k : ℤ, (-1 : ℍ[ℝ]) ^ k * (-1) ^ k = 1 := fun k => by
    rw [← zpow_add' (Or.inl (neg_ne_zero.2 one_ne_zero)), ← two_mul, _root_.zpow_mul]
    simp
  obtain ⟨φ, g, hφ⟩ := hlift H B hcent hH2 Ys (by
    rw [List.forall₂_map_left_iff] at hXs
    exact hXs.imp fun Y x hY => hinj (by
      rw [map_mul, map_pow, specialUnitaryToQuaternion_zpow, map_one,
        show specialUnitaryToQuaternion H = (-1 : ℍ[ℝ]) from hH, hY.2, hsq])) (hinj (by
    rw [map_mul, map_pow, specialUnitaryToQuaternion_zpow,
      show specialUnitaryToQuaternion H = (-1 : ℍ[ℝ]) from hH,
      show specialUnitaryToQuaternion B = A⁻¹ from hB, ← hprod, ← mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hA0), one_mul]
    exact (map_list_prod f Ys).symm))
  obtain ⟨ψ, hψ, g', hg'⟩ := hT φ
  refine ⟨ψ, hψ, ?_⟩
  have h1 := congrArg (fun z => (f z).re) ((hg' a).symm.trans hφ)
  simp only [f, re_specialUnitaryToQuaternion_conj] at h1
  rw [← List.map_take, ← map_list_prod]
  exact h1

end Gauge
