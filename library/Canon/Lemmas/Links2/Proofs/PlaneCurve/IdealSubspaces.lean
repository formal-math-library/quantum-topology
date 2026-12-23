/-
The ideals of finite colength of a plane curve germ as stable subspaces.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ.IdealDictionary

/-!
# Ideals of a plane curve germ as stable subspaces

The proofs describe the ideals of colength `l` of `ℂ[[x]][y]/(f)`, for a Weierstrass polynomial `f`,
as the subspaces of codimension `l` of a truncation that are stable under `x` and `y`.  They are the
points of the official punctual Hilbert scheme of the germ `f = 0`.

## Main result

* `Published2.Links.PlaneCurve.exists_bijOn_idealSubspaces`
-/

open Module SkeinStructure.PlaneCurve
open SkeinStructure.PlaneGerm (xSeries toSeries)
open _root_.PlaneCurve (LocalRing Truncation convergentSeries maximalIdeal nestedPairs toTruncation
  truncate truncationX)

set_option maxSynthPendingDepth 3

namespace Published2.Links.PlaneCurve

/-- A projection of a truncated local ring that respects `x` and `y` and whose kernel is generated
by `x ^ (l + 1)` is injective on the ideals of colength `l`, with the stable subspaces as image. -/
private theorem bijOn_map_truncate {g : convergentSeries} {f : Polynomial (PowerSeries ℂ)}
    {l N : ℕ} {π : Truncation g N →ₗ[ℂ] (Fin (l + 1) × Fin f.natDegree → ℂ)} (hN : l + 1 ≤ N)
    (hsurj : Function.Surjective π)
    (h0 : ∀ t, π (truncationX g N 0 * t) = mulX (l + 1) f.natDegree (π t))
    (h1 : ∀ t, π (truncationX g N 1 * t) = mulY f (l + 1) f.natDegree (π t))
    (hπ : ∀ t, π t = 0 → ∃ s, t = truncationX g N 0 ^ (l + 1) * s) :
    Set.BijOn (fun I => (truncate g N I).map π) {I | (I, I) ∈ nestedPairs g l 0}
      (idealSubspaces f l) := by
  have hker : ∀ I, (I, I) ∈ nestedPairs g l 0 →
      LinearMap.ker π ≤ truncate g N (maximalIdeal g * I) := by
    intro I hI t ht
    obtain ⟨s, rfl⟩ := hπ t ht
    obtain ⟨r, rfl⟩ := _root_.PlaneCurve.toTruncation_surjective g N s
    let x : LocalRing g := Ideal.Quotient.mk _ (_root_.PlaneCurve.X 0)
    have hxm : x ∈ maximalIdeal g := Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
    rw [show truncationX g N 0 = toTruncation g N x from rfl, ← map_pow, ← map_mul,
      _root_.PlaneCurve.toTruncation_mem_truncate_iff (maximalIdeal_pow_le_mul_of_colength hN hI)]
    refine Ideal.mul_mem_right _ _ ?_
    rw [pow_succ']
    exact Ideal.mul_mem_mul hxm
      (_root_.PlaneCurve.maximalIdeal_pow_le_of_rank_eq hI.2.2.1 (Ideal.pow_mem_pow hxm l))
  refine ⟨fun I hI => (map_truncate_mem_idealSubspaces hsurj h0 h1 hN hker hI).1,
    fun I hI J hJ h => ?_, fun V hV => exists_map_truncate_eq hsurj h0 h1 hV⟩
  have h' := congrArg (Submodule.comap π) h
  simp only [Submodule.comap_map_eq_self (ker_le_truncate hN hker hI),
    Submodule.comap_map_eq_self (ker_le_truncate hN hker hJ)] at h'
  exact _root_.PlaneCurve.truncate_injective
    ((maximalIdeal_pow_le_mul_of_colength hN hI).trans Ideal.mul_le_right)
    ((maximalIdeal_pow_le_mul_of_colength hN hJ).trans Ideal.mul_le_right) h'

/-- Let `W` be a Weierstrass polynomial over the convergent power series and `f` a polynomial of the
same degree over the formal ones whose coefficients agree with those of `W` up to `x ^ l`; for
instance `f` is the expansion of `W`.  Then the local ring of the germ `W = 0` has a projection onto
the truncated space of coefficients that carries the multiplications by `x` and `y` to the
operators of the proofs, and it makes the ideals `I` of colength `l`, the official pairs `(I, I)`,
correspond one to one to the subspaces of the proofs. -/
theorem exists_bijOn_idealSubspaces {W : Polynomial xSeries} (hW : W.Monic)
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff = Polynomial.X ^ W.natDegree)
    {f : Polynomial (PowerSeries ℂ)} (hf : f.natDegree = W.natDegree) (l : ℕ)
    (hfW : ∀ i, ∀ j ≤ l, PowerSeries.coeff j (f.coeff i) =
      PowerSeries.coeff j (xExpansion (W.coeff i))) :
    ∃ ρ : LocalRing (toSeries W) →ₗ[ℂ] (Fin (l + 1) × Fin f.natDegree → ℂ),
      Function.Surjective ρ ∧
        (∀ r, ρ (Ideal.Quotient.mk _ (_root_.PlaneCurve.X 0) * r) =
          mulX (l + 1) f.natDegree (ρ r)) ∧
        (∀ r, ρ (Ideal.Quotient.mk _ (_root_.PlaneCurve.X 1) * r) =
          mulY f (l + 1) f.natDegree (ρ r)) ∧
        Set.BijOn (fun I => (I.restrictScalars ℂ).map ρ)
          {I | (I, I) ∈ nestedPairs (toSeries W) l 0} (idealSubspaces f l) := by
  have gen : ∀ n, (W.map xExpansion).natDegree = n →
      ∃ ρ : LocalRing (toSeries W) →ₗ[ℂ] (Fin (l + 1) × Fin n → ℂ), Function.Surjective ρ ∧
        (∀ r, ρ (Ideal.Quotient.mk _ (_root_.PlaneCurve.X 0) * r) = mulX (l + 1) n (ρ r)) ∧
        (∀ r, ρ (Ideal.Quotient.mk _ (_root_.PlaneCurve.X 1) * r) = mulY f (l + 1) n (ρ r)) ∧
        Set.BijOn (fun I => (I.restrictScalars ℂ).map ρ) {I | (I, I) ∈ nestedPairs (toSeries W) l 0}
          {V : Submodule ℂ (Fin (l + 1) × Fin n → ℂ) | V ≤ V.comap (mulX (l + 1) n) ∧
            V ≤ V.comap (mulY f (l + 1) n) ∧ finrank ℂ V + l = (l + 1) * n} := by
    rintro _ rfl
    obtain ⟨π, hsurj, hπ0, hπ1, hπ⟩ := exists_windowMap (L := l + 1) hW
      (by rwa [natDegree_map_xExpansion W hW])
    have hY : mulY f (l + 1) (W.map xExpansion).natDegree =
        mulY (W.map xExpansion) (l + 1) (W.map xExpansion).natDegree := by
      refine congrArg LinearMap.pi (funext fun q => congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
      split_ifs with hk
      · rw [hfW _ _ (by have := q.1.isLt; omega), Polynomial.coeff_map]
      · rfl
    have hρ (I : Ideal (LocalRing (toSeries W))) : (I.restrictScalars ℂ).map
        (π ∘ₗ (toTruncation (toSeries W) _).toLinearMap) = (truncate (toSeries W) _ I).map π := by
      rw [Submodule.map_comp, _root_.PlaneCurve.truncate_eq_map]
      congr 1
      ext t
      exact (Ideal.mem_map_iff_of_surjective _
        (_root_.PlaneCurve.toTruncation_surjective (toSeries W) _)).symm
    rw [hY]
    refine ⟨π ∘ₗ (toTruncation (toSeries W) _).toLinearMap,
      hsurj.comp (_root_.PlaneCurve.toTruncation_surjective _ _), fun r => ?_, fun r => ?_, ?_⟩
    · exact (congrArg π (map_mul (toTruncation (toSeries W) _) _ _)).trans (hπ0 _)
    · exact (congrArg π (map_mul (toTruncation (toSeries W) _) _ _)).trans (hπ1 _)
    · simp only [hρ]
      exact bijOn_map_truncate (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hsurj hπ0 hπ1 hπ
  exact gen _ (by rw [natDegree_map_xExpansion W hW, hf])

end Published2.Links.PlaneCurve
