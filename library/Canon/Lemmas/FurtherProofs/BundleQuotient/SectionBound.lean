/-
Spaces of sections of a bundle with an invertible determinant.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameMaps
import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting
import Canon.Lemmas.FurtherProofs.BundleQuotient.Specialization

/-!
# Spaces of sections

If the determinant of a bundle for some covectors is invertible, then a tuple of `r` sections is
zero as soon as its pairings with the covectors vanish at all marked points.  So a space of sections
whose span has rank `m` over the function field has at most the dimension of the sections of a
trivial bundle of rank `m`: the bundle is semistable.

## Main results

* `BundleQuotient.Setting.IsThetaFrame.finrank_le`
-/

open Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace BundleQuotient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {D : Setting C H} {l : Fin (D.r * D.e) → Fin D.r → k}

/-- The rank at a point is at most the rank over the function field. -/
theorem finrank_map_le {R : Type u} {F : Type*} [CommRing R] [Algebra k R] [Field F] [Algebra k F]
    {φ : R →ₐ[k] F} (hφ : Function.Injective φ) (z : R →ₐ[k] k) {a : ℕ}
    (G : Matrix (Fin a) (Fin a) R) (S : Submodule k (Fin a → k)) :
    finrank k (S.map (Matrix.toLin' (G.map z))) ≤
      finrank F (Submodule.span F (columnMap φ G '' S)) := by
  let b := finBasis k (S.map (Matrix.toLin' (G.map z)))
  choose s hs hsb using fun j ↦ (b j).2
  have h1 : (fun j i ↦ z (∑ l, s j l • G i l)) = fun j ↦ (b j : Fin a → k) :=
    funext fun j ↦ funext fun i ↦ .trans (by
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]) (congrFun (hsb j) i)
  have h2 : (fun j i ↦ φ (∑ l, s j l • G i l)) = fun j ↦ columnMap φ G (s j) :=
    funext fun j ↦ funext fun i ↦ by simp [columnMap, Fintype.linearCombination_apply]
  have h3 : LinearIndependent F fun j ↦ columnMap φ G (s j) := by
    rw [← h2]
    refine linearIndependent_algHom_comp (z := z)
      (fun r hr ↦ by rw [(injective_iff_map_eq_zero φ).1 hφ r hr, map_zero]) ?_
    rw [h1]
    exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  rw [← Fintype.card_fin (finrank k (S.map (Matrix.toLin' (G.map z)))), ← finrank_span_eq_card h3]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨s j, hs j, rfl⟩

/-- **Spaces of sections** of a bundle with an invertible determinant are not larger than those of a
trivial bundle of the same rank. -/
theorem Setting.IsThetaFrame.finrank_le {T : TwoChartTorsor H C k}
    {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} (hw : D.IsThetaFrame l T w) {G₀ G₁}
    (hG : T.IsGram D.σ w G₀ G₁) {F : Type u} [Field F] [Algebra k F] {φ : k ⊗[k] C.A₀ →ₐ[k] F}
    (hφ : Function.Injective φ) (S : Submodule k (Fin D.a → k)) :
    finrank k S ≤ finrank F (Submodule.span F (columnMap φ G₀ '' S)) * D.e := by
  let M (i : Fin (D.r * D.e)) : (Fin D.a → k) →ₗ[k] Fin D.a → k :=
    Matrix.toLin' (G₀.map (D.eval i))
  let J : (Fin D.r → S) →ₗ[k] (i : Fin (D.r * D.e)) → S.map (M i) := LinearMap.pi fun i ↦
    (M i).submoduleMap S ∘ₗ ∑ t, l i t • LinearMap.proj t
  have hJ : Function.Injective J := (injective_iff_map_eq_zero J).2 fun u hu ↦ by
    have h1 : ∀ i j, ∑ t, ∑ q, l i t * (D.eval i (G₀ j q) * (u t).1 q) = 0 := fun i j ↦ by
      have h2 := congrFun (congrArg Subtype.val (congrFun hu i)) j
      simpa [J, M, Matrix.mulVec, dotProduct, Finset.mul_sum] using h2
    have h3 := Matrix.eq_zero_of_mulVec_eq_zero (hw.isUnit_theta G₀ G₁ hG).ne_zero
      (v := fun p : Fin D.r × Fin D.a ↦ (u p.1).1 p.2) (funext fun p ↦ ?_)
    · exact funext fun t ↦ Subtype.ext (funext fun q ↦ congrFun h3 (t, q))
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul,
        Pi.zero_apply]
      simp only [Finset.sum_comm (t := Finset.univ (α := Fin (D.r * D.e)))]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← mul_zero (l i p.1), ← h1 i p.2]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp
      ring
  have h1 := LinearMap.finrank_le_finrank_of_injective hJ
  rw [finrank_pi_fintype, finrank_pi_fintype] at h1
  have h2 := h1.trans (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ finrank_map_le hφ (D.eval i) G₀ S)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  rw [mul_assoc, mul_comm D.e] at h2
  exact Nat.le_of_mul_le_mul_left h2 D.r_pos

end BundleQuotient
