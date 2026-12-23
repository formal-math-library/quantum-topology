/-
Finitely many covectors suffice for all bundles.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.FrameLocus
import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Finitely many covectors

The determinant of a frame is a polynomial in the entries of the covectors, whose degree does not
depend on the bundle. So finitely many covectors suffice for all bundles, and at these the
determinant of a given bundle may be taken invertible as well.

## Main results

* `BundleQuotient.Setting.exists_finset`: finitely many covectors.
-/

noncomputable section

universe u

open TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

/-- The determinant is a polynomial of bounded degree in the entries of the covectors. -/
theorem exists_mvPolynomial (D : Setting C H) :
    ∃ d : Multiset (Fin (D.r * D.e) × Fin D.r), ∀ (K : Type u) [Field K] [Algebra k K]
      (G : Matrix (Fin D.a) (Fin D.a) (K ⊗[k] C.A₀)), ∃ P : MvPolynomial _ K, P.degrees ≤ d ∧
        ∀ l : Fin (D.r * D.e) → Fin D.r → k,
          P.eval (fun p ↦ algebraMap k K (l p.1 p.2)) = D.theta l l G := by
  let Q : MvPolynomial (Fin (D.r * D.e) × Fin D.r)
      (MvPolynomial (Fin (D.r * D.e) × Fin D.a × Fin D.a) ℤ) :=
    (Matrix.of fun p p' : Fin D.r × Fin D.a ↦
      ∑ i, .X (i, p.1) * .X (i, p'.1) * .C (.X (i, p.2, p'.2))).det
  refine ⟨Q.degrees, fun K _ _ G ↦ ⟨Q.map (MvPolynomial.eval₂Hom (Int.castRingHom K) fun p ↦
    D.eval p.1 (G p.2.1 p.2.2)), MvPolynomial.degrees_map_le, fun l ↦ ?_⟩⟩
  simp only [Q, theta, RingHom.map_det]
  congr 1
  ext p p'
  simp

/-- A frame is one for all covectors at which the determinant is invertible. -/
theorem IsThetaFrame.of_isUnit {D : Setting C H} {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C R} {l l' w} (h : D.IsThetaFrame l T w) {G₀ G₁}
    (hG : T.IsGram D.σ w G₀ G₁) (hl' : IsUnit (D.theta l' l' G₀)) : D.IsThetaFrame l' T w :=
  { h with isUnit_theta := fun _ _ hG' ↦ (hG.unique hG').1 ▸ hl' }

/-- **Finitely many covectors suffice for all bundles.** -/
theorem exists_finset [Infinite k] (D : Setting C H) {T₀ : TwoChartTorsor H C k} {l₀ w₀}
    (h₀ : D.IsThetaFrame l₀ T₀ w₀) :
    ∃ Λ : Finset (Fin (D.r * D.e) → Fin D.r → k), (∀ l ∈ Λ, D.IsThetaFrame l T₀ w₀) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (T : TwoChartTorsor H C K) l w,
        D.IsThetaFrame l T w → ∃ l' ∈ Λ, D.IsThetaFrame l' T w := by
  classical
  obtain ⟨d, hd⟩ := D.exists_mvPolynomial
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq k ((d + d).card + 1)
  refine ⟨(Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ S).filter (D.IsThetaFrame · T₀ w₀),
    fun l hl ↦ (Finset.mem_filter.1 hl).2, fun K _ _ T l w h ↦ ?_⟩
  obtain ⟨G₀, G₁, hG⟩ := T.exists_isGram D.isSelfPairing w
  obtain ⟨F₀, F₁, hF⟩ := T₀.exists_isGram D.isSelfPairing w₀
  obtain ⟨P, hPd, hP⟩ := hd K G₀
  obtain ⟨Q, hQd, hQ⟩ := hd k F₀
  have hPQ : P * Q.map (algebraMap k K) ≠ 0 := by
    refine mul_ne_zero ?_ ((map_ne_zero_iff _ (MvPolynomial.map_injective _
      (algebraMap k K).injective)).2 ?_)
    · rintro rfl
      exact (h.isUnit_theta _ _ hG).ne_zero (by simpa using (hP l).symm)
    · rintro rfl
      exact (h₀.isUnit_theta _ _ hF).ne_zero (by simpa using (hQ l₀).symm)
  by_contra! hn
  refine hPQ (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _
    (fun _ ↦ S.map ⟨_, (algebraMap k K).injective⟩) (fun i ↦ ?_) fun x hx ↦ ?_)
  · rw [Finset.card_map, hS, Nat.lt_succ_iff, MvPolynomial.degreeOf_def]
    exact (Multiset.count_le_card _ _).trans (Multiset.card_le_card
      (MvPolynomial.degrees_mul_le.trans (add_le_add hPd (MvPolynomial.degrees_map_le.trans hQd))))
  · choose y hy hx using fun p ↦ Finset.mem_map.1 (hx p)
    obtain rfl : (fun p ↦ algebraMap k K (y p)) = x := funext hx
    by_contra hne
    rw [map_mul, MvPolynomial.eval_map, ← Function.comp_def, ← MvPolynomial.eval₂_comp] at hne
    refine hn (fun i p ↦ y (i, p)) (Finset.mem_filter.2 ⟨by simp [hy], h₀.of_isUnit hF ?_⟩)
      (h.of_isUnit hG ?_)
    · rw [isUnit_iff_ne_zero, ← hQ]
      exact (map_ne_zero _).1 (right_ne_zero_of_mul hne)
    · rw [isUnit_iff_ne_zero, ← hP]
      exact left_ne_zero_of_mul hne

end BundleQuotient.Setting
