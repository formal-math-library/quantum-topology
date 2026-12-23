import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Phase
import Canon.Lemmas.FurtherProofs.SeidelSmith.MirrorLagrangian
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Fibre

/-!
# The squared phase of the real points of a fibre

The mirror image changes the volume forms of the fibres by complex conjugation and a constant.  So
the submanifolds of points that are their own mirror images have one constant squared phase.

## Main results

* `SeidelSmith.exists_phase_of_mirror_eq`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Module FurtherProofs.SeidelSmith Set
  SymplecticKhovanov
open scoped ComplexConjugate

namespace SeidelSmith

/-- The determinant of the images of vectors under an antilinear map. -/
theorem det_antilinear {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
    (B : Basis ι ℂ V) (σ : V →ₗ⋆[ℂ] V) (u : ι → V) :
    B.det (fun i => σ (u i)) = B.det (fun i => σ (B i)) * conj (B.det u) := by
  have h : B.toMatrix (fun i => σ (u i)) =
      B.toMatrix (fun i => σ (B i)) * (B.toMatrix u).map (starRingEnd ℂ) := by
    ext i j
    have h1 : σ (u j) = ∑ k, conj (B.repr (u j) k) • σ (B k) := by
      conv_lhs => rw [← B.sum_repr (u j)]
      simp only [map_sum, map_smulₛₗ]
    rw [Basis.toMatrix_apply, h1]
    simp [Matrix.mul_apply, Basis.toMatrix_apply, mul_comm]
  rw [B.det_apply, B.det_apply, B.det_apply, h, Matrix.det_mul, RingHom.map_det]
  rfl

/-- **The squared phase of submanifolds of points that are their own mirror images** is constant. -/
theorem exists_phase_of_mirror_eq {n : ℕ} (hn : 1 ≤ n) : ∃ u : ℂ, ∀ {μ : Fin (2 * n) → ℂ},
    Function.Injective μ → ∀ {L : Set (Slice n)}, (∀ y ∈ L, y ∈ fibre n μ ∧ mirror n y = y) →
      ∀ {y}, y ∈ L → ∀ {z : Circle}, HasSquaredPhase (fibreVolume n y) (tangent L y) z → z = u := by
  let B := finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n)
  let E := Pi.basisFun ℂ (Fin (2 * n - 1))
  let ε : ℂ := ∏ k : Fin (2 * n - 1), (-1) ^ k.val
  have hε : ε * ε = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => by rw [← mul_pow]; simp
  refine ⟨ε * B.det fun i => mirror n (B i), fun {μ} hμ {L} hL {y} hy {z} hz => ?_⟩
  obtain ⟨b, hb, hz⟩ := hz
  obtain ⟨h1, h2⟩ := mem_tangent_fibre_iff hn hμ (hL y hy).1
  have ha : ∀ i, fderiv ℂ (adjointQuotient n) y (b i) = 0 := fun i =>
    (h2 _).1 (Submodule.span_mono (tangentConeAt_mono fun z hz => (hL z hz).1) (b i).2)
  have hd := (contDiff_adjointQuotient n).differentiable (by simp)
  choose w hw using fun k => h1 (E k)
  -- the mirror images of the complementary vectors
  have hw' : ∀ k, fderiv ℂ (adjointQuotient n) y (mirror n (w k)) = (-1 : ℂ) ^ k.val • E k :=
    fun k => by
    have h3 := fderiv_apply_of_fixed (τ := (realMirror n : Slice n →ₗ[ℝ] Slice n))
      ((hd y).restrictScalars ℝ) adjointQuotient_mirror (hL y hy).2 (w k)
    rw [(hd y).fderiv_restrictScalars ℝ] at h3
    refine h3.trans ?_
    rw [ContinuousLinearMap.coe_restrictScalars', hw]
    funext l
    change (-1) ^ l.val * conj (E k l) = (-1) ^ k.val * E k l
    rcases eq_or_ne l k with rfl | h <;> simp [E, *]
  have h3 := fibreVolume_mul_det h1 ha w
  rw [show fderiv ℂ (adjointQuotient n) y ∘ w = E from funext hw, E.det_self, one_mul] at h3
  have h4 := fibreVolume_mul_det h1 ha fun k => mirror n (w k)
  rw [show (fderiv ℂ (adjointQuotient n) y ∘ fun k => mirror n (w k)) = _ from funext hw',
    E.det.map_smul_univ, E.det_self, smul_eq_mul, mul_one] at h4
  have h5 : Fin.append (fun i => (b i : Slice n)) (fun k => mirror n (w k)) =
      fun i => (mirror n).toLinearEquiv.toLinearMap (Fin.append (fun i => (b i : Slice n)) w i) :=
    funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun k => ?_) i
      · rw [Fin.append_left, Fin.append_left]
        exact (mirror_eq_of_mem_tangent (fun z hz => (hL z hz).2) hy (b i).2).symm
      · rw [Fin.append_right, Fin.append_right]
        rfl
  rw [h5, det_antilinear, ← h3] at h4
  have h6 : conj (fibreVolume n y fun i => b i) ≠ 0 := (map_ne_zero _).2 hb
  rw [hz, ← Complex.mul_conj', div_eq_iff (mul_ne_zero hb h6)]
  change ε * _ = B.det (fun i => mirror n (B i)) * _ at h4
  linear_combination ε * (fibreVolume n y fun i => b i) * h4 -
    (fibreVolume n y fun i => b i) ^ 2 * hε

end SeidelSmith
