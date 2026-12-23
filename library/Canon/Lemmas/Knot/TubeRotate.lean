/-
Tubes turned in each disc by an angle that depends on the core point and the radius.
-/
import Canon.Lemmas.Knot.TubePreserves
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Turning the discs of a tube

The discs of a tube can be turned by an angle that depends smoothly on the point of the core and on
the radius.

## Main result

* `Knot.Tube.exists_rotate`
-/

open scoped Manifold ContDiff ComplexConjugate

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- **The discs of a tube can be turned** by an angle that depends smoothly on the point of the core
and on the radius. -/
theorem exists_rotate (T : Tube L) {c : Fin n → ℝ × ℝ → ℂ} (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hn : ∀ i x, ‖c i x‖ = 1) (hp : ∀ i t s, c i (t + 2 * Real.pi, s) = c i (t, s)) :
    ∃ T' : Tube L, (∀ i t w, T' i (t, w) = T i (t, c i (t, ‖w‖ ^ 2) * w)) ∧
      T'.exterior = T.exterior ∧ ∀ i, T'.boundaryTorus i = T.boundaryTorus i := by
  let R (i : Fin n) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, c i (p.1, ‖p.2‖ ^ 2) * p.2)
  let R' (i : Fin n) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, conj (c i (p.1, ‖p.2‖ ^ 2)) * p.2)
  have hcc i x : conj (c i x) * c i x = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
    simp
  have hcc' i x : c i x * conj (c i x) = 1 := by rw [mul_comm, hcc]
  have hR'R i p : R' i (R i p) = p := by
    simp only [R, R', norm_mul, hn, one_mul, ← mul_assoc, hcc]
  have hcd i : ContDiff ℝ ∞ fun p : ℝ × ℂ => c i (p.1, ‖p.2‖ ^ 2) :=
    (hc i).comp (contDiff_fst.prodMk (ContDiff.norm_sq ℝ contDiff_snd))
  have hR i : ContDiff ℝ ∞ (R i) := contDiff_fst.prodMk ((hcd i).mul contDiff_snd)
  have hR' i : ContDiff ℝ ∞ (R' i) :=
    contDiff_fst.prodMk ((Complex.conjCLE.contDiff.comp (hcd i)).mul contDiff_snd)
  have himage i {A : Set ℂ} (hA : ∀ w w', ‖w‖ = ‖w'‖ → w ∈ A → w' ∈ A) :
      (fun p => T i (R i p)) '' (Set.univ ×ˢ A) = T i '' (Set.univ ×ˢ A) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨R i p, ⟨trivial, hA _ _ (by simp only [R, norm_mul, hn, one_mul]) hp⟩, rfl⟩
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      refine ⟨R' i p, ⟨trivial, hA _ _ ?_ hp⟩, congrArg (T i) ?_⟩
      · simp only [R', norm_mul, RCLike.norm_conj, hn, one_mul]
      · simp only [R, R', norm_mul, RCLike.norm_conj, hn, one_mul, ← mul_assoc, hcc']
  refine ⟨⟨fun i p => T i (R i p), fun i => ?_, fun i t w => ?_, fun i p => ?_,
    fun i j s t w w' h => ?_, fun i t => ?_⟩, fun i t w => rfl,
    congrArg compl (Set.iUnion_congr fun i => himage i fun w w' h hw => ?_),
    fun i => himage i fun w w' h hw => ?_⟩
  · have h1 := (T.contMDiff_self i).comp (hR i).contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h1
  · simp only [R, hp]
    exact T.periodic i t _
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have h1 := mfderiv_comp p ((T.contMDiff_self i).mdifferentiable (by simp) _)
      ((hR i).contMDiff.mdifferentiable (by simp) p)
    rw [mfderiv_eq_fderiv] at h1
    have h2 : Function.LeftInverse (fderiv ℝ (R' i) (R i p)) (fderiv ℝ (R i) p) := fun v => by
      have h3 := fderiv_comp p ((hR' i).differentiable (by simp) _)
        ((hR i).differentiable (by simp) p)
      rw [show R' i ∘ R i = id from funext (hR'R i), fderiv_id] at h3
      exact (DFunLike.congr_fun h3 v).symm
    intro v v' hv
    change mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ R i) p v =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ R i) p v' at hv
    rw [h1] at hv
    exact h2.injective (T.mfderiv_self_injective i _ hv)
  · obtain ⟨rfl, hw, k, hk⟩ := T.injective h
    have h1 : c i (s, ‖w‖ ^ 2) = c i (t, ‖w'‖ ^ 2) := by
      have h2 := congrArg norm hw
      simp only [norm_mul, hn, one_mul] at h2
      have h3 : Function.Periodic (fun t => c i (t, ‖w‖ ^ 2)) (2 * Real.pi) := fun t => hp i t _
      rw [← h2, show s = t + k * (2 * Real.pi) by simp only at hk; linarith]
      exact h3.int_mul k t
    simp only [h1] at hw
    refine ⟨rfl, mul_left_cancel₀ (fun h0 => ?_) hw, k, hk⟩
    have h4 := hn i (t, ‖w'‖ ^ 2)
    rw [h0, norm_zero] at h4
    exact zero_ne_one h4
  · simp only [R, mul_zero]
    exact T.core i t
  · rwa [mem_ball_zero_iff, ← h, ← mem_ball_zero_iff]
  · rwa [mem_sphere_zero_iff_norm, ← h, ← mem_sphere_zero_iff_norm]

end Knot.Tube
