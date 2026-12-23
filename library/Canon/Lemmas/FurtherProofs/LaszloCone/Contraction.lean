/-
Contractions of the irreducible tuples near a tuple in SU(n).
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.Chart
import Canon.Lemmas.FurtherProofs.LaszloCone.Nondegenerate
import Canon.Lemmas.FurtherProofs.LaszloCone.Slice

/-!
# Contractions of irreducible tuples

Every irreducible tuple in `SU(n)` near a tuple `a` with the same central value at the relator is
joined to `a` by a smooth curve of irreducible tuples with this value whose speed is bounded by the
distance from `a`.

## Main results

* `LaszloCone.exists_contraction`: the curve.
-/

open Filter Topology Matrix Set Metric FlatConnection FurtherTheory.Faithful
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace LaszloCone

variable {g n : ℕ} {a : Tuple g n}

/-- Conjugates of the members of a slice depend smoothly on the velocity and the conjugation. -/
theorem IsQuadraticSlice.contDiffAt_conj {r : ℝ} {τ : Harmonic a → Tuple g n}
    (h : IsQuadraticSlice r τ) {p : suAlgebra n × Harmonic a} (hp : p.2 ∈ ball 0 r) :
    ContDiffAt ℝ ∞ (fun p => values (conjTuple (suExp p.1) (τ p.2))) p := by
  have h1 : ContDiffAt ℝ ∞ (fun p : suAlgebra n × Harmonic a => (suExp p.1).1) p :=
    (contDiff_suExp.comp contDiff_fst).contDiffAt
  exact contDiffAt_pi.2 fun x => (h1.mul ((h.contDiffAt _ hp x).comp p contDiffAt_snd)).mul
    ((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ).contDiff.contDiffAt.comp
      p h1)

/-- **Contractions**: every irreducible tuple near `a` with the same central value at the relator is
joined to `a` by a curve of such tuples whose speed is bounded by the distance. -/
theorem exists_contraction (hn : 0 < n) {z : ℂ}
    (hz : (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = z • 1) :
    ∃ C, ∀ᶠ b in 𝓝 a, FreeGroup.lift b (FreeGroup.mk (surfaceWord g)) =
      FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) → IsIrreducible b →
        ∃ c : ℝ → Tuple g n, c 0 = a ∧ c 1 = b ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          (∀ᶠ s in 𝓝 t, FreeGroup.lift (c s) (FreeGroup.mk (surfaceWord g)) =
            FreeGroup.lift a (FreeGroup.mk (surfaceWord g))) ∧ (t ≠ 0 → IsIrreducible (c t)) ∧
          ContDiffAt ℝ ∞ (fun t => values (c t)) t ∧
          ‖deriv (fun t => values (c t)) t‖ ≤ C * ‖values b - values a‖ := by
  have : NeZero n := ⟨hn.ne'⟩
  have hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X := fun X => by
    have h := su_mul_star (FreeGroup.lift a (FreeGroup.mk (surfaceWord g)))
    rw [wordAd_apply]
    rw [hz, smul_mul_assoc, one_mul] at h ⊢
    rw [smul_mul_assoc, ← mul_smul_comm, h, mul_one]
  obtain ⟨σ, m, hσ⟩ := exists_isSlice hz
  obtain ⟨r, τ, hτ⟩ := hσ.exists_isQuadraticSlice hz fun _ => eq_zero_of_cupForm hr
  obtain ⟨Ω, hΩ, -, -⟩ := hσ.exists_cupForm hz
  obtain ⟨p, hp, hp'⟩ := hτ.exists_conj
  let G : suAlgebra n × Harmonic a → Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
    fun p => values (conjTuple (suExp p.1) (τ p.2))
  have hG : ContDiffAt ℝ ∞ G 0 := hτ.contDiffAt_conj (mem_ball_self hτ.pos)
  have hpt : Tendsto p (𝓝 a) (𝓝 0) :=
    hp.trans_tendsto ((continuous_values.sub continuous_const).tendsto' _ _ (sub_self _))
  obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ q in 𝓝 0, ‖fderiv ℝ G q‖ ≤ K := by
    have h1 : ContinuousAt (fun q => ‖fderiv ℝ G q‖) 0 :=
      (hG.continuousAt_fderiv (by simp)).norm
    exact ⟨_, (h1.eventually_le_const (lt_add_one _))⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hK.and
    ((continuous_snd.tendsto' (0 : suAlgebra n × Harmonic a) 0 rfl).eventually
      (ball_mem_nhds 0 hτ.pos)))
  obtain ⟨C, hC⟩ := hp.bound
  refine ⟨K * C, ?_⟩
  filter_upwards [hp', hC, hpt (ball_mem_nhds 0 hδ)] with b h1 h2 h3 hb hirr
  have h4 : conjTuple (suExp (p b).1) (τ (p b).2) = b := h1 hb
  have hv : (p b).2 ∈ cone a := hτ.mem_cone hn hz (hball _ h3).2 (h4.symm ▸ hb) (h4.symm ▸ hirr)
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, t • p b ∈ ball (0 : suAlgebra n × Harmonic a) δ := fun t ht => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.1 h3)
  refine ⟨fun t => conjTuple (suExp (t • p b).1) (τ (t • p b).2), ?_, ?_, fun t ht => ?_⟩
  · simp [hτ.apply_zero]
  · simpa using h4
  have h5 := hball _ (hs t ht)
  have h6 : ContDiffAt ℝ ∞ G (t • p b) := hτ.contDiffAt_conj h5.2
  have h7 : HasDerivAt (fun t => G (t • p b)) (fderiv ℝ G (t • p b) (p b)) t :=
    HasFDerivAt.comp_hasDerivAt (l := G) (f := fun t => t • p b) t
      (h6.differentiableAt (by simp)).hasFDerivAt
      (by simpa using (hasDerivAt_id t).smul_const (p b))
  refine ⟨?_, fun ht0 => isIrreducible_conjTuple ((hτ.isIrreducible_iff hn h5.2).2 fun X hX =>
    (hv X).2 ?_) _, h6.comp t (contDiff_id.smul contDiff_const).contDiffAt, ?_⟩
  · have h8 : Continuous fun s : ℝ => s • p b := by fun_prop
    filter_upwards [h8.continuousAt.eventually (isOpen_ball.mem_nhds (hs t ht))] with s hs
    rw [lift_conjTuple, (hτ.lift_eq_iff _ (hball _ hs).2).2 fun X => ?_, mul_inv_eq_iff_eq_mul]
    · exact Subtype.ext (by rw [Submonoid.coe_mul, Submonoid.coe_mul, hz, mul_smul_comm,
        smul_mul_assoc, mul_one, one_mul])
    · show cupForm a (harmonicBracket X (s • (p b).2)).1 (s • (p b).2 : Harmonic a).1 = 0
      rw [← hΩ, map_smul, map_smul, map_smul, _root_.smul_apply, hΩ, (hv X).1, smul_zero, smul_zero]
  · exact (smul_eq_zero.1 ((map_smul (harmonicBracket X) t (p b).2).symm.trans hX)).resolve_left ht0
  · rw [show deriv (fun t => values (conjTuple (suExp (t • p b).1) (τ (t • p b).2))) t = _ from
      h7.deriv, mul_assoc]
    exact ((fderiv ℝ G (t • p b)).le_opNorm _).trans
      (mul_le_mul h5.1 h2 (norm_nonneg _) ((ContinuousLinearMap.opNorm_nonneg _).trans h5.1))

end LaszloCone

end
