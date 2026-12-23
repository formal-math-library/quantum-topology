/-
A compactly supported motion of space-time does not change the isotopy class of a cobordism.
-/
import Canon.Knot.Cobordism
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Compactly supported changes of coordinates

A diffeomorphism of `ℝ³ × ℝ` whose support is a compact part of the open slab need not be known
to be isotopic to the identity.  Conjugated by contractions of the slab towards a point off a
cobordism, it becomes one supported away from the cobordism, so the cobordism and its image are
isotopic relative to the boundary.

## Main results

* `FloerLinks.Ball.isotopicB_of_compact_support`: the image of a cobordism under such a
  diffeomorphism is isotopic to it.
-/

open scoped Manifold ContDiff Topology
open Knot Set Metric

noncomputable section

namespace FloerLinks.Ball

variable {n₀ n₁ : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The homothety of ratio `s ≠ 0` with centre `c`, as a diffeomorphism. -/
def homothetyDiffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) (s : ℝ)
    (hs : s ≠ 0) : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toFun p := c + s • (p - c)
  invFun p := c + s⁻¹ • (p - c)
  left_inv p := by simp [smul_smul, hs]
  right_inv p := by simp [smul_smul, hs]
  contMDiff_toFun := (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul s)).contMDiff
  contMDiff_invFun :=
    (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul s⁻¹)).contMDiff

/-- Positive parametrisations depend only on the values on their domain. -/
theorem isPositiveChart_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ φ' : ℝ × ℝ → E}
    (h : IsPositiveChart S c V φ) (he : EqOn φ' φ V) : IsPositiveChart S c V φ' := by
  obtain ⟨hV, hs, hinj, hop, hpos⟩ := h
  refine ⟨hV, hs.congr he, hinj.congr he.symm, fun V' hV' ho => ?_, fun q hq => ?_⟩
  · rw [(he.mono hV').image_eq]
    exact hop V' hV' ho
  · rw [he hq, (he.eventuallyEq_of_mem (hV.mem_nhds hq)).fderiv_eq]
    exact hpos q hq

/-- A diffeomorphism of space-time which is the identity off a compact part of the open slab and
carries the oriented surface of one cobordism to that of another makes them isotopic relative to
the boundary. -/
theorem isotopicB_of_compact_support (S S' : LinkCobordism L₀ L₁)
    (Φ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ))
    {K : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hK : IsCompact K)
    (hKslab : ∀ p ∈ K, p.2 ∈ Ioo (0 : ℝ) 1) (hΦ : ∀ p ∉ K, Φ p = p)
    (him : Φ '' S.carrier = S'.carrier)
    (hpos : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      IsPositiveChart S'.carrier S'.coframe V (Φ ∘ φ)) :
    S.IsotopicB S' := by
  -- a small ball in the slab off the surface
  obtain ⟨R, hR0, hR⟩ := (S.isCompact'.union hK).isBounded.subset_closedBall_lt 0
    (0 : EuclideanSpace ℝ (Fin 3) × ℝ)
  set c : EuclideanSpace ℝ (Fin 3) × ℝ :=
    (EuclideanSpace.single (0 : Fin 3) (|R| + 1), 1 / 2)
  have hc1 : R + 1 ≤ ‖c‖ := by
    refine le_trans ?_ (le_max_left _ _)
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self R]
  have hball : ∀ p ∈ ball c (1 / 4), p ∉ S.carrier := fun p hp hpS => by
    rw [mem_ball, dist_eq_norm] at hp
    have h2 : |p.2 - 1 / 2| < 1 / 4 := lt_of_le_of_lt (le_max_right _ _) hp
    rw [abs_lt] at h2
    have := mem_closedBall_zero_iff.1 (hR (Or.inl ⟨hpS, by constructor <;> linarith⟩))
    linarith [norm_sub_norm_le c p, norm_sub_rev c p]
  -- the contractions
  set M : ℝ := 4 * (R + ‖c‖ + 1)
  have hM : 0 ≤ M := by positivity
  set σ : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 * M))
  have hσ : ∀ u, σ u ≠ 0 := fun u => (Real.exp_pos _).ne'
  have hσs : ContDiff ℝ ∞ σ := ((contDiff_id.pow 2).mul contDiff_const).neg.exp
  let h : ℝ → _ := fun u => homothetyDiffeo c (σ u) (hσ u)
  let ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    fun u => (h u).symm.trans (Φ.symm.trans ((h u).trans Φ))
  have hψ : ∀ u p, ψ u p = Φ (c + σ u • (Φ.symm (c + (σ u)⁻¹ • (p - c)) - c)) := fun _ _ => rfl
  -- the shrunk change of coordinates rests off the shrunk support
  have hrest : ∀ u p, (c + (σ u)⁻¹ • (p - c)) ∉ K → ψ u p = Φ p := fun u p hp => by
    have e : Φ.symm (c + (σ u)⁻¹ • (p - c)) = c + (σ u)⁻¹ • (p - c) := by
      conv_lhs => rw [← hΦ _ hp]
      exact Φ.symm_apply_apply _
    rw [hψ, e]
    congr 1
    simp [smul_smul, hσ u]
  have hsum : ∀ u p, p = c + σ u • ((c + (σ u)⁻¹ • (p - c)) - c) := fun u p => by
    simp [smul_smul, hσ u]
  have h1 : ∀ p ∈ S.carrier, ψ 1 p = Φ p := fun p hp => hrest 1 p fun hq => by
    refine hball p ?_ hp
    rw [hsum 1 p, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hn : ‖(c + (σ 1)⁻¹ • (p - c)) - c‖ ≤ R + ‖c‖ :=
      (norm_sub_le _ _).trans (by linarith [mem_closedBall_zero_iff.1 (hR (Or.inr hq))])
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le) ?_
    have hR0 : 0 ≤ R + ‖c‖ := (norm_nonneg _).trans hn
    have he : σ 1 ≤ (1 + M)⁻¹ := by
      rw [show σ 1 = (Real.exp M)⁻¹ by simp [σ, Real.exp_neg]]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp M])
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right he hR0) ?_
    rw [inv_mul_lt_iff₀ (by linarith)]
    simp only [M]
    linarith
  refine ⟨ψ, ?_, fun p => ?_, fun u p hp => ?_, ?_, fun V φ hφ => ?_⟩
  · have hs' : ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => σ q.1 :=
      hσs.comp contDiff_fst
    simp only [hψ]
    exact Φ.contMDiff.contDiff.comp (contDiff_const.add (hs'.smul ((Φ.symm.contMDiff.contDiff.comp
      (contDiff_const.add ((hs'.inv fun q => hσ q.1).smul
        (contDiff_snd.sub contDiff_const)))).sub contDiff_const)))
  · simp [hψ, σ]
  · have hpK : p ∉ K := fun h => by
      have := hKslab p h
      rcases hp with hp | hp <;> linarith [this.1, this.2]
    rw [hrest u p fun hq => ?_, hΦ p hpK]
    have hq2 := hKslab _ hq
    have hle : σ u ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have e := congrArg Prod.snd (hsum u p)
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at e hq2
    have hc : c.2 = 1 / 2 := rfl
    have hpos' : 0 < σ u := Real.exp_pos _
    rcases hp with hp | hp <;> nlinarith [hq2.1, hq2.2]
  · rw [image_congr h1, him]
  · obtain ⟨U, -, hU⟩ := hφ.2.2.2.1 V subset_rfl hφ.1
    exact isPositiveChart_congr (hpos V φ hφ) fun q hq =>
      h1 _ (hU.subset (mem_image_of_mem φ hq)).1

end FloerLinks.Ball
