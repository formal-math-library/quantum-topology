import Canon.Lemmas.FurtherProofs.SeidelSmith.SmoothSquare
import Mathlib.Analysis.Complex.Basic

/-!
# Smooth motions of distinct points with centre of mass zero

Motions of finitely many distinct points of the plane, and homotopies of them, are moved into
smooth ones whose centre of mass stays at the origin, with the ends fixed.

## Main definitions and results

* `SeidelSmith.centre w`: the tuple `w` less its mean.
* `SeidelSmith.exists_smooth_motion`: a motion with centred ends is near a smooth centred one.
* `SeidelSmith.exists_smooth_square`: a square of distinct points with smooth centred edges can be
  taken smooth and centred.
-/

open Set Function
open scoped ContDiff

namespace SeidelSmith

variable {m : ℕ}

/-- The tuple `w` of points of the plane less its mean. -/
noncomputable def centre : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w k => w k - (∑ j, w j) / m
      map_add' := fun v w => by
        funext k
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun c w => by
        funext k
        simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, ← Finset.mul_sum]
        ring }

theorem centre_apply (w : Fin m → ℂ) (k : Fin m) : centre w k = w k - (∑ j, w j) / m :=
  rfl

/-- The centred tuple has sum zero. -/
theorem sum_centre (w : Fin m → ℂ) : ∑ k, centre w k = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [centre_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

/-- A tuple with sum zero is centred. -/
theorem centre_of_sum_eq_zero {w : Fin m → ℂ} (h : ∑ k, w k = 0) : centre w = w := by
  funext k
  simp [centre_apply, h]

/-- Centring keeps points distinct. -/
theorem injective_centre_iff {w : Fin m → ℂ} : Injective (centre w) ↔ Injective w := by
  simp only [Injective, centre_apply, sub_left_inj]

/-- The points of a compact family of tuples of distinct points keep a distance. -/
theorem exists_gap {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → Fin m → ℂ} (hf : ContinuousOn f K) (hi : ∀ x ∈ K, Injective (f x)) :
    ∃ δ > 0, ∀ x ∈ K, ∀ g : Fin m → ℂ, ‖g - f x‖ < δ → Injective g := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  have key : ∀ i j : Fin m, ∃ δ > 0, i ≠ j → ∀ x ∈ K, δ ≤ ‖f x i - f x j‖ := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => (h hij).elim⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
        (((continuous_apply i).comp_continuousOn hf).sub
          ((continuous_apply j).comp_continuousOn hf)).norm
      exact ⟨‖f x₀ i - f x₀ j‖, norm_pos_iff.2 (sub_ne_zero.2 fun h => hij (hi x₀ hx₀ h)),
        fun _ x hx => hmin hx⟩
  choose δ hδ h using key
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · exact ⟨1, one_pos, fun x _ g _ i => (hm.false i).elim⟩
  obtain ⟨p, hp⟩ := Finite.exists_min fun p : Fin m × Fin m => δ p.1 p.2
  refine ⟨δ p.1 p.2 / 2, half_pos (hδ _ _), fun x hx g hg i j hij => ?_⟩
  by_contra hne
  have h1 := h i j hne x hx
  have h2 := hp (i, j)
  have h3 := (norm_le_pi_norm (g - f x) i).trans_lt hg
  have h4 := (norm_le_pi_norm (g - f x) j).trans_lt hg
  have h5 : ‖f x i - f x j‖ ≤ ‖(g - f x) j‖ + ‖(g - f x) i‖ := by
    have : f x i - f x j = (g - f x) j - (g - f x) i := by
      simp only [Pi.sub_apply, hij]
      ring
    rw [this]
    exact norm_sub_le _ _
  simp only at h2
  linarith

/-- A continuous motion of distinct points whose ends have sum zero can be moved in a straight
line into a smooth one with sum zero and the same ends. -/
theorem exists_smooth_motion {f : ℝ → Fin m → ℂ} (hf : Continuous f)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (f s)) (h0 : ∑ k, f 0 k = 0) (h1 : ∑ k, f 1 k = 0) :
    ∃ γ : ℝ → Fin m → ℂ, ContDiff ℝ ∞ γ ∧ γ 0 = f 0 ∧ γ 1 = f 1 ∧ (∀ s, ∑ k, γ s k = 0) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Injective ((1 - r) • f s + r • γ s) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap isCompact_Icc (centre.continuous.comp hf).continuousOn
    fun s hs => injective_centre_iff.2 (hi s hs)
  obtain ⟨g, hg, g0, g1, hd⟩ := exists_contDiff_near_of_ends
    (centre.continuous.comp hf) (ε := δ / (‖(centre : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ))‖ + 1))
    (by positivity)
  have hcc : ∀ w : Fin m → ℂ, centre (centre w) = centre w := fun w =>
    centre_of_sum_eq_zero (sum_centre w)
  refine ⟨fun s => centre (g s), centre.contDiff.comp hg, ?_, ?_, fun s => sum_centre _,
    fun r hr s hs => ?_⟩
  · simp [g0, centre_of_sum_eq_zero h0]
  · simp [g1, centre_of_sum_eq_zero h1]
  · refine injective_centre_iff.1 (hgap s hs _ ?_)
    have e : centre ((1 - r) • f s + r • centre (g s)) - (centre ∘ f) s =
        r • centre (g s - (centre ∘ f) s) := by
      simp only [map_add, map_smul, map_sub, comp_apply, hcc]
      module
    rw [e, norm_smul, Real.norm_of_nonneg hr.1]
    have hn := norm_nonneg (centre : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ))
    calc r * ‖centre (g s - (centre ∘ f) s)‖ ≤ 1 * ‖centre (g s - (centre ∘ f) s)‖ :=
          mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
      _ ≤ ‖(centre : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ))‖ * ‖g s - (centre ∘ f) s‖ := by
          rw [one_mul]; exact centre.le_opNorm _
      _ ≤ (‖(centre : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ))‖ + 1) * ‖g s - (centre ∘ f) s‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < δ := by
          have := hd s hs
          rw [lt_div_iff₀ (by positivity)] at this
          rwa [mul_comm]

/-- A square of distinct points whose edges are smooth motions with sum zero can be taken smooth
and with sum zero. -/
theorem exists_smooth_square {γ γ' e e' : ℝ → Fin m → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e')
    (sγ : ∀ s ∈ Icc (0 : ℝ) 1, ∑ k, γ s k = 0) (sγ' : ∀ s ∈ Icc (0 : ℝ) 1, ∑ k, γ' s k = 0)
    (se : ∀ r ∈ Icc (0 : ℝ) 1, ∑ k, e r k = 0) (se' : ∀ r ∈ Icc (0 : ℝ) 1, ∑ k, e' r k = 0)
    {H : ℝ × ℝ → Fin m → ℂ} (hH : Continuous H)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Injective (H (r, s)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, H (0, s) = γ s) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, H (1, s) = γ' s)
    (h2 : ∀ r ∈ Icc (0 : ℝ) 1, H (r, 0) = e r) (h3 : ∀ r ∈ Icc (0 : ℝ) 1, H (r, 1) = e' r) :
    ∃ Γ : ℝ → ℝ → Fin m → ℂ, ContDiff ℝ ∞ (uncurry Γ) ∧ Γ 0 = γ ∧ Γ 1 = γ' ∧
      (∀ r, Γ r 0 = e r ∧ Γ r 1 = e' r) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Injective (Γ r s) ∧ ∑ k, Γ r s k = 0 := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcc : ∀ w : Fin m → ℂ, centre (centre w) = centre w := fun w =>
    centre_of_sum_eq_zero (sum_centre w)
  have e00 : e 0 = γ 0 := (h2 0 z).symm.trans (h0 0 z)
  have e10 : e 1 = γ' 0 := (h2 1 o).symm.trans (h1 0 z)
  have e01 : e' 0 = γ 1 := (h3 0 z).symm.trans (h0 1 o)
  have e11 : e' 1 = γ' 1 := (h3 1 o).symm.trans (h1 1 o)
  let b : ℝ × ℝ → Fin m → ℂ := fun x =>
    (1 - x.1) • (γ x.2 - ((1 - x.2) • γ 0 + x.2 • γ 1)) +
      x.1 • (γ' x.2 - ((1 - x.2) • γ' 0 + x.2 • γ' 1)) + ((1 - x.2) • e x.1 + x.2 • e' x.1)
  have hb : ContDiff ℝ ∞ b := by
    have a1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => 1 - x.1 := contDiff_const.sub contDiff_fst
    have a2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => 1 - x.2 := contDiff_const.sub contDiff_snd
    have k : ∀ v w : Fin m → ℂ, ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 - x.2) • v + x.2 • w :=
      fun v w => (a2.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
    exact ((a1.smul ((hγ.comp contDiff_snd).sub (k _ _))).add
      (contDiff_fst.smul ((hγ'.comp contDiff_snd).sub (k _ _)))).add
        ((a2.smul (he.comp contDiff_fst)).add (contDiff_snd.smul (he'.comp contDiff_fst)))
  have b0 : ∀ s, b (0, s) = γ s := fun s => by simp only [b, e00, e01]; module
  have b1 : ∀ s, b (1, s) = γ' s := fun s => by simp only [b, e10, e11]; module
  have b2 : ∀ r, b (r, 0) = e r := fun r => by simp only [b]; module
  have b3 : ∀ r, b (r, 1) = e' r := fun r => by simp only [b]; module
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hgap⟩ := exists_gap hK (centre.continuous.comp hH).continuousOn
    fun x hx => injective_centre_iff.2 (hi x.1 hx.1 x.2 hx.2)
  obtain ⟨g, hg, ge, ge', hd⟩ := exists_contDiff_near_of_edges (h := centre ∘ H)
    (b := centre ∘ b) (centre.continuous.comp hH) (centre.contDiff.comp hb)
    (fun s hs => by simp only [comp_apply, h0 s hs, b0])
    (fun s hs => by simp only [comp_apply, h1 s hs, b1])
    (fun r hr => by simp only [comp_apply, h2 r hr, b2])
    (fun r hr => by simp only [comp_apply, h3 r hr, b3]) hδ
  refine ⟨fun r s => centre (g (r, s)) + (b (r, s) - centre (b (r, s))), ?_, ?_, ?_,
    fun r => ⟨?_, ?_⟩, fun r hr s hs => ?_⟩
  · exact (centre.contDiff.comp hg).add (hb.sub (centre.contDiff.comp hb))
  · funext s
    simp [(ge s).1, hcc, b0]
  · funext s
    simp [(ge s).2, hcc, b1]
  · simp [(ge' r).1, hcc, b2]
  · simp [(ge' r).2, hcc, b3]
  · have hz : ∑ k, b (r, s) k = 0 := by
      simp only [b, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.smul_sum, sγ s hs, sγ' s hs, sγ 0 z, sγ 1 o, sγ' 0 z,
        sγ' 1 o, se r hr, se' r hr, smul_zero, add_zero, sub_zero]
    simp only [centre_of_sum_eq_zero hz, sub_self, add_zero]
    exact ⟨injective_centre_iff.2 (hgap (r, s) ⟨hr, hs⟩ _ (hd r hr s hs)), sum_centre _⟩

end SeidelSmith
