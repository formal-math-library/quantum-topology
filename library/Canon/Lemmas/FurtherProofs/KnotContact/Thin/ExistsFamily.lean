/-
Families of thin knots exist.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlocksGeneral
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlocksKnot
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CovectorAngle
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CutPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FibreAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.KnotFamily

/-!
# Families of thin knots

The words in a given number of blocks are finitely many, so their thin knots can be made with the
same waves and in the same size, with names for their chords and with framed paths.

## Main result

* `KnotContact.Thin.KnotFamily.exists_isThin`
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Thin

open Braid

variable {n M q m : ℕ} {δ : ℝ}

/-- Thin knots lie in the ball of radius `2`. -/
theorem eventually_norm_lt {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (h : IsConfLoop ρ r z) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i θ, ‖point r z ε i θ‖ < 2 := by
  obtain ⟨C, hC⟩ := exists_forall_abs_le (fun i => (h.contDiff_r i).continuous) h.shift_r
  obtain ⟨D, hD⟩ := exists_forall_abs_le (fun i => (h.contDiff_z i).continuous) h.shift_z
  have h1 (C : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * C < 1 / 2 :=
    nhdsWithin_le_nhds (((continuous_id.mul continuous_const).tendsto' 0 0
      (zero_mul C)).eventually_lt_const one_half_pos)
  filter_upwards [h1 C, h1 D, self_mem_nhdsWithin] with ε hC' hD' hε i θ
  have h2 : |ε * r i θ| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hC i θ) hε.le).trans_lt hC'
  have h3 : |ε * z i θ| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hD i θ) hε.le).trans_lt hD'
  refine abs_lt_of_sq_lt_sq' ?_ zero_le_two |>.2
  rw [point, BranchedCover.norm_cyl_sq]
  have h6 := abs_lt.1 h2
  have h7 := abs_lt.1 h3
  nlinarith

/-- The thin knots of one word, with names of their chords, a point and framed paths. -/
private theorem eventually_exists_knot (hn : 0 < n) (hm : 0 < m) (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    {β : Blocks n} (hβ : β.IsClosed M) {r z : Fin n → ℝ → ℝ} (h : IsSliced m (β.slot M) r z)
    (hh : ConfHomotopic (β.slot M) (β.radius δ) (β.height δ) r z)
    (σ : ZMod (2 * m) → Equiv.Perm (Fin n)) {θ₀ : ℝ} (h0 : Real.sin (2 * m * θ₀) ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (K : SpaceKnot) (p : Space) (N : SlicedChord n m → ReebChord K)
      (S : LinkCoordinates K p) (path : ∀ c, FramedPath K S.normal c),
      (∀ a, K 0 a = point r z ε ⟨0, hn⟩ (n * a)) ∧ IsNaming r z ε σ N ∧ ‖p‖ ≤ 2 ∧
      (∃ (Θ : (Fin 3 → ℝ) → ℝ) (γ : ℝ × ℝ → ℝ), Continuous Θ ∧
        (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) ∧
        (∀ v A, Θ (v + turns A) = Θ v + 2 * Real.pi * (β.loopClass 1 * A 0 - A 1)) ∧
        S.IsFibreAngle (β.loopClass 2) γ ∧
        IsCutFraming θ₀ Θ γ fun x => (path (N x)).framedChord S) ∧
      IsClosure (BraidGroup.mk n (FreeGroup.mk β.reduceOption)) K ∧
      HasMorseLinkChords K p ∧ HasSimpleLines (unitConormal K ∪ unitFibre p) ∧
      ∀ s, ‖K 0 s‖ < 2 := by
  obtain rfl := hβ.length_eq
  have hρ := hβ.sameCycle
  filter_upwards [self_mem_nhdsWithin, h.exists_chords hm hρ, h.exists_isNaming hm hρ σ,
    eventually_exists_isFibreAngle h.toIsConfLoop, h.eventually_exists_framedPath hm h0,
    eventually_norm_lt h.toIsConfLoop] with ε hε h1 h2 h3 h4 h5
  obtain ⟨K, hK⟩ :=
    exists_knot (confHomotopic_shrink h.toIsConfLoop hε).symm.isConfLoop_right hρ ⟨0, hn⟩
  obtain ⟨N, hN⟩ := h2 K ⟨_, hK⟩
  obtain ⟨p, hp, hpK, hl⟩ := exists_point_hasMorseLinkChords (h1 K ⟨_, hK⟩).1
    (h1 K ⟨_, hK⟩).2.1 Metric.isOpen_ball ⟨0, Metric.mem_ball_self two_pos⟩
  obtain ⟨ν, hν⟩ := exists_isSeifertNormal K
  obtain ⟨R, hR⟩ := hν.exists_isTorusFrame
  let S : LinkCoordinates K p := ⟨ν, hν, R, hR, hpK.1⟩
  obtain ⟨r', z', hh', hw⟩ := β.exists_readsOn hδ
  obtain ⟨Θ, hΘ, hΘ', hΘt⟩ := exists_covectorAngle (hh.symm.trans hh') hw hρ hε hK hν
  obtain ⟨κ, γ, hκ, hγ⟩ := h3 K p _ hK S Θ hΘ hΘ' _ hΘt
  obtain ⟨path, hpath⟩ := h4 K p _ hK σ N hN S Θ _ hΘ hΘ' hΘt κ γ hγ
  have hκ' : β.loopClass 2 = κ := Int.ediv_eq_of_eq_mul_right two_ne_zero hκ.symm
  exact ⟨K, p, N, S, path, hK, hN, (mem_ball_zero_iff.1 hp).le,
    ⟨Θ, γ, hΘ, hΘ', hΘt, hκ' ▸ hγ, hpath⟩, β.isClosure_of_isKnot hδ hρ hh hε ⟨_, hK⟩, hpK, hl,
    fun s => hK s ▸ h5 _ _⟩

/-- **Families of thin knots exist**, with waves as deep as one likes, for each phase with which the
strands are in general position at the rational angles. -/
theorem KnotFamily.exists_isThin (hn : 0 < n) (hM₀ : 0 < M) (hM : ∃ β : Blocks n, β.IsClosed M)
    (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    (hg : ∀ (β : Blocks n) (x : ℚ), IsGeneralAt (β.radius δ) (β.height δ) (x * Real.pi)) :
    ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ T : KnotFamily n M q,
      T.IsThin δ b ε ∧ ∀ β : Blocks n, β.IsClosed M →
        IsClosure (BraidGroup.mk n (FreeGroup.mk β.reduceOption)) (T.knot β) ∧
        HasMorseLinkChords (T.knot β) (T.base β) ∧
        HasSimpleLines (unitConormal (T.knot β) ∪ unitFibre (T.base β)) ∧
        ∀ s, ‖T.knot β 0 s‖ < 2 := by
  classical
  obtain ⟨β₀, h₀⟩ := hM
  obtain ⟨b₀, hb⟩ := Blocks.exists_isSliced hg (fun β => β.isConfLoop hδ) M
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  have hMq : Tendsto (fun q => M * q) atTop atTop := tendsto_id.const_mul_atTop' hM₀
  refine ⟨b₀, fun b hb₀ => ?_⟩
  filter_upwards [hMq.eventually (hb b hb₀), hMq.eventually ((eventually_all_finite hfin).2
    fun β _ => confHomotopic_ripple (β.isConfLoop hδ) b (b ^ 2)), eventually_gt_atTop 0]
    with q h1 h2 hq
  have hm : 0 < M * q := Nat.mul_pos hM₀ hq
  have h0 : Real.sin (2 * (M * q : ℕ) * (9 * Real.pi / (4 * (M * q : ℕ)))) ≠ 0 := by
    have h3 : ((M * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have h4 : 2 * (M * q : ℕ) * (9 * Real.pi / (4 * (M * q : ℕ))) =
        Real.pi / 2 + (2 : ℕ) * (2 * Real.pi) := by
      field_simp
      norm_num
    rw [h4, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    exact one_ne_zero
  have h3 := (eventually_all_finite hfin).2 fun β hβ => eventually_imp_distrib_left.2
    fun hβ' : β.IsClosed M => eventually_exists_knot hn hm hδ hβ'
      (hβ ▸ h1 β hβ) (hβ ▸ h2 β hβ) (β.strandAt q) h0
  filter_upwards [h3] with ε h3
  have h4 (β : {β : Blocks n // β.IsClosed M}) := h3 β.1 β.2.length_eq β.2
  choose K p N S path hP using h4
  let f (β : Blocks n) : {β : Blocks n // β.IsClosed M} :=
    if h : β.IsClosed M then ⟨β, h⟩ else ⟨β₀, h₀⟩
  have hf (β) (h : β.IsClosed M) : (f β).1 = β := congrArg Subtype.val (dif_pos h)
  refine ⟨⟨fun β => K (f β), fun β => N (f β), fun β => p (f β), fun β => S (f β),
    fun β => path (f β)⟩, ⟨hn, fun β hβ => hβ.length_eq ▸ h1 β hβ.length_eq, fun β hβ => ?_,
      fun β hβ => ?_, fun β hβ => ?_, fun β hβ => ?_⟩, fun β hβ => ?_⟩
  all_goals
    have h4 := hP (f β)
    rw [hf β hβ] at h4
  exacts [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2]

end KnotContact.Thin

end
