import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Phase
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Symmetric
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Transport
import Canon.Lemmas.FurtherProofs.SeidelSmith.MirrorConnected

/-!
# Symmetric motions

A motion of points that stay symmetric to the imaginary axis carries the points of the fibre that
are their own mirror images to such points, and their gradings are constant.  If it brings the
points back to where they started, then this graded Lagrangian submanifold is joined to itself over
the motion, up to a shift of the grading.

## Main results

* `FurtherTheory.SymplecticKhovanov.areJoined_mirror`
* `FurtherTheory.SymplecticKhovanov.exists_areJoined_mirror`
-/

open EmbeddedKahler Function FurtherProofs.SeidelSmith SeidelSmith.Transport Set
  SymplecticKhovanov
open scoped ComplexConjugate ContDiff

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

/-- The points that are their own mirror images, as a constant path. -/
theorem isExactPath_mirror_eq (hn : 1 ≤ n) {t : Fin (2 * n) → ℂ} (ht : Injective t)
    (h0 : ∑ k, t k = 0) : IsExactPath (2 * n) (fun _ => fibre n t)
      {y | y ∈ fibre n t ∧ mirror n y = y} fun _ => id := by
  obtain ⟨-, h1, h2, -, -, k, hk, hθ⟩ := isCompactExactLagrangian_mirror_eq hn h0 ht
  refine ⟨h2, isSubmanifold_mirror_eq hn h0 ht, contDiff_snd, fun _ _ => rfl, fun _ _ => h1,
    fun _ _ => injective_id.injOn, fun _ _ y _ v _ hv => ?_, fun _ => k, hk.comp contDiff_snd,
    fun _ _ y hy v hv => ?_⟩
  · simpa using hv
  · rw [hθ y hy v hv, fderiv_id]
    rfl

/-- The gradings of the points that are their own mirror images are constant. -/
theorem exists_eq_of_isGrading_mirror (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ} (hi : Injective μ)
    (hμ : ∑ k, μ k = 0) (hs : ∀ k, μ k.rev = -conj (μ k)) (hr : ∀ k, (μ k).re ≠ 0)
    {a : Slice n → ℝ} (ha : IsGrading (fibreVolume n) {y | y ∈ fibre n μ ∧ mirror n y = y} a) :
    ∃ t, ∀ y ∈ {y | y ∈ fibre n μ ∧ mirror n y = y}, a y = t := by
  obtain ⟨u, hu⟩ := SeidelSmith.exists_phase_of_mirror_eq hn
  obtain ⟨y₀, hy₀⟩ := (isConnected_mirror_eq hμ hs hr).nonempty
  have h := fun y hy => hu hi (fun y hy => hy) hy (ha.2 y hy)
  exact ⟨a y₀, fun y hy => mul_left_cancel₀ Real.two_pi_pos.ne'
    (Circle.isCoveringMap_exp.constOn_of_comp (isConnected_mirror_eq hμ hs hr).isPreconnected
      (continuousOn_const.mul ha.1) (fun y hy y' hy' => Circle.ext ((h y hy).trans (h y' hy').symm))
      hy hy₀)⟩

/-- **Symmetric motions join the Lagrangian submanifolds of the points that are their own mirror
images**, with constant gradings. -/
theorem areJoined_mirror (hn : 1 ≤ n) {c : ℝ → Fin (2 * n) → ℂ} (hc : ContDiff ℝ ∞ c)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective (c r) ∧ ∑ k, c r k = 0)
    (hs : ∀ r k, c r k.rev = -conj (c r k)) {t : ℝ}
    (ht : IsGrading (fibreVolume n) {y | y ∈ fibre n (c 0) ∧ mirror n y = y} fun _ => t) :
    AreJoined (fibreVolume n) (fun r => fibre n (c r)) {y | y ∈ fibre n (c 0) ∧ mirror n y = y}
      (fun _ => t) {y | y ∈ fibre n (c 1) ∧ mirror n y = y} fun _ => t := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hG := isTameFamily_fibreEquation hn
  have hO : ∀ r ∈ Icc (0 : ℝ) 1, c r ∈ {μ | Injective μ} := fun r hr => (hi r hr).1
  have hF : ∀ r, level (fibreEquation n) (c r) = fibre n (c r) := fun r => level_fibreEquation hn _
  obtain ⟨φ, hφ⟩ := hG.exists_isEvolution (isCompact_Icc.image hc.continuous)
    (image_subset_iff.2 hO) (b := fun p : ℝ × ℝ => c p.2) (hc.comp contDiff_snd)
    (σ := fun _ => 0) contDiff_const (S := univ) (ordConnected_Icc (a := (0 : ℝ)) (b := 1))
    fun _ _ s hs => mem_image_of_mem c hs
  have h2 := IsExactPath.evolution (b := fun p => c p.2) (p := fun _ => 0) (q := fun r => r)
    (f := fun _ => id) (A := {y | y ∈ fibre n (c 0) ∧ mirror n y = y}) (d := 2 * n) (by
      simp only [hF]
      exact isExactPath_mirror_eq hn (hi 0 h00).1 (hi 0 h00).2) hG contDiff_const (subset_univ _)
    ordConnected_Icc hφ contDiff_const contDiff_id (fun _ _ => h00) (fun _ hr => hr)
    fun _ _ => hO 0 h00
  simp only [hφ.self, image_id', id] at h2
  obtain ⟨θ, hθ, -⟩ := h2.exists_isGradedPath hG (isVolumeFamily_fibreEquation hn) hO ht
  -- the transport keeps the points that are their own mirror images
  have h3 : ∀ q, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ fibre n (c r), mirror n y = y →
      φ q r s y ∈ fibre n (c s) ∧ mirror n (φ q r s y) = φ q r s y := by
    intro q r hr s hs' y hy hy'
    have h4 := ordConnected_Icc.uIcc_subset hr hs'
    rw [← hF] at hy ⊢
    refine ⟨hφ.mem q trivial r hr s hs' y hy, ?_⟩
    rw [hφ.mirror_apply hG trivial h4 (fun t ht => hO t (h4 ht)) (fun t _ z hz => ?_) hy, hy']
    rw [hF] at hz ⊢
    exact mirror_mem_fibre_of_symmetric (e := Fin.revPerm) (hs t) hz
  obtain ⟨u, hu⟩ := SeidelSmith.exists_phase_of_mirror_eq hn
  refine ⟨_, fun _ _ => t, ⟨hθ.toIsExactPath.congr fun r _ => hF r, continuousOn_const,
    fun y hy r hr => ?_⟩, fun _ _ => rfl, Subset.antisymm ?_ fun y hy => ⟨φ 1 1 0 y,
      h3 1 1 h11 0 h00 y hy.1 hy.2, by beta_reduce; rw [hφ.comp, hφ.self]⟩, fun _ _ => rfl⟩
  · have h4 := hθ.hasSquaredPhase y hy r hr
    have h5 := (hu (hO r hr) (by
      rintro _ ⟨z, hz, rfl⟩
      exact h3 r 0 h00 r hr z hz.1 hz.2) (mem_image_of_mem _ hy) h4).trans
        (hu (hO 0 h00) (fun z hz => hz) hy (ht.2 y hy)).symm
    rwa [Circle.ext h5] at h4
  · rintro _ ⟨y, hy, rfl⟩
    exact h3 1 0 h00 1 h11 y hy.1 hy.2

/-- **Symmetric motions join the Lagrangian submanifold of the points that are their own mirror
images to itself**, up to a shift of the grading. -/
theorem exists_areJoined_mirror (hn : 1 ≤ n) {c : ℝ → Fin (2 * n) → ℂ} (hc : ContDiff ℝ ∞ c)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective (c r) ∧ ∑ k, c r k = 0) (h1 : range (c 1) = range (c 0))
    (hs : ∀ r k, c r k.rev = -conj (c r k)) (hr : ∀ k, (c 0 k).re ≠ 0) {L : Set (Slice n)}
    (hL : L = {y | y ∈ fibre n (c 0) ∧ mirror n y = y}) {a a' : Slice n → ℝ}
    (ha : IsGrading (fibreVolume n) L a) (ha' : IsGrading (fibreVolume n) L a') :
    ∃ m : ℤ, AreJoined (fibreVolume n) (fun r => fibre n (c r)) L a L fun y => a' y + m := by
  have h00 := hi 0 (left_mem_Icc.2 zero_le_one)
  have h2 := SeidelSmith.fibre_eq_of_range_eq h00.1 (hi 1 (right_mem_Icc.2 zero_le_one)).1 h1
  subst hL
  obtain ⟨t, ht⟩ := exists_eq_of_isGrading_mirror hn h00.1 h00.2 (hs 0) hr ha
  obtain ⟨t', ht'⟩ := exists_eq_of_isGrading_mirror hn h00.1 h00.2 (hs 0) hr ha'
  obtain ⟨y₀, hy₀⟩ := (isConnected_mirror_eq h00.2 (hs 0) hr).nonempty
  have h3 := SymplecticKhovanov.phase_unique (ha.2 y₀ hy₀) (ha'.2 y₀ hy₀)
  rw [ht y₀ hy₀, ht' y₀ hy₀] at h3
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h3
  obtain ⟨f, θ, hf, h4, h5, h6⟩ := areJoined_mirror hn hc hi hs (t := t)
    ⟨continuousOn_const, fun y hy => ht y hy ▸ ha.2 y hy⟩
  rw [h2] at h5
  refine ⟨m, f, θ, hf, fun y hy => (h4 y hy).trans (ht y hy).symm, h5, fun y hy => ?_⟩
  beta_reduce
  rw [ht' _ (h5 ▸ mem_image_of_mem _ hy), ← h6 y hy]
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination -hm)

end FurtherTheory.SymplecticKhovanov
