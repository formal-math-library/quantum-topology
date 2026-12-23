/-
A flat saddle of a concordance gives a saddle between plane diagrams.
-/
import Canon.Lemmas.Knot.Concordance.SaddleGraph
import Canon.Lemmas.Knot.Concordance.SlabJoined
import Canon.Lemmas.Knot.Concordance.RegularSlab
import Canon.Lemmas.Knot.Concordance.ClearDirections
import Canon.Lemmas.Knot.Concordance.ProjectionPair
import Canon.Lemmas.Diagram.ProjectionBranch

/-!
# A flat saddle of a concordance

A slab of a concordance whose only critical point is a flat saddle: the level links below and
above have plane diagrams which differ by a saddle in a round disc.

The height is pushed down near the saddle point by a bump function, so that the critical value
drops below a level just under the critical level.  The level link of the old height at this
level is isotopic to the level link at the bottom of the slab, the level link of the new height
at the same level is isotopic to a level link at the top, and a projection along a direction
which is clear of the rest of the surface shows the two as diagrams which differ only in a round
disc: by the two branches of a hyperbola there.

The slab is a slab of a slab map (`Knot.IsSlabMap`), a map of the plane which is a concordance
over a set of heights containing the slab.

## Main results

* `Knot.IsSlabMap.exists_saddle_bump`: the bump function of a flat saddle.
* `Knot.IsSlabMap.exists_saddle_of_flat`: a slab with a flat saddle gives a saddle between
  plane diagrams.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace Knot

variable {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {S : Set ℝ}

/-- **The bump function of a flat saddle.**  For a slab map which is flat near `c`, with the
height `σ + X² - Y²` there, the value `σ` an inner point of the set of heights `S`, and for
every small radius `r` of the disc of the future diagram, there is a deck-invariant bump
function `β`, equal to `χ ((X² + Y²) / r²)` on the squares about the deck translates of `c` and
supported in the discs `X² + Y² ≤ r² / 2`, such that for all small `τ` the map with the height
pushed by `τ β` is a slab map over `S` whose height has the same critical points. -/
theorem IsSlabMap.exists_saddle_bump (hF : IsSlabMap F S) {c : ℝ × ℝ} (hcS : S ∈ 𝓝 (F c).2)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Q : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} (hQs : ∀ v w, Q v w = Q w v) (hQ : Function.Injective Q)
    (hflat : ∀ w : ℝ × ℝ, ‖w‖ ≤ ρ → F (c + w) = ((F c).1 + A w, (F c).2 + Q w w / 2))
    {X Y : ℝ × ℝ →L[ℝ] ℝ} (hdet : X (1, 0) * Y (0, 1) - X (0, 1) * Y (1, 0) ≠ 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hone : ∀ t, t ≤ 1 / 4 → χ t = 1)
    (hzero : ∀ t, 1 / 2 ≤ t → χ t = 0) (hχ01 : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ (β : ℝ × ℝ → ℝ) (η₀ : ℝ), 0 < η₀ ∧
      (∀ (w : ℝ × ℝ) (k : ℤ), ‖w‖ ≤ ρ →
        β (c + w + deck k) = χ ((X w ^ 2 + Y w ^ 2) / r ^ 2)) ∧
      (∀ p, |β p| ≤ 1) ∧
      (∀ p ∈ tsupport β, ∃ (w : ℝ × ℝ) (k : ℤ), p = c + w + deck k ∧ ‖w‖ < ρ ∧
        X w ^ 2 + Y w ^ 2 ≤ r ^ 2 / 2) ∧
      ∀ τ : ℝ, |τ| ≤ η₀ → IsSlabMap (fun p => ((F p).1, (F p).2 + τ * β p)) S ∧
        ∀ p, fderiv ℝ (fun p => (F p).2 + τ * β p) p = 0 ↔
          fderiv ℝ (fun p => (F p).2) p = 0 := by
  obtain ⟨ρ₁, hρ₁, hρ₁ρ, -, hshift⟩ := hF.exists_shift hcS hρ hQs hQ hflat
  obtain ⟨K, hK, hKle⟩ := exists_norm_le_of_forms hdet
  refine ⟨ρ₁ / (2 * K), by positivity, fun r hr hrr₀ => ?_⟩
  have hKr : K * r < ρ₁ := by
    have h1 : K * r ≤ K * (ρ₁ / (2 * K)) := by gcongr
    have h2 : K * (ρ₁ / (2 * K)) = ρ₁ / 2 := by field_simp
    linarith
  have hr2 : 0 < r ^ 2 := by positivity
  -- the disc of radius `r` in the coordinates lies inside the square of radius `ρ₁`
  have hsmall : ∀ w : ℝ × ℝ, X w ^ 2 + Y w ^ 2 ≤ r ^ 2 → ‖w‖ ≤ K * r := fun w hw =>
    hKle w r hr.le hw
  set β₀ : ℝ × ℝ → ℝ := fun w => χ ((X w ^ 2 + Y w ^ 2) / r ^ 2) with hβ₀
  have hβ₀sm : ContDiff ℝ ∞ β₀ := by
    refine hχ.comp ?_
    exact ((X.contDiff.pow 2).add (Y.contDiff.pow 2)).div_const _
  have hβ₀zero : ∀ w : ℝ × ℝ, r ^ 2 / 2 ≤ X w ^ 2 + Y w ^ 2 → β₀ w = 0 := fun w hw =>
    hzero _ (by rw [le_div_iff₀ hr2]; linarith)
  have hβ₀supp : ∀ w : ℝ × ℝ, ρ₁ ≤ ‖w‖ → β₀ w = 0 := by
    intro w hw
    apply hβ₀zero
    by_contra hlt
    have := hsmall w (by linarith [not_le.1 hlt])
    linarith
  have hβ₀one : ∃ ρ₂ > 0, ∀ w : ℝ × ℝ, ‖w‖ < ρ₂ → β₀ w = 1 := by
    have hcont : Continuous fun w : ℝ × ℝ => (X w ^ 2 + Y w ^ 2) / r ^ 2 := by fun_prop
    have h0 : (fun w : ℝ × ℝ => (X w ^ 2 + Y w ^ 2) / r ^ 2) 0 < 1 / 4 := by
      simp
    have hev : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), (X w ^ 2 + Y w ^ 2) / r ^ 2 < 1 / 4 :=
      hcont.continuousAt.eventually (gt_mem_nhds h0)
    obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ρ₂, hρ₂, fun w hw => hone _ (hball (by rwa [dist_zero_right])).le⟩
  obtain ⟨β, η₀, hη₀, -, hβper, hβeq, hβsupp, hτ⟩ := hshift β₀ hβ₀sm hβ₀supp hβ₀one
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hbump : ∀ (w : ℝ × ℝ) (k : ℤ), ‖w‖ ≤ ρ →
      β (c + w + deck k) = χ ((X w ^ 2 + Y w ^ 2) / r ^ 2) := by
    intro w k hw
    rw [apply_add_deck_of_forall hβper, hβeq w]
    exact lt_of_le_of_lt ((norm_fst_le w).trans (hw.trans hρ1)) hpi
  -- a point is in a square about a deck translate of `c` or the bump function vanishes
  have hsq : ∀ (p : ℝ × ℝ) (k : ℤ), ‖p - (c + deck k)‖ ≤ ρ →
      β p = χ ((X (p - (c + deck k)) ^ 2 + Y (p - (c + deck k)) ^ 2) / r ^ 2) := by
    intro p k hp
    have e : p = c + (p - (c + deck k)) + deck k := by abel
    conv_lhs => rw [e]
    exact hbump _ k hp
  have hfar : ∀ p : ℝ × ℝ, (∀ k : ℤ, K * r < ‖p - (c + deck k)‖) → β p = 0 := by
    intro p hp
    by_cases h : ∀ k : ℤ, ρ₁ ≤ ‖p - (c + deck k)‖
    · exact hβsupp p h
    · simp only [not_forall, not_le] at h
      obtain ⟨k, hk⟩ := h
      rw [hsq p k (hk.le.trans hρ₁ρ)]
      apply hβ₀zero
      by_contra hlt
      have := hsmall (p - (c + deck k)) (by linarith [not_le.1 hlt])
      linarith [hp k]
  refine ⟨β, η₀, hη₀, hbump, fun p => ?_, fun p hp => ?_, hτ⟩
  · by_cases h : ∀ k : ℤ, K * r < ‖p - (c + deck k)‖
    · rw [hfar p h, abs_zero]
      exact zero_le_one
    · simp only [not_forall, not_lt] at h
      obtain ⟨k, hk⟩ := h
      rw [hsq p k ((hk.trans hKr.le).trans hρ₁ρ), abs_of_nonneg (hχ01 _).1]
      exact (hχ01 _).2
  · -- the support
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    apply (notMem_tsupport_iff_eventuallyEq.2 ?_) hp
    by_cases h : ∃ k : ℤ, ‖p - (c + deck k)‖ < ρ
    · obtain ⟨k, hk⟩ := h
      have hlt := hcon (p - (c + deck k)) k (by abel) hk
      have hopen : IsOpen {q : ℝ × ℝ | ‖q - (c + deck k)‖ < ρ ∧
          r ^ 2 / 2 < X (q - (c + deck k)) ^ 2 + Y (q - (c + deck k)) ^ 2} := by
        have h1 : Continuous fun q : ℝ × ℝ => ‖q - (c + deck k)‖ := by fun_prop
        have h2 : Continuous fun q : ℝ × ℝ =>
            X (q - (c + deck k)) ^ 2 + Y (q - (c + deck k)) ^ 2 := by fun_prop
        exact (isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_const h2)
      filter_upwards [hopen.mem_nhds ⟨hk, hlt⟩] with q hq
      rw [hsq q k hq.1.le]
      exact hβ₀zero _ hq.2.le
    · simp only [not_exists, not_lt] at h
      have h' : ∀ k : ℤ, K * r < ‖p - (c + deck k)‖ := fun k =>
        lt_of_lt_of_le (hKr.trans_le hρ₁ρ) (h k)
      filter_upwards [eventually_forall_lt_norm_sub_deck h'] with q hq
      exact hfar q hq

/-- **A slab with a flat saddle.**  Let the height of a slab map have, in the slab between the
levels `a` and `b`, which lies in its set of heights, only the critical points `c + deck k`, and
let the map be flat near `c`: affine in space, with an indefinite nondegenerate quadratic form
as height.  Then a level link at the height `a` and a suitable level link at the height `b` have
plane diagrams which differ by a saddle in a round disc, and components with a common branch off
the disc are joined inside the slab. -/
theorem IsSlabMap.exists_saddle_of_flat (hF : IsSlabMap F S) {a b : ℝ} (hS : Icc a b ⊆ S)
    {c : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : Function.Injective A)
    {Q : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} (hQs : ∀ v w, Q v w = Q w v) (hQ : Function.Injective Q)
    (hneg : ∃ v, Q v v < 0) (hpos : ∃ u, 0 < Q u u)
    (hflat : ∀ w : ℝ × ℝ, ‖w‖ ≤ ρ → F (c + w) = ((F c).1 + A w, (F c).2 + Q w w / 2))
    (hac : a < (F c).2) (hcb : (F c).2 < b)
    (huniq : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ∈ Icc a b →
      ∃ k : ℤ, p = c + deck k)
    {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {γ : Fin n → ℝ → ℝ × ℝ} (hL : IsLevelLink F a L γ) :
    ∃ (n' : ℕ) (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')
      (γ' : Fin n' → ℝ → ℝ × ℝ) (D : Diagram.PlaneDiagram n) (D' : Diagram.PlaneDiagram n')
      (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      IsLevelLink F b L' γ' ∧ D.IsDiagramOf L ∧ D'.IsDiagramOf L' ∧ D.IsSaddleIn D' x r ∧
      ∀ i j, D.SharesBranchOff D' x r i j →
        SlabJoined (fun p => (F p).2) a b (γ i 0) (γ' j 0) := by
  -- a radius at most `1`
  obtain ⟨ρ', hρ', hρ'ρ, hρ'1⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ ρ' ≤ 1 :=
    ⟨min ρ 1, lt_min hρ one_pos, min_le_left _ _, min_le_right _ _⟩
  have hflat' : ∀ w : ℝ × ℝ, ‖w‖ ≤ ρ' →
      F (c + w) = ((F c).1 + A w, (F c).2 + Q w w / 2) := fun w hw => hflat w (hw.trans hρ'ρ)
  set σ := (F c).2 with hσ
  have hgA : IsAnnulusHeight fun p => (F p).2 := hF.isAnnulusHeight
  have hgper : ∀ (x : ℝ × ℝ) (k : ℤ), (F (x + deck k)).2 = (F x).2 := fun x k => by
    rw [hF.apply_add_deck]
  -- the coordinates of the saddle
  obtain ⟨X, Y, hXY, hdet⟩ := exists_saddle_coordinates Q hQs hneg hpos
  have hflatXY : ∀ w : ℝ × ℝ, ‖w‖ ≤ ρ' →
      F (c + w) = ((F c).1 + A w, σ + (X w ^ 2 - Y w ^ 2)) := fun w hw => by
    rw [hflat' w hw, hXY]
  obtain ⟨B, hB⟩ := exists_plane_map X Y
  obtain ⟨K, hK, hKle⟩ := exists_norm_le_of_forms hdet.ne
  have hBinj : Function.Injective B := by
    intro w w' hww
    have h1 : !₂[X w, Y w] = !₂[X w', Y w'] := by rw [← hB, ← hB, hww]
    have hX : X (w - w') = 0 := by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h1
      rw [map_sub]
      simpa [sub_eq_zero] using this
    have hY : Y (w - w') = 0 := by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h1
      rw [map_sub]
      simpa [sub_eq_zero] using this
    have h2 := hKle (w - w') 0 le_rfl (by rw [hX, hY]; simp)
    rw [mul_zero] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  -- clear directions
  have huniq' : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 = (F c).2 →
      ∃ k : ℤ, p = c + deck k := fun p hp hv =>
    huniq p hp (by rw [hv]; exact ⟨hac.le, hcb.le⟩)
  have hcS : S ∈ 𝓝 (F c).2 := Filter.mem_of_superset (Icc_mem_nhds hac hcb) hS
  obtain ⟨v₀, δ, hδ, hdir⟩ := hF.exists_clear_directions (hS ⟨hac.le, hcb.le⟩) hρ' A huniq'
  have hv₀A : v₀ ∉ range A := (hdir v₀ (by rw [sub_self, norm_zero]; exact hδ)).2.1
  -- the cutoff function and the bump function
  obtain ⟨χ, hχ, hanti, hone, hzero, hχ01⟩ := exists_antitone_cutoff
  obtain ⟨r₀, hr₀, hbumps⟩ := hF.exists_saddle_bump hcS hρ' hρ'1 hQs hQ hflat' hdet.ne hχ hone
    hzero hχ01
  -- the radius of the disc
  set m := min (σ - a) (b - σ) with hm
  have hm0 : 0 < m := lt_min (sub_pos.2 hac) (sub_pos.2 hcb)
  obtain ⟨r, hr, hrr₀, hrK, hr1, hrm⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ K * r < min δ ρ' ∧ r ≤ 1 ∧
      r ≤ m / 2 := by
    have hδρ : 0 < min δ ρ' := lt_min hδ hρ'
    refine ⟨min (min r₀ (min δ ρ' / (2 * K))) (min 1 (m / 2)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
    have h1 : K * min (min r₀ (min δ ρ' / (2 * K))) (min 1 (m / 2)) ≤
        K * (min δ ρ' / (2 * K)) := by
      gcongr
      exact (min_le_left _ _).trans (min_le_right _ _)
    have h2 : K * (min δ ρ' / (2 * K)) = min δ ρ' / 2 := by field_simp
    linarith
  have hr2m : r ^ 2 < m := by nlinarith
  have hsmall : ∀ w : ℝ × ℝ, X w ^ 2 + Y w ^ 2 ≤ r ^ 2 → ‖w‖ ≤ δ ∧ ‖w‖ < ρ' := fun w hw => by
    have h1 := hKle w r hr.le hw
    exact ⟨by linarith [min_le_left δ ρ'], by linarith [min_le_right δ ρ']⟩
  obtain ⟨β, η₀, hη₀, hbump, hβle, hβsupp, hτ⟩ := hbumps r hr hrr₀
  have hβc : ∀ k : ℤ, β (c + deck k) = 1 := fun k => by
    have h := hbump 0 k (by rw [norm_zero]; exact hρ'.le)
    rw [add_zero] at h
    rw [h]
    exact hone _ (by simp)
  -- the height on the support of the bump function
  have hsupp : ∀ p ∈ tsupport β, |(F p).2 - σ| ≤ r ^ 2 / 2 := by
    intro p hp
    obtain ⟨w, k, rfl, hw, hle⟩ := hβsupp p hp
    rw [hF.apply_add_deck, hflatXY w hw.le]
    have e : σ + (X w ^ 2 - Y w ^ 2) - σ = X w ^ 2 - Y w ^ 2 := by ring
    show |σ + (X w ^ 2 - Y w ^ 2) - σ| ≤ r ^ 2 / 2
    rw [e, abs_le]
    constructor <;> nlinarith [sq_nonneg (X w), sq_nonneg (Y w)]
  have hsupp' : ∀ p, β p ≠ 0 → |(F p).2 - σ| ≤ r ^ 2 / 2 := fun p hp =>
    hsupp p (subset_tsupport β hp)
  have hσa : r ^ 2 < σ - a := lt_of_lt_of_le hr2m (min_le_left _ _)
  have hσb : r ^ 2 < b - σ := lt_of_lt_of_le hr2m (min_le_right _ _)
  have hr2 : 0 < r ^ 2 := by positivity
  -- the depth of the two levels below the critical level
  obtain ⟨ε, hε, hεη, hεδ, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ η₀ ∧ 3 * ε ≤ δ ∧ ε ≤ r ^ 2 / 4 := by
    refine ⟨min (min (η₀ / 2) (δ / 3)) (r ^ 2 / 4), by positivity, ?_, ?_, min_le_right _ _⟩
    · have h1 : min (min (η₀ / 2) (δ / 3)) (r ^ 2 / 4) ≤ η₀ / 2 :=
        (min_le_left _ _).trans (min_le_left _ _)
      linarith
    · have h1 : min (min (η₀ / 2) (δ / 3)) (r ^ 2 / 4) ≤ δ / 3 :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
  obtain ⟨hG, hcrit⟩ := hτ (-(2 * ε)) (by rw [abs_neg, abs_of_pos (by positivity)]; exact hεη)
  -- the slab below: the level link at the height `σ - ε`
  have hreg₁ : ∀ p, (F p).2 ∈ Icc a (σ - ε) → fderiv ℝ (fun p => (F p).2) p ≠ 0 := by
    intro p hp h0
    obtain ⟨k, rfl⟩ := huniq p h0 ⟨hp.1, by linarith [hp.2]⟩
    rw [hF.apply_add_deck] at hp
    linarith [hp.2]
  obtain ⟨L₁, γ₁, hL₁, hiso₁, hpath₁⟩ :=
    hL.exists_isLevelLink_of_regular hF (by linarith)
      (fun y hy => hS ⟨hy.1, by linarith [hy.2]⟩) hreg₁
  -- the slab above for the bumped height
  have hmem : ∀ p, (F p).2 + -(2 * ε) * β p ∈ Icc (σ - ε) b → (F p).2 ∈ Icc a b := by
    intro p hp
    by_cases h0 : β p = 0
    · rw [h0, mul_zero, add_zero] at hp
      exact ⟨by linarith [hp.1], hp.2⟩
    · have := abs_le.1 (hsupp' p h0)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hreg₂ : ∀ p, (F p).2 + -(2 * ε) * β p ∈ Icc (σ - ε) b →
      fderiv ℝ (fun p => (F p).2 + -(2 * ε) * β p) p ≠ 0 := by
    intro p hp h0
    obtain ⟨k, rfl⟩ := huniq p ((hcrit p).1 h0) (hmem p hp)
    rw [hF.apply_add_deck, hβc] at hp
    linarith [hp.1]
  obtain ⟨n₂, L₂, γ₂, hL₂⟩ := hG.exists_isLevelLink (c := σ - ε)
    (hS ⟨by linarith, by linarith⟩)
    (fun p hp => hreg₂ p (by rw [show (F p).2 + -(2 * ε) * β p = σ - ε from hp]
                             exact ⟨le_rfl, by linarith⟩))
  obtain ⟨L', γ', hL'G, hiso₂, hpath₂⟩ :=
    hL₂.exists_isLevelLink_of_regular hG (by linarith)
      (fun y hy => hS ⟨by linarith [hy.1], hy.2⟩) hreg₂
  have hL' : IsLevelLink F b L' γ' := by
    refine hL'G.of_eventuallyEq (fun p hp => ?_) (fun p hp => ?_)
    · have h0 : β p = 0 := by
        by_contra h0
        have := abs_le.1 (hsupp' p h0)
        linarith [this.2]
      show (F p).2 + -(2 * ε) * β p = b
      rw [h0, mul_zero, add_zero, hp]
    · have hp' : (F p).2 + -(2 * ε) * β p = b := hp
      have hnot : p ∉ tsupport β := by
        intro hmem'
        have h1 := abs_le.1 (hsupp p hmem')
        have h2 := abs_le.1 (hβle p)
        nlinarith [h1.2, h2.1, h2.2]
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with q hq
      refine Prod.ext rfl ?_
      show (F q).2 = (F q).2 + -(2 * ε) * β q
      rw [hq]
      simp
  -- the projection
  obtain ⟨v, Φ, D₁, D₂, hv, hvA, hproj, hfib, hisoΦ₁, hisoΦ₂, hD₁, hD₂⟩ :=
    Link.exists_isProjectionOf_mapEquiv_pair L₁ L₂ A hA B hBinj hv₀A hδ
  have hS : IsSaddleChart F c (F c).1 σ A X Y ρ' δ r χ β v Φ :=
    { pos := hr
      injective := hA
      det_neg := hdet
      flat := hflatXY
      smooth := hχ
      antitone := hanti
      one := hone
      zero := hzero
      bump := hbump
      abs_bump_le := hβle
      tsupport_subset := hβsupp
      small := hsmall
      notMem := hvA
      clear := (hdir v hv).2.2
      proj := fun w => by rw [hproj, hB]
      fibre := hfib }
  set x := Diagram.vertProj (Φ (F c).1) with hx
  -- the two diagrams in the disc
  have hgr₁ := hS.isGraphArcsIn_lower hF hε hεr (by linarith) hL₁ hD₁
  have hgr₂ := hS.isGraphArcsIn_upper hF hε hεr hεδ hG hL₂ hD₂
  -- the two level links off the disc
  have e0 : (fun p => ((F p).1, (F p).2 + 0 * β p)) = F := by
    funext p
    simp
  have hG₀ : IsSlabMap (fun p => ((F p).1, (F p).2 + 0 * β p)) S := by
    rw [e0]
    exact hF
  have hL₁₀ : IsLevelLink (fun p => ((F p).1, (F p).2 + 0 * β p)) (σ - ε) L₁ γ₁ := by
    rw [e0]
    exact hL₁
  have hC₁ : ∀ i s, D₁ i s ∉ ball x r → ∃ (j : Fin n₂) (t : ℝ) (k : ℤ),
      γ₁ i s = γ₂ j t + deck k ∧ L₂ j t = L₁ i s ∧
        ∃ κ : ℝ, 0 < κ ∧ deriv (L₂ j) t = κ • deriv (L₁ i) s := fun i s hs =>
    hS.exists_common_point hF hG₀ hG hL₁₀ hL₂ (by rw [← Link.mapEquiv_apply, ← hD₁.1]; exact hs)
  have hC₂ : ∀ j t, D₂ j t ∉ ball x r → ∃ (i : Fin n) (s : ℝ) (k : ℤ),
      γ₂ j t = γ₁ i s + deck k ∧ L₁ i s = L₂ j t ∧
        ∃ κ : ℝ, 0 < κ ∧ deriv (L₁ i) s = κ • deriv (L₂ j) t := fun j t ht =>
    hS.exists_common_point hF hG hG₀ hL₂ hL₁₀ (by rw [← Link.mapEquiv_apply, ← hD₂.1]; exact ht)
  have hM₁ : ∀ i s, D₁ i s ∉ ball x r → ∃ j t, (L₂.mapEquiv Φ) j t = (L₁.mapEquiv Φ) i s ∧
      ∃ κ : ℝ, 0 < κ ∧ deriv ((L₂.mapEquiv Φ) j) t = κ • deriv ((L₁.mapEquiv Φ) i) s := by
    intro i s hs
    obtain ⟨j, t, -, -, hΛ, κ, hκ, hd⟩ := hC₁ i s hs
    refine ⟨j, t, by rw [Link.mapEquiv_apply, Link.mapEquiv_apply, hΛ], κ, hκ, ?_⟩
    rw [Link.deriv_mapEquiv, Link.deriv_mapEquiv, hd, map_smul]
  have hM₂ : ∀ j t, D₂ j t ∉ ball x r → ∃ i s, (L₂.mapEquiv Φ) j t = (L₁.mapEquiv Φ) i s ∧
      ∃ κ : ℝ, 0 < κ ∧ deriv ((L₂.mapEquiv Φ) j) t = κ • deriv ((L₁.mapEquiv Φ) i) s := by
    intro j t ht
    obtain ⟨i, s, -, -, hΛ, κ, hκ, hd⟩ := hC₂ j t ht
    refine ⟨i, s, by rw [Link.mapEquiv_apply, Link.mapEquiv_apply, hΛ], κ⁻¹, inv_pos.2 hκ, ?_⟩
    rw [Link.deriv_mapEquiv, Link.deriv_mapEquiv, hd, map_smul, smul_smul,
      inv_mul_cancel₀ hκ.ne', one_smul]
  obtain ⟨hoff, hoff'⟩ := hD₁.exists_sameBranch hD₂ hM₁ hM₂
  -- the saddle
  have hX₁ : 0 < Real.sqrt ((r ^ 2 - ε) / 2) := Real.sqrt_pos.2 (by linarith)
  have hY₁ : 0 < Real.sqrt ((r ^ 2 + ε) / 2) := Real.sqrt_pos.2 (by linarith)
  have hsum : Real.sqrt ((r ^ 2 - ε) / 2) ^ 2 + Real.sqrt ((r ^ 2 + ε) / 2) ^ 2 = r ^ 2 := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  have he₁ : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have he₂ : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[-(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) 1,
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) 0] := by
    ext j
    fin_cases j <;> simp
  have hsaddle : D₁.IsSaddleIn D₂ x r :=
    Diagram.PlaneDiagram.isSaddleIn_of_isGraphArcsIn he₁ he₂ hX₁ hY₁ hr hsum hoff hoff' hgr₁ hgr₂
  refine ⟨n₂, L', γ', D₁, D₂, x, r, hL', ⟨L₁.mapEquiv Φ, hiso₁.trans hisoΦ₁, hD₁⟩,
    ⟨L₂.mapEquiv Φ, hiso₂.symm.trans hisoΦ₂, hD₂⟩, hsaddle, ?_⟩
  -- components with a common branch off the disc are joined inside the slab
  rintro i j ⟨s, t, hs, hb⟩
  obtain ⟨j₁, t₁, k, hk, hΛ, κ, hκ, hd⟩ := hC₁ i s hs
  have hsp : Diagram.SameParam j j₁ t t₁ := by
    refine hD₁.sameParam_of_sameBranch hD₂ hb
      (by rw [Link.mapEquiv_apply, Link.mapEquiv_apply, hΛ]) hκ ?_
    rw [Link.deriv_mapEquiv, Link.deriv_mapEquiv, hd, map_smul]
  obtain ⟨rfl, -⟩ := hsp
  have h1 : SlabJoined (fun p => (F p).2) a b (γ i 0) (γ i s) :=
    hL.slabJoined ⟨le_rfl, by linarith⟩ i 0 s
  have h2 : SlabJoined (fun p => (F p).2) a b (γ i s) (γ₁ i s) := by
    obtain ⟨δp, hδp, hin, hp0, hp1⟩ := hpath₁ i s
    exact SlabJoined.of_path hδp (fun u hu => ⟨(hin u hu).1, by linarith [(hin u hu).2]⟩) hp0 hp1
  have h3 : SlabJoined (fun p => (F p).2) a b (γ₁ i s) (γ₂ j t₁) :=
    ⟨fun _ => γ₁ i s, continuous_const, fun _ _ => by
      show (F (γ₁ i s)).2 ∈ Icc a b
      rw [hL₁.snd_apply]
      exact ⟨by linarith, by linarith⟩, rfl, k, hk⟩
  have h4 : SlabJoined (fun p => (F p).2) a b (γ₂ j t₁) (γ' j t₁) := by
    obtain ⟨δp, hδp, hin, hp0, hp1⟩ := hpath₂ j t₁
    exact SlabJoined.of_path hδp (fun u hu => hmem _ (hin u hu)) hp0 hp1
  have h5 : SlabJoined (fun p => (F p).2) a b (γ' j t₁) (γ' j 0) :=
    hL'.slabJoined ⟨by linarith, le_rfl⟩ j t₁ 0
  exact (((h1.trans hgper h2).trans hgper h3).trans hgper h4).trans hgper h5

end Knot
